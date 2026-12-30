module

public import Referee

@[expose] public section

noncomputable section
namespace RiemannHeat
open MvPolynomial Matrix Real Set
open scoped RealInnerProductSpace

abbrev R3 := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

def partialAt (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

def D (f : R3 → ℝ) (x : R3) (i : Fin 3) : ℝ := partialAt i f x

def L (f : R3 → ℝ) (x : R3) : ℝ :=
  partialAt 0 (partialAt 0 f) x + partialAt 1 (partialAt 1 f) x +
    partialAt 2 (partialAt 2 f) x

def Sym {K : Type} [CommRing K] (A : Mat K) : Prop := ∀ i j, A i j = A j i
def Orth {K : Type} [CommRing K] (A : Mat K) : Prop := A * Aᵀ = 1
def Proj {K : Type} [CommRing K] (A : Mat K) : Prop := Sym A ∧ A * A = A

def lin {K : Type} [CommRing K] (A : Mat K) (i : Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ j, C (A i j) * X j

def quadForm {K : Type} [CommRing K] (A : Mat K) : MvPolynomial (Fin 3) K :=
  ∑ i, X i * lin A i

def rotate {K : Type} [CommRing K] (A : Mat K) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (lin A)

def polyLap {K : Type} [CommRing K] (p : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

def polyX : Poly := X 0
def polyY : Poly := X 1
def polyZ : Poly := X 2
def polyRho : Poly := polyX ^ 2 + polyY ^ 2
def polyR : Poly := polyRho + polyZ ^ 2
def polyQ5 : Poly := polyRho + 2 * polyZ ^ 2

def Solid (n : ℕ) (f : Poly) : Prop := f.IsHomogeneous n ∧ polyLap f = 0
def Planar (n : ℕ) (f : Poly) : Prop := Solid n f ∧ pderiv 2 f = 0

def fifth (a : ℝ) (H : Poly) : Poly := polyQ5 * (C a * (3 * polyRho ^ 2 + 2 * polyQ5 ^ 2) + H)

def q6 (t j : ℝ) : Poly := C (1 + t) * polyX ^ 2 + C (1 - t) * polyY ^ 2 + C j * polyZ ^ 2

def tail6 (t k : ℝ) : Poly := C (12 * (1 - t ^ 2)) * (polyX ^ 2 * polyY ^ 2) + C k * polyZ ^ 4

def sixth (t j : ℝ) : Poly :=
  q6 t j * (q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0))

def realPart (v : Poly) (p : MvPolynomial (Fin 3) ℂ) : Prop :=
  MvPolynomial.map Complex.ofRealHom v =
    C (1 / 2 : ℂ) * (p + MvPolynomial.map (starRingEnd ℂ) p)

def onto (u : Fin 3 → ℂ) : Mat ℂ := Matrix.of fun i j => u i * u j / (u ⬝ᵥ u)

def First (v : Poly) : Prop :=
  (∃ k h : Poly, Solid 6 k ∧ Solid 4 h ∧ v = k + polyR * h) ∨
  (v.IsHomogeneous 6 ∧ pderiv 2 v = 0) ∨
  (∃ (M : Mat ℝ) (a : ℝ) (k : Poly), Proj M ∧ M ≠ 0 ∧ Solid 6 k ∧ v = k + C a * quadForm M ^ 3) ∨
  ∃ a b c d : ℝ,
    v = C a * polyRho ^ 3 + C b * (polyRho ^ 2 * polyZ ^ 2) +
      C c * ((polyZ ^ 2) ^ 2 * polyRho) + C d * (polyZ ^ 2) ^ 3

def Second (v : Poly) : Prop :=
  (∃ (M N : Mat ℝ) (a b : ℝ), Proj M ∧ Proj N ∧
    v = C a * quadForm M ^ 3 + C b * quadForm N ^ 3) ∨
  ∃ (u : Fin 3 → ℂ) (γ : ℂ) (M : Mat ℂ), u ⬝ᵥ u ≠ 0 ∧
    (M = onto u ∨ M = 1 - onto u) ∧ realPart v (C γ * quadForm M ^ 3)

def Third (v : Poly) : Prop :=
  ∃ (M N : Mat ℝ) (a δ : ℝ), Proj M ∧ Sym N ∧
    (δ = 1 ∨ δ = 0 ∨ δ = 1 / 2) ∧ M * N + N * M = (2 * δ) • N ∧
    v = quadForm M ^ 2 * (C a * quadForm M + quadForm N)

def Fourth (v : Poly) : Prop :=
  ∃ (ν : Fin 3 → ℝ) (u w : Fin 3 → ℂ) (a b c d γ : ℂ),
    ν ≠ 0 ∧ (∑ i, (ν i : ℂ) * u i = 0) ∧ (∑ i, (ν i : ℂ) * w i = 0) ∧
    (∑ i, (ν i : ℂ) * u i ^ 2 = 0) ∧ (∑ i, (ν i : ℂ) * w i ^ 2 = 0) ∧
    (∑ i, (ν i : ℂ) * u i * w i ≠ 0) ∧
    (((∀ i, starRingEnd ℂ (u i) = u i) ∧ (∀ i, starRingEnd ℂ (w i) = w i)) ∨
      (∀ i, starRingEnd ℂ (u i) = w i)) ∧
    diagonal u * diagonal u = a • diagonal u + b • diagonal w ∧
    diagonal w * diagonal w = c • diagonal u + d • diagonal w ∧
    realPart v (C γ * (C c * quadForm (diagonal u) ^ 3 - C b * quadForm (diagonal w) ^ 3))

def Fifth (v : Poly) : Prop :=
  (∃ (a : ℝ) (k : Poly), Solid 4 k ∧ v = polyR * (C a * polyR ^ 2 + k)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = polyZ ^ 2 * (C a * polyZ ^ 4 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = polyZ ^ 3 * (C a * polyZ ^ 3 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = polyRho * (C a * polyRho ^ 2 + polyZ * h)) ∨
  ∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = fifth a h

def Sixth (v : Poly) : Prop :=
  ∃ t j : ℝ, (j = 1 ∨ j = 2) ∧ v = sixth t j

def SixFamilies (v : Poly) : Prop :=
  ∃ (A : Mat ℝ) (c : ℝ) (w : Poly), Orth A ∧
    (First w ∨ Second w ∨ Third w ∨ Fourth w ∨ Fifth w ∨ Sixth w) ∧
    v = C c * rotate A w

def inFibre (p v : Poly) : Prop :=
  v.IsHomogeneous 6 ∧ L (fun y => eval y v) = (fun y => eval y p) ∧
    ∀ x : R3, let f := fun y => eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]

def ball (p : R3) (r : ℝ) : Set R3 :=
  {_q : R3 | 0 < r} ∩ {q : R3 | (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 < r ^ 2}

def gram (a b : R3 → ℝ) (x : R3) : R3 :=
  ![D a x ⬝ᵥ D a x, D a x ⬝ᵥ D b x, D b x ⬝ᵥ D b x]

def regular (a b : R3 → ℝ) (x : R3) : Prop := D a x ⨯₃ D b x ≠ 0

def fibre (a b : R3 → ℝ) (B : Set R3) (x : R3) : Set R3 :=
  {y | y ∈ B ∧ a y = a x ∧ b y = b x}

def rankOn (a b : R3 → ℝ) (S : Set R3) : ℕ :=
  1 + Module.finrank ℝ (vectorSpan ℝ (gram a b '' S))

def globalRank (a b : R3 → ℝ) (B : Set R3) (x : R3) : ℕ := rankOn a b (fibre a b B x)

def arcRank (a b : R3 → ℝ) (B : Set R3) (x : R3) : ℕ :=
  rankOn a b (connectedComponentIn (fibre a b B x) x)

def basicOnArcs (a b : R3 → ℝ) (B : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ p ∈ B, ∀ x ∈ connectedComponentIn (fibre a b B p) p,
    ∀ y ∈ connectedComponentIn (fibre a b B p) p, g x = g y

def basicOnFibres (a b : R3 → ℝ) (B : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, a x = a y → b x = b y → g x = g y

def Caloric (u : ℝ → R3 → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 (u t)) ∧ ∀ t x, HasDerivAt (fun τ => u τ x) (L (u t) x) t

def CaloricOn (B : Set R3) (I : Set ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ B, ContDiffAt ℝ 2 (u t) x ∧ HasDerivAt (fun τ => u τ x) (L (u t) x) t

def ClassicalOn (B : Set R3) (I : Set ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  CaloricOn B I u ∧
  (∀ t ∈ I, ∀ y ∈ B, ContinuousAt (Function.uncurry u) (t, y)) ∧
  (∀ t ∈ I, ∀ y ∈ B, ∀ i : Fin 3,
    ContinuousAt (fun z : ℝ × R3 => partialAt i (u z.1) z.2) (t, y)) ∧
  (∀ t ∈ I, ∀ y ∈ B, ContinuousAt (fun z : ℝ × R3 => L (u z.1) z.2) (t, y))

def Spanning (u : ℝ → R3 → ℝ) (I : Set ℝ) (x : R3) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ ((fun t => D (u t) x) '' I)) = 2

def upper : Set R3 := {p | 0 < p 1}
def rCyl (p : R3) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)
def H (p : R3) : ℝ := √(rCyl p + p 0) / rCyl p
def sCoord (p : R3) : ℝ := rCyl p + p 2
def Q (p : R3) : ℝ := H p * sCoord p

def OneDim (F : ℝ → ℝ → ℝ) (J I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ z ∈ J, ContDiffAt ℝ 2 (F t) z) ∧
  ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun τ => F τ z) (2 * deriv (deriv (F t)) z) t

def JetSpans (F : ℝ → ℝ → ℝ) (I : Set ℝ) (z : ℝ) : Prop :=
  ∃ t ∈ I, ∃ u ∈ I, F t z * deriv (F u) z - deriv (F t) z * F u z ≠ 0

def signal4 (t : ℝ) (x : R3) : ℝ :=
  H x * ∑ i : Fin 4, exp (((i.val : ℝ) + 1) * sCoord x) * exp (2 * ((i.val : ℝ) + 1) ^ 2 * t)

def pulse (t : ℝ) (x : R3) : ℝ :=
  H x * (exp (-(sCoord x ^ 2) / (8 * t)) / √t)

def ParallelEnvelope (u : ℝ → R3 → ℝ) (B : Set R3) (I : Set ℝ) : Prop :=
  ∃ (α β : R3 → ℝ) (μ : ℝ) (g : ℝ → ℝ → ℝ), ContinuousOn β B ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = α x * exp (μ * t) + g t (β x)

def ThreeProducts (u : ℝ → R3 → ℝ) (B : Set R3) (I : Set ℝ) : Prop :=
  ∃ (v : R3 → ℝ) (f : Fin 3 → R3 → ℝ) (g : Fin 3 → ℝ → ℝ),
    ∀ t ∈ I, ∀ x ∈ B, u t x = v x + ∑ i, g i t * f i x

def EigenOn (B : Set R3) (f : R3 → ℝ) (μ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f B ∧ ∀ x ∈ B, L f x = μ * f x

def Generic (B : Set R3) (P : R3 → Prop) : Prop :=
  ∃ U : Set R3, IsOpen U ∧ U ⊆ B ∧ B ⊆ closure U ∧ ∀ x ∈ U, P x

def Active (B : Set R3) (a b : R3 → ℝ) : Prop := ∃ x ∈ B, regular a b x
def Constant (B : Set R3) (f : R3 → ℝ) : Prop := ∃ k : ℝ, ∀ x ∈ B, f x = k
def Varying (B : Set R3) (a b c : R3 → ℝ) : Prop :=
  ¬Constant B a ∧ ¬Constant B b ∧ ¬Constant B c

def motion (d w x : R3) : R3 := d + (w ⨯₃ x)
def Kills (B : Set R3) (d w : R3) (f : R3 → ℝ) : Prop :=
  ∀ x ∈ B, motion d w x ⬝ᵥ D f x = 0

private lemma fourth_iff (v : Poly) : Heat.Normal.Fourth v ↔ Fourth v := by
  constructor
  · rintro ⟨D, γ, hv⟩
    exact ⟨D.ν, D.u, D.w, D.a, D.b, D.c, D.d, γ, D.normal_ne, D.in_u, D.in_w, D.null_u,
      D.null_w, D.cross_ne, D.reality, D.square_u, D.square_w, hv⟩
  · rintro ⟨ν, u, w, a, b, c, d, γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hv⟩
    exact ⟨⟨ν, u, w, h1, h2, h3, h4, h5, h6, h7, a, b, c, d, h8, h9⟩, γ, hv⟩

private lemma sixFamilies_iff (v : Poly) : Heat.Normal.SixFamilies v ↔ SixFamilies v := by
  constructor <;> rintro ⟨A, c, w, hA, hw, rfl⟩ <;> refine ⟨A, c, w, hA, ?_, rfl⟩
  · rcases hw with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((fourth_iff w).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases hw with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((fourth_iff w).mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private lemma signal4_eq : signal4 = Heat.Weighted.signal 4 := by
  funext t x
  simp [signal4, Heat.Weighted.signal, Heat.Weighted.heat, Heat.Weighted.packet,
    Heat.Weighted.freq, Heat.Weighted.rate, H, rCyl, sCoord, Heat.Weighted.H,
    Heat.Weighted.T, Heat.Weighted.r, Heat.Weighted.s]

private lemma pulse_eq : pulse = Heat.Weighted.pulse := by
  funext t x
  simp [pulse, Heat.Weighted.pulse, Heat.Weighted.heat, Heat.Weighted.gaussian,
    H, rCyl, sCoord, Heat.Weighted.H, Heat.Weighted.T, Heat.Weighted.r, Heat.Weighted.s]

private lemma classicalOn_iff {B : Set R3} {I : Set ℝ} {u : ℝ → R3 → ℝ} :
    Heat.Flows.ClassicalOn B I u ↔ ClassicalOn B I u :=
  ⟨fun h => ⟨h.heat, h.field, h.grad, h.lap⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

private lemma basicOnFibres_iff {a b : R3 → ℝ} {B : Set R3} {g : R3 → ℝ} :
    Heat.Flows.Quadratic.basicOnFibres a b B g ↔ basicOnFibres a b B g := by
  constructor
  · intro h x hx y hy ha hb
    exact h x hx y hy (Heat.Flows.pair_eq_iff.mpr ⟨ha, hb⟩)
  · intro h x hx y hy hab
    obtain ⟨ha, hb⟩ := Heat.Flows.pair_eq_iff.mp hab
    exact h x hx y hy ha hb

theorem sextics (v : Poly) :
    (v.IsHomogeneous 6 ∧ ∀ x : R3,
      let f := fun y => eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]) ↔
    SixFamilies v :=
  (Referee.sextics v).trans (sixFamilies_iff v)

theorem quartic (p : Poly) (hp : p.IsHomogeneous 4) :
    let g := fun y => eval y p
    ((L g = 0 ∨ ∃ c : ℝ, ∀ x, g x = c * L g x ^ 2) ∧
      ∀ v : Poly, v.IsHomogeneous 6 → L (fun y => eval y v) = g → inFibre p v) ∨
    (∃ a : R3, let n := a ⨯₃ (D g a ⨯₃ D (L g) a)
      n ≠ 0 ∧ ∀ v w, inFibre p v → inFibre p w →
        eval a v = eval a w →
        n ⬝ᵥ D (fun y => eval y v) a = n ⬝ᵥ D (fun y => eval y w) a → v = w) :=
  Referee.quartic p hp

theorem rows {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (r : I → E) (b : I → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    (∀ c : I →₀ ℝ,
      (Finsupp.linearCombination ℝ b c) ^ 2 ≤
        M ^ 2 * ⟪Finsupp.linearCombination ℝ r c, Finsupp.linearCombination ℝ r c⟫) ↔
    (∃ u : E, ‖u‖ ≤ M ∧ ∀ i, ⟪u, r i⟫ = b i) :=
  Referee.rows r b M hM

theorem weighted_classification {p : R3} {R : ℝ} {I : Set ℝ} {u : ℝ → R3 → ℝ}
    (hr : 0 < R) (hp : R ≤ p 1) (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    ((CaloricOn (ball p R) I u ∧ ∀ t ∈ I, basicOnArcs H Q (ball p R) (u t)) ∧
      ∀ x ∈ ball p R, Spanning u I x) ↔
    ∃ (c : ℝ) (F : ℝ → ℝ → ℝ), OneDim F (sCoord '' ball p R) I ∧
      (∀ t ∈ I, ∀ x ∈ ball p R, u t x = H x * F t (sCoord x) + c) ∧
      ∀ z ∈ sCoord '' ball p R, JetSpans F I z :=
  Referee.weighted_classification hr hp hi hc hn

theorem weighted_cone {p : R3} {R : ℝ} {I : Set ℝ}
    (hr : 0 < R) (hp : R ≤ p 1) (hi : IsOpen I) (hn : I.Nonempty) :
    let B := ball p R
    (∀ x ∈ B, regular H Q x ∧ L H x = 0 ∧ L Q x = 0 ∧
      arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    AnalyticOnNhd ℝ (fun z : ℝ × R3 => signal4 z.1 z.2) (I ×ˢ B) ∧
    CaloricOn B I signal4 ∧
    (∀ t ∈ I, basicOnArcs H Q B (signal4 t)) ∧
    (∀ x ∈ B, Spanning signal4 I x) ∧
    ¬ParallelEnvelope signal4 B I ∧ ¬ThreeProducts signal4 B I := by
  rw [signal4_eq]
  exact Referee.weighted_cone hr hp hi hn

theorem weighted_gaussian {I : Set ℝ} (hi : IsOpen I) (hn : I.Nonempty)
    (ht : I ⊆ Ioi (0 : ℝ)) :
    let B := ball ![0, 1, 0] (1 / 2)
    (∀ x ∈ upper, Spanning pulse I x ↔ sCoord x ≠ 0) ∧
    (∀ x ∈ B, regular H Q x ∧ arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    (CaloricOn B I pulse ∧ ∀ t ∈ I, basicOnArcs H Q B (pulse t)) ∧
    (∀ x ∈ B, Spanning pulse I x) ∧
    ¬ParallelEnvelope pulse B I ∧ ¬ThreeProducts pulse B I := by
  rw [pulse_eq]
  exact Referee.weighted_gaussian hi hn ht

theorem rank_four_extremal (B : Set R3) (ho : IsOpen B) (hn : B.Nonempty) :
    let alpha : R3 → ℝ := fun p => exp (p 0) + exp (p 1)
    let beta : R3 → ℝ := fun p => exp (√2 * p 0) + exp (√2 * p 2)
    let temp : ℝ → R3 → ℝ := fun t p => exp t * alpha p + exp (2 * t) * beta p
    Caloric temp ∧
    (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ B, Spanning temp I x) ∧
    (∀ x ∈ B, regular alpha beta x ∧ arcRank alpha beta B x = 4 ∧
      globalRank alpha beta B x = 4) ∧
    IsGreatest (arcRank alpha beta B '' B) 4 :=
  Heat.Flows.Full.extremal B ho hn

theorem separation_local_global :
    let D := ball ![0, π, 0] 4
    let a : R3 → ℝ := fun p => exp (p 0) * cos (p 1)
    let b : R3 → ℝ := fun p =>
      exp (2 * p 0) * sin (p 1) + (1 / 100 : ℝ) * exp ((√13 / 2) * p 0) * sin (p 1 / 2)
    let u : ℝ → R3 → ℝ := fun t p => a p + exp (3 * t) * b p
    let p₀ : R3 := ![0, 0, 0]
    let p₂ : R3 := ![0, π, 0]
    Caloric u ∧ (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ D, Spanning u I x) ∧
    (∀ x ∈ D, regular a b x ∧ arcRank a b D x = 1) ∧
    p₀ ∈ D ∧ p₂ ∈ D ∧ globalRank a b D p₀ = 2 ∧ globalRank a b D p₂ = 1 :=
  Heat.Flows.Separation.local_global

theorem global_obstruction :
    let p : R3 → ℝ := fun x => exp (x 0) * cos (x 1)
    let ang : ℝ → ℝ := fun z => z + sin (z / 2) / 2
    let a : R3 → ℝ := fun x => exp (p x) * cos (ang (x 2))
    let b : R3 → ℝ := fun x => exp (p x) * sin (ang (x 2))
    let dom := ball ![0, 0, π] 5
    let w : ℝ → R3 → ℝ := fun t x => p x + exp (-t) * sin (x 2) + exp (-4 * t) * sin (2 * x 2)
    (∀ x, AnalyticAt ℝ a x ∧ AnalyticAt ℝ b x ∧ regular a b x) ∧
    (∀ x ∈ dom, arcRank a b dom x = 2) ∧
    (∀ I, IsOpen I → ClassicalOn dom I w) ∧ (∀ t, basicOnArcs a b dom (w t)) ∧
    (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ dom, Spanning w I x) ∧
    ∀ (I : Set ℝ) (u : ℝ → R3 → ℝ), IsOpen I → IsPreconnected I → I.Nonempty →
      ClassicalOn dom I u → (∀ t ∈ I, basicOnFibres a b dom (u t)) →
      (∃ d c : ℝ, ∀ t ∈ I, ∀ x ∈ dom, u t x = d * p x + c) ∧
        ∀ x ∈ dom, ¬Spanning u I x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Heat.Flows.Cover.global_obstruction
  refine ⟨h1, h2, fun I hi => classicalOn_iff.mp (h3 I hi), h4, h5, ?_⟩
  intro I u hi hc hne hu hf
  exact h6 I u hi hc hne (classicalOn_iff.mpr hu) (fun t ht => basicOnFibres_iff.mpr (hf t ht))

theorem helmholtz_classification {B : Set R3} {a b c : R3 → ℝ} {μ₁ μ₂ μ₃ : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂) (hce : EigenOn B c μ₃)
    (hrank : ∀ x ∈ B, Module.finrank ℝ (Submodule.span ℝ {D a x, D b x, D c x}) = 2) :
    AnalyticOnNhd ℝ a B ∧ AnalyticOnNhd ℝ b B ∧ AnalyticOnNhd ℝ c B ∧
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ 4 ∧
      (∀ x ∈ B, regular a b x →
        (∀ y ∈ connectedComponentIn (fibre a b B x) x, regular a b y ∧ c y = c x) ∧
        arcRank a b B x ≤ r) ∧
      Generic B (fun x =>
        (regular a b x ∨ regular b c x ∨ regular c a x) ∧
        (Active B a b → regular a b x ∧ arcRank a b B x = r) ∧
        (Active B b c → regular b c x ∧ arcRank b c B x = r) ∧
        (Active B c a → regular c a x ∧ arcRank c a B x = r)) ∧
      ((Constant B a ∨ Constant B b ∨ Constant B c) ∨
        (Varying B a b c ∧ ¬(Active B a b ∧ Active B b c ∧ Active B c a)) ∨
        (Varying B a b c ∧ Active B a b ∧ Active B b c ∧ Active B c a ∧
          (r = 1 ∨ r = 2 ∨ r = 3))) ∧
      (Varying B a b c → r ≤ 3) ∧
      (Constant B c → (∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ μ₃ * k = 0) ∧
        ∀ x ∈ B, regular a b x) ∧
      ((∃ d w : R3, (d ≠ 0 ∨ w ≠ 0) ∧ Kills B d w a ∧ Kills B d w b ∧ Kills B d w c) ↔
        r = 1) ∧
      ((∃ d w : R3, (∀ x ∈ B, motion d w x ≠ 0) ∧
        Kills B d w a ∧ Kills B d w b ∧ Kills B d w c) ↔ r = 1) := by
  let hT : Heat.Flows.Triple B a b c μ₁ μ₂ μ₃ := ⟨hd, ha, hb, hce, hrank⟩
  obtain ⟨haA, hbA, hcA, harc, hgen, _⟩ := Referee.helmholtz_rank hT ho hc
  obtain ⟨⟨cls, hcls, _⟩, hvar, hconst, hsym, hnv⟩ := Referee.helmholtz_partition hT ho hc hn
  obtain ⟨hlo, hhi⟩ := Heat.Helmholtz.generic_bounds B a b c
  refine ⟨haA, hbA, hcA, Heat.Helmholtz.genericRank B a b c,
    ⟨hlo, hhi, harc, hgen, ?_, hvar, hconst, hsym, hnv⟩, ?_⟩
  · cases cls with
    | constant => exact Or.inl hcls
    | dependent => exact Or.inr (Or.inl hcls)
    | one => exact Or.inr (Or.inr ⟨hcls.1, hcls.2.1.1, hcls.2.1.2.1, hcls.2.1.2.2, Or.inl hcls.2.2⟩)
    | two => exact Or.inr (Or.inr ⟨hcls.1, hcls.2.1.1, hcls.2.1.2.1, hcls.2.1.2.2, Or.inr (Or.inl hcls.2.2)⟩)
    | three => exact Or.inr (Or.inr ⟨hcls.1, hcls.2.1.1, hcls.2.1.2.1, hcls.2.1.2.2, Or.inr (Or.inr hcls.2.2)⟩)
  · intro r' hr'
    obtain ⟨x, hx, h1, h2⟩ := (hgen.and hr'.2.2.2.1).witness hn
    rcases h1.1 with hab | hbc | hca
    · exact (h2.2.1 ⟨x, hx, hab⟩).2.symm.trans (h1.2.1 ⟨x, hx, hab⟩).2
    · exact (h2.2.2.1 ⟨x, hx, hbc⟩).2.symm.trans (h1.2.2.1 ⟨x, hx, hbc⟩).2
    · exact (h2.2.2.2 ⟨x, hx, hca⟩).2.symm.trans (h1.2.2.2 ⟨x, hx, hca⟩).2

end RiemannHeat

#print axioms RiemannHeat.sextics
#print axioms RiemannHeat.quartic
#print axioms RiemannHeat.rows
#print axioms RiemannHeat.weighted_classification
#print axioms RiemannHeat.weighted_cone
#print axioms RiemannHeat.weighted_gaussian
#print axioms RiemannHeat.rank_four_extremal
#print axioms RiemannHeat.separation_local_global
#print axioms RiemannHeat.global_obstruction
#print axioms RiemannHeat.helmholtz_classification
