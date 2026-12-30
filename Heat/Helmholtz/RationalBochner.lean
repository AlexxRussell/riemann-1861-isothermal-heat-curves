module

public import Heat.Helmholtz.RationalWeight

@[expose] public section

/-! Apply the contracted drift equations to the Gram entries. The third spatial jet of the result needs only fifth spatial jets. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

lemma lap_sum_apply {K : Type*} [Fintype K] (F : K → Batch p) :
    lap (∑ k, F k) = ∑ k, lap (F k) := by
  simp only [lap_sum,d_sum]
  rw [Finset.sum_comm]

lemma Jet.lap_gram (hf : Jet s (n+2) f) (hg : Jet s (n+2) g)
    (hl : Jet s (n+1) (lap f)) (hk : Jet s (n+1) (lap g)) :
    Jet s n (lap (Rational.gram f g)) := by
  rw [Rational.gram,dotProduct,lap_sum_apply]
  apply Jet.sum
  intro i
  simp only [Rational.vector,lap_mul,lap_d]
  exact (((hl.lower i).mul (hg.lower i).down).add ((hf.lower i).down.mul (hk.lower i))).add
    (Jet.two.mul ((hf.lower i).gram (hg.lower i)))

def drift (X : Collection p) (F : ℕ → ℕ → Batch p) :=
  F 1 0*lap X.a + F 0 1*lap X.b

lemma Visible.drift (h : Visible s 4 X) (ha : Jet s 3 X.a) (hb : Jet s 3 X.b)
    (hf : Chart X.a X.b F) (hF : Prefix s 4 F) : Jet s 3 (Rational.drift X F) :=
  ((hf.jet ha hb hF 1 0 (by decide)).mul (h.lapA ha hb)).add
    ((hf.jet ha hb hF 0 1 (by decide)).mul (h.lapB ha hb))

lemma quad_lap (hf : Chart X.a X.b F) (hg : Chart X.a X.b G) :
    quad X F G 0 0 = lap (F 0 0 + gram X.b X.b*G 0 0) - drift X F - gram X.b X.b*drift X G -
      lap (gram X.b X.b)*G 0 0 - 2*gram (gram X.b X.b) (G 0 0) := by
  simp only [quad,contract_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lap_add,lap_mul,
    hf.lap,hg.lap,drift]
  ring

lemma Visible.contracted (h : Visible s 4 X) (ha : Jet s 5 X.a) (hb : Jet s 5 X.b)
    (hf : Chart X.a X.b F) (hg : Chart X.a X.b G) (hF : Prefix s 4 F) (hG : Prefix s 4 G)
    (hl : Jet s 3 (lap (F 0 0 + gram X.b X.b*G 0 0))) : Prefix s 3 (quad X F G) := by
  apply h.extract_quad ha.down hb.down hf hg hF hG
  rw [quad_lap hf hg]
  have ht := hb.gram hb
  have hk := h.lapB ha.down hb.down
  have hu := hg.jet ha.down hb.down hG 0 0 (by decide)
  exact (((hl.sub (h.drift ha.down.down hb.down.down hf hF)).sub
    (ht.down.mul (h.drift ha.down.down hb.down.down hg hG))).sub
      ((hb.lap_gram hb hk hk).mul hu.down)).sub (Jet.two.mul (ht.gram hu))

end Heat.Helmholtz.Rational
