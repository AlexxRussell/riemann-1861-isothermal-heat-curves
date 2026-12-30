module

public import Heat.Helmholtz.WaveCut

@[expose] public section

/-! Reality of the marked equations allows both real components of a complex wave. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


lemma reflected_dot (q w : Direction) : star q ⬝ᵥ star w = star (q ⬝ᵥ w) := by
  rw [star_dotProduct_star,dotProduct_comm]

lemma reflected_axis (G : Fin 3 → germs p) (w : Direction) :
    axisC G ⬝ᵥ star w = star (axisC G ⬝ᵥ w) := by
  have he : star (axisC G) = axisC G := by
    funext i
    simp [axisC,vec,ev]
  simpa only [he] using reflected_dot (axisC G) w

lemma reflected_additional (G : Fin 3 → germs p) (q w : Direction) :
    additional G (star q) (star w) = star (additional G q w) := by
  funext i
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals simp only [additional,Pi.star_apply,Matrix.cons_val,reflected_axis,reflected_dot,
    reflected_J,star_mul',star_neg,star_pow,star_zero]

structure SymbolKernel (G : Fin 3 → germs p) (w V : Direction) : Prop where
  base : Base G w V
  extra : ∀ q, Isotropic q → Fails G q → V ⬝ᵥ additional G q w = 0

variable {V : Direction}

lemma SymbolKernel.extra_test (h : SymbolKernel G w V) (hw : Isotropic w)
    (hq : Isotropic q) (hf : Fails G q) (hp : P.natDegree + 8 ≤ 2*n) :
    pairing n (packet p w n V) (P • Invertible.extra G q) = 0 := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+4 := ⟨n-4,by omega⟩
  have hd : P.natDegree ≤ 2*d := by omega
  apply packet_reads _ _ _ _ _ (additional G q w) (additional G q (star w))
    (functional p w d P) (functional p (star w) d P)
  · exact functional_extra hw _ hd _
  · exact functional_extra (star_iso hw) _ hd _
  · exact h.extra q hq hf
  have he := reflected_additional G (star q) w
  rw [star_star] at he
  rw [he,reflected_dot,h.extra _ (star_iso hq) hf.conjugate,star_zero]

end Heat.Helmholtz.Wave
