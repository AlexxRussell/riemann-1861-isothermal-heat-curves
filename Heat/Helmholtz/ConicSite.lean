module

public import Heat.Helmholtz.ConicFamily

@[expose] public section

/-! At a simple exceptional parameter one additional coordinate completes the two independent rows. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {S : Set Row} {d n : ℕ} {L : Dual} {W U V : Row} {z w : ℂ} {i : Fin 3} {P : RingC}

def unit (i : Fin 3) := atom i 0

structure Site (S : Set Row) (z : ℂ) (i : Fin 3) : Prop where
  simple : ∃ M ∈ minors S, (Polynomial.derivative M).eval z ≠ 0
  independent : ∃ U ∈ S, ∃ V ∈ S, (minor U V (unit i)).eval z ≠ 0

structure Pair (S : Set Row) (z w : ℂ) (i j : Fin 3) : Prop where
  distinct : z ≠ w
  first : Site S z i
  second : Site S w j
  remaining : ∀ y, y ≠ z → y ≠ w → Regular S y

lemma Site.generator (h : Site S z i) (I : Ideal RingC) (hi : minors S ⊆ I) :
    Simple (Submodule.IsPrincipal.generator I) z := by
  obtain ⟨M,hm,hs⟩ := h.simple
  exact simple_of_derivative hs ((mem_iff_generator_dvd _).mp (hi hm))

lemma Bounded.smul (hw : Bounded d W) (hp : P.natDegree ≤ n) :
    Bounded (n+d) (P • W) := fun r => deg_mul hp (hw r)

lemma Bounded.scale (hw : Bounded d W) (r : ℂ) : Bounded d (C r • W) := by
  simpa using hw.smul (P := C r) (n := 0) (by simp)

lemma unit_degree (i : Fin 3) : Bounded 14 (unit i) :=
  fun j => (atom_degree i 0 j).trans (Nat.zero_le _)

lemma scalar_row (r : ℂ) (W : Row) : C r • W = r • W := by
  funext j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_C_mul]

lemma zero_scale (he : L (P • W) = 0) (r : ℂ) : L (P • C r • W) = 0 := by
  rw [scalar_row,smul_comm,map_smul,he,smul_zero]

lemma Site.represent (h : Site S z i) (hs : Short S) (hl : Reads S L)
    (hp : P.natDegree ≤ 11) (he : L (P • unit i) = 0) (W : Row) :
    ∃ Z : Row, Bounded 14 Z ∧ L (P • Z) = 0 ∧ ∀ j, (Z j).eval z = (W j).eval z := by
  obtain ⟨U,hu,V,hv,hn⟩ := h.independent
  let a := (minor U V (unit i)).eval z
  let b := (minor W V (unit i)).eval z
  let c := (minor W (unit i) U).eval z
  let e := (minor W U V).eval z
  refine ⟨C (b/a) • U + C (c/a) • V + C (e/a) • unit i,
    (((hs _ hu).scale _).add ((hs _ hv).scale _)).add ((unit_degree i).scale _),?_,?_⟩
  · rw [smul_add,smul_add,map_add,map_add,zero_scale (hl _ hu _ hp),
      zero_scale (hl _ hv _ hp),zero_scale he,add_zero,add_zero]
  intro j
  have hi := congrArg (fun T : Row => (T j).eval z) (cramer U V (unit i) W)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval_add,eval_mul,eval_C] at hi ⊢
  have ha : a ≠ 0 := hn
  change a * (W j).eval z = b * (U j).eval z + c * (V j).eval z + e * (unit i j).eval z at hi
  field_simp
  linear_combination -hi

end Heat.Helmholtz.Conic
