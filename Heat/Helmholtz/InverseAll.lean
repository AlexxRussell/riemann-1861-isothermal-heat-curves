module

public import Heat.Helmholtz.InverseExtra

@[expose] public section

/-! The additional test is homogeneous and is available at every point where the original rows lose rank. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


variable {q : Direction} {P : RingC}

lemma cut_smul (q : Direction) (c : ℂ) : cut (c • q) = C c * cut q := by
  simp only [cut,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

lemma extra_scale (G : Fin 3 → germs p) (q : Direction) (c : ℂ) :
    extra G (c • q) = C (c^4) • extra G q := by
  funext i
  fin_cases i <;>
    simp [extra,cut_smul,J_scale] <;> ring

lemma marked_row (hs : Valid s) (ht : Valid t) (hn : 12 ≤ n)
    (hh : Layer n (H-G)) (he : Tests (n+1) (Conic.roots G) (pairing (n+1) (H-G)))
    (hz : Fails G (direction (some z))) (b : Bool) (hp : P.natDegree + 8 ≤ 2*(n+1)) :
    pairing (n+1) (H-G) (P • extra G (sign b (direction (some z)))) = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
  obtain ⟨hm,hl⟩ := hs.slopes t hn hh he
  obtain ⟨u,hu⟩ := hs.roots z hz
  obtain ⟨v,hv⟩ := ht.roots z (hz.same hh.van (by omega))
  exact hu.signed_row hv hs.bend_ne hm hl hh b (by omega)

lemma Valid.extra_row (hs : Valid s) (ht : Valid t) (hn : 12 ≤ n)
    (hh : Layer n (H-G)) (he : Tests (n+1) (Conic.roots G) (pairing (n+1) (H-G)))
    (hx : Isotropic q) (hz : Fails G q) (hp : P.natDegree + 8 ≤ 2*(n+1)) :
    pairing (n+1) (H-G) (P • extra G q) = 0 := by
  obtain ⟨z,hz,c,_,hx|hx⟩ := hz.finite hx
  · rw [hx,extra_scale]
    exact zero_scale (marked_row hs ht hn hh he hz false hp) _
  rw [hx,extra_scale]
  exact zero_scale (marked_row hs ht hn hh he hz true hp) _

def atlas (a : ℂ) (G : Fin 3 → germs p) :=
  family (reciprocal a (Conic.roots G)) ∪
    {W | ∃ q, Isotropic q ∧ Fails G q ∧ vector a 8 (extra G q) = W}

lemma atlas_base (a : ℂ) (G : Fin 3 → germs p) (k : ℕ) (hk : k ≤ 6) :
    reciprocal a (Conic.roots G) k ∈ atlas a G := Or.inl ⟨k,hk,rfl⟩

lemma atlas_extra (a : ℂ) (hq : Isotropic q) (hz : Fails G q) :
    vector a 8 (extra G q) ∈ atlas a G := Or.inr ⟨q,hq,hz,rfl⟩

lemma atlas_short (a : ℂ) (G : Fin 3 → germs p) : Short (atlas a G) := by
  rintro _ (⟨k,hk,rfl⟩ | ⟨q,_,_,rfl⟩) i
  · exact (vector_bound a (principal_degree (adj G) k) i).trans (by omega)
  exact (vector_bound a (extra_bound G q) i).trans (by decide)

lemma Valid.atlas_reads (hs : Valid s) (ht : Valid t) (hn : 12 ≤ n)
    (hh : Layer n (H-G)) (he : Tests (n+1) (Conic.roots G) (pairing (n+1) (H-G)))
    (a : ℂ) :
    Reads (atlas a G) (transported a (n+1) (pairing (n+1) (H-G))) := by
  rintro W (hw | ⟨q,hq,hz,rfl⟩) P hp
  · exact (Conic.transport a (fun k _ => principal_degree _ k) he).reads (by omega) W hw P hp
  let k := 2*(n+1)-8
  have h₁ : P.natDegree ≤ k := by unfold k; omega
  have h₂ : 2*(n+1) = k+8 := by unfold k; omega
  rw [transported,LinearMap.comp_apply,h₂,restore_smul a (extra_bound G q) h₁]
  exact hs.extra_row ht hn hh he hq hz ((Nat.add_le_add_right (undo_deg a h₁) _).trans_eq h₂.symm)

end Heat.Helmholtz.Invertible
