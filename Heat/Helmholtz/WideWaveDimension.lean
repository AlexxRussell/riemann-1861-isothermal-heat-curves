module

public import Heat.Helmholtz.WideWaveProbes

@[expose] public section

/-! The two real sixth jets have at most eighteen independent readings. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
variable {R : Rows} {M : Type} [AddCommGroup M] [Module ℝ M]
  {A B : M →ₗ[ℝ] germs p}
open Conic (Sound separate form_smul)
open Complex (I)

lemma Probes.injective (h : Probes R A B) : Function.Injective (joint h) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ he
  have hz (Z : Tests) : readout A B x Z + I * readout A B y Z = 0 :=
    congrArg (fun t : residual R => t.val Z) he
  have ha := Conic.separate 6 (h.left x) (h.left y) (fun P hp => by
    simpa [readout] using hz (⟨P,part_mem.mpr hp⟩,0))
  have hb := Conic.separate 6 (h.right x) (h.right y) (fun P hp => by
    simpa [readout] using hz (0,⟨P,part_mem.mpr hp⟩))
  exact Prod.ext (h.faithful x ha.1 hb.1) (h.faithful y ha.2 hb.2)

lemma Probes.dimension [FiniteDimensional ℝ M] (h : Probes R A B) (hd : det R ≠ 0) :
    finrank ℝ M ≤ 18 := by
  let _ := part_finite 12
  have hq := LinearMap.finrank_le_finrank_of_injective h.injective
  rw [Module.finrank_prod,←Module.finrank_mul_finrank ℝ ℂ (residual R),
    Complex.finrank_real_complex,residual_dim hd] at hq
  omega

lemma Probes.zero (h : Probes R A B) (hk : K.natDegree = 2) (hc : IsCoprime (det R) K)
    (x : M) (ha : Kills K (Conic.form 6 (A x))) (hb : Kills K (Conic.form 6 (B x))) :
    x = 0 := by
  have he {P Q : RingC} (hp : P.natDegree ≤ 12) (hq : Q.natDegree ≤ 12) :
      Conic.form 6 (A x) P + Conic.form 6 (B x) Q = 0 :=
    (h.solves x).kills ha hb hk hc hp hq
  apply h.faithful
  · exact (Conic.separate 6 (h.left x) (h.left x) fun P hp => by
      have hz : Conic.form 6 (A x) P = 0 := by
        simpa using he hp (show (0 : RingC).natDegree ≤ 12 by simp)
      rw [hz,mul_zero,add_zero]).1
  exact (Conic.separate 6 (h.right x) (h.right x) fun P hp => by
    have hz : Conic.form 6 (B x) P = 0 := by
      simpa using he (show (0 : RingC).natDegree ≤ 12 by simp) hp
    rw [hz,mul_zero,add_zero]).1

end WideWave

end Heat.Helmholtz.Rational
