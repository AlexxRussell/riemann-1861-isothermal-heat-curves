module

public import Heat.Helmholtz.Tube
public import Heat.Helmholtz.ModeSystem

@[expose] public section

/-! Regular Fourier–Bessel expansion on an entire cylinder about any interior
point of a helical axis. The original mode is assumed only C² and real-valued. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {o u v w : Point} {q h μ R : ℝ} {B : Set Point} {f : Scalar}

def complexify (F : ℝ → ℝ → ℝ) (r θ : ℝ) : ℂ := F r θ

lemma complex_family {F : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hc : ∀ r ∈ U, ∀ θ, ContinuousAt (Function.uncurry F) (r,θ)) :
    ContinuousFamily U (complexify F) :=
  fun t ht θ => Complex.continuous_ofReal.continuousAt.comp (hc t ht θ)

theorem disk_equation (F : Frame3 u v w) (ho : IsOpen B) (hf : EigenOn B f μ)
    (hq : q ≠ 0) (hR : 0 < R) (ht : Tube B (o+h • w) u v w R)
    (hk : Kills B (Generator.screw o w q).linear (Generator.screw o w q).angular f) :
    DiskEquation R μ q
      (complexify (value (o+h • w) u v f)) (complexify (speed (o+h • w) u v f))
      (complexify (accel (o+h • w) u v f)) (complexify (spin (o+h • w) u v f))
      (complexify (bend (o+h • w) u v f)) := by
  have ha (r) (hr : r ∈ Ioo (-R) R) (θ) := Reg.eigen_analytic ho hf _ (ht.mid hR hr θ)
  constructor
  · exact complex_family fun r hr θ => continuous_value (ha r hr θ)
  · exact complex_family fun r hr θ => continuous_speed (ha r hr θ)
  · exact complex_family fun r hr θ => continuous_accel (ha r hr θ)
  · exact complex_family fun r hr θ => continuous_bend (ha r hr θ)
  · intro r θ
    simp [complexify,value,rim_periodic _ _ _ r θ,period]
  · intro r θ
    simp [complexify,spin,rim_periodic _ _ _ r θ,az_periodic _ _ θ,period]
  · exact fun r hr θ => (d_speed (ha r hr θ)).ofReal_comp
  · intro r hr θ
    simpa only [eulerFamily,complexify,euler,Complex.ofReal_mul] using!
      (d_accel (ha r hr θ)).ofReal_comp
  · exact fun r hr θ => (d_spin (ha r hr θ)).ofReal_comp
  · exact fun r hr θ => (d_bend (ha r hr θ)).ofReal_comp
  intro r hr θ
  have he := congrArg Complex.ofReal (screw_disk F ho hf hq hk (ht.mid hR hr θ))
  push_cast at he
  exact he

def expansionTerm (μ q : ℝ) (c : ℤ → ℂ) (r θ z : ℝ) (n : ℤ) :=
  c n * regularBessel n.natAbs (spectrum μ q n) r * wave n (θ-z/q)

theorem helical_expansion (F : Frame3 u v w) (ho : IsOpen B) (hf : EigenOn B f μ)
    (hq : q ≠ 0) (ha : (Generator.screw o w q).Admissible B)
    (hk : Kills B (Generator.screw o w q).linear (Generator.screw o w q).angular f)
    (hx : o + h • w ∈ B) :
    ∃ R > 0, Tube B (o+h • w) u v w R ∧ ∃ c : ℤ → ℂ,
      ∀ z ∈ Ioo (-R) R, ∀ r ∈ Ico 0 R, ∀ θ : ℝ,
        HasSum (expansionTerm μ q c r θ z) (f (rim (o+h • w + z • w) u v r θ) : ℂ) := by
  obtain ⟨R,hR,ht⟩ := tube_exists F ho hx
  obtain ⟨c,hc⟩ := (disk_equation F ho hf hq hR ht hk).expansion hR
  have hi := (Generator.invariant_iff ha ho (Reg.eigen_analytic ho hf)).mpr hk
  refine ⟨R,hR,ht,c,fun z hz r hr θ => ?_⟩
  rw [ht.transport F hR hi hq hz ⟨(neg_lt_zero.mpr hR).trans_le hr.1,hr.2⟩ θ]
  exact hc r hr (θ-z/q)

end Heat.Helmholtz.Cyl
