module

public import Heat.Flows.JetProbe

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}

variable {σ τ : Space d → Point} {z : Space d}


lemma joint_eval (F : Data ho hi E) (t : I) (l : Word) (hp : p ∈ B) :
    ContinuousAt (fun u : Data ho hi E × Point => recover (u.1.val l) t u.2) (F,p) := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  let U : Set (Data ho hi E × Point) := Prod.snd ⁻¹' B
  let e : U → I × B := fun y => (t,⟨y.val.2,y.property⟩)
  have he : Continuous e := by unfold e; fun_prop
  have hg : Continuous (fun y : U => y.val.1.val l) :=
    (continuous_apply l).comp (continuous_subtypeVal.comp
      (continuous_fst.comp continuous_subtypeVal))
  have hc : ContinuousOn (fun u : Data ho hi E × Point => recover (u.1.val l) t u.2) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (hg.eval he).congr
    exact fun y => (recover_mem _ t.property y.property).symm
  exact hc.continuousAt ((ho.preimage continuous_snd).mem_nhds hp)

def moves (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop)
    (σ τ : Space d → Point) : Signal (Data ho hi E) I d :=
  fun z => probe ho hi E (σ z) (τ z)

theorem moves_smooth (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop)
    (hm : σ z ∈ B) (hp : DifferentiableAt ℝ σ z) (hv : DifferentiableAt ℝ τ z) :
    Avoid.smooth (moves ho hi E σ τ) z := by
  intro F t
  change DifferentiableAt ℝ (fun x => ∑ i, recover (F.val [i]) t (σ x) * τ x i) z
  exact DifferentiableAt.fun_sum fun i _ =>
    (((equation F).dx [i] _ t.property _ hm).differentiableAt.comp z hp).mul
      (differentiableAt_pi.mp hv i)

theorem moves_joint (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop)
    (hm : σ z ∈ B) (hp : ContinuousAt σ z) (hv : ContinuousAt τ z) :
    joint (moves ho hi E σ τ) z := by
  intro F t
  have hg : ContinuousAt (fun u : Data ho hi E × Space d => (u.1,σ u.2)) (F,z) :=
    continuousAt_fst.prodMk (hp.comp (f := Prod.snd) (x := (F,z)) continuousAt_snd)
  change ContinuousAt (fun x : Data ho hi E × Space d =>
    ∑ i, recover (x.1.val [i]) t (σ x.2) * τ x.2 i) (F,z)
  have h (i : Fin 3) : ContinuousAt (fun x : Data ho hi E × Space d =>
      recover (x.1.val [i]) t (σ x.2) * τ x.2 i) (F,z) :=
    ((joint_eval F t [i] hm).comp (f := fun u : Data ho hi E × Space d => (u.1,σ u.2)) (x := (F,z)) hg).mul
      ((continuousAt_pi.mp hv i).comp (f := Prod.snd) (x := (F,z)) continuousAt_snd)
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end JetSpace
end Heat.Flows
