module

public import Heat.Helmholtz.SingularSmooth

@[expose] public section

/-! Finite sets of analytic tests can be made stable on a smaller nonempty open patch. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {P : Point → Prop} {A B : Stalk P} {U V : Bundle P}

variable {X : ∀ p, P p → Model p}

def Ground (P : Point → Prop) (Q : ∀ x, P x → Prop) :=
  ∀ U : Set Point, IsOpen U → U.Nonempty → (∀ p ∈ U, P p) →
    ∃ V : Set Point, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ p ∈ V, ∀ h, Q p h

def Stable {p : Point} (f : germs p) := f = 0 ∨ evaluate p f ≠ 0

lemma Coherent.stable (ha : Coherent A) : Ground P fun x h => Stable (A x h) := by
  intro U ho hne hp
  by_cases hz : ∀ x ∈ U, ∀ h, evaluate x (A x h) = 0
  · refine ⟨U,ho,hne,Subset.rfl,?_⟩
    intro p hu h
    obtain ⟨a,ha⟩ := ha p h
    obtain ⟨hp',he⟩ := ha.self_of_nhds h
    refine Or.inl (he.trans ((Null.zero_iff hp').mpr ?_))
    filter_upwards [ho.eventually_mem hu,ha] with x hx h₁
    obtain ⟨hx',he'⟩ := h₁ (hp x hx)
    have hk := hz x hx (hp x hx)
    rw [he',Line.evaluate_at] at hk
    exact hk
  push Not at hz
  obtain ⟨p,hu,h,he⟩ := hz
  obtain ⟨a,ha⟩ := ha p h
  obtain ⟨hp',he'⟩ := ha.self_of_nhds h
  rw [he',Line.evaluate_at] at he
  obtain ⟨V,hV,hv,hp⟩ := mem_nhds_iff.mp ((ho.eventually_mem hu).and
    (ha.and (hp'.continuousAt.eventually_ne he)))
  refine ⟨V,hv,⟨_,hp⟩,fun _ h => (hV h).1,?_⟩
  intro x hx k
  obtain ⟨hx',he'⟩ := (hV hx).2.1 k
  exact Or.inr (by rw [he',Line.evaluate_at]; exact (hV hx).2.2)

variable {J K : ∀ x, P x → Prop}

lemma Ground.and (hj : Ground P J) (hk : Ground P K) :
    Ground P fun x h => J x h ∧ K x h := by
  intro U ho hn hp
  obtain ⟨V,hv,hn',hs,hj'⟩ := hj U ho hn hp
  obtain ⟨W,hw,hn'',hs',hk'⟩ := hk V hv hn' (fun _ h => hp _ (hs h))
  exact ⟨W,hw,hn'',hs'.trans hs,fun x hx h => ⟨hj' _ (hs' hx) h,hk' x hx h⟩⟩

lemma Ground.imp (hj : Ground P J) (he : ∀ x h, J x h → K x h) : Ground P K := by
  intro U ho hn hp
  obtain ⟨V,hv,hn',hs,hj'⟩ := hj U ho hn hp
  exact ⟨V,hv,hn',hs,fun x hx h => he _ _ (hj' x hx h)⟩

end Heat.Helmholtz.Singular
