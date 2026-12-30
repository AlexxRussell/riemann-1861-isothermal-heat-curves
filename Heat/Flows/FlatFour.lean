module

public import Heat.Flows.FlatSample

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ} {C : Labels → Array4} {v : State} {d : Point} {M N : Law}


open Frequencies

def ExactlyFour (ho : IsOpen B) (E : Point → Point → Prop) :=
  ∀ t : ℝ, Nonempty (Module.End.eigenspace (generator ho E) t ≃ₗ[ℝ] State)

lemma ExactlyFour.rank (h : ExactlyFour ho E) (t : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (generator ho E) t) = 4 := by
  obtain ⟨e⟩ := h t
  rw [e.finrank_eq]
  simp [State]

/-- The initial data parametrize the entire spatial eigenspace. The
observations also separate solutions descending only along connected arcs. -/
theorem Family.four (hf : Family a b x B (normalized H V) (evolution A W (normalized H V)))
    (h : LineChart B a b A H W V) (hx : x ∈ B) (hc : IsPreconnected B)
    (hn : ∀ᶠ z in 𝓝 (pair a b x), H z 2 ≠ 0)
    (hd : Analytic (normalized H V) (pair a b x))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b x))
    (hq : RegularSymbol A H W V (pair a b x)) (he : Six.Pencil.Fits B a b E) :
    ExactlyFour h.dom E := by
  have patch : Patch B B E a b A H W V := ⟨h,Subset.rfl,he.lower⟩
  obtain ⟨o,hr⟩ := observe patch hx hc h.dom hn hd hl hq
  intro t
  refine ⟨LinearEquiv.ofBijective _ ⟨eigenspace_injective o t,?_⟩⟩
  intro z
  obtain ⟨C,h₁,h₂,hv⟩ := hf t
  obtain ⟨v,hv'⟩ := sample_surjective (C := C) (D := (normalized H V).coeff (pair a b x))
    (L := (evolution A W (normalized H V)).coeff (pair a b x)) hq h₁ h₂ z
  obtain ⟨F,hen,_,ha,hf'⟩ := hv v
  have hu : descends B E (F ∘ pair a b) := fun p hp q hq e => congrArg F (he.upper p hp q hq e)
  let f := eigen h.dom hf' hu
  have hm : f ∈ Module.End.eigenspace (generator h.dom E) t :=
    Module.End.mem_eigenspace_iff.mpr (eigen_value h.dom hf' hu)
  refine ⟨⟨f,hm⟩,?_⟩
  have hF := ha _ (mem_image_of_mem _ hx)
  have hg : extend B f.val =ᶠ[𝓝 x] F ∘ pair a b :=
    (h.dom.eventually_mem hx).mono fun _ hy => extend_mem _ hy
  change o.read f = z
  rw [hr f F hF hg,sample_read hF hen,hv']

end Flat
end Reduced
end Heat.Flows
