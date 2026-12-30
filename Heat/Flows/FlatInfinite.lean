module

public import Heat.Flows.FlatFamily
public import Heat.Flows.SharpInfinite
public import Heat.Flows.VisibleSpectrum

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


open Fixed Fields

lemma Family.mode (h : Family a b x U M N) (hx : x ∈ U)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (t c r s : ℝ) :
    ∃ f : Scalar, EigenOn U f t ∧ descends U (fibres a b) f ∧ f x = c ∧
      gradient f x = r • gradient a x + s • gradient b x := by
  obtain ⟨C,_,_,hp⟩ := h t
  obtain ⟨F,he,_,hf,hu⟩ := hp ![c,r,s,0]
  refine ⟨F ∘ pair a b,hu,fun _ _ _ _ h => congrArg F h,he.1,?_⟩
  rw [grad_chain ha.differentiableAt hb.differentiableAt
    (hf _ (mem_image_of_mem _ hx)).differentiableAt]
  exact congrArg₂ (fun l m : ℝ => l • gradient a x + m • gradient b x) he.2.1 he.2.2.1

lemma Family.visible (h : Family a b x U M N) (hx : x ∈ U)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hd : direction a b x d) (t : ℝ) : Frequencies.visible U (fibres a b) x d t := by
  rcases hd with hd|hd
  · obtain ⟨f,hf,he,_,hg⟩ := h.mode hx ha hb t 0 1 0
    exact ⟨f,hf,he,by simpa only [hg,zero_smul,one_smul,add_zero] using hd⟩
  obtain ⟨f,hf,he,_,hg⟩ := h.mode hx ha hb t 0 0 1
  exact ⟨f,hf,he,by simpa only [hg,zero_smul,one_smul,zero_add] using hd⟩

theorem Family.traces (h : Family a b x U M N) (hu : IsOpen U) (hi : IsOpen I)
    (ht : I.Nonempty) (hx : x ∈ U) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hd : direction a b x d) :
    ¬ FiniteDimensional ℝ (Fixed.traces U (fibres a b) I x d) := by
  intro hf
  exact Set.infinite_univ ((Frequencies.finite_spectrum hu hi ht hx hf).subset
    (fun t _ => h.visible hx ha hb hd t))

theorem Family.infinite (h : Family a b x U M N) (hu : IsOpen U) (hi : IsOpen I)
    (ht : I.Nonempty) (hx : x ∈ U) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hr : regular a b x) (he : Six.Pencil.Fits U a b E) :
    ¬ FiniteDimensional ℝ (space hu hi E) := by
  obtain ⟨d,_,hd,_,_,_⟩ := dual_pair hr
  exact Sharp.infinite_of_trace hu hi hx he (h.traces hu hi ht hx ha hb (d := d) (Or.inl hd))

end Flat
end Reduced
end Heat.Flows
