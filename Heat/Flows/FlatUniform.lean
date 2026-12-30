module

public import Heat.Flows.FlatContinue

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

variable {U : Set Labels} {u v : Row p} {r s k : germs p} {H : Hessian p}

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


lemma columns (ha : Represents A S.horizontal) (hs : S.Normal D L t) :
    A p 1 3 = evaluate p L.b ∧ A p 2 3 = -evaluate p L.a := by
  have h₁ := hs.xx
  have h₂ := hs.xy
  rw [hs.x,System.dx_basis] at h₁
  rw [hs.y,System.dx_basis] at h₂
  have he := congrArg (evaluate p) ((ha.germ 2 3).trans h₂)
  rw [map_neg] at he
  exact ⟨congrArg (evaluate p) ((ha.germ 1 3).trans h₁),he⟩

def PencilOn (M N : Law) (p : Labels) (U : Set Labels) : Prop :=
  ∀ t : ℝ, ∃ A : Labels → Array4, A p 1 3 = evaluate p (N.coeff p).b ∧
    A p 2 3 = -evaluate p (N.coeff p).a ∧
    ∀ v : State, ∃ F, Encodes A F p v ∧ ∀ z ∈ U, Equations M N t F z

/-- A single open rectangle works for every spectral parameter and every
choice of the four data. No uniform bound on the parameters is needed. -/
theorem uniform (hm : Analytic M p) (hn : Analytic N p)
    (hq : IsUnit ((M.coeff p).resultant (N.coeff p).a (N.coeff p).b))
    (h : flat ((M.coeff p).Rop (N.coeff p))) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ PencilOn M N p U := by
  obtain ⟨U,hu,hc,hm',hn',hw⟩ := common_domain hm hn hq
  obtain ⟨J,K,hp,hb⟩ := Frobenius.rectangle (P := fun z => z ∈ U) hu
  have sub : Frobenius.box J K ⊆ U := by
    intro z hz
    have he := hb (z 0) (J.inner_subset hz.1) (z 1) (K.inner_subset hz.2)
    rwa [Frobenius.place_coords] at he
  have ho := Frobenius.box_open J K
  refine ⟨_,ho.mem_nhds hp,ho,?_⟩
  intro t
  obtain ⟨S,A,B,hs,ha,hb',ha',hb''⟩ := hw t
  have hf := compatibility_on hc (sub hp) ha hb' ha' hb'' (hs.is_flat hq h)
  have ht := fits_on hc (sub hp) ha hb' ha' hb'' hm' hn' hs
  have hcol := columns ha hs
  refine ⟨A,hcol.1,hcol.2,?_⟩
  intro v
  obtain ⟨w,hw,hp',_⟩ := Frobenius.integrate
    (fun r hr s hs => hf _ (hb r hr s hs)) hp v
  have hh (z) (hz : z ∈ Frobenius.box J K) := profile (w := w) (A := A) (B := B)
    (M := M) (N := N) (t := t) (q := z) ((ho.eventually_mem hz).mono
      fun y hy => ⟨hp' _ hy,ht _ (sub hy)⟩)
  exact ⟨slot w 0,hw ▸ (hh p hp).1,fun z hz => (hh z hz).2⟩

end Flat
end Reduced
end Heat.Flows
