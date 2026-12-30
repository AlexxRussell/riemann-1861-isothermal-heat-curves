module

public import Heat.Helmholtz.RecoveryModel

@[expose] public section

/-! Propagation of spatial contact and contact for normalized coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}

variable {M : Law} {X Y : Model p}

lemma Spatial.prolong (h : Spatial X.core (n+1) X Y) (hx : System M X) (hy : System M Y)
    (hL : Agreement X.core (n+1) X Y) : Spatial X.core (n+2) X Y := by
  have he {F G} (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b G)
      (hh : Coeff X.core (n+1) (G-F)) : G 0 0 - F 0 0 ∈ jet X.core (n+1) :=
    ((hf.compare hg h.first h.last).depth hh).value
  obtain ⟨ha,hb⟩ := h.high hx hy
  have hh := hx.frame.prolong X.stable h.first h.last ha.trace hb.trace
  have hp : Principal X.core (n+1) (Line.grad X.a) (Line.grad X.b) (X.U 0 0)
      (X.V 0 0) (Y.a-X.a) (Y.b-X.b) := by
    apply principal h.first h.last
    · rw [hx.frame.first,hy.frame.first]
      exact switching (he hx.trackC hy.trackC hL.first) (he hx.trackU hy.trackU hL.slope)
    rw [hx.frame.mixed,hy.frame.mixed]
    exact switching (he hx.trackD hy.trackD hL.mixed) (he hx.trackV hy.trackV hL.cross)
  exact ⟨(hh hp).1,(hh hp).2⟩

lemma high_combine {c' u' t' : germs p} (h₁ : High I n (c'+t'*u'-(c+t*u)))
    (h₂ : High I n (t'-t)) : High I n (c'-c+t*(u'-u)) := by
  convert h₁.sub (h₂.mul u') using 1
  ring

lemma Spatial.basic (h : Spatial I (n+1) X Y) (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b G) :
    Basic I X.field (G-F) := by
  have hm (a b) (ha : Fixed I X.field a) (hb : b-a ∈ jet I (n+1)) : Fixed I X.field b := by
    have he := base (lower_walk hb X.field)
    rw [walk_sub] at he
    unfold Fixed at *
    simpa using I.add_mem he ha
  exact (hg.basic (hm _ _ (X.fixedA I) h.first) (hm _ _ (X.fixedB I) h.last)).sub
    (hf.basic (X.fixedA I) (X.fixedB I))

lemma Spatial.agreement (h : Spatial X.core (n+5) X Y) (hx : System M X) (hy : System M Y)
    (hL : Agreement X.core (n+4) X Y) : Agreement X.core (n+5) X Y := by
  have he {F G K L} (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b G)
      (hk : Tracks X.a X.b K) (hl : Tracks Y.a Y.b L)
      (hh : Coeff X.core (n+4) (G-F)) (hi : Coeff X.core (n+4) (L-K))
      (hw : High X.core (n+3) (G 0 0 + Y.t*L 0 0 - (F 0 0 + X.t*K 0 0))) :
      Coeff X.core (n+5) (G-F) ∧ Coeff X.core (n+5) (L-K) := by
    have hu : Top X.core (n+4) X.a X.b (G-F) := ⟨hf.compare hg h.first h.last,hh⟩
    have hv : Top X.core (n+4) X.a X.b (L-K) := ⟨hk.compare hl h.first h.last,hi⟩
    have hyb := (h.high hx hy).2
    exact hx.pencil.fifth hx.frame.regular (h.basic hf hg) (h.basic hk hl) hu hv
      (hx.frame.contract_zero hu hv (high_combine hw (hyb.gram hyb)).trace)
  obtain ⟨ha,hb⟩ := h.high hx hy
  have h₁ := ha.gram ha
  have h₂ := ha.gram hb
  rw [hx.frame.first,hy.frame.first] at h₁
  rw [hx.frame.mixed,hy.frame.mixed] at h₂
  obtain ⟨hC,hU⟩ := he hx.trackC hy.trackC hx.trackU hy.trackU hL.first hL.slope h₁
  obtain ⟨hD,hV⟩ := he hx.trackD hy.trackD hx.trackV hy.trackV hL.mixed hL.cross h₂
  exact ⟨hC,hD,hU,hV⟩

theorem determined (hx : System M X) (hy : System M Y) (h : Spatial X.core 3 X Y)
    (hL : Agreement X.core 4 X Y) : Y.a = X.a ∧ Y.b = X.b := by
  have lift (k : ℕ) : Spatial X.core (k+4) X Y ∧ Agreement X.core (k+4) X Y := by
    induction k with
    | zero => exact ⟨h.prolong hx hy (hL.le (by decide)),hL⟩
    | succ k ih =>
      rw [show k.succ+4 = k+5 by omega]
      have hs := ih.1.prolong hx hy ih.2
      exact ⟨hs,hs.agreement hx hy ih.2⟩
  have hs (k : ℕ) : Spatial X.core k X Y := (lift k).1.le (by omega)
  exact ⟨sub_eq_zero.mp (Line.separated _ (fun k => jet_vanish (hs k).first)),
    sub_eq_zero.mp (Line.separated _ (fun k => jet_vanish (hs k).last))⟩

end Heat.Helmholtz.Recovery
