module

public import Heat.Helmholtz.RationalField

@[expose] public section

/-! Differentiate additional second-order identities on ordinary strata. Only the linear part in the unseen third derivatives survives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {X : Collection p} {x : Ω} {v : ThirdIndex → ℝ} {y z : ℝ}
  {L M : Fin 3 → Batch p} {R S : Cube}

structure Shadow (s : I → Batch p) (X : Collection p) (x : Ω) (v : ThirdIndex → ℝ)
    (i : Fin 3) (f : Batch p) (y : ℝ) : Prop where
  base : Known (readAt p) s f
  top : Lead (readAt p) s (third X) x v (d i f) y

lemma Jet.shadow (hf : Jet s 1 f) : Shadow s X x v i f 0 :=
  ⟨hf.base,(hf.lower i).base.lead⟩

lemma Shadow.kill (hf : Shadow s X x v i f y) (hv : Probe (readAt p) s (third X) x v)
    (he : f = 0) : y = 0 := by
  have hh := hf.top
  rw [he,d_zero] at hh
  exact hv.kill Known.zero hh

lemma Shadow.add (hf : Shadow s X x v i f y) (hg : Shadow s X x v i g z) :
    Shadow s X x v i (f+g) (y+z) :=
  ⟨hf.base.add hg.base,by rw [d_add];exact hf.top.add hg.top⟩

lemma Shadow.sub (hf : Shadow s X x v i f y) (hg : Shadow s X x v i g z) :
    Shadow s X x v i (f-g) (y-z) :=
  ⟨hf.base.sub hg.base,by rw [d_sub];exact hf.top.sub hg.top⟩

lemma Shadow.mul (hf : Shadow s X x v i f y) (hg : Shadow s X x v i g z) :
    Shadow s X x v i (f*g) (y*readAt p x g + readAt p x f*z) :=
  ⟨hf.base.mul hg.base,by rw [d_mul];exact (hf.top.right hg.base).add (hg.top.left hf.base)⟩

lemma Shadow.left (hf : Shadow s X x v i f y) (hg : Jet s 1 g) :
    Shadow s X x v i (g*f) (readAt p x g*y) := by
  simpa only [zero_mul,zero_add] using hg.shadow.mul hf

lemma Shadow.right (hf : Shadow s X x v i f y) (hg : Jet s 1 g) :
    Shadow s X x v i (f*g) (y*readAt p x g) := by
  simpa only [mul_zero,add_zero] using hf.mul hg.shadow

lemma Shadow.sq (hf : Shadow s X x v i f y) :
    Shadow s X x v i (f^2) (2*readAt p x f*y) := by
  rw [_root_.sq,show 2*readAt p x f*y = y*readAt p x f + readAt p x f*y by ring]
  exact hf.mul hf

lemma Shadow.sum {K : Type*} [Fintype K] {F : K → Batch p} {Y : K → ℝ}
    (hf : ∀ j, Shadow s X x v i (F j) (Y j)) : Shadow s X x v i (∑ j,F j) (∑ j,Y j) :=
  ⟨Known.sum (fun j => (hf j).base),by rw [d_sum];exact Lead.sum fun j => (hf j).top⟩

def Sound (s : I → Batch p) (X : Collection p) :=
  ∀ (x : Ω) (v : ThirdIndex → ℝ), Probe (readAt p) s (third X) x v →
    view v false = 0 ∧ view v true = 0

lemma Visible.recover [Finite I] (h : Visible s n X) (hS : Sound s X) :
    Jet s 3 X.a ∧ Jet s 3 X.b := by
  have ht : ∀ i, Known (readAt p) s (Rational.third X i) := by
    apply reconstruct
    intro x v hv
    obtain ⟨ha,hb⟩ := hS x v hv
    funext ⟨b,i,j,k⟩
    cases b
    · exact congrFun (congrFun (congrFun ha i) j) k
    exact congrFun (congrFun (congrFun hb i) j) k
  exact ⟨jet3_of_top h.left (fun i j k => ht (false,i,j,k)),
    jet3_of_top h.right (fun i j k => ht (true,i,j,k))⟩

theorem closed_of_sound {H : Family p} (hs : Sound (state H) H.X) : Closed H := by
  obtain ⟨ha,hb⟩ := (state_visible H).recover hs
  exact closed_of_third ha hb

end Heat.Helmholtz.Rational
