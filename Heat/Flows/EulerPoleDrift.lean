module

public import Heat.Flows.EulerPoleNormal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
structure Pole (S : Frame K) (x r : K) (m : ℕ) (a : K) : Prop where
  hyp : Hyp S x
  measured : Measured S x
  fixed : Coeff S r
  pos : 0 < m
  velocity : Lead S x r m (u S x) a

namespace Pole
variable {S : Frame K} {x r a : K} {m : ℕ} [CharZero K]
  (H : Pole S x r m a)
include H

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

local notation "b₀" => (-(m : K)*r*a)

lemma drift : Lead S x r (m+1) v₀ b₀ := by
  rw [H.hyp.transform]
  have hx : Integral S x r (p₀*x^3) := (Integral.const H.hyp.cp).mul (.pow .var 3)
  have hp := Lead.incl hx H.fixed (Nat.succ_pos m)
  have hu := H.velocity.up H.fixed (Nat.lt_succ_self _)
  simpa only [zero_add,mul_zero,sub_zero] using
    (hp.add (H.velocity.transverse H.hyp H.fixed)).sub (hu.scale Lead.four)

lemma force : Lead S x r (m+(m+1)) (pot S x) 0 := by
  obtain ⟨c,d,e,f,hc,hd,he,hf,hi⟩ := H.measured
  rw [hi]
  have hm := H.pos
  have hc' := (H.hyp.eval_line hc r).sub ((Integral.var.pow 4).mul (H.hyp.eval_line hd r))
  have hu := H.velocity.up H.fixed (Nat.lt_succ_self _)
  obtain ⟨_,he'⟩ := H.hyp.eval_line he r
  obtain ⟨_,hf'⟩ := H.hyp.eval_line hf r
  have hw := ((Lead.incl hc' H.fixed (Nat.succ_pos m)).sub
    ((H.drift.add (hu.scale Lead.two)).mul (Lead.regular he'))).sub
      ((hu.scale Lead.two).mul (Lead.regular hf'))
  have hx : At S x r x r := .variable_x
  exact (hw.scale (hx.pow 3)).up H.fixed (by omega)

end Pole

end Exceptional
end Shear
end Moving
end Heat.Flows
