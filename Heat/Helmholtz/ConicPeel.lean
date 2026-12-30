module

public import Heat.Helmholtz.ConicUnique

@[expose] public section

/-! A generator with no other zeros and at most two simple exceptional parameters divides their product. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {g : RingC} {z w : ℂ}

def Simple (g : RingC) (z : ℂ) := g.eval z = 0 → (Polynomial.derivative g).eval z ≠ 0

lemma Simple.of_dvd {h : RingC} (hs : Simple h z) (hd : g ∣ h) : Simple g z := by
  obtain ⟨Q,rfl⟩ := hd
  intro h₀ h₁
  apply hs (by rw [eval_mul,h₀,zero_mul])
  rw [derivative_mul,eval_add,eval_mul,eval_mul,h₁,h₀,zero_mul,zero_mul,add_zero]

lemma peel (hs : Simple g z) :
    ∃ a b : RingC, g = a*b ∧ a ∣ Polynomial.X - C z ∧ b.eval z ≠ 0 := by
  by_cases h : g.eval z = 0
  · obtain ⟨b,hb⟩ := (dvd_iff_isRoot.mpr h : Polynomial.X - C z ∣ g)
    refine ⟨_,_,hb,dvd_refl _,?_⟩
    intro hh
    apply hs h
    rw [hb,derivative_mul,eval_add,eval_mul,eval_mul,hh,eval_sub,eval_X,eval_C,sub_self,
      mul_zero,zero_mul,add_zero]
  exact ⟨1,g,(one_mul g).symm,one_dvd _,h⟩

def divisor (z w : ℂ) : RingC := (Polynomial.X - C z) * (Polynomial.X - C w)

lemma divisor_dvd (hz : Simple g z) (hw : Simple g w)
    (h : ∀ y : ℂ, y ≠ z → y ≠ w → g.eval y ≠ 0) : g ∣ divisor z w := by
  obtain ⟨a,b,he,ha,hb⟩ := peel hz
  obtain ⟨r,s,he',hr,hs⟩ := peel (hw.of_dvd (show b ∣ g by rw [he]; exact dvd_mul_left ..))
  have hu : IsUnit s := by
    by_contra hn
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_root s (mt isUnit_iff_degree_eq_zero.mpr hn)
    by_cases h₀ : y = z
    · subst y
      exact hb (by rw [he',eval_mul,hy.eq_zero,mul_zero])
    by_cases h₁ : y = w
    · subst y
      exact hs hy.eq_zero
    exact h y h₀ h₁ (by rw [he,he',eval_mul,eval_mul,hy.eq_zero,mul_zero,mul_zero])
  rw [he,he',← mul_assoc,divisor]
  simpa using mul_dvd_mul (mul_dvd_mul ha hr) (show s ∣ (1 : RingC) from hu.dvd)

lemma simple_of_derivative {P : RingC} (h : (Polynomial.derivative P).eval z ≠ 0)
    (hd : g ∣ P) : Simple g z :=
  Simple.of_dvd (fun _ => h) hd

end Heat.Helmholtz.Conic
