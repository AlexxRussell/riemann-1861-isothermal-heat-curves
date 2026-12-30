module

public import Heat.Flows.FocalDifferentiation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

namespace Val

lemma scaled (L : Derivation ℤ K K) (n : ℕ)
    (h : Val P t (t^(n+1)*x) a) (hL : Val P t (L t) (L t))
    (hd : ∃ b, Val P t (L (t^(n+1)*x)) b) :
    Val P t (t^(n+2)*L x) (-((n:K)+1)*L t*a) := by
  obtain ⟨b,hb⟩ := hd
  have hc : Val P t (↑n+1) (↑n+1) :=
    (.const (P.R.map_natCast n) (P.T.map_natCast n) : Val P t (n:K) n).add (one _ _)
  refine (hb.raised.sub ((hc.mul hL).mul h)).congr ?_ (by ring)
  rw [Derivation.leibniz,Derivation.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

lemma dt (P : Base K) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (P.D t) (P.D t) :=
  .const (by rw [P.comm _ ht,hr,Derivation.map_one_eq_zero]) (P.preserveD _ ht)

lemma d (n : ℕ) (h : Val P t (t^(n+1)*x) a) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (t^(n+2)*P.D x) (-((n:K)+1)*P.D t*a) :=
  scaled P.D n h (dt _ hr ht) (h.transverse hr ht)

lemma r (n : ℕ) (h : Val P t (t^(n+1)*x) a) (hr : P.R t = 1) :
    Val P t (t^(n+2)*P.R x) (-((n:K)+1)*a) := by
  simpa only [hr,mul_one] using scaled P.R n h (by rw [hr]; exact one _ _) (h.radial hr)

end Val

end Focal
end Heat.Flows
