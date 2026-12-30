module

public import Heat.Flows.SheetReduced
public import Heat.Flows.SheetActive

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

def proportional (B : Set Point) (E : Point → Point → Prop) (a b : Scalar) :=
  ∀ x ∈ B, ∀ y ∈ B, E x y → ∃ r : ℝ, gram a b x = r • gram a b y

namespace Branch

variable {D : Frame B E a b} (L M : Branch D p)

/-- Both normalized principal coefficients agree on a neighbourhood
when the Gram matrices on identified sheets are proportional. -/
theorem symbols (h : proportional B E a b) :
    L.row.a = M.row.a ∧ L.row.b = M.row.b := by
  have he (i : Fin 3) :
      ∀ᶠ q in 𝓝 p, gram a b (L.lift q) i * (gram a b (L.lift q) 2)⁻¹ =
        gram a b (M.lift q) i * (gram a b (M.lift q) 2)⁻¹ := by
    filter_upwards [L.near,M.near,L.sec,M.sec,
      (L.gramAnalytic 2).continuousAt.eventually_ne (positive L.reg).ne',
      (M.gramAnalytic 2).continuousAt.eventually_ne (positive M.reg).ne'] with q hl hm hs ht hn hk
    obtain ⟨r,hr⟩ := h _ (D.sub hl) _ (D.sub hm) (D.common _ hl _ hm (hs.trans ht.symm))
    rw [←div_eq_mul_inv,←div_eq_mul_inv,div_eq_div_iff hn hk,hr]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨Subtype.ext (Germ.coe_eq.mpr (he 0)),Subtype.ext (Germ.coe_eq.mpr (he 1))⟩

lemma changed (h : proportional B E a b) (hv : gram a b (L.lift p) ≠ gram a b (M.lift p)) :
    evaluate p L.row.k ≠ evaluate p M.row.k := by
  change (gram a b (L.lift p) 2)⁻¹ ≠ (gram a b (M.lift p) 2)⁻¹
  intro he
  have hh := inv_injective he
  apply hv
  obtain ⟨r,hr⟩ := h _ (D.sub L.mem) _ (D.sub M.mem)
    (D.common _ L.mem _ M.mem (L.sec.self_of_nhds.trans M.sec.self_of_nhds.symm))
  have h₁ : r = 1 := by
    rw [hr,Pi.smul_apply,smul_eq_mul] at hh
    exact mul_right_cancel₀ (positive M.reg).ne' (hh.trans (one_mul _).symm)
  rw [hr,h₁,one_smul]

theorem two_at (hc : IsPreconnected B) (h : proportional B E a b)
    (hv : gram a b (L.lift p) ≠ gram a b (M.lift p))
    (v : core ho E) (hn : evaluate p (L.expr (generator ho E v)) ≠ 0) :
    Nonempty (Fields.Observation (generator ho E) 2) := by
  obtain ⟨ha,hb⟩ := L.symbols M h
  have ht (z : core ho E) : M.row.law (L.expr z) (L.expr (generator ho E z)) := by
    rw [L.same M,L.same M]
    exact M.law z
  refine Row.first_order (L.model ho hc) L.elliptic ha hb ?_ L.law ht
  by_contra! hd
  apply L.changed M h hv
  apply mul_right_cancel₀ hn
  have hl := L.law v
  have hm := ht v
  unfold Row.law at hl hm
  rw [←map_mul,←map_mul,←hl,←hm,ha,hb]
  simp only [map_add,map_mul,hd.1,hd.2]

end Branch
end TwoSheet
end Heat.Flows
