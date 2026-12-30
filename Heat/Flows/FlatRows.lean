module

public import Heat.Flows.FlatCovariant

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

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


def vector (i : Fin 4) : State := Pi.single i 1

lemma value_basis (i j : Fin 4) : basis p i j = scalar p (vector i j) := by
  by_cases h : j = i
  · rw [h,basis,vector,Pi.single_eq_same,Pi.single_eq_same]
    rfl
  rw [basis,vector,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
  rfl

def row (A : Labels → Array4) (M : Law) (z : Labels) (j : Fin 4) :=
  M.a z * A z 1 j + M.b z * A z 2 j + M.c z * vector 1 j + M.d z * vector 2 j

def Fits (A B : Labels → Array4) (M N : Law) (t : ℝ) (z : Labels) :=
  ∀ j : Fin 4, A z 0 j = vector 1 j ∧ B z 0 j = vector 2 j ∧
    row A M z j + B z 2 j = 0 ∧ row A N z j = t * vector 0 j

lemma row_germ (ha : Represents A S.horizontal) (h : Analytic M p)
    (hx : S.dx (basis p 0) = basis p 1) (hy : S.dy (basis p 0) = basis p 2) (j : Fin 4) :
    (S.op (M.coeff p) (basis p 0) j).val =
      ((fun z => row A M z j) : Germ (𝓝 p) ℝ) := by
  rw [System.op,hx,hy,System.dx_basis,System.dx_basis,Law.coeff]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [germ_eq h.a,germ_eq h.b,germ_eq h.c,germ_eq h.d,← ha.germ 1 j,← ha.germ 2 j,
    value_basis,value_basis]
  rfl

theorem fits_near (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (hm : Analytic M p) (hn : Analytic N p) (hs : S.Normal (M.coeff p) (N.coeff p) t) :
    ∀ᶠ z in 𝓝 p, Fits A B M N t z := by
  apply eventually_all.mpr
  intro j
  have h₁ := hs.x
  have h₂ := hs.y
  rw [System.dx_basis] at h₁
  rw [System.dy_basis] at h₂
  have hh : ∀ᶠ z in 𝓝 p, A z 0 j = vector 1 j := Germ.coe_eq.mp
    (congrArg Subtype.val ((ha.germ 0 j).trans ((congrFun h₁ j).trans (value_basis _ _))))
  have hk : ∀ᶠ z in 𝓝 p, B z 0 j = vector 2 j := Germ.coe_eq.mp
    (congrArg Subtype.val ((hb.germ 0 j).trans ((congrFun h₂ j).trans (value_basis _ _))))
  have hd : ∀ᶠ z in 𝓝 p, row A M z j + B z 2 j = 0 := by
    have h := hs.dd
    rw [System.act,one_smul,hs.y,System.dy_basis] at h
    have he := congrFun h j
    rw [Pi.add_apply,← hb.germ 2 j] at he
    have he' := congrArg Subtype.val he
    rw [Subring.coe_add,row_germ ha hm hs.x hs.y] at he'
    exact Germ.coe_eq.mp he'
  have hl : ∀ᶠ z in 𝓝 p, row A N z j = t * vector 0 j := by
    have he := congrFun hs.ll j
    rw [Pi.smul_apply,smul_eq_mul,value_basis] at he
    have he' := congrArg Subtype.val he
    rw [row_germ ha hn hs.x hs.y] at he'
    exact Germ.coe_eq.mp he'
  exact hh.and (hk.and (hd.and hl))

end Flat
end Reduced
end Heat.Flows
