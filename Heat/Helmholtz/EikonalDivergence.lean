module

public import Heat.Helmholtz.EikonalField

@[expose] public section

/-! The vanishing characteristic drift removes the only variable coefficient in the divergence. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

lemma Gauge.divergence (h : Gauge X z f) (hs : System M X)
    (hm : G f = m • nv X z + (f*slope X z) • gb X) :
    divg (field X z f) = m*rad X z + f * (divg (ga X) + z*divg (gb X) +
      2*slope X z*row X.D 0 0) := by
  have hh : divg (nv X z) = divg (ga X) + (along (gb X) z + z*divg (gb X)) := by
    rw [nv,divg_add,divg_smul]
  have ht : gb X ⬝ᵥ gb X = time X := by rw [gb,G_real,real_dot,hs.frame.last]; rfl
  rw [field,divg_smul,hh]
  simp only [along,hm,h.grad hs,dotProduct_add,dotProduct_smul,smul_eq_mul,h.width hs,ht,
    dotProduct_comm (gb X) (nv X z),nv_gb hs,h.turn_eq_slope,gap]
  ring

theorem Gauge.basic_div (h : Gauge X z f) (hs : System M X) : Basic X (divg (field X z f)) := by
  obtain ⟨m,h₁,h₂⟩ := h.grad_norm hs
  rw [h.divergence hs h₂]
  obtain ⟨ha,hb⟩ := delta_basic hs
  exact ((h.scaled_basic hs h₁).mul (h.rad_basic hs)).add ((h.basic hs).mul
    ((ha.add ((h.root_basic hs).mul hb)).add
      (((Basic.two X).mul (h.slope_basic hs)).mul (Basic.row hs.trackD 0 0))))

lemma Basic.rates {a₀ b₀ : Q p} (hh : Basic X h) (ha : Basic X a₀) (hb : Basic X b₀)
    (he : h = a₀ + b₀ * time X) (hs : System M X) : b₀ = 0 := by
  unfold Basic at *
  rw [he,along_add,along_mul,ha,hb,zero_mul,zero_add,zero_add] at hh
  exact (vert_rate hs).mul_right_cancel (by rw [hh,zero_mul])

end Heat.Helmholtz.Elliptic
