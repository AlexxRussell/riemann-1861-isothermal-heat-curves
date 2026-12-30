module

public import Heat.Flows.SpectralStable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix Bivariate Heat.Helmholtz.Fiber.Order Reduced.Flat
open scoped Topology
variable {p : Labels} {A B : Matrix (Fin 4) (Fin 4) (germs p)} {I : Set (Fin 4)}
abbrev RealRow := Fin 4 → ℝ
abbrev RealTable := Matrix (Fin 4) (Fin 4) ℝ
abbrev PolyTable := Matrix (Fin 4) (Fin 4) P


def Shows (u : Row p) (f : Labels → RealRow) :=
  ∀ j, (u j).val = ((fun q => f q j) : Germ (𝓝 p) ℝ)

def Displays (A : Matrix (Fin 4) (Fin 4) (germs p)) (M : Labels → RealTable) :=
  ∀ i, Shows (A i) (fun q => M q i)

variable {u : Row p} {f : Labels → RealRow} {M : Labels → RealTable}

lemma Shows.eval (h : Shows u f) : (fun j => evaluate p (u j)) = f p :=
  funext fun j => congrArg Germ.value (h j)

lemma Displays.eval (h : Displays A M) : A.map (evaluate p) = M p := by
  apply Matrix.ext
  intro i j
  exact congrFun (Shows.eval (h i)) j

lemma Displays.update (h : Displays A M) (i : Fin 4) (hf : Shows u f) :
    Displays (A.updateRow i u) (fun q => (M q).updateRow i (f q)) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [updateRow_self]
    exact hf
  simp only [updateRow_ne he]
  exact h _

lemma Displays.unit (h : Displays A M) (hn : (M p).det ≠ 0) : IsUnit A.det := by
  apply unit_of_ne
  rw [RingHom.map_det]
  exact show (A.map (evaluate p)).det ≠ 0 by rwa [h.eval]

lemma Displays.zero (h : Displays A M) (hz : ∀ᶠ q in 𝓝 p, (M q).det = 0) :
    A.det = 0 := by
  let B := Matrix.of fun i j q => M q i j
  let φ := Germ.coeRingHom (R := ℝ) (𝓝 p)
  have he : (germs p).subtype.mapMatrix A = φ.mapMatrix B := by
    apply Matrix.ext
    intro i j
    exact h i j
  apply Subtype.ext
  change (germs p).subtype A.det = 0
  rw [RingHom.map_det,he,← RingHom.map_det]
  change ((B.det : Labels → ℝ) : Germ (𝓝 p) ℝ) = ((fun _ : Labels => (0:ℝ)) : Germ (𝓝 p) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with q hq
  change Pi.evalRingHom (fun _ : Labels => ℝ) q B.det = 0
  rw [RingHom.map_det]
  exact hq

end Spectral
end Heat.Flows
