module

public import Heat.Helmholtz.WideWaveMetric

@[expose] public section

/-! The torsion determinant and its trace annihilate the two successive principal rows. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Ray (Graded)
open ConstantMode (chord normal metric vertical torsion)
variable {Ω I J : Type} [Fintype J] {q : Ω → Point} {s : I → Batch q} {t : J → Batch q}
  {x : Ω} {z : J → ℝ} {f g : Batch q} {F G : germs (q x)}
  {A B : Fin 3 → Batch q}

lemma at_normal (f g : Batch q) (x : Ω) (i : Fin 3) :
    ConstantMode.normal f g i x = Ray.minor (f x) (g x) i := by
  have hA (j) : ConstantMode.A f g j x = Singular.alongGram (f x) (g x) j :=
    ConstantMode.vertical_at f g x (ConstantMode.metric_at f g x) j
  have hB (j) : ConstantMode.B f g j x = Singular.secondGram (f x) (g x) j :=
    ConstantMode.vertical_at f g x hA j
  have e (j k : Fin 3) :
      ConstantMode.A f g j x * ConstantMode.B f g k x -
          ConstantMode.A f g k x * ConstantMode.B f g j x =
        Singular.alongGram (f x) (g x) j * Singular.secondGram (f x) (g x) k -
          Singular.alongGram (f x) (g x) k * Singular.secondGram (f x) (g x) j := by
    rw [hA,hA,hB,hB]
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  exact e 0 1

def signal (a b u v : germs p) :=
  variation (Singular.direction a b) (Ray.minor a b) (Line.grad a) (Line.grad b) u v

lemma volume_watch (h : Watch s t x z 6 f F) (k : Watch s t x z 6 g G) :
    Watch s t x z 2 (torsion f g) (signal (f x) (g x) F G) := by
  have ht := chord_watch h k
  have hu (j) := watch_walk ht (metric_watch h k j)
  have hw (j) := watch_walk (fun i => (ht i).down (by decide)) (hu j)
  have hz (j) := watch_walk (fun i => (ht i).down (by decide) |>.down (by decide)) (hw j)
  have hn (i) : Watch s t x z 2 (ConstantMode.normal f g i) 0 :=
    fixed_cross (A:=ConstantMode.A f g) (B:=ConstantMode.B f g)
      (fun j => (drop (hu j)).down (by decide)) (fun j => drop (hw j)) i
  have he := Graded.sum fun i => fixed_mul (hn i) (hz i)
  simp only [at_normal] at he
  exact he

lemma volume_vanish (h : Watch s t x z 6 f F) (k : Watch s t x z 6 g G)
    (hv : Probe (readAt q) s t x z) (he : torsion f g = 0) :
    signal (f x) (g x) F G ∈ vanish (q x) 2 ∧
    Line.lap (signal (f x) (g x) F G) ∈ vanish (q x) 1 := by
  have hw := volume_watch h k
  rw [he] at hw
  exact ⟨hw.now.base hv Jet.zero,hw.next.now.base hv (by rw [Ray.lap_zero];exact Jet.zero)⟩

end WideWave

end Heat.Helmholtz.Rational
