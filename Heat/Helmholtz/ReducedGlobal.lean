module

public import Heat.Helmholtz.ReducedDecode

@[expose] public section

/-! Generic coverage and global uniqueness among ordinary competitors from 83, 84 or 85 real coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}
variable {A B C : Scalar} {μ ν σ : ℝ} {k : ChartType} {b : Kind} {l : Fin 4}
  {P : Recovery.Cover k A B C μ ν σ o}

variable {U : Set Point} {D E G : Scalar}

structure Scheme (k : ChartType) (l : Fin 4) (b : Kind) where
  law : SystemN (Slot b)
  conditions : Finset (Poly (Slot b))
  valid : Verified k l law conditions

abbrev Library := ∀ k l b, Scheme k l b

theorem library : Nonempty Library := by
  choose L Q h using verified
  exact ⟨fun k l b => ⟨L k l b,Q k l b,h k l b⟩⟩

def Data (b : Kind) (P : Recovery.Cover k A B C μ ν σ o) := values (record P) ∘ keep b

def Determined (U : Set Point) (b : Kind) (P : Recovery.Cover k A B C μ ν σ o) :=
  ∀ D E G, Triple U D E G μ ν σ → On k D E G U b →
    ∀ Q : Recovery.Cover k D E G μ ν σ o, Elliptic.Ordinary Q.model →
      Data b Q = Data b P → EqOn D A U ∧ EqOn E B U ∧ EqOn G C U

def Classified (L : Library) (b : Kind) (ho : IsOpen U) (hp : o ∈ U)
    (ht : Triple U A B C μ ν σ) (P : Recovery.Cover k A B C μ ν σ o) :=
  (Singular.singular P.model ∧ Singular.Profiles (Line.input ho hp ht) μ ν σ) ∨
  (0 < evaluate o (Singular.det P.model) ∧ ∃ u, Elliptic.Repeated u ∧
    Elliptic.Profiles u (Line.input ho hp ht) μ ν σ) ∨
  (∃ l, Test P.model l ∧ Accepted (L k l b).law (L k l b).conditions (Data b P)) ∧
    Determined U b P

theorem dense (L : Library) (j : ChartType → Kind) (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U A B C μ ν σ) (hr : pairRank U A B = 2) (h : ∀ k, On k A B C U (j k)) :
    Generic U (fun o => ∃ hp : o ∈ U, ∃ k, ∃ P : Recovery.Cover k A B C μ ν σ o,
      Elliptic.Ordinary P.model ∧ Classified L (j k) ho hp ht P) := by
  apply (Rational.dense ho hc ht hr).imp
  rintro o _ ⟨hp,k,P,he,hP⟩
  refine ⟨hp,k,P,he,?_⟩
  rcases hP with hs|hs|⟨⟨l,hl⟩,hd⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  have hf := (on_iff ho hc hp ht k (j k)).mp (h k)
  refine .inr (.inr ⟨⟨l,hl,(L k l (j k)).valid.member (record P) hl hf⟩,?_⟩)
  intro D E G ht' hg Q hq hv
  exact hd D E G ht' Q hq (same_data (P:=P) Q hf ((on_iff ho hc hp ht' k (j k)).mp hg) hv)

end Reduced

end Heat.Helmholtz.Rational
