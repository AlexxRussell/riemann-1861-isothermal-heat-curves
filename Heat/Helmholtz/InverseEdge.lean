module

public import Heat.Helmholtz.InverseTangent

@[expose] public section

/-! Horizontal null directions satisfy a full-rank test at every seed where the relevant root conditions persist. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {z : ℂ} {a b : Scalar} {T : Point → Point} {G : Fin 3 → germs p}

def rim (T : Point → Point) (a b : Scalar) :=
  hit (spur T) (fun j : Fin 4 => run a b j.val)

theorem excludes (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hT : AnalyticAt ℝ T p) (ht : T p ≠ 0)
    (hh : Nearby (rim T a b) p)
    (hn : (bend (Null.atPoint ha) (Null.atPoint hb)).map (read p) ≠ 0)
    (he : rim T a b p z)
    (hs : alongC (direction (some z)) 1 (pack hT) ≠ 0) : False := by
  have h0 := track_spur hT
  have h1 (j : Fin 4) := track_run ha hb j.val (by omega)
  obtain ⟨w,hw,hv,hp⟩ := h0.choose h1 hh he (spur_simple ht he.1)
  have hm : Transverse w := by
    apply transverse_of hv
    rw [flow_stream,←eval_map_apply,hw,eval_stream]
    exact hs
  apply no_chain hn hm
  intro k hk
  exact hp ⟨k,by omega⟩

theorem edge_rank (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hT : AnalyticAt ℝ T p) (ht : T p ≠ 0)
    (hg : Graph G (Null.atPoint ha) (Null.atPoint hb))
    (hv : Conic.tangent G = pack hT)
    (hh : Nearby (rim T a b) p)
    (hn : (bend (Null.atPoint ha) (Null.atPoint hb)).map (read p) ≠ 0)
    (hz : alongC (direction (some z)) 0 (Conic.tangent G) = 0)
    (hs : alongC (direction (some z)) 1 (Conic.tangent G) ≠ 0)
    (hu : J (direction (some z)) 1 (Null.atPoint ha) ≠ 0 ∨
      J (direction (some z)) 1 (Null.atPoint hb) ≠ 0) : ¬ Fails G (direction (some z)) := by
  intro h
  have he := h.edge hg hz hs hu
  rw [hv] at hz hs
  refine excludes ha hb hT ht hh hn ⟨?_,?_⟩ hs
  · rw [←(track_spur hT).read_eq,eval_stream]
    exact hz
  intro j
  dsimp only
  rw [←(track_run ha hb j.val (by omega)).read_eq]
  exact he _ (by omega)

end Heat.Helmholtz.Invertible
