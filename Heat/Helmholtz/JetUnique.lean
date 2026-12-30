module

public import Heat.Helmholtz.JetBezout

@[expose] public section

/-! Finite determination for scalar systems when the quadratic and cubic have no common projective null direction. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}

variable {C : Fin 3 → germs p} {D : germs p} {N M : ℕ}


def P (η : ℝ) (C : Fin 3 → germs p) := restrictSymbol (extend coord) (quad η C)
def R (η : ℝ) (C : Fin 3 → germs p) := restrictSymbol (extend (extend coord)) (cubic η C)

def Ordinary (η : ℝ) (C : Fin 3 → germs p) : Prop := Apart 4 6 (P η C) (R η C)

lemma P_degree (η : ℝ) (C : Fin 3 → germs p) : (P η C).natDegree ≤ 4 :=
  symbol_degree (extend_degree (m := 2) coord_degree) _

lemma R_degree (η : ℝ) (C : Fin 3 → germs p) : (R η C).natDegree ≤ 6 :=
  symbol_degree (extend_degree (extend_degree (m := 2) coord_degree)) _

lemma principal_kills (h : Matched S (n+4) (n+6)) (a : Model S C D) :
    Kills (form (n+5) S.f) (2*(n+5)) 4 (P S.η C) ∧
      Kills (form (n+5) S.f) (2*(n+5)) 6 (R S.η C) := by
  have hb := base (sound h.1 (h.harmonic a (by omega)))
  obtain ⟨_,hq,hr⟩ := ScalarJet.principal h a
  exact ⟨fun _ hp => hb.next.kill hq _ (by omega),
    fun _ hp => hb.next.next.kill hr _ (by omega)⟩

theorem step (h : Matched S (n+4) (n+6)) (a : Model S C D) (he : Ordinary S.η C) :
    Matched S (n+5) (n+7) := by
  refine ⟨?_,(h.fourth a).2⟩
  obtain ⟨hp,hr⟩ := principal_kills h a
  apply recover (h.harmonic a (by omega)) h.1
  intro i hi
  rw [←form_X]
  exact apart_kills (by decide) (by decide) (P_degree S.η C) (R_degree S.η C)
    (by omega) he hp hr _ (by simpa using hi)

def Complete (S : System p) := S.f = 0 ∧ S.g = 0 ∧ ∀ j, S.X j = 0

lemma complete (a : Model S C D) (h : ∀ n, Matched S (n+4) (n+6)) : Complete S := by
  refine ⟨separated _ (fun n => restrict (h n).1 (by omega)),?_,?_⟩
  · exact separated _ (fun n => (h n).second a (by omega) _ (by omega))
  intro j
  exact separated _ (fun n => (h (j+n)).profile _ _ (by omega) (by omega))

theorem unique (h : Matched S 4 6) (a : Model S C D) (he : Ordinary S.η C) : Complete S := by
  apply ScalarJet.complete a
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact ScalarJet.step ih a he

end Heat.Helmholtz.ScalarJet
