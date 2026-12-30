module

public import Heat.Helmholtz.WaveAdditional

@[expose] public section

/-! Two independent real moments survive at each order when the augmented symbol has a null kernel. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


variable {V : Direction}

lemma SymbolKernel.scale (h : SymbolKernel G w V) (c : ℂ) :
    SymbolKernel G w (c • V) := by
  constructor
  · intro k hk
    rw [smul_dotProduct,h.base k hk,smul_zero]
  intro q hq hf
  rw [smul_dotProduct,h.extra q hq hf,smul_zero]

lemma SymbolKernel.chosen_mem (h : SymbolKernel G w V) (hw : Isotropic w) (hn : 12 ≤ n)
    (a : ℂ) : pairing (n+1) (packet p w (n+1) V) ∈ chosen n a G := by
  have ht := h.base.tests hw (n+1)
  refine ⟨mem_space.mpr ⟨ht,ht.reads (by omega),_,packet_layer p hw n V,rfl⟩,?_⟩
  rintro W (hr|⟨q,hq,hf,rfl⟩) P hp
  · exact (Conic.transport a (fun k _ => principal_degree _ k) ht).reads (by omega) W hr P hp
  let k := 2*(n+1)-8
  have h₁ : P.natDegree ≤ k := by unfold k; omega
  have h₂ : 2*(n+1) = k+8 := by unfold k; omega
  rw [transported,LinearMap.comp_apply,h₂,restore_smul a (extra_bound G q) h₁]
  exact h.extra_test hw hq hf ((Nat.add_le_add_right (undo_deg a h₁) _).trans_eq h₂.symm)

def amplitudes (p : Point) (n : ℕ) (w V : Direction) : ℂ →ₗ[ℝ] (Fin 3 → germs p) where
  toFun c := packet p w n (c • V)
  map_add' a b := by
    funext i
    simp only [packet,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,model_add]
  map_smul' r c := by
    funext i
    simp only [packet,Pi.smul_apply,RingHom.id_apply,smul_assoc,model_smul]

def modes (h : SymbolKernel G w V) (hw : Isotropic w) (hn : 12 ≤ n)
    (a : ℂ) : ℂ →ₗ[ℝ] chosen n a G :=
  ((project p (n+1)).comp (amplitudes p (n+1) w V)).codRestrict _ fun c =>
    (h.scale c).chosen_mem hw hn a

lemma modes_injective (h : SymbolKernel G w V) (hw : Isotropic w) (hn : 12 ≤ n)
    (a : ℂ) (hv : V ≠ 0) : Function.Injective (modes h hw hn a) := by
  suffices ∀ c, modes h hw hn a c = 0 → c = 0 from
    fun x y he => sub_eq_zero.mp (this (x-y) (by rw [map_sub,he,sub_self]))
  intro c hc
  have hh : pairing (n+1) (packet p w (n+1) (c • V)) = 0 := congrArg Subtype.val hc
  have he : c • V = (0:Direction) := by
    funext i
    exact model_unique hw ((pair_kernel (packet_layer p hw _ _)).mp hh i)
  exact (smul_eq_zero.mp he).resolve_right hv

lemma lower_bound (h : SymbolKernel G w V) (hw : Isotropic w) (hn : 12 ≤ n)
    (a : ℂ) (hv : V ≠ 0) [FiniteDimensional ℝ (chosen n a G)] :
    2 ≤ Module.finrank ℝ (chosen n a G) := by
  simpa using LinearMap.finrank_le_finrank_of_injective (modes_injective h hw hn a hv)

end Heat.Helmholtz.Wave
