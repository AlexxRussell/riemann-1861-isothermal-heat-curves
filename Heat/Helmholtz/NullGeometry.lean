module

public import Heat.Helmholtz.NullConstants

@[expose] public section

/-! Spatial field equations for a rank-three Helmholtz triple. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point}

@[simp] lemma X_add (f g : Frac o) : X (f+g) = X f + X g := dir_add ..
@[simp] lemma X_sub (f g : Frac o) : X (f-g) = X f - X g := dir_sub ..
@[simp] lemma X_mul (f g : Frac o) : X (f*g) = X f * g + f * X g := dir_mul ..
@[simp] lemma X_neg (f : Frac o) : X (-f) = -X f := dir_neg ..
@[simp] lemma X_sq (f : Frac o) : X (f^2) = 2*f*X f := dir_sq ..
@[simp] lemma X_C (t : ℝ) : X (C o t) = 0 := dir_C ..
@[simp] lemma X_zero : X (0 : Frac o) = 0 := dir_zero ..
@[simp] lemma X_one : X (1 : Frac o) = 0 := dir_one ..
@[simp] lemma X_two : X (2 : Frac o) = 0 := dir_two ..

@[simp] lemma Y_add (f g : Frac o) : Y (f+g) = Y f + Y g := dir_add ..
@[simp] lemma Y_sub (f g : Frac o) : Y (f-g) = Y f - Y g := dir_sub ..
@[simp] lemma Y_mul (f g : Frac o) : Y (f*g) = Y f * g + f * Y g := dir_mul ..
@[simp] lemma Y_neg (f : Frac o) : Y (-f) = -Y f := dir_neg ..
@[simp] lemma Y_sq (f : Frac o) : Y (f^2) = 2*f*Y f := dir_sq ..
@[simp] lemma Y_C (t : ℝ) : Y (C o t) = 0 := dir_C ..
@[simp] lemma Y_zero : Y (0 : Frac o) = 0 := dir_zero ..
@[simp] lemma Y_one : Y (1 : Frac o) = 0 := dir_one ..
@[simp] lemma Y_two : Y (2 : Frac o) = 0 := dir_two ..

@[simp] lemma Z_add (f g : Frac o) : Z (f+g) = Z f + Z g := dir_add ..
@[simp] lemma Z_sub (f g : Frac o) : Z (f-g) = Z f - Z g := dir_sub ..
@[simp] lemma Z_mul (f g : Frac o) : Z (f*g) = Z f * g + f * Z g := dir_mul ..
@[simp] lemma Z_neg (f : Frac o) : Z (-f) = -Z f := dir_neg ..
@[simp] lemma Z_sq (f : Frac o) : Z (f^2) = 2*f*Z f := dir_sq ..
@[simp] lemma Z_C (t : ℝ) : Z (C o t) = 0 := dir_C ..
@[simp] lemma Z_zero : Z (0 : Frac o) = 0 := dir_zero ..
@[simp] lemma Z_one : Z (1 : Frac o) = 0 := dir_one ..
@[simp] lemma Z_two : Z (2 : Frac o) = 0 := dir_two ..

def Vertical (f : Frac o) : Prop := X f = 0 ∧ Y f = 0

lemma YX (f : Frac o) : Y (X f) = X (Y f) := dir_comm .. 
lemma ZX (f : Frac o) : Z (X f) = X (Z f) := dir_comm ..
lemma ZY (f : Frac o) : Z (Y f) = Y (Z f) := dir_comm ..

lemma Vertical.z {f : Frac o} (h : Vertical f) : Vertical (Z f) :=
  ⟨by rw [← ZX,h.1]; exact dir_zero _,by rw [← ZY,h.2]; exact dir_zero _⟩

lemma Vertical.c (t : ℝ) : Vertical (C o t) := ⟨dir_C ..,dir_C ..⟩

lemma Vertical.add {f g : Frac o} (h : Vertical f) (k : Vertical g) : Vertical (f+g) :=
  ⟨by rw [X_add,h.1,k.1,zero_add],
    by rw [Y_add,h.2,k.2,zero_add]⟩

lemma Vertical.mul {f g : Frac o} (h : Vertical f) (k : Vertical g) : Vertical (f*g) :=
  ⟨by rw [X_mul,h.1,k.1,zero_mul,mul_zero,add_zero],
    by rw [Y_mul,h.2,k.2,zero_mul,mul_zero,add_zero]⟩

lemma Vertical.neg {f : Frac o} (h : Vertical f) : Vertical (-f) :=
  ⟨by rw [X_neg,h.1,neg_zero],by rw [Y_neg,h.2,neg_zero]⟩

lemma Vertical.sub {f g : Frac o} (h : Vertical f) (k : Vertical g) : Vertical (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Vertical.div {f g : Frac o} (h : Vertical f) (k : Vertical g) : Vertical (f/g) := by
  by_cases hn : g = 0
  · rw [hn,div_zero]
    exact ⟨dir_zero _,dir_zero _⟩
  have he (v : Point) (hf : dir v f = 0) (hg : dir v g = 0) : dir v (f/g) = 0 := by
    have hb := congrArg (dir v) (div_mul_cancel₀ f hn)
    rw [dir_mul,hf,hg,mul_zero,add_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_right hn
  exact ⟨he _ h.1 k.1,he _ h.2 k.2⟩

def Jac (a b : Frac o) := X a*Y b - Y a*X b

def T (a b f : Frac o) := (Y a*Z b - Z a*Y b)*X f +
  (Z a*X b - X a*Z b)*Y f + Jac a b*Z f

def G (a b : Frac o) := X a*X b + Y a*Y b + Z a*Z b

def lap (a : Frac o) := X (X a) + Y (Y a) + Z (Z a)

def Parallel (f g h F G H : Frac o) : Prop :=
  g*H = h*G ∧ h*F = f*H ∧ f*G = g*F

def Three (a b : Frac o) : Prop :=
  ¬ Parallel (T a b (G a a)) (T a b (G a b)) (T a b (G b b))
    (T a b (T a b (G a a))) (T a b (T a b (G a b))) (T a b (T a b (G b b)))

/-- Spatial form of the chain rule for c=F(a,b), m=F₁ and n=F₂. -/
structure Profile (a b c m n p q r : Frac o) : Prop where
  dc (u : Point) : dir u c = m*dir u a + n*dir u b
  dm (u : Point) : dir u m = p*dir u a + q*dir u b
  dn (u : Point) : dir u n = q*dir u a + r*dir u b
  dp : T a b p = 0
  dq : T a b q = 0
  dr : T a b r = 0
  inv : p*r-q^2 ≠ 0

structure Wave (a b c : Frac o) (μ ν ρ : ℝ) : Prop where
  aEq : lap a = C o μ * a
  bEq : lap b = C o ν * b
  cEq : lap c = C o ρ * c
  rates : μ ≠ ν ∧ μ ≠ ρ ∧ ν ≠ ρ

/-- The real and imaginary parts of t=(bₓ−i bᵧ)/(aₓ−i aᵧ). -/
structure Ratio (a b P Q : Frac o) : Prop where
  nonzero : X a ≠ 0 ∨ Y a ≠ 0
  dx : X b = P*X a + Q*Y a
  dy : Y b = P*Y a - Q*X a

def E₂re (f : Frac o) := X (X f) - Y (Y f)
def E₂im (f : Frac o) := X (Y f) + Y (X f)

/-- The real and imaginary parts of det(EW,E²W)=0 for E=∂ₓ+i∂ᵧ. -/
def NullRoot (m n : Frac o) : Prop :=
  X m*E₂re n - Y m*E₂im n = X n*E₂re m - Y n*E₂im m ∧
  X m*E₂im n + Y m*E₂re n = X n*E₂im m + Y n*E₂re m

/-- The null trace (Dq ℓ)ᵀH(conj Dq ℓ) for ℓ=(1,i,0). -/
def Trace (a b p q r : Frac o) : Prop :=
  p*((X a)^2+(Y a)^2) + 2*q*(X a*X b+Y a*Y b) + r*((X b)^2+(Y b)^2) = 0

/-- The extra equation (∂ₓ−i∂ᵧ)t=0 in the constant-line proposition. -/
def Additional (P Q : Frac o) : Prop := X P + Y Q = 0 ∧ X Q - Y P = 0

end Heat.Helmholtz.Null
