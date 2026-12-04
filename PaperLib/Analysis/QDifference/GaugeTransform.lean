module

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Term $q$-Difference Equations, Matrix Lax Elimination, and Gauge Transformations

Reusable theory of three-term multiplicative $q$-difference equations
$a(x) y(x / q) + b(x) y(x) + c(x) y(q x) = 0$, $2 \times 2$ matrix $q$-difference Lax systems
$Y(q x) = A(x) Y(x)$, scalar $q$-shift Lax operator reductions, inversion symmetry
$x \mapsto x^{-1}$, the power, infinite $q$-Pochhammer, and Jacobi $q$-theta gauge
transformations, and explicit construction of meromorphic linear shift multipliers
$u(q x) = (x - c) u(x)$.

## Main declarations

* `QCalculus.IsQShiftEqOn`, `QCalculus.isQShiftEqOn_def`, `QCalculus.isQShiftEqOn_iff`,
  `QCalculus.IsQShiftEqOn.mono`, `QCalculus.IsQShiftEqOn.congr`,
  `QCalculus.IsQShiftEqOn.zero`, `QCalculus.IsQShiftEqOn.add`, `QCalculus.IsQShiftEqOn.neg`,
  `QCalculus.IsQShiftEqOn.sub`, `QCalculus.IsQShiftEqOn.smul`,
  `QCalculus.IsQShiftEqOn.mul_left`, `QCalculus.isQShiftEqOn_mul_left_iff`,
  `QCalculus.IsQShiftEqOn.invSubst`.
* `QCalculus.IsQMatrixShiftEqOn`, `QCalculus.isQMatrixShiftEqOn_def`,
  `QCalculus.isQMatrixShiftEqOn_iff`, `QCalculus.IsQMatrixShiftEqOn.mono`,
  `QCalculus.fst_qShift_poly_eq_zero_of_isQMatrixShiftEqOn`,
  `QCalculus.fst_qShift_div_eq_zero_of_isQMatrixShiftEqOn`,
  `QCalculus.isQShiftEqOn_fst_of_isQMatrixShiftEqOn`,
  `QCalculus.isQShiftEqOn_of_scalarLax`.
* `QCalculus.thetaQ`, `QCalculus.thetaQ_def`, `QCalculus.thetaQ_zero`,
  `QCalculus.thetaQ_neg_one`, `QCalculus.thetaQ_mul_left`, `QCalculus.thetaQ_ne_zero`.
* `QCalculus.isQShiftEqOn_character_gauge`, `QCalculus.isQShiftEqOn_character_gauge_iff`,
  `QCalculus.isQShiftEqOn_cpow_gauge`, `QCalculus.isQShiftEqOn_rpow_gauge`,
  `QCalculus.isQShiftEqOn_zpow_gauge`, `QCalculus.qPochhammerInf_gauge_residual`,
  `QCalculus.isQShiftEqOn_qPochhammerInf_gauge`, `QCalculus.isQShiftEqOn_qPochhammerInf_gauge_iff`,
  `QCalculus.isQShiftEqOn_qPochhammerInf_rev_gauge`, `QCalculus.thetaQ_gauge_residual`,
  `QCalculus.isQShiftEqOn_thetaQ_gauge`, `QCalculus.isQShiftEqOn_thetaQ_gauge_iff`,
  `QCalculus.isQShiftEqOn_multiplier_gauge`.
* `QCalculus.thetaRatio`, `QCalculus.thetaRatio_def`, `QCalculus.thetaRatio_one`,
  `QCalculus.thetaRatio_mul_left`, `QCalculus.thetaRatio_ne_zero`,
  `QCalculus.linearShiftMultiplier`, `QCalculus.linearShiftMultiplier_def`,
  `QCalculus.linearShiftMultiplier_zero`, `QCalculus.linearShiftMultiplier_mul_left`,
  `QCalculus.linearShiftMultiplier_ne_zero`.
* `QCalculus.exists_isQShiftEqOn_witness`, `QCalculus.not_isQShiftEqOn_witness`.
-/

@[expose] public section

namespace QCalculus

/-! ### Three-Term $q$-Difference Equations and Inversion Symmetry -/

section QShiftEq

variable {K : Type*}

/-- Solution predicate for the three-term linear $q$-difference equation
$a(x) y(x / q) + b(x) y(x) + c(x) y(q x) = 0$ on a subset $S \subseteq K$. -/
def IsQShiftEqOn [Div K] [Mul K] [Add K] [Zero K]
    (a b c : K → K) (q : K) (y : K → K) (S : Set K) : Prop :=
  ∀ x ∈ S, a x * y (x / q) + b x * y x + c x * y (q * x) = 0

/-- Definitional unfolding of `QCalculus.IsQShiftEqOn`. -/
theorem isQShiftEqOn_def [Div K] [Mul K] [Add K] [Zero K]
    (a b c : K → K) (q : K) (y : K → K) (S : Set K) :
    IsQShiftEqOn a b c q y S =
      (∀ x ∈ S, a x * y (x / q) + b x * y x + c x * y (q * x) = 0) :=
  rfl

/-- Pointwise characterization of `QCalculus.IsQShiftEqOn`. -/
@[simp, grind =]
theorem isQShiftEqOn_iff [Div K] [Mul K] [Add K] [Zero K]
    (a b c : K → K) (q : K) (y : K → K) (S : Set K) :
    IsQShiftEqOn a b c q y S ↔
      ∀ x ∈ S, a x * y (x / q) + b x * y x + c x * y (q * x) = 0 :=
  Iff.rfl

/-- Domain monotonicity for `QCalculus.IsQShiftEqOn`. -/
theorem IsQShiftEqOn.mono [Div K] [Mul K] [Add K] [Zero K]
    {a b c : K → K} {q : K} {y : K → K} {S T : Set K}
    (hy : IsQShiftEqOn a b c q y T) (hST : S ⊆ T) : IsQShiftEqOn a b c q y S :=
  fun x hx ↦ hy x (hST hx)

/-- Congruence under pointwise equality of the solution function on the shifted domain. -/
theorem IsQShiftEqOn.congr [Div K] [Mul K] [Add K] [Zero K]
    {a b c : K → K} {q : K} {y₁ y₂ : K → K} {S : Set K}
    (hy : IsQShiftEqOn a b c q y₁ S)
    (hm : ∀ x ∈ S, y₁ (x / q) = y₂ (x / q))
    (h0 : ∀ x ∈ S, y₁ x = y₂ x)
    (hp : ∀ x ∈ S, y₁ (q * x) = y₂ (q * x)) :
    IsQShiftEqOn a b c q y₂ S := fun x hx ↦ by
  rw [← hm x hx, ← h0 x hx, ← hp x hx]
  exact hy x hx

section CommRing

variable [CommRing K] [Div K]

/-- The zero function solves any homogeneous three-term $q$-difference equation. -/
theorem IsQShiftEqOn.zero (a b c : K → K) (q : K) (S : Set K) :
    IsQShiftEqOn a b c q 0 S := fun x _ ↦ by
  simp

/-- Sum of two solutions to a homogeneous three-term $q$-difference equation. -/
theorem IsQShiftEqOn.add {a b c : K → K} {q : K} {y₁ y₂ : K → K} {S : Set K}
    (h₁ : IsQShiftEqOn a b c q y₁ S) (h₂ : IsQShiftEqOn a b c q y₂ S) :
    IsQShiftEqOn a b c q (y₁ + y₂) S := fun x hx ↦ by
  simp only [Pi.add_apply]
  linear_combination h₁ x hx + h₂ x hx

/-- Negation of a solution to a homogeneous three-term $q$-difference equation. -/
theorem IsQShiftEqOn.neg {a b c : K → K} {q : K} {y : K → K} {S : Set K}
    (h : IsQShiftEqOn a b c q y S) :
    IsQShiftEqOn a b c q (-y) S := fun x hx ↦ by
  simp only [Pi.neg_apply]
  linear_combination -h x hx

/-- Difference of two solutions to a homogeneous three-term $q$-difference equation. -/
theorem IsQShiftEqOn.sub {a b c : K → K} {q : K} {y₁ y₂ : K → K} {S : Set K}
    (h₁ : IsQShiftEqOn a b c q y₁ S) (h₂ : IsQShiftEqOn a b c q y₂ S) :
    IsQShiftEqOn a b c q (y₁ - y₂) S := fun x hx ↦ by
  simp only [Pi.sub_apply]
  linear_combination h₁ x hx - h₂ x hx

/-- Scalar multiple of a solution to a homogeneous three-term $q$-difference equation. -/
theorem IsQShiftEqOn.smul {a b c : K → K} {q : K} {y : K → K} {S : Set K}
    (h : IsQShiftEqOn a b c q y S) (k : K) :
    IsQShiftEqOn a b c q (k • y) S := fun x hx ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination k * h x hx

/-- Scaling the equation coefficients by a pointwise multiplier on `S` preserves solutions. -/
theorem IsQShiftEqOn.mul_left {a b c : K → K} (m : K → K) {q : K} {y : K → K} {S : Set K}
    (h : IsQShiftEqOn a b c q y S) :
    IsQShiftEqOn (fun x ↦ m x * a x) (fun x ↦ m x * b x) (fun x ↦ m x * c x) q y S :=
  fun x hx ↦ by linear_combination m x * h x hx

end CommRing

section Field

variable [Field K]

/-- Scaling the equation coefficients by a nonvanishing multiplier on `S` is an equivalence. -/
theorem isQShiftEqOn_mul_left_iff {a b c m : K → K} {q : K} {y : K → K} {S : Set K}
    (hm : ∀ x ∈ S, m x ≠ 0) :
    IsQShiftEqOn (fun x ↦ m x * a x) (fun x ↦ m x * b x) (fun x ↦ m x * c x) q y S ↔
      IsQShiftEqOn a b c q y S := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ h.mul_left m⟩
  have hmx := h x hx
  have hmul : m x * (a x * y (x / q) + b x * y x + c x * y (q * x)) = 0 := by
    linear_combination hmx
  exact (mul_eq_zero.mp hmul).resolve_left (hm x hx)

/-- Inversion symmetry $x \mapsto x^{-1}$: if $y$ solves $a y_- + b y + c y_+ = 0$ on $S$, then
$\tilde{y}(x) = y(x^{-1})$ solves $x^2 c(x^{-1}) \tilde{y}(x/q) + x^2 b(x^{-1}) \tilde{y}(x) +
x^2 a(x^{-1}) \tilde{y}(q x) = 0$ whenever $q \ne 0$, $x \ne 0$, and $x^{-1} \in S$. -/
theorem IsQShiftEqOn.invSubst {a b c : K → K} {q : K} (hq : q ≠ 0) {y : K → K} {S T : Set K}
    (h : IsQShiftEqOn a b c q y S) (hT : ∀ x ∈ T, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQShiftEqOn (fun x ↦ x ^ 2 * c x⁻¹) (fun x ↦ x ^ 2 * b x⁻¹)
      (fun x ↦ x ^ 2 * a x⁻¹) q (fun x ↦ y x⁻¹) T := fun x hx ↦ by
  obtain ⟨hx0, hxS⟩ := hT x hx
  have hinv_div : (x / q)⁻¹ = q * x⁻¹ := by field_simp [hx0, hq]
  have hinv_mul : (q * x)⁻¹ = x⁻¹ / q := by field_simp [hx0, hq]
  dsimp only
  rw [hinv_div, hinv_mul]
  linear_combination x ^ 2 * h x⁻¹ hxS

end Field

end QShiftEq

/-! ### Matrix $q$-Difference Lax Systems and Scalar Reductions -/

section MatrixLax

variable {K : Type*}

/-- First-order $2 \times 2$ matrix $q$-difference Lax system $Y(q x) = A(x) Y(x)$ on $S$. -/
def IsQMatrixShiftEqOn [Semiring K]
    (A : K → Matrix (Fin 2) (Fin 2) K) (q : K) (Y : K → Fin 2 → K) (S : Set K) : Prop :=
  ∀ x ∈ S, Y (q * x) = Matrix.mulVec (A x) (Y x)

/-- Definitional unfolding of `QCalculus.IsQMatrixShiftEqOn`. -/
theorem isQMatrixShiftEqOn_def [Semiring K]
    (A : K → Matrix (Fin 2) (Fin 2) K) (q : K) (Y : K → Fin 2 → K) (S : Set K) :
    IsQMatrixShiftEqOn A q Y S = (∀ x ∈ S, Y (q * x) = Matrix.mulVec (A x) (Y x)) :=
  rfl

/-- Pointwise characterization of `QCalculus.IsQMatrixShiftEqOn`. -/
@[simp, grind =]
theorem isQMatrixShiftEqOn_iff [Semiring K]
    (A : K → Matrix (Fin 2) (Fin 2) K) (q : K) (Y : K → Fin 2 → K) (S : Set K) :
    IsQMatrixShiftEqOn A q Y S ↔ ∀ x ∈ S, Y (q * x) = Matrix.mulVec (A x) (Y x) :=
  Iff.rfl

/-- Domain monotonicity for `QCalculus.IsQMatrixShiftEqOn`. -/
theorem IsQMatrixShiftEqOn.mono [Semiring K]
    {A : K → Matrix (Fin 2) (Fin 2) K} {q : K} {Y : K → Fin 2 → K} {S T : Set K}
    (h : IsQMatrixShiftEqOn A q Y T) (hST : S ⊆ T) : IsQMatrixShiftEqOn A q Y S :=
  fun x hx ↦ h x (hST hx)

/-- Pointwise polynomial elimination of $Y_2$ from a $2 \times 2$ $q$-difference Lax system
$Y(q x) = A(x) Y(x)$ over any commutative ring `K`. -/
theorem fst_qShift_poly_eq_zero_of_isQMatrixShiftEqOn [CommRing K]
    {A : K → Matrix (Fin 2) (Fin 2) K} {q : K} {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn A q Y S) {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) :
    A x 0 1 * Y (q * (q * x)) 0 -
      (A x 0 1 * A (q * x) 0 0 + A (q * x) 0 1 * A x 1 1) * Y (q * x) 0 +
      A (q * x) 0 1 * (A x).det * Y x 0 = 0 := by
  have h1 := congr_fun (hY x hx) 0
  have h2 := congr_fun (hY x hx) 1
  have h3 := congr_fun (hY (q * x) hqx) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
  rw [Matrix.det_fin_two]
  linear_combination A x 0 1 * h3 + A (q * x) 0 1 * A x 0 1 * h2 -
    (A (q * x) 0 1 * A x 1 1) * h1

/-- Field-level elimination of $Y_2$ from $Y(q x) = A(x) Y(x)$ as a monic equation for
$y_1(q^2 x)$, valid whenever $A_{01}(x) \neq 0$. -/
theorem fst_qShift_div_eq_zero_of_isQMatrixShiftEqOn [Field K]
    {A : K → Matrix (Fin 2) (Fin 2) K} {q : K} {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn A q Y S) {x : K} (hx : x ∈ S) (hqx : q * x ∈ S)
    (h01 : A x 0 1 ≠ 0) :
    Y (q * (q * x)) 0 -
      ((A x 0 1 * A (q * x) 0 0 + A (q * x) 0 1 * A x 1 1) / A x 0 1) * Y (q * x) 0 +
      ((A (q * x) 0 1 * (A x).det) / A x 0 1) * Y x 0 = 0 := by
  have hpoly := fst_qShift_poly_eq_zero_of_isQMatrixShiftEqOn hY hx hqx
  have hqq : q * (q * x) = q ^ 2 * x := by ring
  field_simp [h01]
  rw [← hqq]
  linear_combination hpoly

/-- Shifted three-term `IsQShiftEqOn` form for the first component $y_1$ of a $2 \times 2$ Lax
system on a domain $T$ such that $x \in S$ and $x / q \in S$ for all $x \in T$. -/
theorem isQShiftEqOn_fst_of_isQMatrixShiftEqOn [Field K]
    {A : K → Matrix (Fin 2) (Fin 2) K} {q : K} (hq : q ≠ 0) {Y : K → Fin 2 → K} {S T : Set K}
    (hY : IsQMatrixShiftEqOn A q Y S) (hT : ∀ x ∈ T, x ∈ S ∧ x / q ∈ S) :
    IsQShiftEqOn (fun x ↦ A x 0 1 * (A (x / q)).det)
      (fun x ↦ -(A (x / q) 0 1 * A x 0 0 + A x 0 1 * A (x / q) 1 1))
      (fun x ↦ A (x / q) 0 1) q (fun x ↦ Y x 0) T := fun x hx ↦ by
  obtain ⟨hxS, hxqS⟩ := hT x hx
  have hqxS : q * (x / q) ∈ S := by rwa [mul_div_cancel₀ x hq]
  have hpoly := fst_qShift_poly_eq_zero_of_isQMatrixShiftEqOn hY hxqS hqxS
  rw [mul_div_cancel₀ x hq] at hpoly
  linear_combination hpoly

/-- Scalar Lax operator reduction: converts
$c_0(z) y(z) + c_-(z)(g y(z) - y(z / q)) + c_+(z)(y(q z) - g^{-1} y(z)) = 0$
into a three-term $q$-difference equation scaled by $m(z)$. -/
theorem isQShiftEqOn_of_scalarLax [Field K]
    {c₀ c_neg c_pos m : K → K} {q g : K} {y : K → K} {S : Set K}
    (hL : ∀ z ∈ S,
      c₀ z * y z + c_neg z * (g * y z - y (z / q)) + c_pos z * (y (q * z) - g⁻¹ * y z) = 0) :
    IsQShiftEqOn (fun z ↦ -m z * c_neg z)
      (fun z ↦ m z * (c₀ z + g * c_neg z - g⁻¹ * c_pos z))
      (fun z ↦ m z * c_pos z) q y S := fun z hz ↦ by
  linear_combination m z * hL z hz

end MatrixLax

/-! ### Normalized Jacobi $q$-Theta Function $\theta_q(x) = (q, -x, -q/x; q)_\infty$ -/

section ThetaQ

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The normalized Jacobi $q$-theta function
$\theta_q(x) = (q, -x, -q/x; q)_\infty = (q; q)_\infty \cdot \mathrm{qTheta}(q, -x)$. -/
noncomputable def thetaQ (q x : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x)

/-- Explicit product definition of `QCalculus.thetaQ`. -/
theorem thetaQ_def (q x : 𝕜) :
    thetaQ q x = TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x) :=
  rfl

/-- At base $q = 0$, $\theta_0(x) = 1 + x$. -/
@[simp, grind =]
theorem thetaQ_zero (x : 𝕜) : thetaQ 0 x = 1 + x := by
  simp [thetaQ_def, TauCeti.qTheta_def]

/-- At argument $x = -1$, $\theta_q(-1) = 0$. -/
@[simp, grind =]
theorem thetaQ_neg_one (q : 𝕜) : thetaQ q (-1) = 0 := by
  simp [thetaQ_def]

variable [CompleteSpace 𝕜]

/-- Quasi-periodicity identity $x\,\theta_q(q x) = \theta_q(x)$ for $0 < \|q\| < 1$ and
$x \neq 0$. -/
theorem thetaQ_mul_left {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {x : 𝕜} (hx : x ≠ 0) :
    x * thetaQ q (q * x) = thetaQ q x := by
  rw [thetaQ_def, thetaQ_def, show -(q * x) = q * (-x) by ring,
    TauCeti.qTheta_mul_left hq1 hq0 (neg_ne_zero.mpr hx)]
  have hneg : x * (-(-x)⁻¹) = 1 := by field_simp [hx]
  linear_combination (TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x)) * hneg

omit [CompleteSpace 𝕜] in
/-- Nonvanishing of `thetaQ q x` for $\|q\| < 1$ whenever $-x$ is not an integer power of $q$. -/
theorem thetaQ_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {x : 𝕜} (hx : ∀ k : ℤ, -x ≠ q ^ k) :
    thetaQ q x ≠ 0 := by
  rw [thetaQ_def]
  have hqq : TauCeti.qPochhammerInf q q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    have hlt : ‖q * q ^ k‖ < 1 := by
      rw [← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact mul_ne_zero hqq (TauCeti.qTheta_ne_zero hq hx)

end ThetaQ

/-! ### Gauge Transformations (Power, $q$-Pochhammer, and $q$-Theta) -/

section GaugeTransforms

/-- Abstract character gauge transformation: if $\varphi$ satisfies
$\varphi(q x) = q_\lambda \varphi(x)$ and $\varphi(x / q) = q_\lambda^{-1} \varphi(x)$ on $S$,
then $h(x) = \varphi(x) y(x)$ transforms
$q_\lambda^{-1} a(x) y(x / q) + b(x) y(x) + q_\lambda c(x) y(q x) = 0$ into
$a(x) h(x / q) + b(x) h(x) + c(x) h(q x) = 0$. -/
theorem isQShiftEqOn_character_gauge {K : Type*} [Field K]
    {a b c φ : K → K} {q q_lam : K} {y : K → K} {S : Set K}
    (hφ_mul : ∀ x ∈ S, φ (q * x) = q_lam * φ x)
    (hφ_div : ∀ x ∈ S, φ (x / q) = q_lam⁻¹ * φ x)
    (hy : IsQShiftEqOn (fun x ↦ q_lam⁻¹ * a x) b (fun x ↦ q_lam * c x) q y S) :
    IsQShiftEqOn a b c q (fun x ↦ φ x * y x) S := fun x hx ↦ by
  dsimp only
  rw [hφ_mul x hx, hφ_div x hx]
  linear_combination φ x * hy x hx

/-- Bidirectional character gauge equivalence whenever $\varphi(x) \neq 0$ on $S$. -/
theorem isQShiftEqOn_character_gauge_iff {K : Type*} [Field K]
    {a b c φ : K → K} {q q_lam : K} {y : K → K} {S : Set K}
    (hφ_ne : ∀ x ∈ S, φ x ≠ 0)
    (hφ_mul : ∀ x ∈ S, φ (q * x) = q_lam * φ x)
    (hφ_div : ∀ x ∈ S, φ (x / q) = q_lam⁻¹ * φ x) :
    IsQShiftEqOn a b c q (fun x ↦ φ x * y x) S ↔
      IsQShiftEqOn (fun x ↦ q_lam⁻¹ * a x) b (fun x ↦ q_lam * c x) q y S := by
  refine ⟨fun h x hx ↦ ?_, isQShiftEqOn_character_gauge hφ_mul hφ_div⟩
  have hx_eq := h x hx
  dsimp only at hx_eq ⊢
  rw [hφ_mul x hx, hφ_div x hx] at hx_eq
  have hmul : φ x * (q_lam⁻¹ * a x * y (x / q) + b x * y x + q_lam * c x * y (q * x)) = 0 := by
    linear_combination hx_eq
  exact (mul_eq_zero.mp hmul).resolve_left (hφ_ne x hx)

/-- Complex power gauge transformation $h(x) = x^\lambda y(x)$ for positive real $q > 0$ on any
subset $S \subseteq \mathbb{C} \setminus \{0\}$. -/
theorem isQShiftEqOn_cpow_gauge {a b c : ℂ → ℂ} {q : ℝ} (hq : 0 < q) (lam : ℂ)
    {y : ℂ → ℂ} {S : Set ℂ} (hS : ∀ x ∈ S, x ≠ 0) :
    IsQShiftEqOn a b c (q : ℂ) (fun x ↦ x ^ lam * y x) S ↔
      IsQShiftEqOn (fun x ↦ (q : ℂ) ^ (-lam) * a x) b
        (fun x ↦ (q : ℂ) ^ lam * c x) (q : ℂ) y S := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hiff := isQShiftEqOn_character_gauge_iff (a := a) (b := b) (c := c) (q := (q : ℂ))
    (φ := fun x : ℂ ↦ x ^ lam) (q_lam := (q : ℂ) ^ lam) (y := y) (S := S)
    (fun x hx ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (hS x hx)))
    (fun x hx ↦ by
      have hx0 := hS x hx
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq0 hx0),
        Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hx0,
        ← Complex.exp_add, ← add_mul, Complex.log_ofReal_mul hq hx0, Complex.ofReal_log hq.le])
    (fun x hx ↦ by
      have hx0 := hS x hx
      have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
      have hdiv : x / (q : ℂ) = ((q⁻¹ : ℝ) : ℂ) * x := by push_cast; ring
      rw [hdiv, Complex.cpow_def_of_ne_zero
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hqinv.ne') hx0),
        ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hx0,
        ← Complex.exp_add, Complex.log_ofReal_mul hqinv hx0, Real.log_inv,
        Complex.ofReal_neg, Complex.ofReal_log hq.le]
      congr 1; ring)
  simpa only [Complex.cpow_neg] using hiff

/-- Real power gauge transformation $h(x) = x^\lambda y(x)$ on $(0, \infty)$ for $q > 0$. -/
theorem isQShiftEqOn_rpow_gauge {a b c : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (lam : ℝ)
    {y : ℝ → ℝ} {S : Set ℝ} (hS : ∀ x ∈ S, 0 < x) :
    IsQShiftEqOn a b c q (fun x ↦ x ^ lam * y x) S ↔
      IsQShiftEqOn (fun x ↦ q ^ (-lam) * a x) b (fun x ↦ q ^ lam * c x) q y S := by
  have hiff := isQShiftEqOn_character_gauge_iff (a := a) (b := b) (c := c) (q := q)
    (φ := fun x : ℝ ↦ x ^ lam) (q_lam := q ^ lam) (y := y) (S := S)
    (fun x hx ↦ (Real.rpow_pos_of_pos (hS x hx) lam).ne')
    (fun x hx ↦ Real.mul_rpow hq.le (hS x hx).le)
    (fun x hx ↦ by
      rw [Real.div_rpow (hS x hx).le hq.le, div_eq_mul_inv, mul_comm])
  simpa only [Real.rpow_neg hq.le] using hiff

/-- Integer power gauge transformation $h(x) = x^k y(x)$ ($k \in \mathbb{Z}$) over any field
`K` on $S \subseteq K \setminus \{0\}$. -/
theorem isQShiftEqOn_zpow_gauge {K : Type*} [Field K]
    {a b c : K → K} (q : K) (k : ℤ) {y : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0) :
    IsQShiftEqOn a b c q (fun x ↦ x ^ k * y x) S ↔
      IsQShiftEqOn (fun x ↦ q ^ (-k) * a x) b (fun x ↦ q ^ k * c x) q y S := by
  have hiff := isQShiftEqOn_character_gauge_iff (a := a) (b := b) (c := c) (q := q)
    (φ := fun x : K ↦ x ^ k) (q_lam := q ^ k) (y := y) (S := S)
    (fun x hx ↦ zpow_ne_zero k (hS x hx))
    (fun x _ ↦ mul_zpow q x k)
    (fun x _ ↦ by rw [div_zpow, div_eq_mul_inv, mul_comm])
  simpa only [zpow_neg] using hiff

/-- Infinite $q$-Pochhammer gauge identity: for $\|q\| < 1$, $q \neq 0$ in a complete normed field
`𝕜`, setting $u(x) = (q \alpha x; q)_\infty y(x)$ yields
$a(x) u(x/q) + b(x) u(x) + (1 - q \alpha x) c(x) u(q x) =
(q \alpha x; q)_\infty \bigl((1 - \alpha x) a(x) y(x/q) + b(x) y(x) + c(x) y(q x)\bigr)$. -/
theorem qPochhammerInf_gauge_residual {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b c : 𝕜 → 𝕜) {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (α : 𝕜) (y : 𝕜 → 𝕜) (x : 𝕜) :
    a x * (TauCeti.qPochhammerInf (q * α * (x / q)) q * y (x / q)) +
        b x * (TauCeti.qPochhammerInf (q * α * x) q * y x) +
        (1 - q * α * x) * c x * (TauCeti.qPochhammerInf (q * α * (q * x)) q * y (q * x)) =
      TauCeti.qPochhammerInf (q * α * x) q *
        ((1 - α * x) * a x * y (x / q) + b x * y x + c x * y (q * x)) := by
  have h1 : TauCeti.qPochhammerInf (q * α * (x / q)) q =
      (1 - α * x) * TauCeti.qPochhammerInf (q * α * x) q := by
    have harg : q * α * (x / q) = α * x := by field_simp [hq0]
    rw [harg, TauCeti.qPochhammerInf_eq_mul_shift hq1 (α * x), mul_comm (α * x) q, ← mul_assoc]
  have h2 : TauCeti.qPochhammerInf (q * α * x) q =
      (1 - q * α * x) * TauCeti.qPochhammerInf (q * α * (q * x)) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (q * α * x),
      show q * α * x * q = q * α * (q * x) by ring]
  rw [h1, h2]
  ring

/-- Infinite $q$-Pochhammer gauge transformation: if $y$ solves
$(1 - \alpha x) a(x) y(x/q) + b(x) y(x) + c(x) y(q x) = 0$ on $S$, then
$u(x) = (q \alpha x; q)_\infty y(x)$ solves
$a(x) u(x/q) + b(x) u(x) + (1 - q \alpha x) c(x) u(q x) = 0$ on $S$. -/
theorem isQShiftEqOn_qPochhammerInf_gauge {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b c : 𝕜 → 𝕜} {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (α : 𝕜) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsQShiftEqOn (fun x ↦ (1 - α * x) * a x) b c q y S) :
    IsQShiftEqOn a b (fun x ↦ (1 - q * α * x) * c x) q
      (fun x ↦ TauCeti.qPochhammerInf (q * α * x) q * y x) S := fun x hx ↦ by
  rw [qPochhammerInf_gauge_residual a b c hq0 hq1 α y x, hy x hx, mul_zero]

/-- Bidirectional infinite $q$-Pochhammer gauge equivalence whenever $(q \alpha x; q)_\infty \neq 0$
on $S$. -/
theorem isQShiftEqOn_qPochhammerInf_gauge_iff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b c : 𝕜 → 𝕜} {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (α : 𝕜) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ x ∈ S, TauCeti.qPochhammerInf (q * α * x) q ≠ 0) :
    IsQShiftEqOn a b (fun x ↦ (1 - q * α * x) * c x) q
        (fun x ↦ TauCeti.qPochhammerInf (q * α * x) q * y x) S ↔
      IsQShiftEqOn (fun x ↦ (1 - α * x) * a x) b c q y S := by
  refine ⟨fun h x hx ↦ ?_, isQShiftEqOn_qPochhammerInf_gauge hq0 hq1 α⟩
  have hres := h x hx
  rw [qPochhammerInf_gauge_residual a b c hq0 hq1 α y x] at hres
  exact (mul_eq_zero.mp hres).resolve_left (hne x hx)

/-- Reverse infinite $q$-Pochhammer gauge transformation: setting $f(x) = (\alpha x; q)_\infty g(x)$
shifts a root factor $(1 - \alpha x)$ from $f(q x)$ to $(1 - \alpha x / q)$ on $g(x / q)$. -/
theorem isQShiftEqOn_qPochhammerInf_rev_gauge {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b c : 𝕜 → 𝕜} {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (α : 𝕜) {g : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ x ∈ S, TauCeti.qPochhammerInf (α * x) q ≠ 0) :
    IsQShiftEqOn a b (fun x ↦ (1 - α * x) * c x) q
        (fun x ↦ TauCeti.qPochhammerInf (α * x) q * g x) S ↔
      IsQShiftEqOn (fun x ↦ (1 - α * x / q) * a x) b c q g S := by
  have hrew : ∀ x, TauCeti.qPochhammerInf (α * x) q =
      TauCeti.qPochhammerInf (q * (α / q) * x) q := fun x ↦ by
    congr 1; field_simp [hq0]
  have heq := isQShiftEqOn_qPochhammerInf_gauge_iff (a := a) (b := b) (c := c) (y := g)
    hq0 hq1 (α / q) (fun x hx ↦ by simpa only [← hrew] using hne x hx)
  have hl : (fun x ↦ (1 - q * (α / q) * x) * c x) = fun x ↦ (1 - α * x) * c x :=
    funext fun x ↦ by congr 2; field_simp [hq0]
  have hf : (fun x ↦ TauCeti.qPochhammerInf (q * (α / q) * x) q * g x) =
      fun x ↦ TauCeti.qPochhammerInf (α * x) q * g x :=
    funext fun x ↦ by rw [← hrew x]
  have ha : (fun x ↦ (1 - (α / q) * x) * a x) = fun x ↦ (1 - α * x / q) * a x :=
    funext fun x ↦ by rw [div_mul_eq_mul_div]
  rwa [hl, hf, ha] at heq

/-- Jacobi $q$-theta gauge identity: for $0 < \|q\| < 1$, $\alpha \neq 0$, $x \neq 0$, setting
$w(x) = \theta_q(q \alpha x) y(x)$ gives
$a(x) w(x/q) + b(x) w(x) + q \alpha x\,c(x) w(q x) =
\theta_q(q \alpha x)\bigl(\alpha x\,a(x) y(x/q) + b(x) y(x) + c(x) y(q x)\bigr)$. -/
theorem thetaQ_gauge_residual {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b c : 𝕜 → 𝕜) {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {α : 𝕜} (hα : α ≠ 0)
    (y : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    a x * (thetaQ q (q * α * (x / q)) * y (x / q)) +
        b x * (thetaQ q (q * α * x) * y x) +
        (q * α * x) * c x * (thetaQ q (q * α * (q * x)) * y (q * x)) =
      thetaQ q (q * α * x) * (α * x * a x * y (x / q) + b x * y x + c x * y (q * x)) := by
  have h1 : thetaQ q (q * α * (x / q)) = (α * x) * thetaQ q (q * α * x) := by
    have harg : q * α * (x / q) = α * x := by field_simp [hq0]
    rw [harg, ← thetaQ_mul_left hq0 hq1 (mul_ne_zero hα hx), mul_assoc q α x]
  have h2 : (q * α * x) * thetaQ q (q * α * (q * x)) = thetaQ q (q * α * x) := by
    rw [show q * α * (q * x) = q * (q * α * x) by ring,
      thetaQ_mul_left hq0 hq1 (mul_ne_zero (mul_ne_zero hq0 hα) hx)]
  rw [h1]
  linear_combination c x * y (q * x) * h2

/-- Jacobi $q$-theta gauge transformation: if $y$ solves
$\alpha x\,a(x) y(x/q) + b(x) y(x) + c(x) y(q x) = 0$ on $S \subseteq \mathbb{K} \setminus \{0\}$,
then $w(x) = \theta_q(q \alpha x) y(x)$ solves
$a(x) w(x/q) + b(x) w(x) + q \alpha x\,c(x) w(q x) = 0$ on $S$. -/
theorem isQShiftEqOn_thetaQ_gauge {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b c : 𝕜 → 𝕜} {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {α : 𝕜} (hα : α ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ x ∈ S, x ≠ 0)
    (hy : IsQShiftEqOn (fun x ↦ α * x * a x) b c q y S) :
    IsQShiftEqOn a b (fun x ↦ q * α * x * c x) q
      (fun x ↦ thetaQ q (q * α * x) * y x) S := fun x hx ↦ by
  rw [thetaQ_gauge_residual a b c hq0 hq1 hα y (hS x hx), hy x hx, mul_zero]

/-- Bidirectional Jacobi $q$-theta gauge equivalence whenever $\theta_q(q \alpha x) \neq 0$ on
$S \subseteq \mathbb{K} \setminus \{0\}$. -/
theorem isQShiftEqOn_thetaQ_gauge_iff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b c : 𝕜 → 𝕜} {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {α : 𝕜} (hα : α ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ x ∈ S, x ≠ 0)
    (hne : ∀ x ∈ S, thetaQ q (q * α * x) ≠ 0) :
    IsQShiftEqOn a b (fun x ↦ q * α * x * c x) q
        (fun x ↦ thetaQ q (q * α * x) * y x) S ↔
      IsQShiftEqOn (fun x ↦ α * x * a x) b c q y S := by
  refine ⟨fun h x hx ↦ ?_, isQShiftEqOn_thetaQ_gauge hq0 hq1 hα hS⟩
  have hres := h x hx
  rw [thetaQ_gauge_residual a b c hq0 hq1 hα y (hS x hx)] at hres
  exact (mul_eq_zero.mp hres).resolve_left (hne x hx)

/-- Shifted-multiplier gauge equivalence: if $u(q x) = p(x) u(x)$ at $x$ and $q x$ with
$u(q x) \neq 0$ and $p(q x) \neq 0$ on $S$, then setting $f(x) = y(q x) / u(q x)$ transforms
$y(q^2 x) + b(x) y(q x) + c(x) p(x) y(x) = 0$ into
$p(q x) f(q x) + b(x) f(x) + c(x) f(x / q) = 0$ on $S$. -/
theorem isQShiftEqOn_multiplier_gauge {K : Type*} [Field K]
    {b c p u : K → K} {q : K} (hq : q ≠ 0) {y : K → K} {S : Set K}
    (hu_eq : ∀ x ∈ S, u (q * x) = p x * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = p (q * x) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, p (q * x) ≠ 0) :
    IsQShiftEqOn c b (fun x ↦ p (q * x)) q (fun x ↦ y (q * x) / u (q * x)) S ↔
      ∀ x ∈ S, y (q * (q * x)) + b x * y (q * x) + c x * p x * y x = 0 := by
  refine forall₂_congr fun x hx ↦ ?_
  have hux : u (q * x) ≠ 0 := hu_ne x hx
  have hpqx : p (q * x) ≠ 0 := hpq_ne x hx
  have hdiv : q * (x / q) = x := mul_div_cancel₀ x hq
  dsimp only
  rw [hdiv, hu_qeq x hx]
  have hpxu : p x * u x ≠ 0 := by rwa [← hu_eq x hx]
  have hux0 : u x ≠ 0 := fun h ↦ hpxu (by simp [h])
  have hp0 : p x ≠ 0 := fun h ↦ hpxu (by simp [h])
  have hleft : c x * (y x / u x) + b x * (y (q * x) / u (q * x)) +
      p (q * x) * (y (q * (q * x)) / (p (q * x) * u (q * x))) =
      (y (q * (q * x)) + b x * y (q * x) + c x * p x * y x) / u (q * x) := by
    rw [hu_eq x hx]
    field_simp [hpqx, hux0, hp0]
    ring
  rw [hleft, div_eq_zero_iff, or_iff_left hux]

end GaugeTransforms

/-! ### Explicit Construction of Meromorphic Linear Shift Multipliers -/

section LinearShiftMultiplier

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The Jacobi theta ratio $\psi_\alpha(x) = \theta_q(x) / \theta_q(\alpha x)$, which yields a
meromorphic multiplicative character $\psi_\alpha(q x) = \alpha\,\psi_\alpha(x)$ without branch
cuts on any complete normed field `𝕜`. -/
noncomputable def thetaRatio (q α x : 𝕜) : 𝕜 :=
  thetaQ q x / thetaQ q (α * x)

/-- Definitional unfolding of `QCalculus.thetaRatio`. -/
theorem thetaRatio_def (q α x : 𝕜) :
    thetaRatio q α x = thetaQ q x / thetaQ q (α * x) :=
  rfl

/-- At $\alpha = 1$, $\psi_1(x) = 1$ whenever $\theta_q(x) \neq 0$. -/
theorem thetaRatio_one {q x : 𝕜} (hx : thetaQ q x ≠ 0) :
    thetaRatio q 1 x = 1 := by
  rw [thetaRatio_def, one_mul, div_self hx]

/-- Nonvanishing of `thetaRatio q α x` for $\|q\| < 1$ away from $-q^{\mathbb{Z}}$ and
$-\alpha^{-1} q^{\mathbb{Z}}$. -/
theorem thetaRatio_ne_zero {q α x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℤ, -x ≠ q ^ k) (hax : ∀ k : ℤ, -(α * x) ≠ q ^ k) :
    thetaRatio q α x ≠ 0 :=
  div_ne_zero (thetaQ_ne_zero hq hx) (thetaQ_ne_zero hq hax)

/-- Explicit construction of a function $u(x)$ solving $u(q x) = (x - c) u(x)$:
for $c = 0$, $u_0(x) = \theta_q(x)^{-1}$; for $c \neq 0$,
$u_c(x) = \psi_{-c}(x) / (x / c; q)_\infty$. -/
noncomputable def linearShiftMultiplier (q c x : 𝕜) : 𝕜 :=
  by classical
    exact if c = 0 then (thetaQ q x)⁻¹ else thetaRatio q (-c) x / TauCeti.qPochhammerInf (x / c) q

/-- Definitional unfolding of `QCalculus.linearShiftMultiplier`. -/
theorem linearShiftMultiplier_def (q c x : 𝕜) :
    linearShiftMultiplier q c x =
      by classical
        exact if c = 0 then (thetaQ q x)⁻¹ else
          thetaRatio q (-c) x / TauCeti.qPochhammerInf (x / c) q :=
  rfl

/-- Specialization at $c = 0$: `linearShiftMultiplier q 0 x = (thetaQ q x)⁻¹`. -/
@[simp, grind =]
theorem linearShiftMultiplier_zero (q x : 𝕜) :
    linearShiftMultiplier q 0 x = (thetaQ q x)⁻¹ := by
  classical simp [linearShiftMultiplier_def]

/-- Nonvanishing of `linearShiftMultiplier q c x` away from the discrete zero/pole spiral. -/
theorem linearShiftMultiplier_ne_zero {q c x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℤ, -x ≠ q ^ k)
    (hc : c ≠ 0 → (∀ k : ℤ, -(-c * x) ≠ q ^ k) ∧ ∀ n : ℕ, (x / c) * q ^ n ≠ 1) :
    linearShiftMultiplier q c x ≠ 0 := by
  classical
  rw [linearShiftMultiplier_def]
  split_ifs with hc0
  · exact inv_ne_zero (thetaQ_ne_zero hq hx)
  · obtain ⟨hax, hp⟩ := hc hc0
    exact div_ne_zero (thetaRatio_ne_zero hq hx hax) (TauCeti.qPochhammerInf_ne_zero hq hp)

variable [CompleteSpace 𝕜]

/-- Shift law $\psi_\alpha(q x) = \alpha\,\psi_\alpha(x)$ for $0 < \|q\| < 1$, $\alpha \neq 0$,
$x \neq 0$, and $\theta_q(\alpha x) \neq 0$. -/
theorem thetaRatio_mul_left {q α x : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hα : α ≠ 0)
    (hx : x ≠ 0) (ht : thetaQ q (α * x) ≠ 0) :
    thetaRatio q α (q * x) = α * thetaRatio q α x := by
  have h1 : x * thetaQ q (q * x) = thetaQ q x := thetaQ_mul_left hq0 hq1 hx
  have h2 : (α * x) * thetaQ q (q * (α * x)) = thetaQ q (α * x) :=
    thetaQ_mul_left hq0 hq1 (mul_ne_zero hα hx)
  have htq : thetaQ q (q * (α * x)) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h2
    exact ht h2.symm
  rw [thetaRatio_def, thetaRatio_def, show α * (q * x) = q * (α * x) by ring]
  have h1' : thetaQ q x = x * thetaQ q (q * x) := h1.symm
  have h2' : thetaQ q (α * x) = α * x * thetaQ q (q * (α * x)) := h2.symm
  rw [h1', h2']
  field_simp [hx, hα, htq]

/-- Shift functional equation $u(q x) = (x - c) u(x)$ for `linearShiftMultiplier q c` away from
zeros/poles (`x ≠ c` and `(q * x / c; q)_∞ ≠ 0` when `c ≠ 0`). -/
theorem linearShiftMultiplier_mul_left {q c x : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx : x ≠ 0)
    (h1 : c = 0 → thetaQ q (q * x) ≠ 0)
    (h2 : c ≠ 0 → x ≠ c ∧ thetaQ q (-c * x) ≠ 0 ∧ TauCeti.qPochhammerInf (q * x / c) q ≠ 0) :
    linearShiftMultiplier q c (q * x) = (x - c) * linearShiftMultiplier q c x := by
  classical
  rw [linearShiftMultiplier_def, linearShiftMultiplier_def]
  split_ifs with hc0
  · subst hc0
    have hmul := thetaQ_mul_left hq0 hq1 hx
    have hqx : thetaQ q (q * x) ≠ 0 := h1 rfl
    have htx : thetaQ q x ≠ 0 := fun hz ↦
      hqx (by rw [hz] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hx)
    rw [sub_zero]
    field_simp [hqx, htx]
    exact hmul.symm
  · obtain ⟨hxc, htax, hpq⟩ := h2 hc0
    have htr := thetaRatio_mul_left hq0 hq1 (neg_ne_zero.mpr hc0) hx htax
    have hpoch := TauCeti.qPochhammerInf_eq_mul_shift hq1 (x / c)
    rw [show x / c * q = q * x / c by ring] at hpoch
    have h1xc : 1 - x / c ≠ 0 := by
      intro h0
      apply hxc
      have : x / c = 1 := sub_eq_zero.mp h0 |>.symm
      exact (div_eq_one_iff_eq hc0).mp this
    rw [htr, hpoch]
    field_simp [hc0, hpq, h1xc]
    ring

end LinearShiftMultiplier

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℂ`: constant functions solve $y(x/q) - 2 y(x) + y(q x) = 0$. -/
theorem exists_isQShiftEqOn_witness :
    ∃ a b c y : ℂ → ℂ, ∃ q : ℂ, ∃ S : Set ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧ S.Nonempty ∧
      IsQShiftEqOn a b c q y S ∧ ∃ x ∈ S, y x ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ -2, fun _ ↦ 1, fun _ ↦ 1, (1 / 2 : ℂ), Set.univ,
    by norm_num, by norm_num, ⟨1, Set.mem_univ 1⟩, ?_, 1, Set.mem_univ 1, one_ne_zero⟩
  intro x _
  norm_num

/-- Sharpness witness: the constant function `1` does not satisfy `IsQShiftEqOn` when the
coefficient sum `a x + b x + c x` is nonzero. -/
theorem not_isQShiftEqOn_witness :
    ¬ IsQShiftEqOn (fun _ : ℂ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (1 / 2 : ℂ) (fun _ ↦ 1) Set.univ := by
  intro h
  have h1 := h 1 (Set.mem_univ 1)
  norm_num at h1

end Witnesses

end QCalculus
