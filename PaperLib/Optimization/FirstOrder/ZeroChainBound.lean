module

public import PaperLib.Optimization.FirstOrder.SmoothInterpolation
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-Order Zero-Chain Lower Bounds for Smooth Strongly Convex Minimization

Information-theoretic worst-case lower bounds for first-order zero-chain methods minimizing smooth
strongly convex potentials on complete real Hilbert spaces under standard Lean axioms:

- The Drori–Taylor / Information-Theoretic Exact Method (ITEM) gain recurrence
  `Optimization.itemGainSeq` ($A_k(q)$) for inverse condition ratio $q = \mu / L \in (0, 1)$,
  together with closed-form initial values and positivity bounds.
- The first-order zero-chain predicate `Optimization.IsZeroChainWrt` with respect to an
  orthonormal system $(e_0, \dots, e_k)$ in a complete real Hilbert space $H$.
- Constructive base-case lower-bound witnesses for $k = 0$
  (`Optimization.exists_zeroChain_lowerBound_zero`) and $k = 1$
  (`Optimization.exists_zeroChain_lowerBound_one`, proved via two-point smooth strongly convex
  interpolation), together with the equal-moduli sharpness theorem
  (`Optimization.inner_last_eq_zero_of_equal_moduli`) showing that $\mu < L$ is strictly required
  for $k \ge 1$.
- Orthogonal-complement Cauchy–Schwarz bounds (`Optimization.inner_last_eq_zero_of_mem_span` and
  `Optimization.inner_last_sq_le_norm_sub_sq_of_mem_span`).
- Constructive general-horizon Drori–Taylor zero-chain lower bound
  (`Optimization.drori_taylor_exists_zeroChain_lowerBound`, proved unconditionally for every
  $k \in \mathbb{N}$ via explicit $(k + 1)$-point Moreau–Yosida smooth strongly convex
  interpolation) and its Krylov-subspace distance corollary
  (`Optimization.drori_taylor_exists_zeroChain_span_lowerBound`).

## Main declarations

- **ITEM gain recurrence**: `Optimization.itemGainSeq`, `Optimization.itemGainSeq_zero`,
  `Optimization.itemGainSeq_succ`, `Optimization.itemGainSeq_one`,
  `Optimization.one_add_mul_itemGainSeq_one`, `Optimization.itemGainSeq_succ_pos`,
  `Optimization.itemGainSeq_nonneg`, `Optimization.one_le_one_add_mul_itemGainSeq`.
- **Zero-chain predicate**: `Optimization.IsZeroChainWrt`, `Optimization.isZeroChainWrt_def`,
  `Optimization.isZeroChainWrt_iff`, `Optimization.isZeroChainWrt_zero`.
- **Base cases, sharpness & Krylov distance**:
  `Optimization.inner_last_eq_zero_of_mem_span`,
  `Optimization.inner_last_sq_le_norm_sub_sq_of_mem_span`,
  `Optimization.exists_zeroChain_lowerBound_zero`,
  `Optimization.exists_zeroChain_lowerBound_one`,
  `Optimization.inner_last_eq_zero_of_equal_moduli`.
- **General-horizon zero-chain lower bound & span corollary**:
  `Optimization.drori_taylor_exists_zeroChain_lowerBound`,
  `Optimization.drori_taylor_exists_zeroChain_span_lowerBound`.
-/

public section

open Set
open scoped NNReal InnerProductSpace

universe u

namespace Optimization

/-! ### Information-theoretic gain recurrence -/

/-- The Drori–Taylor / Information-Theoretic Exact Method (ITEM) gain sequence $A_k(q)$
associated with inverse condition ratio $q \in \mathbb{R}$, defined recursively by $A_0(q) = 0$
and $A_{k+1}(q) = \frac{(1 + q) A_k(q) + 2(1 + \sqrt{(1 + A_k(q))(1 + q A_k(q))})}{(1 - q)^2}$. -/
noncomputable def itemGainSeq (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      ((1 + q) * itemGainSeq q k +
        2 * (1 + Real.sqrt ((1 + itemGainSeq q k) * (1 + q * itemGainSeq q k)))) /
        (1 - q) ^ 2

@[simp, grind =] theorem itemGainSeq_zero (q : ℝ) : itemGainSeq q 0 = 0 := by
  rfl

/-- One-step recurrence equation for `itemGainSeq`. -/
theorem itemGainSeq_succ (q : ℝ) (k : ℕ) :
    itemGainSeq q (k + 1) =
      ((1 + q) * itemGainSeq q k +
        2 * (1 + Real.sqrt ((1 + itemGainSeq q k) * (1 + q * itemGainSeq q k)))) /
        (1 - q) ^ 2 := by
  rfl

/-- Closed-form value $A_1(q) = \frac{4}{(1 - q)^2}$ at horizon $k = 1$. -/
theorem itemGainSeq_one {q : ℝ} : itemGainSeq q 1 = 4 / (1 - q) ^ 2 := by
  rw [itemGainSeq_succ, itemGainSeq_zero]
  norm_num

/-- Identity $1 + q A_1(q) = \bigl(\frac{1 + q}{1 - q}\bigr)^2$ for $q \ne 1$, matching the
single-step optimal gradient contraction factor. -/
theorem one_add_mul_itemGainSeq_one {q : ℝ} (hq1 : q ≠ 1) :
    1 + q * itemGainSeq q 1 = ((1 + q) / (1 - q)) ^ 2 := by
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [itemGainSeq_one]
  field_simp [hsub]
  ring

private lemma itemGainSeq_nonneg_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) :
    ∀ k : ℕ, 0 ≤ itemGainSeq q k
  | 0 => le_rfl
  | k + 1 => by
      have ih := itemGainSeq_nonneg_of_nonneg hq0 k
      rw [itemGainSeq_succ]
      positivity

/-- Strict positivity $A_{k+1}(q) > 0$ for $0 < q < 1$ and all $k \in \mathbb{N}$. -/
theorem itemGainSeq_succ_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 < itemGainSeq q (k + 1) := by
  have ih : 0 ≤ itemGainSeq q k := itemGainSeq_nonneg_of_nonneg hq0.le k
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  rw [itemGainSeq_succ]
  positivity

/-- Nonnegativity $A_k(q) \ge 0$ for $0 < q < 1$ and all $k \in \mathbb{N}$. -/
theorem itemGainSeq_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 ≤ itemGainSeq q k := by
  cases k with
  | zero => simp
  | succ k => exact (itemGainSeq_succ_pos hq0 hq1 k).le

/-- Lower bound $1 \le 1 + q A_k(q)$ for $0 < q < 1$ and all $k \in \mathbb{N}$. -/
theorem one_le_one_add_mul_itemGainSeq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 ≤ 1 + q * itemGainSeq q k := by
  have hnn : 0 ≤ itemGainSeq q k := itemGainSeq_nonneg hq0 hq1 k
  have hmul : 0 ≤ q * itemGainSeq q k := mul_nonneg hq0.le hnn
  linarith

/-! ### First-order zero-chain predicate -/

/-- A differentiable-potential oracle $f : H \to \mathbb{R}$ is a *first-order zero-chain* with
respect to vectors $e : \mathrm{Fin}(k + 1) \to H$ if for every step $\ell < k$ and every query
point $v \in \mathrm{span}_{\mathbb{R}}\{e_0, \dots, e_{\ell - 1}\}$, the gradient $\nabla f(v)$
lies in $\mathrm{span}_{\mathbb{R}}\{e_0, \dots, e_\ell\}$. -/
def IsZeroChainWrt {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} (e : Fin (k + 1) → H) (f : H → ℝ) : Prop :=
  ∀ ℓ : ℕ, ℓ < k →
    ∀ v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < ℓ}),
      gradient f v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ ℓ})

theorem isZeroChainWrt_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {k : ℕ} (e : Fin (k + 1) → H) (f : H → ℝ) :
    IsZeroChainWrt e f =
      (∀ ℓ : ℕ, ℓ < k →
        ∀ v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < ℓ}),
          gradient f v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ ℓ})) := by
  rfl

@[grind =] theorem isZeroChainWrt_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ} {e : Fin (k + 1) → H} {f : H → ℝ} :
    IsZeroChainWrt e f ↔
      ∀ ℓ : ℕ, ℓ < k →
        ∀ v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < ℓ}),
          gradient f v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ ℓ}) := by
  rfl

/-- At horizon $k = 0$, every potential $f : H \to \mathbb{R}$ vacuously satisfies
`IsZeroChainWrt e f`. -/
@[simp] theorem isZeroChainWrt_zero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : Fin 1 → H) (f : H → ℝ) :
    IsZeroChainWrt e f :=
  fun _ hℓ ↦ absurd hℓ (Nat.not_lt_zero _)

/-! ### Orthogonal-complement Cauchy–Schwarz bounds -/

/-- For an orthonormal family $e : \mathrm{Fin}(k + 1) \to H$, the final basis vector $e_k$ is
orthogonal to every vector in $\mathrm{span}_{\mathbb{R}}\{e_i : i < k\}$. -/
theorem inner_last_eq_zero_of_mem_span {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {u : H} (hu : u ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < k})) :
    ⟪e (Fin.last k), u⟫_ℝ = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      have hne : Fin.last k ≠ i := fun h ↦ hi.ne (congrArg Fin.val h).symm
      exact he.2 hne
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a _ _ hx => rw [inner_smul_right, hx, mul_zero]

/-- For an orthonormal family $e : \mathrm{Fin}(k + 1) \to H$ and any vector
$u \in \mathrm{span}_{\mathbb{R}}\{e_i : i < k\}$, the squared last coordinate
$\langle e_k, x^\star \rangle^2$ lower-bounds the squared distance $\|u - x^\star\|^2$. -/
theorem inner_last_sq_le_norm_sub_sq_of_mem_span {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {u : H} (hu : u ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < k})) (xStar : H) :
    ⟪e (Fin.last k), xStar⟫_ℝ ^ 2 ≤ ‖u - xStar‖ ^ 2 := by
  have hu0 : ⟪e (Fin.last k), u⟫_ℝ = 0 := inner_last_eq_zero_of_mem_span he hu
  have hsub : ⟪e (Fin.last k), u - xStar⟫_ℝ = -⟪e (Fin.last k), xStar⟫_ℝ := by
    rw [inner_sub_right, hu0, zero_sub]
  have hcs : |⟪e (Fin.last k), u - xStar⟫_ℝ| ≤ ‖u - xStar‖ := by
    calc |⟪e (Fin.last k), u - xStar⟫_ℝ|
        ≤ ‖e (Fin.last k)‖ * ‖u - xStar‖ := abs_real_inner_le_norm _ _
      _ = ‖u - xStar‖ := by rw [he.1 (Fin.last k), one_mul]
  calc ⟪e (Fin.last k), xStar⟫_ℝ ^ 2
      = |⟪e (Fin.last k), u - xStar⟫_ℝ| ^ 2 := by rw [hsub, sq_abs, neg_sq]
    _ ≤ ‖u - xStar‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-! ### Constructive base cases and equal-moduli sharpness under standard Lean axioms -/

private lemma hasFDerivAt_innerSL_of_differentiable {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : Differentiable ℝ f) (x : H) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hg := (hf x).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  convert hg using 1
  ext w
  rfl

private lemma hasFDerivAt_half_mul_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ c / 2 * ‖z‖ ^ 2) (innerSL ℝ (c • x)) x := by
  have hbase : HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ x) x :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
  convert hbase.const_mul c using 1
  · ext z
    ring
  · ext v
    simp

/-- Constructive zero-chain lower-bound witness at horizon $k = 0$: for $0 < \mu < L$ and unit
vector $e_0$, the shifted quadratic $f(x) = \frac{L}{2}\|x - e_0\|^2$ with unique minimizer
$x^\star = e_0$ belongs to $\mathcal{F}_{\mu, L}(H)$ and achieves equality
$\|x^\star\|^2 = \langle e_0, x^\star \rangle^2$. -/
theorem exists_zeroChain_lowerBound_zero
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : Fin 1 → H} (he : Orthonormal ℝ e)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (f : H → ℝ) (xStar : H),
      IsSmoothStronglyConvexProper μ (L : EReal) (fun x ↦ (f x : EReal)) ∧
      IsZeroChainWrt e f ∧
      IsMinOn f Set.univ xStar ∧
      xStar ≠ 0 ∧
      ‖xStar‖ ^ 2 / (1 + (μ / L) * itemGainSeq (μ / L) 0) ≤
        ⟪e (Fin.last 0), xStar⟫_ℝ ^ 2 := by
  have hL : 0 < L := hμ.trans hμL
  refine ⟨fun x ↦ L / 2 * ‖x - e 0‖ ^ 2, e 0,
    isSmoothStronglyConvexProper_half_mul_norm_sub_sq hL.le hμL.le le_rfl (e 0),
    isZeroChainWrt_zero e _, ?_, he.ne_zero 0, ?_⟩
  · intro x _
    change L / 2 * ‖e 0 - e 0‖ ^ 2 ≤ L / 2 * ‖x - e 0‖ ^ 2
    rw [sub_self, norm_zero, show L / 2 * (0 : ℝ) ^ 2 = 0 by ring]; positivity
  · have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, itemGainSeq_zero, mul_zero, add_zero, div_one, real_inner_self_eq_norm_sq,
      he.1 0, one_pow]; norm_num

/-- Constructive zero-chain lower-bound witness at horizon $k = 1$: for $0 < \mu < L$ and an
orthonormal pair $(e_0, e_1)$ in $H$, smooth strongly convex two-point interpolation produces
$f \in \mathcal{F}_{\mu, L}(H)$ and nonzero global minimizer $x^\star$ with
$\nabla f(0) \in \mathrm{span}_{\mathbb{R}}\{e_0\}$ and
$\langle e_1, x^\star \rangle^2 = \bigl(\frac{1 - \mu / L}{1 + \mu / L}\bigr)^2 \|x^\star\|^2
= \frac{\|x^\star\|^2}{1 + (\mu / L) A_1(\mu / L)}$. -/
theorem exists_zeroChain_lowerBound_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : Fin 2 → H} (he : Orthonormal ℝ e)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (f : H → ℝ) (xStar : H),
      IsSmoothStronglyConvexProper μ (L : EReal) (fun x ↦ (f x : EReal)) ∧
      IsZeroChainWrt e f ∧
      IsMinOn f Set.univ xStar ∧
      xStar ≠ 0 ∧
      ‖xStar‖ ^ 2 / (1 + (μ / L) * itemGainSeq (μ / L) 1) ≤
        ⟪e (Fin.last 1), xStar⟫_ℝ ^ 2 := by
  have hL : 0 < L := hμ.trans hμL
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  set q : ℝ := μ / L
  have hq0 : 0 < q := div_pos hμ hL
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have h1q_pos : 0 < 1 + q := by linarith
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hμ_eq : μ = q * L := (div_mul_cancel₀ μ hL.ne').symm
  set rq : ℝ := Real.sqrt q
  have hrq_sq : rq ^ 2 = q := Real.sq_sqrt hq0.le
  set α : ℝ := 2 * rq / (1 + q)
  set β : ℝ := (1 - q) / (1 + q)
  set xStar : H := α • e 0 + β • e 1
  have he01 : ⟪e 0, e 1⟫_ℝ = 0 := he.2 (by decide)
  have he10 : ⟪e 1, e 0⟫_ℝ = 0 := he.2 (by decide)
  have he00 : ⟪e 0, e 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he.1 0, one_pow]
  have he11 : ⟪e 1, e 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he.1 1, one_pow]
  have horth_norm : ∀ a b : ℝ, ‖a • e 0 + b • e 1‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, he.1 0, he.1 1, mul_one, mul_one,
      inner_smul_left, inner_smul_right, he01, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [horth_norm α β]; dsimp only [α, β]; field_simp [h1q_pos.ne']
    linear_combination 4 * hrq_sq
  have hxStar_ne : xStar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hxStar_norm_sq; norm_num at hxStar_norm_sq
  set g₀ : ℝ := -L * rq
  set u₀ : H := g₀ • e 0
  set F₀ : ℝ := μ / 2 * ‖xStar‖ ^ 2 + 1 / (2 * (L - μ)) * ‖u₀ + μ • xStar‖ ^ 2
  let xPt : Bool → H := fun b ↦ Bool.rec 0 xStar b
  let FPt : Bool → ℝ := fun b ↦ Bool.rec F₀ 0 b
  let uPt : Bool → H := fun b ↦ Bool.rec u₀ 0 b
  have hinterp : ∀ i j : Bool,
      FPt j + ⟪uPt j, xPt i - xPt j⟫_ℝ + μ / 2 * ‖xPt i - xPt j‖ ^ 2 +
        interpCurvatureCoeff μ (L : EReal) * ‖uPt i - uPt j - μ • (xPt i - xPt j)‖ ^ 2 ≤
        FPt i := by
    intro i j; rw [interpCurvatureCoeff_coe]; cases i <;> cases j
    · simp [xPt, FPt, uPt]
    · simp only [xPt, FPt, uPt, zero_sub, inner_zero_left, add_zero, zero_add, norm_neg, sub_zero,
        smul_neg, sub_neg_eq_add]; exact le_rfl
    · simp only [xPt, FPt, uPt, sub_zero, zero_sub]
      have hvec_neg : -u₀ - μ • xStar = -(u₀ + μ • xStar) := by abel
      rw [hvec_neg, norm_neg]
      have hu_sum : u₀ + μ • xStar = (g₀ + μ * α) • e 0 + (μ * β) • e 1 := by
        dsimp only [u₀, xStar]; module
      have hu_norm : ‖u₀ + μ • xStar‖ ^ 2 = (g₀ + μ * α) ^ 2 + (μ * β) ^ 2 := by
        rw [hu_sum, horth_norm]
      have hinner_u : ⟪u₀, xStar⟫_ℝ = g₀ * α := by
        dsimp only [u₀, xStar]
        rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, he00, he01]
        simp only [conj_trivial]; ring
      have hident : F₀ + ⟪u₀, xStar⟫_ℝ + μ / 2 * ‖xStar‖ ^ 2 +
          1 / (2 * (L - μ)) * ‖u₀ + μ • xStar‖ ^ 2 = 0 := by
        dsimp only [F₀]; rw [hxStar_norm_sq, hu_norm, hinner_u]
        have hga : (g₀ + μ * α) ^ 2 = (L * (1 - q) / (1 + q)) ^ 2 * q := by
          have h1 : g₀ + μ * α = -(L * (1 - q) / (1 + q)) * rq := by
            dsimp only [g₀, α]; rw [hμ_eq]; field_simp [h1q_pos.ne']; ring
          rw [h1, mul_pow, neg_sq, hrq_sq]
        have hga_in : g₀ * α = -(2 * L * q) / (1 + q) := by
          have h1 : g₀ * α = -(2 * L / (1 + q)) * rq ^ 2 := by dsimp only [g₀, α]; ring
          rw [h1, hrq_sq]; ring
        rw [hga, hga_in]; have hLμ_ne : L - μ ≠ 0 := hLμ.ne'; dsimp only [β]
        rw [hμ_eq] at hLμ_ne ⊢; field_simp [hLμ_ne, h1q_pos.ne', hL.ne']; ring
      exact hident.le
    · simp [xPt, FPt, uPt]
  obtain ⟨h, hh, hh_pts⟩ := (exists_isSmoothStronglyConvexProper_interpolating_iff
    hμ.le (EReal.coe_lt_coe_iff.mpr hμL) xPt FPt uPt).mpr hinterp
  have hh_raw := hh; rw [isSmoothStronglyConvexProper_iff] at hh_raw
  obtain ⟨_, hh_prop, _, _, hh_sm⟩ := hh_raw
  obtain ⟨hfin, _, _⟩ := hh_sm (EReal.coe_ne_top L)
  set f : H → ℝ := fun z ↦ (h z).toReal
  have hh_coe : h = fun z ↦ (f z : EReal) :=
    funext fun z ↦ (EReal.coe_toReal (hfin z) (hh_prop.ne_bot z)).symm
  have hf_ss : IsSmoothStronglyConvexProper μ (L : EReal) (fun z ↦ (f z : EReal)) := hh_coe ▸ hh
  obtain ⟨hf_sc, hf_diff, _⟩ := isSmoothStronglyConvexProper_coe_iff.mp hf_ss
  have hf_conv : ConvexOn ℝ Set.univ f := hf_sc.convexOn fun r ↦ by positivity
  have hu0_mem : u₀ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) 0 := by
    simpa [hh_coe, xPt, uPt] using (hh_pts false).2
  have hu1_mem : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) xStar := by
    simpa [hh_coe, xPt, uPt] using (hh_pts true).2
  have hgrad0 : gradient f 0 = u₀ :=
    ((TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
      (hasFDerivAt_innerSL_of_differentiable hf_diff 0)).mp hu0_mem).symm
  refine ⟨f, xStar, hf_ss, ?_, ?_, hxStar_ne, ?_⟩
  · rw [isZeroChainWrt_iff]; intro ℓ hℓ v hv
    have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ; subst hℓ0
    have hempty : {i : Fin 2 | i.1 < 0} = ∅ := by ext i; simp
    rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, hgrad0]; refine Submodule.smul_mem _ g₀ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  · intro z _
    have hle := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp hu1_mem z; simpa using hle
  · have hlast : Fin.last 1 = (1 : Fin 2) := rfl
    have hinner1 : ⟪e (Fin.last 1), xStar⟫_ℝ = β := by
      rw [hlast]; dsimp only [xStar]
      rw [inner_add_right, inner_smul_right, inner_smul_right, he10, he11]; ring
    rw [hxStar_norm_sq, hinner1, one_add_mul_itemGainSeq_one hq1.ne]; dsimp only [β]
    have h1 : 1 / ((1 + q) / (1 - q)) ^ 2 = ((1 - q) / (1 + q)) ^ 2 := by
      field_simp [h1mq_pos.ne', h1q_pos.ne']
    exact h1.le

/-- Equal-moduli sharpness for zero-chain minimization: when the strong convexity parameter equals
the gradient Lipschitz constant ($0 < L$) and $k \ge 1$, every $L$-strongly convex differentiable
zero-chain potential $f : H \to \mathbb{R}$ with $L$-Lipschitz gradient and global minimizer
$x^\star$ satisfies $\langle e_k, x^\star \rangle = 0$, showing that $\mu < L$ is strictly
necessary for a positive last-coordinate lower bound at $x^\star \ne 0$. -/
theorem inner_last_eq_zero_of_equal_moduli
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} (hk : 1 ≤ k) {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {L : ℝ} (hL : 0 < L) {f : H → ℝ}
    (hf_sc : StrongConvexOn Set.univ L f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hf_zc : IsZeroChainWrt e f) {xStar : H} (hmin : IsMinOn f Set.univ xStar) :
    ⟪e (Fin.last k), xStar⟫_ℝ = 0 := by
  have hgrad_xStar : gradient f xStar = 0 := by
    have hloc : IsLocalMin f xStar := hmin.isLocalMin Filter.univ_mem
    have hfderiv := IsLocalMin.hasFDerivAt_eq_zero hloc
      (hasFDerivAt_innerSL_of_differentiable hf_diff xStar)
    have hinner0 : ⟪gradient f xStar, gradient f xStar⟫_ℝ = 0 := by
      have := ContinuousLinearMap.ext_iff.mp hfderiv (gradient f xStar)
      simpa using this
    exact inner_self_eq_zero.mp hinner0
  have hlip0 : ‖gradient f 0‖ ≤ L * ‖xStar‖ := by
    have h := hf_lip 0 xStar
    simpa [hgrad_xStar] using h
  have hlip_sq : ‖gradient f 0‖ ^ 2 ≤ L ^ 2 * ‖xStar‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hlip0 2
    linarith [show (L * ‖xStar‖) ^ 2 = L ^ 2 * ‖xStar‖ ^ 2 by ring]
  set g : H → ℝ := fun z ↦ f z - L / 2 * ‖z‖ ^ 2
  have hg_conv : ConvexOn ℝ Set.univ g := strongConvexOn_iff_convex.mp hf_sc
  have hg_fderiv : ∀ z : H, HasFDerivAt g (innerSL ℝ (gradient f z - L • z)) z := fun z ↦ by
    have h1 := hasFDerivAt_innerSL_of_differentiable hf_diff z
    have h2 := hasFDerivAt_half_mul_norm_sq L z
    convert h1.fun_sub h2 using 1
    exact map_sub (innerSL ℝ) (gradient f z) (L • z)
  have hsub0 :=
    hg_conv.add_inner_le_of_hasFDerivAt (g := fun z ↦ gradient f z - L • z) (hg_fderiv 0) xStar
  have hsub_star :=
    hg_conv.add_inner_le_of_hasFDerivAt (g := fun z ↦ gradient f z - L • z) (hg_fderiv xStar) 0
  have hinner_le : ⟪gradient f 0, xStar⟫_ℝ + L * ‖xStar‖ ^ 2 ≤ 0 := by
    simp only [g, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, smul_zero] at hsub0
    simp only [g, hgrad_xStar, zero_sub, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      norm_zero, mul_zero, sub_zero, inner_neg_left, inner_neg_right, neg_neg,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hsub_star
    linarith
  have hsum_sq : ‖gradient f 0 + L • xStar‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hL.le, inner_smul_right]
    have hmul : 2 * L * (⟪gradient f 0, xStar⟫_ℝ + L * ‖xStar‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hinner_le
    nlinarith
  have hsum_eq : gradient f 0 + L • xStar = 0 :=
    norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (gradient f 0 + L • xStar)])
      (norm_nonneg _))
  have hxStar_eq : xStar = (-L⁻¹) • gradient f 0 := by
    have h1 : L • xStar = -gradient f 0 := eq_neg_of_add_eq_zero_right hsum_eq
    calc xStar = L⁻¹ • (L • xStar) := by rw [inv_smul_smul₀ hL.ne']
      _ = L⁻¹ • (-gradient f 0) := by rw [h1]
      _ = (-L⁻¹) • gradient f 0 := by rw [smul_neg, neg_smul]
  have hgrad0_mem : gradient f 0 ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ 0}) :=
    (isZeroChainWrt_iff.mp hf_zc) 0 hk 0 (Submodule.zero_mem _)
  have hspan_mono : Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ 0}) ≤
      Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < k}) := by
    refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    exact Nat.lt_of_le_of_lt hi hk
  have hxStar_mem : xStar ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < k}) := by
    rw [hxStar_eq]
    exact Submodule.smul_mem _ (-L⁻¹) (hspan_mono hgrad0_mem)
  exact inner_last_eq_zero_of_mem_span he hxStar_mem

/-! ### Constructive Drori–Taylor zero-chain lower bound under standard Lean axioms -/

private noncomputable def dtSigma (q : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 + itemGainSeq q n) * (1 + q * itemGainSeq q n))

private noncomputable def dtDelta (q : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (itemGainSeq q (n + 1) / (1 + q * itemGainSeq q (n + 1)))

private noncomputable def dtD (q : ℝ) (n : ℕ) : ℝ := (dtDelta q n)⁻¹

private lemma dtSigma_ge_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 ≤ dtSigma q n := by
  rw [dtSigma]
  have hA := itemGainSeq_nonneg hq0 hq1 n
  have h1 : 1 ≤ 1 + itemGainSeq q n := by linarith
  have h2 := one_le_one_add_mul_itemGainSeq hq0 hq1 n
  simpa using Real.sqrt_le_sqrt
    (by nlinarith : 1 ≤ (1 + itemGainSeq q n) * (1 + q * itemGainSeq q n))

private lemma itemGainSeq_succ_eq_dtSigma (q : ℝ) (n : ℕ) :
    itemGainSeq q (n + 1) =
      ((1 + q) * itemGainSeq q n + 2 * (1 + dtSigma q n)) / (1 - q) ^ 2 := rfl

private lemma itemGainSeq_lt_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    itemGainSeq q n < itemGainSeq q (n + 1) := by
  have hA := itemGainSeq_nonneg hq0 hq1 n
  have hσ := dtSigma_ge_one hq0 hq1 n
  have hsub_sq : 0 < (1 - q) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq1)
  have hid : (1 - q) ^ 2 * (itemGainSeq q (n + 1) - itemGainSeq q n) =
      q * (3 - q) * itemGainSeq q n + 2 * (1 + dtSigma q n) := by
    rw [itemGainSeq_succ_eq_dtSigma]; field_simp [hsub_sq.ne']; ring
  have h3q : 0 < 3 - q := by linarith
  have hrhs : 0 < q * (3 - q) * itemGainSeq q n + 2 * (1 + dtSigma q n) := by positivity
  nlinarith

private lemma one_lt_one_sub_mul_itemGainSeq_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 < (1 - q) * itemGainSeq q (n + 1) := by
  have hA := itemGainSeq_nonneg hq0 hq1 n
  have hσ := dtSigma_ge_one hq0 hq1 n
  have h1mq := sub_pos.mpr hq1
  have hid : (1 - q) * ((1 - q) * itemGainSeq q (n + 1)) =
      (1 + q) * itemGainSeq q n + 2 * (1 + dtSigma q n) := by
    rw [itemGainSeq_succ_eq_dtSigma]; field_simp [h1mq.ne']
  have h0 : 0 ≤ (1 + q) * itemGainSeq q n := by positivity
  exact lt_of_mul_lt_mul_left
    (by linarith : (1 - q) * 1 < (1 - q) * ((1 - q) * itemGainSeq q (n + 1))) h1mq.le

private lemma dtDelta_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < dtDelta q n := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  exact Real.sqrt_pos.mpr (div_pos hA1 (by positivity))

private lemma dtD_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < dtD q n :=
  inv_pos.mpr (dtDelta_pos hq0 hq1 n)

private lemma sq_dtDelta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    dtDelta q n ^ 2 = itemGainSeq q (n + 1) / (1 + q * itemGainSeq q (n + 1)) := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  exact Real.sq_sqrt (by positivity)

private lemma sq_dtD {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    dtD q n ^ 2 = q + (itemGainSeq q (n + 1))⁻¹ := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  rw [dtD, inv_pow, sq_dtDelta hq0 hq1 n]; field_simp [hA1.ne']; ring

private lemma dtD_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : dtD q n < 1 := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  have hd_pos := dtD_pos hq0 hq1 n
  have hinv : (itemGainSeq q (n + 1))⁻¹ < 1 - q :=
    (inv_lt_comm₀ hA1 (sub_pos.mpr hq1)).mpr (by
      rw [inv_eq_one_div, one_div_lt (sub_pos.mpr hq1) hA1]
      exact (div_lt_iff₀ hA1).mpr (one_lt_one_sub_mul_itemGainSeq_succ hq0 hq1 n))
  have hsq : dtD q n ^ 2 < 1 := by rw [sq_dtD hq0 hq1 n]; linarith
  nlinarith

private lemma q_lt_dtD {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : q < dtD q n := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  have hd_pos := dtD_pos hq0 hq1 n
  have hsq : q ^ 2 < dtD q n ^ 2 := by
    rw [sq_dtD hq0 hq1 n]
    have hq2 : q ^ 2 < q := by nlinarith
    have hinv : 0 < (itemGainSeq q (n + 1))⁻¹ := inv_pos.mpr hA1
    linarith
  nlinarith

private lemma itemGainSeq_quadratic_id {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 - q) ^ 2 * itemGainSeq q (n + 1) ^ 2 -
      2 * ((1 + q) * itemGainSeq q n + 2) * itemGainSeq q (n + 1) + itemGainSeq q n ^ 2 = 0 := by
  have hA := itemGainSeq_nonneg hq0 hq1 n
  have hsub_sq : (1 - q) ^ 2 ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hq1)).ne'
  have hrec : (1 - q) ^ 2 * itemGainSeq q (n + 1) - ((1 + q) * itemGainSeq q n + 2) =
      2 * dtSigma q n := by rw [itemGainSeq_succ_eq_dtSigma]; field_simp [hsub_sq]; ring
  have hσ2 : dtSigma q n ^ 2 = (1 + itemGainSeq q n) * (1 + q * itemGainSeq q n) :=
    Real.sq_sqrt (by positivity)
  have hmul : (1 - q) ^ 2 *
      ((1 - q) ^ 2 * itemGainSeq q (n + 1) ^ 2 -
        2 * ((1 + q) * itemGainSeq q n + 2) * itemGainSeq q (n + 1) +
        itemGainSeq q n ^ 2) = 0 := by
    linear_combination
      ((1 - q) ^ 2 * itemGainSeq q (n + 1) - ((1 + q) * itemGainSeq q n + 2) +
        2 * dtSigma q n) * hrec + 4 * hσ2
  exact (mul_eq_zero.mp hmul).resolve_left hsub_sq

private lemma dtDelta_p1_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    dtDelta q n * (itemGainSeq q n - (1 + q) * itemGainSeq q (n + 1)) +
      2 * itemGainSeq q (n + 1) = 0 := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  have hδ := (dtDelta_pos hq0 hq1 n).le
  have hsub : 0 ≤ (1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n := by
    have := itemGainSeq_lt_succ hq0 hq1 n; nlinarith
  have hquad := itemGainSeq_quadratic_id hq0 hq1 n
  have hden : 0 < 1 + q * itemGainSeq q (n + 1) := by positivity
  have hp3 : itemGainSeq q (n + 1) - (1 + q * itemGainSeq q (n + 1)) * dtDelta q n ^ 2 = 0 := by
    rw [sq_dtDelta hq0 hq1 n]; field_simp [hden.ne']; ring
  have hsq : (dtDelta q n * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n)) ^ 2 =
      (2 * itemGainSeq q (n + 1)) ^ 2 := by
    have hmul : (1 + q * itemGainSeq q (n + 1)) *
        ((dtDelta q n * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n)) ^ 2 -
          (2 * itemGainSeq q (n + 1)) ^ 2) = 0 := by
      linear_combination
        -((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n) ^ 2 * hp3 +
          itemGainSeq q (n + 1) * hquad
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hden.ne')
  have heq : dtDelta q n * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n) =
      2 * itemGainSeq q (n + 1) := by nlinarith [mul_nonneg hδ hsub]
  linarith

private lemma dtD_p1_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n = 2 * dtD q n * itemGainSeq q (n + 1) := by
  have hp1 := dtDelta_p1_eq_zero hq0 hq1 n
  have hd_mul : dtD q n * dtDelta q n = 1 := inv_mul_cancel₀ (dtDelta_pos hq0 hq1 n).ne'
  have hstep : dtDelta q n * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n) =
      2 * itemGainSeq q (n + 1) := by linarith
  calc (1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n
      = (dtD q n * dtDelta q n) * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n) := by
          rw [hd_mul, one_mul]
    _ = dtD q n * (dtDelta q n * ((1 + q) * itemGainSeq q (n + 1) - itemGainSeq q n)) := by ring
    _ = 2 * dtD q n * itemGainSeq q (n + 1) := by rw [hstep]; ring

private lemma itemGainSeq_succ_mul_dtD_factors {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    itemGainSeq q (n + 1) * (dtD q n - q) * (1 - dtD q n) = 1 + dtD q n * itemGainSeq q n := by
  have hA1 := itemGainSeq_succ_pos hq0 hq1 n
  have hsq : itemGainSeq q (n + 1) * dtD q n ^ 2 - q * itemGainSeq q (n + 1) - 1 = 0 := by
    rw [sq_dtD hq0 hq1 n]; field_simp [hA1.ne']; ring
  have hp1 := sub_eq_zero.mpr (dtD_p1_eq hq0 hq1 n)
  linear_combination hsq + dtD q n * hp1

private lemma one_sub_dtD_mul_itemGainSeq_succ_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 - dtD q n) * itemGainSeq q (n + 1) - itemGainSeq q n =
      (dtD q n - q) * itemGainSeq q (n + 1) := by
  have hp1 := dtD_p1_eq hq0 hq1 n; linarith

private noncomputable def dtWeightFromEnd (q : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => (1 + q * itemGainSeq q k)⁻¹
  | m + 1 =>
      (if m = 0 then q else dtD q (k - m)) /
        ((dtD q (k - (m + 1)) - q) * (1 - dtD q (k - (m + 1)))) * dtWeightFromEnd q k m

private noncomputable def dtWeight (q : ℝ) (k j : ℕ) : ℝ := dtWeightFromEnd q k (k - j)

private lemma dtWeightFromEnd_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    ∀ m : ℕ, 0 < dtWeightFromEnd q k m
  | 0 => inv_pos.mpr (by have := one_le_one_add_mul_itemGainSeq hq0 hq1 k; linarith)
  | m + 1 => by
      have ih := dtWeightFromEnd_pos hq0 hq1 k m
      have hnum : 0 < if m = 0 then q else dtD q (k - m) := by
        split_ifs
        · exact hq0
        · exact dtD_pos hq0 hq1 (k - m)
      have h1 : 0 < dtD q (k - (m + 1)) - q := sub_pos.mpr (q_lt_dtD hq0 hq1 (k - (m + 1)))
      have h2 : 0 < 1 - dtD q (k - (m + 1)) := sub_pos.mpr (dtD_lt_one hq0 hq1 (k - (m + 1)))
      rw [dtWeightFromEnd]; exact mul_pos (div_pos hnum (mul_pos h1 h2)) ih

private lemma dtWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k j : ℕ) :
    0 < dtWeight q k j := dtWeightFromEnd_pos hq0 hq1 k (k - j)

private lemma dtWeight_last (q : ℝ) (k : ℕ) :
    dtWeight q k k = (1 + q * itemGainSeq q k)⁻¹ := by
  rw [dtWeight, Nat.sub_self, dtWeightFromEnd]

private lemma dtWeight_mul_factors {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k r : ℕ} (hr : r < k) :
    dtWeight q k r * ((dtD q r - q) * (1 - dtD q r)) =
      (if r + 1 = k then q else dtD q (r + 1)) * dtWeight q k (r + 1) := by
  have h1 := sub_pos.mpr (q_lt_dtD hq0 hq1 r)
  have h2 := sub_pos.mpr (dtD_lt_one hq0 hq1 r)
  have hden := (mul_pos h1 h2).ne'
  rw [dtWeight, show k - r = (k - (r + 1)) + 1 by omega, dtWeightFromEnd,
    show k - ((k - (r + 1)) + 1) = r by omega]
  change (if k - (r + 1) = 0 then q else dtD q (k - (k - (r + 1)))) /
      ((dtD q r - q) * (1 - dtD q r)) * dtWeight q k (r + 1) *
      ((dtD q r - q) * (1 - dtD q r)) =
    (if r + 1 = k then q else dtD q (r + 1)) * dtWeight q k (r + 1)
  by_cases hlast : r + 1 = k
  · simp only [hlast, Nat.sub_self, ↓reduceIte]; field_simp [hden]
  · simp only [hlast, show k - (r + 1) ≠ 0 by omega, show k - (k - (r + 1)) = r + 1 by omega,
      ↓reduceIte]; field_simp [hden]

private lemma sum_range_dtWeight_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    ∀ r : ℕ, 0 < r → r ≤ k →
      (∑ j ∈ Finset.range r, dtWeight q k j) =
        itemGainSeq q r * (dtWeight q k (r - 1) * (dtD q (r - 1) - q) * (1 - dtD q (r - 1))) := by
  intro r hr_pos hr_le
  induction r with
  | zero => exact absurd hr_pos (Nat.not_lt_zero _)
  | succ s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [Nat.zero_add, Finset.sum_range_one, Nat.sub_self]
        have hid := itemGainSeq_succ_mul_dtD_factors hq0 hq1 0
        rw [itemGainSeq_zero, mul_zero, add_zero] at hid
        calc dtWeight q k 0 = dtWeight q k 0 * 1 := (mul_one _).symm
          _ = dtWeight q k 0 * (itemGainSeq q 1 * (dtD q 0 - q) * (1 - dtD q 0)) := by rw [hid]
          _ = itemGainSeq q 1 * (dtWeight q k 0 * (dtD q 0 - q) * (1 - dtD q 0)) := by ring
      · have ih' := ih hs_pos (by omega)
        have hfac := dtWeight_mul_factors hq0 hq1 (by omega : s - 1 < k)
        have hne : s ≠ k := by omega
        have heq : (s - 1) + 1 = s := by omega
        simp only [heq] at hfac
        simp only [hne, ↓reduceIte] at hfac
        have ih_s : (∑ j ∈ Finset.range s, dtWeight q k j) =
            itemGainSeq q s * (dtD q s * dtWeight q k s) := by
          rw [ih']; linear_combination itemGainSeq q s * hfac
        have hid := itemGainSeq_succ_mul_dtD_factors hq0 hq1 s
        rw [Finset.sum_range_succ, ih_s, Nat.add_sub_cancel]
        linear_combination dtWeight q k s * hid.symm

private lemma sum_univ_dtWeight_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j : Fin (k + 1), dtWeight q k j.1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ, sum_range_dtWeight_eq hq0 hq1 k k hk le_rfl]
  have hfac := dtWeight_mul_factors hq0 hq1 (by omega : k - 1 < k)
  have hlast : (k - 1) + 1 = k := by omega
  simp only [hlast, ↓reduceIte] at hfac
  have hden : 1 + q * itemGainSeq q k ≠ 0 := by
    have := one_le_one_add_mul_itemGainSeq hq0 hq1 k; linarith
  calc itemGainSeq q k * (dtWeight q k (k - 1) * (dtD q (k - 1) - q) * (1 - dtD q (k - 1))) +
        dtWeight q k k
      = itemGainSeq q k * (dtWeight q k (k - 1) * ((dtD q (k - 1) - q) * (1 - dtD q (k - 1)))) +
          dtWeight q k k := by ring
    _ = (1 + q * itemGainSeq q k) * (1 + q * itemGainSeq q k)⁻¹ := by
          rw [hfac, dtWeight_last]; ring
    _ = 1 := mul_inv_cancel₀ hden

private noncomputable def dtAlpha (q : ℝ) (k i j : ℕ) : ℝ :=
  if i = k then 1
  else if j < i then
    1 - (itemGainSeq q (j + 1) / itemGainSeq q (i + 1)) * ((1 - dtD q j) / (1 - q))
  else 0

private noncomputable def dtGStar (q L : ℝ) (k i j : ℕ) : ℝ :=
  if i = k then 0
  else if j < i then q * L * (dtAlpha q k i j - 1)
  else if j = i then -L * dtD q j
  else 0

private noncomputable def dtC (q L : ℝ) (k i j : ℕ) : ℝ :=
  if i = k then 0
  else if j < i then q * L / 2 * (1 - dtAlpha q k i j) ^ 2
  else if j = i then
    L * dtD q j - q * L / 2 - (L * dtD q j - q * L) ^ 2 / (2 * (L - q * L))
  else -(q * L) * L / (2 * (L - q * L))

private noncomputable def dtUTilStar (q L : ℝ) (k i j : ℕ) : ℝ :=
  dtGStar q L k i j - q * L * dtAlpha q k i j

private lemma dtAlpha_eq_zero_of_le {q : ℝ} (k : ℕ) {i j : ℕ} (hik : i < k) (hij : i ≤ j) :
    dtAlpha q k i j = 0 := by simp [dtAlpha, hik.ne, not_lt.mpr hij]

private lemma dtGStar_eq_zero_of_lt {q L : ℝ} (k : ℕ) {i j : ℕ} (hik : i < k) (hij : i < j) :
    dtGStar q L k i j = 0 := by simp [dtGStar, hik.ne, not_lt.mpr hij.le, hij.ne']

private lemma dtUTilStar_eq_of_lt {q L : ℝ} {k i j : ℕ} (hji : j < i) :
    dtUTilStar q L k i j = -(q * L) := by
  by_cases hik : i = k
  · simp [dtUTilStar, dtGStar, dtAlpha, hik]
  · simp [dtUTilStar, dtGStar, dtAlpha, hik, hji]; ring

private lemma dtUTilStar_self {q L : ℝ} (k : ℕ) {i : ℕ} (hik : i < k) :
    dtUTilStar q L k i i = -L * dtD q i := by simp [dtUTilStar, dtGStar, dtAlpha, hik.ne]

private noncomputable def dtRes1D (q L : ℝ) (k i m j : ℕ) : ℝ :=
  dtC q L k i j - dtC q L k m j - dtGStar q L k m j * (dtAlpha q k i j - dtAlpha q k m j) -
    q * L / 2 * (dtAlpha q k i j - dtAlpha q k m j) ^ 2 -
    1 / (2 * (L - q * L)) *
      (dtGStar q L k i j - dtGStar q L k m j - q * L * (dtAlpha q k i j - dtAlpha q k m j)) ^ 2

private lemma dtDen_pos {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) : 0 < L - q * L := by
  rw [show L - q * L = L * (1 - q) by ring]; exact mul_pos hL (sub_pos.mpr hq1)

private lemma dtRes1D_self (q L : ℝ) (k i j : ℕ) : dtRes1D q L k i i j = 0 := by simp [dtRes1D]

private lemma dtRes1D_last_eq_zero {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) {k m j : ℕ} (hmk : m ≤ k) :
    dtRes1D q L k k m j = 0 := by
  have hden := (dtDen_pos hq1 hL).ne'
  rcases eq_or_lt_of_le hmk with hmk_eq | hm_lt
  · rw [hmk_eq, dtRes1D_self]
  · rcases lt_trichotomy j m with hjm | rfl | hmj
    · simp [dtRes1D, dtC, dtGStar, dtAlpha, hm_lt.ne, hjm]; field_simp [hden]; ring
    · simp [dtRes1D, dtC, dtGStar, dtAlpha, hm_lt.ne]; field_simp [hden]; ring
    · simp [dtRes1D, dtC, dtGStar, dtAlpha, hm_lt.ne, not_lt.mpr hmj.le, hmj.ne']
      field_simp [hden]; ring

private lemma dtRes1D_lt_of_lt_left {q L : ℝ} {k i m j : ℕ} (him : i < m) (hmk : m ≤ k)
    (hji : j < i) : dtRes1D q L k i m j = 0 := by
  have hik : i ≠ k := by omega
  by_cases hm_eq : m = k
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hji, hm_eq]
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hji, hm_eq, hji.trans him]; ring

private lemma dtRes1D_lt_of_gt_right {q L : ℝ} {k i m j : ℕ} (him : i < m) (hmk : m < k)
    (hmj : m < j) : dtRes1D q L k i m j = 0 := by
  have hij := him.trans hmj
  simp [dtRes1D, dtC, dtGStar, dtAlpha, (him.trans hmk).ne, hmk.ne, not_lt.mpr hij.le,
    not_lt.mpr hmj.le, hij.ne', hmj.ne']

private lemma dtRes1D_lt_at_left {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) {k i m : ℕ}
    (him : i < m) (hmk : m ≤ k) :
    dtRes1D q L k i m i = L * (dtD q i - q) * (1 - dtD q i) / (1 - q) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  have hik : i ≠ k := by omega
  by_cases hm_eq : m = k
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hm_eq]; field_simp [hden, h1mq]; ring
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hm_eq, him]; field_simp [hden, h1mq]; ring

private lemma dtRes1D_lt_mid {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) {k i m j : ℕ}
    (hij : i < j) (hjm : j < m) (hmk : m ≤ k) : dtRes1D q L k i m j = -L * q / (1 - q) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  have hik : i ≠ k := by omega
  have hji := not_lt.mpr hij.le
  by_cases hm_eq : m = k
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hm_eq, hji, hij.ne']; field_simp [hden, h1mq]; ring
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hm_eq, hji, hij.ne', hjm]
    field_simp [hden, h1mq]; ring

private lemma dtRes1D_lt_at_right {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) {k i m : ℕ}
    (him : i < m) (hmk : m ≤ k) :
    dtRes1D q L k i m m = -(L / (1 - q)) * (if m = k then q else dtD q m) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  have hik : i ≠ k := by omega
  by_cases hm_eq : m = k
  · subst hm_eq
    simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, not_lt.mpr him.le, him.ne']
    field_simp [hden, h1mq]; ring
  · simp [dtRes1D, dtC, dtGStar, dtAlpha, hik, hm_eq, not_lt.mpr him.le, him.ne']
    field_simp [hden, h1mq]; ring

private lemma dtRes1D_gt_of_lt_left {q L : ℝ} {k i m j : ℕ} (hmi : m < i) (hik : i < k)
    (hjm : j < m) : dtRes1D q L k i m j = 0 := by
  simp [dtRes1D, dtC, dtGStar, dtAlpha, hik.ne, (hmi.trans hik).ne, hjm, hjm.trans hmi]; ring

private lemma dtRes1D_gt_of_gt_right {q L : ℝ} {k i m j : ℕ} (hmi : m < i) (hik : i < k)
    (hij : i < j) : dtRes1D q L k i m j = 0 := by
  have hmj := hmi.trans hij
  simp [dtRes1D, dtC, dtGStar, dtAlpha, hik.ne, (hmi.trans hik).ne, not_lt.mpr hij.le,
    not_lt.mpr hmj.le, hij.ne', hmj.ne']

private lemma dtRes1D_gt_at_left {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 0 < L)
    {k i m : ℕ} (hmi : m < i) (hik : i < k) :
    dtRes1D q L k i m m =
      -(L * (dtD q m - q) * (1 - dtD q m) / (1 - q) *
        (itemGainSeq q (m + 1) / itemGainSeq q (i + 1))) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  have hA := (itemGainSeq_succ_pos hq0 hq1 i).ne'
  simp [dtRes1D, dtC, dtGStar, dtAlpha, hik.ne, (hmi.trans hik).ne, hmi]
  field_simp [hden, h1mq, hA]; ring

private lemma dtRes1D_gt_mid {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 0 < L)
    {k i m j : ℕ} (hmj : m < j) (hji : j < i) (hik : i < k) :
    dtRes1D q L k i m j =
      L * q * (1 - dtD q j) / (1 - q) * (itemGainSeq q (j + 1) / itemGainSeq q (i + 1)) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  have hA := (itemGainSeq_succ_pos hq0 hq1 i).ne'
  simp [dtRes1D, dtC, dtGStar, dtAlpha, hik.ne, ((hmj.trans hji).trans hik).ne,
    not_lt.mpr hmj.le, hmj.ne', hji]
  field_simp [hden, h1mq, hA]; ring

private lemma dtRes1D_gt_at_right {q L : ℝ} (hq1 : q < 1) (hL : 0 < L) {k i m : ℕ}
    (hmi : m < i) (hik : i < k) :
    dtRes1D q L k i m i = L * dtD q i * (1 - dtD q i) / (1 - q) := by
  have hden := (dtDen_pos hq1 hL).ne'
  have h1mq := (sub_pos.mpr hq1).ne'
  simp [dtRes1D, dtC, dtGStar, dtAlpha, hik.ne, (hmi.trans hik).ne, not_lt.mpr hmi.le, hmi.ne']
  field_simp [hden, h1mq]; ring

private lemma sum_range_eq_const_of_zero_above (f : ℕ → ℝ) (n₀ : ℕ)
    (hf : ∀ j : ℕ, n₀ ≤ j → f j = 0) :
    ∀ n : ℕ, n₀ ≤ n → (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n₀, f j := by
  intro n hn
  induction n with
  | zero => rw [Nat.le_zero.mp hn]
  | succ m ih =>
      rcases eq_or_lt_of_le hn with rfl | hlt
      · rfl
      · rw [Finset.sum_range_succ, ih (by omega), hf m (by omega), add_zero]

private lemma sum_dtRes1D_lt_nonneg {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 0 < L)
    {k i m : ℕ} (him : i < m) (hmk : m ≤ k) :
    0 ≤ ∑ j : Fin (k + 1), dtWeight q k j.1 * dtRes1D q L k i m j.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ dtWeight q k j * dtRes1D q L k i m j)]
  have hcut : (∑ j ∈ Finset.range (k + 1), dtWeight q k j * dtRes1D q L k i m j) =
      ∑ j ∈ Finset.range (m + 1), dtWeight q k j * dtRes1D q L k i m j := by
    rcases eq_or_lt_of_le hmk with hmk_eq | hm_lt
    · rw [hmk_eq]
    · exact sum_range_eq_const_of_zero_above _ (m + 1)
        (fun j hj ↦ by rw [dtRes1D_lt_of_gt_right him hm_lt (by omega), mul_zero])
        (k + 1) (by omega)
  rw [hcut]
  let rem : ℕ → ℝ := fun j ↦
    if i < j then dtWeight q k j * (L * dtD q j * (dtD q j - q) / (1 - q)) else 0
  have h1mq : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hmid : ∀ r : ℕ, i < r → r ≤ m →
      (∑ j ∈ Finset.range r, dtWeight q k j * dtRes1D q L k i m j) =
        L / (1 - q) * ((if r = k then q else dtD q r) * dtWeight q k r) +
          ∑ j ∈ Finset.range r, rem j := by
    intro r hr_gt hr_le
    induction r with
    | zero => exact absurd hr_gt (Nat.not_lt_zero _)
    | succ s ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr_gt) with hsi | hsi
        · obtain rfl : i = s := by omega
          have hpre : (∑ j ∈ Finset.range i, dtWeight q k j * dtRes1D q L k i m j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [dtRes1D_lt_of_lt_left him hmk (Finset.mem_range.mp hj), mul_zero]
          have hzero : (∑ j ∈ Finset.range (i + 1), rem j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [rem, not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          rw [Finset.sum_range_succ, hpre, zero_add, hzero, add_zero,
            dtRes1D_lt_at_left hq1 hL him hmk]
          have hfac := dtWeight_mul_factors hq0 hq1 (by omega : i < k)
          linear_combination L / (1 - q) * hfac
        · have ih' := ih (by omega) (by omega)
          have hsk : s < k := by omega
          have hfac := dtWeight_mul_factors hq0 hq1 hsk
          have hite : (if s = k then q else dtD q s) = dtD q s := by simp [hsk.ne]
          have hrem : rem s = dtWeight q k s * (L * dtD q s * (dtD q s - q) / (1 - q)) := by
            simp [rem, show i < s by omega]
          rw [Finset.sum_range_succ, ih', hite,
            dtRes1D_lt_mid hq1 hL (by omega : i < s) (by omega : s < m) hmk,
            Finset.sum_range_succ, hrem]
          have hpol : L / (1 - q) * (dtD q s * dtWeight q k s) +
                dtWeight q k s * (-L * q / (1 - q)) =
              L / (1 - q) * (dtWeight q k s * ((dtD q s - q) * (1 - dtD q s))) +
                dtWeight q k s * (L * dtD q s * (dtD q s - q) / (1 - q)) := by
            field_simp [h1mq]; ring
          linear_combination hpol + L / (1 - q) * hfac
  rw [Finset.sum_range_succ, hmid m him le_rfl, dtRes1D_lt_at_right hq1 hL him hmk]
  have hfin : L / (1 - q) * ((if m = k then q else dtD q m) * dtWeight q k m) +
      ∑ j ∈ Finset.range m, rem j +
      dtWeight q k m * (-(L / (1 - q)) * if m = k then q else dtD q m) =
      ∑ j ∈ Finset.range m, rem j := by ring
  rw [hfin]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  dsimp only [rem]; split_ifs
  · have := (dtWeight_pos hq0 hq1 k j).le; have := (dtD_pos hq0 hq1 j).le
    have : 0 ≤ dtD q j - q := sub_nonneg.mpr (q_lt_dtD hq0 hq1 j).le
    have : 0 ≤ 1 - q := (sub_pos.mpr hq1).le; positivity
  · exact le_rfl

private lemma sum_dtRes1D_gt_nonneg {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 0 < L)
    {k i m : ℕ} (hmi : m < i) (hik : i < k) :
    0 ≤ ∑ j : Fin (k + 1), dtWeight q k j.1 * dtRes1D q L k i m j.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ dtWeight q k j * dtRes1D q L k i m j)]
  have hcut : (∑ j ∈ Finset.range (k + 1), dtWeight q k j * dtRes1D q L k i m j) =
      ∑ j ∈ Finset.range (i + 1), dtWeight q k j * dtRes1D q L k i m j :=
    sum_range_eq_const_of_zero_above _ (i + 1)
      (fun j hj ↦ by rw [dtRes1D_gt_of_gt_right hmi hik (by omega), mul_zero])
      (k + 1) (by omega)
  rw [hcut]
  have h1mq : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hAi : itemGainSeq q (i + 1) ≠ 0 := (itemGainSeq_succ_pos hq0 hq1 i).ne'
  let rem : ℕ → ℝ := fun j ↦
    if m < j then
      dtWeight q k j * (itemGainSeq q (j + 1) / itemGainSeq q (i + 1) *
        (L * dtD q j * (dtD q j - q) / (1 - q)))
    else 0
  let C : ℝ := L / ((1 - q) * itemGainSeq q (i + 1))
  have hmid : ∀ r : ℕ, m < r → r ≤ i →
      (∑ j ∈ Finset.range r, dtWeight q k j * dtRes1D q L k i m j) =
        -(C * (itemGainSeq q r * dtD q r * dtWeight q k r)) + ∑ j ∈ Finset.range r, rem j := by
    intro r hr_gt hr_le
    induction r with
    | zero => exact absurd hr_gt (Nat.not_lt_zero _)
    | succ s ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr_gt) with hsm | hsm
        · obtain rfl : m = s := by omega
          have hpre : (∑ j ∈ Finset.range m, dtWeight q k j * dtRes1D q L k i m j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [dtRes1D_gt_of_lt_left hmi hik (Finset.mem_range.mp hj), mul_zero]
          have hzero : (∑ j ∈ Finset.range (m + 1), rem j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [rem, not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          have hfac := dtWeight_mul_factors hq0 hq1 (by omega : m < k)
          simp only [show m + 1 ≠ k by omega, ↓reduceIte] at hfac
          rw [Finset.sum_range_succ, hpre, zero_add, hzero, add_zero,
            dtRes1D_gt_at_left hq0 hq1 hL hmi hik]
          have hpol : dtWeight q k m *
              (-(L * (dtD q m - q) * (1 - dtD q m) / (1 - q) *
                (itemGainSeq q (m + 1) / itemGainSeq q (i + 1)))) =
              -(C * (itemGainSeq q (m + 1) *
                (dtWeight q k m * ((dtD q m - q) * (1 - dtD q m))))) := by
            dsimp only [C]; field_simp [h1mq, hAi]
          linear_combination hpol - C * itemGainSeq q (m + 1) * hfac
        · have ih' := ih (by omega) (by omega)
          have hfac := dtWeight_mul_factors hq0 hq1 (by omega : s < k)
          simp only [show s + 1 ≠ k by omega, ↓reduceIte] at hfac
          have hrec := one_sub_dtD_mul_itemGainSeq_succ_sub hq0 hq1 s
          have hrem : rem s = dtWeight q k s * (itemGainSeq q (s + 1) / itemGainSeq q (i + 1) *
              (L * dtD q s * (dtD q s - q) / (1 - q))) := by
            simp [rem, show m < s by omega]
          rw [Finset.sum_range_succ, ih',
            dtRes1D_gt_mid hq0 hq1 hL (by omega : m < s) (by omega : s < i) hik,
            Finset.sum_range_succ, hrem]
          have hAs : itemGainSeq q (s + 1) ≠ 0 := (itemGainSeq_succ_pos hq0 hq1 s).ne'
          have hpol : -(C * (itemGainSeq q s * dtD q s * dtWeight q k s)) +
              dtWeight q k s * (L * q * (1 - dtD q s) / (1 - q) *
                (itemGainSeq q (s + 1) / itemGainSeq q (i + 1))) -
              (dtWeight q k s * (itemGainSeq q (s + 1) / itemGainSeq q (i + 1) *
                (L * dtD q s * (dtD q s - q) / (1 - q))) -
                C * (itemGainSeq q (s + 1) * dtD q (s + 1) * dtWeight q k (s + 1))) =
              -(C * itemGainSeq q (s + 1) *
                (dtWeight q k s * ((dtD q s - q) * (1 - dtD q s)) -
                  dtD q (s + 1) * dtWeight q k (s + 1))) +
                C * dtWeight q k s * dtD q s *
                  ((1 - dtD q s) * itemGainSeq q (s + 1) - itemGainSeq q s -
                    (dtD q s - q) * itemGainSeq q (s + 1)) := by
            dsimp only [C]; field_simp [h1mq, hAi, hAs]; ring
          linear_combination hpol - C * itemGainSeq q (s + 1) * hfac +
            C * dtWeight q k s * dtD q s * hrec
  rw [Finset.sum_range_succ, hmid i hmi le_rfl, dtRes1D_gt_at_right hq1 hL hmi hik]
  have hrec_i := one_sub_dtD_mul_itemGainSeq_succ_sub hq0 hq1 i
  have hfin : -(C * (itemGainSeq q i * dtD q i * dtWeight q k i)) +
      ∑ j ∈ Finset.range i, rem j + dtWeight q k i * (L * dtD q i * (1 - dtD q i) / (1 - q)) =
      ∑ j ∈ Finset.range i, rem j + dtWeight q k i * (L * dtD q i * (dtD q i - q) / (1 - q)) := by
    have hpol : -(C * (itemGainSeq q i * dtD q i * dtWeight q k i)) +
        dtWeight q k i * (L * dtD q i * (1 - dtD q i) / (1 - q)) -
        dtWeight q k i * (L * dtD q i * (dtD q i - q) / (1 - q)) =
        C * dtWeight q k i * dtD q i *
          ((1 - dtD q i) * itemGainSeq q (i + 1) - itemGainSeq q i -
            (dtD q i - q) * itemGainSeq q (i + 1)) := by
      dsimp only [C]; field_simp [h1mq, hAi]; ring
    linear_combination hpol + C * dtWeight q k i * dtD q i * hrec_i
  rw [hfin]
  have h1_nn : 0 ≤ ∑ j ∈ Finset.range i, rem j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    dsimp only [rem]; split_ifs
    · have := (dtWeight_pos hq0 hq1 k j).le; have := (itemGainSeq_succ_pos hq0 hq1 j).le
      have := (itemGainSeq_succ_pos hq0 hq1 i).le; have := (dtD_pos hq0 hq1 j).le
      have : 0 ≤ dtD q j - q := sub_nonneg.mpr (q_lt_dtD hq0 hq1 j).le
      have : 0 ≤ 1 - q := (sub_pos.mpr hq1).le; positivity
    · exact le_rfl
  have h2_nn : 0 ≤ dtWeight q k i * (L * dtD q i * (dtD q i - q) / (1 - q)) := by
    have := (dtWeight_pos hq0 hq1 k i).le; have := (dtD_pos hq0 hq1 i).le
    have : 0 ≤ dtD q i - q := sub_nonneg.mpr (q_lt_dtD hq0 hq1 i).le
    have : 0 ≤ 1 - q := (sub_pos.mpr hq1).le; positivity
  linarith

private lemma sum_dtRes1D_nonneg {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 0 < L)
    {k : ℕ} (i m : Fin (k + 1)) :
    0 ≤ ∑ j : Fin (k + 1), dtWeight q k j.1 * dtRes1D q L k i.1 m.1 j.1 := by
  rcases lt_trichotomy i.1 m.1 with him | him | hmi
  · exact sum_dtRes1D_lt_nonneg hq0 hq1 hL him (Nat.lt_succ_iff.mp m.2)
  · simp_rw [him, dtRes1D_self, mul_zero, Finset.sum_const_zero, le_rfl]
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hik | hik
    · have h0 : ∀ j : Fin (k + 1), dtRes1D q L k i.1 m.1 j.1 = 0 := fun j ↦ by
        rw [hik]; exact dtRes1D_last_eq_zero hq1 hL (Nat.lt_succ_iff.mp m.2)
      simp_rw [h0, mul_zero, Finset.sum_const_zero, le_rfl]
    · exact sum_dtRes1D_gt_nonneg hq0 hq1 hL hmi hik

private lemma inner_e_sum_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e) (a : Fin (k + 1) → ℝ)
    (m : Fin (k + 1)) : ⟪e m, ∑ j : Fin (k + 1), a j • e j⟫_ℝ = a m := by
  rw [inner_sum]
  refine (Finset.sum_eq_single m (fun j _ hjm ↦ ?_) (by simp)).trans ?_
  · rw [inner_smul_right, he.2 hjm.symm, mul_zero]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, he.1 m, one_pow, mul_one]

private lemma inner_sum_smul_sum_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e) (a b : Fin (k + 1) → ℝ) :
    ⟪∑ i : Fin (k + 1), a i • e i, ∑ j : Fin (k + 1), b j • e j⟫_ℝ =
      ∑ i : Fin (k + 1), a i * b i := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, conj_trivial, inner_e_sum_smul he]

private lemma norm_sq_sum_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e) (a : Fin (k + 1) → ℝ) :
    ‖∑ i : Fin (k + 1), a i • e i‖ ^ 2 = ∑ i : Fin (k + 1), a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_smul_sum_smul he]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (a i)).symm

private lemma inner_eq_zero_of_mem_span_set {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {P : Fin (k + 1) → Prop} {m : Fin (k + 1)} (hm : ¬ P m)
    {v : H} (hv : v ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | P i})) : ⟪e m, v⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, hi, rfl⟩; exact he.2 fun h ↦ hm (h ▸ hi)
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]

private lemma dtPhi_inGamma0 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (s : Finset (Fin (k + 1))) (hs : s.Nonempty)
    (y : Fin (k + 1) → H) (c : Fin (k + 1) → ℝ) (v : Fin (k + 1) → H) :
    let φ₀ : H → ℝ := fun z ↦ s.sup' hs (fun j ↦ c j + ⟪v j, z - y j⟫_ℝ)
    Continuous φ₀ ∧ ConvexOn ℝ Set.univ φ₀ ∧
      VariationalAnalysis.InGamma0 (fun z ↦ (φ₀ z : EReal)) := by
  intro φ₀
  have hcont : Continuous φ₀ := Continuous.finset_sup'_apply hs fun j _ ↦ by fun_prop
  have hconv : ConvexOn ℝ Set.univ φ₀ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [φ₀, smul_eq_mul, Finset.sup'_le_iff]; intro j hj
    have hsub : (a • z₁ + b • z₂) - y j = a • (z₁ - y j) + b • (z₂ - y j) := by
      calc (a • z₁ + b • z₂) - y j = (a • z₁ + b • z₂) - (a + b) • y j := by rw [hab, one_smul]
        _ = a • (z₁ - y j) + b • (z₂ - y j) := by module
    have hlin : c j + ⟪v j, (a • z₁ + b • z₂) - y j⟫_ℝ =
        a * (c j + ⟪v j, z₁ - y j⟫_ℝ) + b * (c j + ⟪v j, z₂ - y j⟫_ℝ) := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination c j * hab.symm
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun m ↦ c m + ⟪v m, z₁ - y m⟫_ℝ) hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun m ↦ c m + ⟪v m, z₂ - y m⟫_ℝ) hj) hb)
  have hgamma : VariationalAnalysis.InGamma0 (fun z ↦ (φ₀ z : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
    convert hconv.convex_epigraph using 1; ext ⟨z, r⟩; simp [Set.mem_ofPred_eq]
  exact ⟨hcont, hconv, hgamma⟩

private lemma exists_zeroChain_lowerBound_succ
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} (hk : 1 ≤ k) {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (f : H → ℝ) (xStar : H),
      IsSmoothStronglyConvexProper μ (L : EReal) (fun x ↦ (f x : EReal)) ∧
      IsZeroChainWrt e f ∧
      IsMinOn f Set.univ xStar ∧
      xStar ≠ 0 ∧
      ‖xStar‖ ^ 2 / (1 + (μ / L) * itemGainSeq (μ / L) k) ≤ ⟪e (Fin.last k), xStar⟫_ℝ ^ 2 := by
  have hL : 0 < L := hμ.trans hμL
  have hLTil : 0 < L - μ := sub_pos.mpr hμL
  set q : ℝ := μ / L
  have hq0 : 0 < q := div_pos hμ hL
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hμ_eq : q * L = μ := div_mul_cancel₀ μ hL.ne'
  set LTil : ℝ := L - μ
  set sw : Fin (k + 1) → ℝ := fun j ↦ Real.sqrt (dtWeight q k j.1)
  have hsw_sq : ∀ j, sw j ^ 2 = dtWeight q k j.1 := fun j ↦
    Real.sq_sqrt (dtWeight_pos hq0 hq1 k j.1).le
  have hsw_pos : ∀ j, 0 < sw j := fun j ↦ Real.sqrt_pos.mpr (dtWeight_pos hq0 hq1 k j.1)
  set p : Fin (k + 1) → H := fun i ↦ ∑ j : Fin (k + 1), (dtAlpha q k i.1 j.1 * sw j) • e j
  set g : Fin (k + 1) → H := fun i ↦ ∑ j : Fin (k + 1), (dtGStar q L k i.1 j.1 * sw j) • e j
  set F : Fin (k + 1) → ℝ := fun i ↦ ∑ j : Fin (k + 1), dtWeight q k j.1 * dtC q L k i.1 j.1
  set xStar : H := p (Fin.last k)
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [norm_sq_sum_smul he]; simp [dtAlpha, hsw_sq, sum_univ_dtWeight_eq_one hq0 hq1 hk]
  have hxStar_ne : xStar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hxStar_norm_sq; norm_num at hxStar_norm_sq
  have hxStar_last : ⟪e (Fin.last k), xStar⟫_ℝ = sw (Fin.last k) := by
    rw [inner_e_sum_smul he]; simp [dtAlpha]
  have hxStar_bound :
      ‖xStar‖ ^ 2 / (1 + q * itemGainSeq q k) ≤ ⟪e (Fin.last k), xStar⟫_ℝ ^ 2 := by
    rw [hxStar_norm_sq, hxStar_last, hsw_sq, Fin.val_last, dtWeight_last, one_div]
  have hpair : ∀ i m : Fin (k + 1),
      F m + ⟪g m, p i - p m⟫_ℝ + μ / 2 * ‖p i - p m‖ ^ 2 +
        1 / (2 * LTil) * ‖g i - g m - μ • (p i - p m)‖ ^ 2 ≤ F i := fun i m ↦ by
    have hp_diff : p i - p m =
        ∑ j : Fin (k + 1), ((dtAlpha q k i.1 j.1 - dtAlpha q k m.1 j.1) * sw j) • e j := by
      dsimp only [p]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← sub_smul]; congr 1; ring
    have hgu_diff : g i - g m - μ • (p i - p m) =
        ∑ j : Fin (k + 1), ((dtGStar q L k i.1 j.1 - dtGStar q L k m.1 j.1 -
          μ * (dtAlpha q k i.1 j.1 - dtAlpha q k m.1 j.1)) * sw j) • e j := by
      rw [hp_diff]; dsimp only [g]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← sub_smul, ← sub_smul]; congr 1; ring
    have hres_eq : F i - F m - ⟪g m, p i - p m⟫_ℝ - μ / 2 * ‖p i - p m‖ ^ 2 -
          1 / (2 * LTil) * ‖g i - g m - μ • (p i - p m)‖ ^ 2 =
        ∑ j : Fin (k + 1), dtWeight q k j.1 * dtRes1D q L k i.1 m.1 j.1 := by
      rw [hgu_diff, hp_diff]; dsimp only [F, g]
      rw [inner_sum_smul_sum_smul he, norm_sq_sum_smul he, norm_sq_sum_smul he,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmid : (dtGStar q L k m.1 j.1 * sw j) *
          ((dtAlpha q k i.1 j.1 - dtAlpha q k m.1 j.1) * sw j) =
          dtGStar q L k m.1 j.1 * (dtAlpha q k i.1 j.1 - dtAlpha q k m.1 j.1) * sw j ^ 2 := by
        ring
      rw [hmid, mul_pow, mul_pow, hsw_sq j]; dsimp only [dtRes1D, LTil]; rw [hμ_eq]; ring
    have hnn := sum_dtRes1D_nonneg hq0 hq1 hL i m; linarith
  set uTil : Fin (k + 1) → H := fun i ↦ g i - μ • p i
  set yHat : Fin (k + 1) → H := fun i ↦ p i - LTil⁻¹ • uTil i
  set cVal : Fin (k + 1) → ℝ := fun i ↦ (F i - μ / 2 * ‖p i‖ ^ 2) - 1 / (2 * LTil) * ‖uTil i‖ ^ 2
  have hc_pair : ∀ i m : Fin (k + 1), cVal m + ⟪uTil m, yHat i - yHat m⟫_ℝ ≤ cVal i := fun i m ↦ by
    have hp := hpair i m
    have hu_diff : uTil i - uTil m = g i - g m - μ • (p i - p m) := by dsimp only [uTil]; module
    have hnorm_im : ‖p i - p m‖ ^ 2 = ‖p i‖ ^ 2 - ‖p m‖ ^ 2 - 2 * ⟪p m, p i - p m⟫_ℝ := by
      rw [show p i = p m + (p i - p m) by abel, norm_add_sq_real]
      rw [show p m + (p i - p m) - p m = p i - p m by abel]; ring
    have hinner_u : ⟪uTil m, p i - p m⟫_ℝ = ⟪g m, p i - p m⟫_ℝ - μ * ⟪p m, p i - p m⟫_ℝ := by
      dsimp only [uTil]; rw [inner_sub_left, inner_smul_left]; simp only [conj_trivial]
    have hnorm_u : ‖uTil i - uTil m‖ ^ 2 =
        ‖uTil i‖ ^ 2 - ‖uTil m‖ ^ 2 - 2 * ⟪uTil m, uTil i - uTil m⟫_ℝ := by
      rw [show uTil i = uTil m + (uTil i - uTil m) by abel, norm_add_sq_real]
      rw [show uTil m + (uTil i - uTil m) - uTil m = uTil i - uTil m by abel]; ring
    have hnorm_u' : 1 / (2 * LTil) * ‖uTil i - uTil m‖ ^ 2 = 1 / (2 * LTil) * ‖uTil i‖ ^ 2 -
        1 / (2 * LTil) * ‖uTil m‖ ^ 2 - LTil⁻¹ * ⟪uTil m, uTil i - uTil m⟫_ℝ := by
      have h1 := congrArg (1 / (2 * LTil) * ·) hnorm_u
      have h2 : 1 / (2 * LTil) * (2 * ⟪uTil m, uTil i - uTil m⟫_ℝ) =
          LTil⁻¹ * ⟪uTil m, uTil i - uTil m⟫_ℝ := by field_simp [hLTil.ne']
      linarith [h1, h2]
    rw [show yHat i - yHat m = (p i - p m) - LTil⁻¹ • (uTil i - uTil m) by
        dsimp only [yHat]; module, inner_sub_right, inner_smul_right, hu_diff]
    rw [hu_diff] at hnorm_u'; dsimp only [cVal]
    linarith [hp, hinner_u, hnorm_u', show μ / 2 * ‖p i - p m‖ ^ 2 =
      μ / 2 * ‖p i‖ ^ 2 - μ / 2 * ‖p m‖ ^ 2 - μ * ⟪p m, p i - p m⟫_ℝ by
      linear_combination (μ / 2) * hnorm_im]
  let φ : H → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ cVal j + ⟪uTil j, z - yHat j⟫_ℝ)
  have ⟨_, _, hΦ⟩ := dtPhi_inGamma0 Finset.univ Finset.univ_nonempty yHat cVal uTil
  let Φ : H → EReal := fun z ↦ (φ z : EReal)
  let τ : ℝ≥0 := ⟨LTil⁻¹, inv_nonneg.mpr hLTil.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hLTil)
  have hτ_inv : (τ : ℝ)⁻¹ = LTil := inv_inv LTil
  let hTil : H → ℝ := fun z ↦ (TauCeti.moreauYosida Φ τ z).toReal
  let f : H → ℝ := fun z ↦ hTil z + μ / 2 * ‖z‖ ^ 2
  have hgrad_f : ∀ z : H,
      HasGradientAt f (LTil • (z - VariationalAnalysis.proximalOp Φ τ z) + μ • z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp
      (VariationalAnalysis.hasGradientAt_toReal_moreauYosida hΦ.isProperPotential
        hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ z)
    have h2 : HasFDerivAt (fun z ↦ μ / 2 * ‖z‖ ^ 2) (InnerProductSpace.toDual ℝ H (μ • z)) z :=
      (hasFDerivAt_half_mul_norm_sq μ z).congr_fderiv (by ext w; rfl)
    exact (h1.add h2).congr_fderiv (by rw [← map_add, hτ_inv])
  have hf_diff : Differentiable ℝ f := fun z ↦ (hgrad_f z).differentiableAt
  have hf_sc : StrongConvexOn Set.univ μ f := by
    rw [strongConvexOn_iff_convex]
    convert VariationalAnalysis.convexOn_toReal_moreauYosida
      hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ using 1
    ext z; dsimp only [f]; ring
  have hf_conv : ConvexOn ℝ Set.univ f := hf_sc.convexOn fun r ↦ by positivity
  have hf_lip : ∀ z w : H, ‖gradient f z - gradient f w‖ ≤ L * ‖z - w‖ := fun z w ↦ by
    have hlip_M := VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
      hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ
    have hM_zw : ‖gradient hTil z - gradient hTil w‖ ≤ LTil * ‖z - w‖ := by
      simpa [hTil, dist_eq_norm, NNReal.coe_inv, hτ_inv] using hlip_M.dist_le_mul z w
    have hgz : gradient f z = gradient hTil z + μ • z := by
      rw [(hgrad_f z).gradient, VariationalAnalysis.gradient_toReal_moreauYosida
        hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ z, hτ_inv]
    have hgw : gradient f w = gradient hTil w + μ • w := by
      rw [(hgrad_f w).gradient, VariationalAnalysis.gradient_toReal_moreauYosida
        hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ w, hτ_inv]
    calc ‖gradient f z - gradient f w‖
        = ‖(gradient hTil z - gradient hTil w) + μ • (z - w)‖ := by rw [hgz, hgw]; congr 1; module
      _ ≤ ‖gradient hTil z - gradient hTil w‖ + ‖μ • (z - w)‖ := norm_add_le _ _
      _ = ‖gradient hTil z - gradient hTil w‖ + μ * ‖z - w‖ := by
            rw [norm_smul, Real.norm_of_nonneg hμ.le]
      _ ≤ LTil * ‖z - w‖ + μ * ‖z - w‖ := by gcongr
      _ = L * ‖z - w‖ := by dsimp only [LTil]; ring
  have hf_ss : IsSmoothStronglyConvexProper μ (L : EReal) (fun z ↦ (f z : EReal)) :=
    isSmoothStronglyConvexProper_coe_iff.mpr ⟨hf_sc, hf_diff, hf_lip⟩
  have hy_eval : ∀ i : Fin (k + 1), φ (yHat i) = cVal i := fun i ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ hc_pair i m) ?_
    have hle := Finset.le_sup' (fun m ↦ cVal m + ⟪uTil m, yHat i - yHat m⟫_ℝ) (Finset.mem_univ i)
    rwa [sub_self, inner_zero_right, add_zero] at hle
  have hy_prox : ∀ i : Fin (k + 1), yHat i = VariationalAnalysis.proximalOp Φ τ (p i) := fun i ↦ by
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hΦ.isProperPotential
      hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ]
    rw [show p i - yHat i = LTil⁻¹ • uTil i by dsimp only [yHat]; abel, hτ_inv, smul_smul,
      mul_inv_cancel₀ hLTil.ne', one_smul, TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [show (Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ cVal j + ⟪uTil j, yHat i - yHat j⟫_ℝ) = φ (yHat i) from rfl,
      hy_eval i, innerₗ_apply_apply, real_inner_comm]
    exact Finset.le_sup' (fun m ↦ cVal m + ⟪uTil m, z - yHat m⟫_ℝ) (Finset.mem_univ i)
  have hgrad_star : gradient f xStar = 0 := by
    rw [(hgrad_f xStar).gradient]; dsimp only [xStar]
    rw [← hy_prox (Fin.last k),
      show p (Fin.last k) - yHat (Fin.last k) = LTil⁻¹ • uTil (Fin.last k) by
        dsimp only [yHat]; abel, smul_smul, mul_inv_cancel₀ hLTil.ne', one_smul]
    have hg_last : g (Fin.last k) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [dtGStar]
    dsimp only [uTil]; rw [hg_last, zero_sub, neg_add_cancel]
  have hxStar_min : IsMinOn f Set.univ xStar := fun z _ ↦ by
    have hle := hf_conv.add_inner_le_of_hasFDerivAt
      (g := gradient f) (hasFDerivAt_innerSL_of_differentiable hf_diff xStar) z
    rwa [hgrad_star, inner_zero_left, add_zero] at hle
  have huTil_eq : ∀ i : Fin (k + 1),
      uTil i = ∑ j : Fin (k + 1), (dtUTilStar q L k i.1 j.1 * sw j) • e j := fun i ↦ by
    dsimp only [uTil, g, p]; rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← sub_smul]; congr 1; dsimp only [dtUTilStar]; rw [← hμ_eq]; ring
  have hf_zc : IsZeroChainWrt e f := by
    rw [isZeroChainWrt_iff]; intro ℓ hℓ v hv
    let iℓ : Fin (k + 1) := ⟨ℓ, by omega⟩
    let sℓ : Finset (Fin (k + 1)) := Finset.univ.filter (fun j ↦ j.1 ≤ ℓ)
    have hiℓ_mem : iℓ ∈ sℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ iℓ, le_rfl⟩
    have hsℓ : sℓ.Nonempty := ⟨iℓ, hiℓ_mem⟩
    let φℓ : H → ℝ := fun z ↦ sℓ.sup' hsℓ (fun j ↦ cVal j + ⟪uTil j, z - yHat j⟫_ℝ)
    have ⟨_, _, hΦℓ⟩ := dtPhi_inGamma0 sℓ hsℓ yHat cVal uTil
    let Φℓ : H → EReal := fun z ↦ (φℓ z : EReal)
    let w : H := VariationalAnalysis.proximalOp Φℓ τ v
    have hw_sub : ∀ z : H, φℓ w + LTil * ⟪v - w, z - w⟫_ℝ ≤ φℓ z := fun z ↦ by
      have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
        hΦℓ.isProperPotential hΦℓ.convex_epigraph hΦℓ.lowerSemicontinuous hτ v
      rw [TauCeti.mem_subdifferential_coe_iff] at hsub
      have hz := hsub z
      rwa [innerₗ_apply_apply, hτ_inv, real_inner_comm, real_inner_smul_left] at hz
    let Vℓ : Submodule ℝ H := Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 ≤ ℓ})
    have hv_Vℓ : v ∈ Vℓ := by
      refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_) hv
      exact Nat.le_of_lt hi
    have huTil_span : ∀ (j : Fin (k + 1)) {b : ℕ}, j.1 ≤ b → b < k →
        uTil j ∈ Submodule.span ℝ (e '' {m : Fin (k + 1) | m.1 ≤ b}) := fun j b hjb hbk ↦ by
      rw [huTil_eq j]; refine Submodule.sum_mem _ fun m _ ↦ ?_
      by_cases hmb : m.1 ≤ b
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmb, rfl⟩)
      · have hjk : j.1 < k := hjb.trans_lt hbk
        have hzero : dtUTilStar q L k j.1 m.1 = 0 := by
          dsimp only [dtUTilStar]
          rw [dtGStar_eq_zero_of_lt k hjk (by omega),
            dtAlpha_eq_zero_of_le k hjk (by omega), mul_zero, sub_zero]
        rw [hzero, zero_mul, zero_smul]; exact Submodule.zero_mem _
    have huTil_Vℓ : ∀ j : Fin (k + 1), j.1 ≤ ℓ → uTil j ∈ Vℓ := fun j hjℓ ↦
      huTil_span j hjℓ hℓ
    have hyHat_Vℓ : yHat iℓ ∈ Vℓ := by
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (huTil_Vℓ iℓ le_rfl))
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      by_cases hmℓ : m.1 ≤ ℓ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmℓ, rfl⟩)
      · rw [dtAlpha_eq_zero_of_le k hℓ (by omega), zero_mul, zero_smul]; exact Submodule.zero_mem _
    let Pw : H := ∑ j ∈ sℓ, ⟪e j, w⟫_ℝ • e j
    have hPw_Vℓ : Pw ∈ Vℓ := Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
    have horth_Vℓ : ∀ z ∈ Vℓ, ⟪z, Pw - w⟫_ℝ = 0 := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨m, hm, rfl⟩
          have hm_sℓ : m ∈ sℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
          dsimp only [Pw]; rw [inner_sub_right, inner_sum]
          have hsum : (∑ j ∈ sℓ, ⟪e m, ⟪e j, w⟫_ℝ • e j⟫_ℝ) = ⟪e m, w⟫_ℝ := by
            refine (Finset.sum_eq_single m (fun j _ hjm ↦ ?_) (fun h ↦ absurd hm_sℓ h)).trans ?_
            · rw [inner_smul_right, he.2 hjm.symm, mul_zero]
            · rw [inner_smul_right, real_inner_self_eq_norm_sq, he.1 m, one_pow, mul_one]
          rw [hsum, sub_self]
      | zero => exact inner_zero_left _
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a _ _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
    have hφℓ_Pw : φℓ Pw = φℓ w := Finset.sup'_congr hsℓ rfl fun j hj ↦ by
      rw [show Pw - yHat j = (w - yHat j) + (Pw - w) by abel, inner_add_right,
        horth_Vℓ (uTil j) (huTil_Vℓ j (Finset.mem_filter.mp hj).2), add_zero]
    have hw_eq_Pw : w = Pw := by
      have hle := hw_sub Pw
      rw [hφℓ_Pw, show v - w = (v - Pw) + (Pw - w) by abel, inner_add_left,
        real_inner_self_eq_norm_sq, horth_Vℓ (v - Pw) (Submodule.sub_mem _ hv_Vℓ hPw_Vℓ),
        zero_add] at hle
      have hsq0 : ‖Pw - w‖ ^ 2 ≤ 0 := by nlinarith
      have hzero : Pw - w = 0 := norm_eq_zero.mp
        (le_antisymm (by nlinarith [norm_nonneg (Pw - w)]) (norm_nonneg _))
      exact (sub_eq_zero.mp hzero).symm
    have hw_Vℓ : w ∈ Vℓ := hw_eq_Pw ▸ hPw_Vℓ
    set tStar : ℝ := L * dtD q ℓ * sw iℓ / LTil
    have htStar_pos : 0 < tStar := by have := dtD_pos hq0 hq1 ℓ; have := hsw_pos iℓ; positivity
    have huTil_iℓ_last : ⟪uTil iℓ, e iℓ⟫_ℝ = -(LTil * tStar) := by
      rw [huTil_eq iℓ, sum_inner]
      have hsum : (∑ m : Fin (k + 1), ⟪(dtUTilStar q L k iℓ.1 m.1 * sw m) • e m, e iℓ⟫_ℝ) =
          dtUTilStar q L k iℓ.1 iℓ.1 * sw iℓ := by
        refine (Finset.sum_eq_single iℓ (fun m _ hmi ↦ ?_) (by simp)).trans ?_
        · rw [inner_smul_left, conj_trivial, he.2 hmi, mul_zero]
        · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, he.1 iℓ, one_pow, mul_one]
      rw [hsum, Fin.val_mk, dtUTilStar_self k hℓ]; dsimp only [tStar]; field_simp [hLTil.ne']
    have hyHat_iℓ_last : ⟪e iℓ, yHat iℓ⟫_ℝ = tStar := by
      dsimp only [yHat]; rw [inner_sub_right, inner_smul_right]
      have hp0 : ⟪e iℓ, p iℓ⟫_ℝ = 0 := by
        dsimp only [p]
        rw [inner_e_sum_smul he, Fin.val_mk, dtAlpha_eq_zero_of_le k hℓ le_rfl, zero_mul]
      rw [hp0, zero_sub, real_inner_comm, huTil_iℓ_last]
      field_simp [hLTil.ne']
    have hw_le_tStar : ⟪e iℓ, w⟫_ℝ ≤ tStar := by
      by_contra hgt; rw [not_le] at hgt
      set s : ℝ := ⟪e iℓ, w⟫_ℝ - tStar
      have hs_pos : 0 < s := sub_pos.mpr hgt
      set z : H := w - s • e iℓ
      have hv0 : ⟪e iℓ, v⟫_ℝ = 0 := inner_eq_zero_of_mem_span_set he (by simp [iℓ]) hv
      have hvw : ⟪v - w, z - w⟫_ℝ = s * ⟪e iℓ, w⟫_ℝ := by
        have hv0' : ⟪v, e iℓ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv0
        have hw' : ⟪w, e iℓ⟫_ℝ = ⟪e iℓ, w⟫_ℝ := real_inner_comm _ _
        rw [show z - w = -(s • e iℓ) by dsimp only [z]; abel, inner_neg_right,
          inner_smul_right, inner_sub_left, hv0', hw', zero_sub]
        ring
      have hφ_lt : φℓ z < φℓ w + LTil * ⟪v - w, z - w⟫_ℝ := by
        rw [hvw]; dsimp only [φℓ]; rw [Finset.sup'_lt_iff]; intro j hj
        have hj_le : cVal j + ⟪uTil j, w - yHat j⟫_ℝ ≤ φℓ w :=
          Finset.le_sup' (fun m ↦ cVal m + ⟪uTil m, w - yHat m⟫_ℝ) hj
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hj).2 with hj_eq | hj_lt
        · have hj_iℓ : j = iℓ := Fin.ext hj_eq
          rw [hj_iℓ] at hj_le ⊢
          have hzw : ⟪uTil iℓ, z - yHat iℓ⟫_ℝ =
              ⟪uTil iℓ, w - yHat iℓ⟫_ℝ + LTil * s * tStar := by
            rw [show z - yHat iℓ = (w - yHat iℓ) - s • e iℓ by dsimp only [z]; abel,
              inner_sub_right, inner_smul_right, huTil_iℓ_last]
            ring
          have : 0 < LTil * s := mul_pos hLTil hs_pos
          nlinarith
        · have hji_orth : ⟪uTil j, e iℓ⟫_ℝ = 0 := by
            rw [real_inner_comm]
            have hu_mem : uTil j ∈ Submodule.span ℝ (e '' {m : Fin (k + 1) | m.1 < ℓ}) :=
              (Submodule.span_mono (Set.image_mono fun _ hm ↦ lt_of_le_of_lt hm hj_lt))
                (huTil_span j le_rfl (hj_lt.trans hℓ))
            exact inner_eq_zero_of_mem_span_set he (by simp [iℓ]) hu_mem
          have hzw : ⟪uTil j, z - yHat j⟫_ℝ = ⟪uTil j, w - yHat j⟫_ℝ := by
            rw [show z - yHat j = (w - yHat j) - s • e iℓ by dsimp only [z]; abel,
              inner_sub_right, inner_smul_right, hji_orth, mul_zero, sub_zero]
          have : 0 < LTil * (s * ⟪e iℓ, w⟫_ℝ) := by have := htStar_pos.trans hgt; positivity
          linarith
      exact absurd (hw_sub z) (not_le_of_gt hφ_lt)
    have hφ_eq : φ w = φℓ w := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
        (Finset.sup'_mono (fun j ↦ cVal j + ⟪uTil j, w - yHat j⟫_ℝ) (Finset.subset_univ sℓ) hsℓ)
      by_cases hjℓ : j.1 ≤ ℓ
      · exact Finset.le_sup' (fun m ↦ cVal m + ⟪uTil m, w - yHat m⟫_ℝ)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjℓ⟩)
      · have hiℓ_le := Finset.le_sup' (fun m ↦ cVal m + ⟪uTil m, w - yHat m⟫_ℝ) hiℓ_mem
        have hpair_ji := hc_pair iℓ j
        have hudiff_le : ⟪uTil j - uTil iℓ, w - yHat iℓ⟫_ℝ ≤ 0 := by
          have hdiff_eq : uTil j - uTil iℓ = ∑ m : Fin (k + 1),
              ((dtUTilStar q L k j.1 m.1 - dtUTilStar q L k iℓ.1 m.1) * sw m) • e m := by
            rw [huTil_eq j, huTil_eq iℓ, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← sub_smul]; congr 1; ring
          rw [hdiff_eq, sum_inner]; refine Finset.sum_nonpos fun m _ ↦ ?_
          rw [inner_smul_left, conj_trivial]
          rcases lt_trichotomy m.1 ℓ with hmℓ | hmℓ | hℓm
          · rw [dtUTilStar_eq_of_lt (hmℓ.trans (by omega)), dtUTilStar_eq_of_lt hmℓ,
              sub_self, zero_mul, zero_mul]
          · have hm_iℓ : m = iℓ := Fin.ext hmℓ
            rw [hm_iℓ, Fin.val_mk, dtUTilStar_eq_of_lt (by omega : ℓ < j.1), dtUTilStar_self k hℓ]
            have hcoeff : 0 ≤ (-(q * L) - -L * dtD q ℓ) * sw iℓ := by
              have : 0 ≤ L * dtD q ℓ - q * L := by have := q_lt_dtD hq0 hq1 ℓ; nlinarith
              have := (hsw_pos iℓ).le; nlinarith
            have hinner_le : ⟪e iℓ, w - yHat iℓ⟫_ℝ ≤ 0 := by
              rw [inner_sub_right, hyHat_iℓ_last]; linarith
            exact mul_nonpos_of_nonneg_of_nonpos hcoeff hinner_le
          · rw [inner_eq_zero_of_mem_span_set he (by simpa using hℓm)
              (Submodule.sub_mem _ hw_Vℓ hyHat_Vℓ), mul_zero]
        have hdecom : cVal j + ⟪uTil j, w - yHat j⟫_ℝ = (cVal j + ⟪uTil j, yHat iℓ - yHat j⟫_ℝ) +
            ⟪uTil j - uTil iℓ, w - yHat iℓ⟫_ℝ + ⟪uTil iℓ, w - yHat iℓ⟫_ℝ := by
          have h1 : ⟪uTil j, w - yHat j⟫_ℝ =
              ⟪uTil j, yHat iℓ - yHat j⟫_ℝ + ⟪uTil j, w - yHat iℓ⟫_ℝ := by
            rw [show w - yHat j = (yHat iℓ - yHat j) + (w - yHat iℓ) by abel, inner_add_right]
          have h2 : ⟪uTil j - uTil iℓ, w - yHat iℓ⟫_ℝ =
              ⟪uTil j, w - yHat iℓ⟫_ℝ - ⟪uTil iℓ, w - yHat iℓ⟫_ℝ := inner_sub_left _ _ _
          linarith
        linarith
    have hw_prox : w = VariationalAnalysis.proximalOp Φ τ v := by
      rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hΦ.isProperPotential
        hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ, TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, hτ_inv, real_inner_comm, real_inner_smul_left]
      have hzℓ := hw_sub z
      have hφ_le : φℓ z ≤ φ z :=
        Finset.sup'_mono (fun j ↦ cVal j + ⟪uTil j, z - yHat j⟫_ℝ) (Finset.subset_univ sℓ) hsℓ
      change φ w + LTil * ⟪v - w, z - w⟫_ℝ ≤ φ z
      linarith
    rw [(hgrad_f v).gradient, ← hw_prox]
    exact Vℓ.add_mem (Vℓ.smul_mem LTil (Vℓ.sub_mem hv_Vℓ hw_Vℓ)) (Vℓ.smul_mem μ hv_Vℓ)
  exact ⟨f, xStar, hf_ss, hf_zc, hxStar_min, hxStar_ne, hxStar_bound⟩

/-- **Drori–Taylor Zero-Chain Lower Bound for Smooth Strongly Convex Minimization**: for every
complete real Hilbert space $H$, horizon $k \in \mathbb{N}$, orthonormal system
$e : \mathrm{Fin}(k + 1) \to H$, and curvature parameters $0 < \mu < L$, there exist a potential
$f \in \mathcal{F}_{\mu, L}(H)$ and a nonzero global minimizer $x^\star \in H$ of $f$ such that
$f$ is a first-order zero-chain with respect to $e$ and
$\frac{\|x^\star\|^2}{1 + (\mu / L) A_k(\mu / L)} \le \langle e_k, x^\star \rangle^2$. -/
theorem drori_taylor_exists_zeroChain_lowerBound
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (f : H → ℝ) (xStar : H),
      IsSmoothStronglyConvexProper μ (L : EReal) (fun x ↦ (f x : EReal)) ∧
      IsZeroChainWrt e f ∧
      IsMinOn f Set.univ xStar ∧
      xStar ≠ 0 ∧
      ‖xStar‖ ^ 2 / (1 + (μ / L) * itemGainSeq (μ / L) k) ≤
        ⟪e (Fin.last k), xStar⟫_ℝ ^ 2 := by
  cases k with
  | zero => exact exists_zeroChain_lowerBound_zero he hμ hμL
  | succ k' => exact exists_zeroChain_lowerBound_succ (Nat.succ_pos k') he hμ hμL

/-- Krylov-subspace distance corollary of `drori_taylor_exists_zeroChain_lowerBound`: for every
orthonormal system $e : \mathrm{Fin}(k + 1) \to H$ and $0 < \mu < L$, there exist a zero-chain
potential $f \in \mathcal{F}_{\mu, L}(H)$ and a nonzero global minimizer $x^\star$ whose squared
distance to every point $u \in \mathrm{span}_{\mathbb{R}}\{e_0, \dots, e_{k-1}\}$ is at least
$\frac{\|x^\star\|^2}{1 + (\mu / L) A_k(\mu / L)}$. -/
theorem drori_taylor_exists_zeroChain_span_lowerBound
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} {e : Fin (k + 1) → H} (he : Orthonormal ℝ e)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (f : H → ℝ) (xStar : H),
      IsSmoothStronglyConvexProper μ (L : EReal) (fun x ↦ (f x : EReal)) ∧
      IsZeroChainWrt e f ∧
      IsMinOn f Set.univ xStar ∧
      xStar ≠ 0 ∧
      ∀ u ∈ Submodule.span ℝ (e '' {i : Fin (k + 1) | i.1 < k}),
        ‖xStar‖ ^ 2 / (1 + (μ / L) * itemGainSeq (μ / L) k) ≤ ‖u - xStar‖ ^ 2 := by
  obtain ⟨f, xStar, hf_ss, hf_zc, hmin, hx0, hbound⟩ :=
    drori_taylor_exists_zeroChain_lowerBound he hμ hμL
  exact ⟨f, xStar, hf_ss, hf_zc, hmin, hx0, fun u hu ↦
    hbound.trans (inner_last_sq_le_norm_sub_sq_of_mem_span he hu xStar)⟩

end Optimization
