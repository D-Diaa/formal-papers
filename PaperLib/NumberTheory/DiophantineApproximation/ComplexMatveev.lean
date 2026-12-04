module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.FundamentalInequality
public import TauCeti.NumberTheory.Height.NumberField

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.Matveev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# General Complex-Embedding Matveev Bounds over Number Fields

This module derives the general complex-embedding ($\chi \le 2$) quantitative lower bound of
Matveev (2000) and Bugeaud–Mignotte–Siksek (2006, Theorem 9.4) for multiplicative linear forms
$\Lambda = \prod_{i=1}^t \alpha_i^{b_i} - 1 \ne 0$ over any number field $L$ and any complex
embedding $\sigma : L \hookrightarrow \mathbb{C}$ as a `@[megatheorem_corollary]` consequence of
the unified additive principal-logarithm pillar `PaperLib.NumberField.matveev_linearForm_log` in
`PaperLib.NumberTheory.DiophantineApproximation.Matveev`, alongside its height/constant API,
Liouville archimedean height lower bound, unconditional base cases ($t = 1$ with $|b_1| = 1$ over
every number field and $t = 2$ at $(2, 3)$ over $\mathbb{Q}$) and hypothesis-sharpness
counterexamples under standard Lean axioms, and `@[megatheorem_corollary]` consequences
(zero-exponent support reduction, arbitrary infinite-place bounds, and normalized archimedean
inverse bounds).

## Main declarations

- `PaperLib.NumberField.complexMatveevConst`, `PaperLib.NumberField.complexMatveevHeight`,
  `PaperLib.NumberField.complexMatveevLowerBoundRHS`,
  `PaperLib.NumberField.SatisfiesComplexMatveevBound`:
  general complex-embedding ($\chi \le 2$) Matveev constant
  $C_{\mathrm{Mat},\mathbb{C}}(t, D) = 3 \cdot 30^{t+4} (t+1)^{5.5} D^2 \log(e D)$, modified
  height $\max(D\, h(\alpha), \lVert \log \sigma(\alpha) \rVert, 0.16)$, lower-bound magnitude,
  and lower-bound predicate under standard Lean axioms.
- `PaperLib.NumberField.complexMatveevHeight_le_finrank_mul_sqrt`,
  `PaperLib.NumberField.liouville_log_norm_embedding_sub_one_ge`: bridge (under standard Lean
  axioms) to `√(h(α)² + π² / D²)` and Liouville's fundamental height inequality at any complex
  embedding.
- `PaperLib.NumberField.complexMatveev_unit_exp_base`,
  `PaperLib.NumberField.complexMatveev_two_three`,
  `PaperLib.NumberField.exists_satisfiesComplexMatveevBound`,
  `PaperLib.NumberField.exists_complexMatveev_prod_zpow_sub_one_eq_zero`,
  `PaperLib.NumberField.exists_not_satisfiesComplexMatveevBound`: unconditional base cases and
  hypothesis-sharpness counterexamples under standard Lean axioms.
- `PaperLib.NumberField.complexMatveev_linearForm_log`: `@[megatheorem_corollary]` proof of the
  general $\chi \le 2$ multiplicative lower bound of Bugeaud–Mignotte–Siksek (2006, Theorem 9.4)
  over any number field $L$ and complex embedding $\sigma : L \to+* \mathbb{C}$.
- `PaperLib.NumberField.complexMatveev_linearForm_log_of_ne_zero`,
  `PaperLib.NumberField.satisfiesComplexMatveevBound_of_ne_zero`,
  `PaperLib.NumberField.complexMatveev_infinitePlace_linearForm_log`,
  `PaperLib.NumberField.log_pow_infinitePlace_inv_le_of_complexMatveev`: `@[megatheorem_corollary]`
  consequences extending the bound to arbitrary integer tuples $b \in \mathbb{Z}^t$ and infinite
  places `w : NumberField.InfinitePlace L`.
-/

public section

namespace PaperLib.NumberField

open _root_.NumberField

/-! ### Complex Matveev Constants, Heights, and Liouville Bound (under standard Lean axioms)-/

/-- Complex-embedding Matveev structural constant
$C_{\mathrm{Mat},\mathbb{C}}(t, D) = 3 \cdot 30^{t+4} (t+1)^{5.5} D^2 \log(e D)$. -/
noncomputable def complexMatveevConst (t D : ℕ) : ℝ :=
  3 * 30 ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
    Real.log (Real.exp 1 * (D : ℝ))

/-- Defining formula for `PaperLib.NumberField.complexMatveevConst`. -/
theorem complexMatveevConst_def (t D : ℕ) :
    complexMatveevConst t D =
      3 * 30 ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
        Real.log (Real.exp 1 * (D : ℝ)) :=
  (rfl)

/-- At degree $D = 0$, `PaperLib.NumberField.complexMatveevConst t 0` equals `0`. -/
@[simp, grind =]
theorem complexMatveevConst_zero_right (t : ℕ) : complexMatveevConst t 0 = 0 := by
  simp [complexMatveevConst_def]

/-- Strict positivity of `PaperLib.NumberField.complexMatveevConst` for `1 ≤ D`. -/
theorem complexMatveevConst_pos (t : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    0 < complexMatveevConst t D := by
  rw [complexMatveevConst_def]
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hlog : 0 < Real.log (Real.exp 1 * (D : ℝ)) :=
    Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  positivity

/-- Modified complex Matveev height
$h''_{D,\sigma}(\alpha) =
\max\bigl(D\, h(\alpha), \lVert \log \sigma(\alpha) \rVert, 0.16\bigr)$. -/
noncomputable def complexMatveevHeight {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (σ : L →+* ℂ) (α : L) : ℝ :=
  max ((D : ℝ) * absLogHeight₁ α) (max ‖Complex.log (σ α)‖ 0.16)

/-- Defining formula for `PaperLib.NumberField.complexMatveevHeight`. -/
theorem complexMatveevHeight_def {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (σ : L →+* ℂ) (α : L) :
    complexMatveevHeight D σ α =
      max ((D : ℝ) * absLogHeight₁ α) (max ‖Complex.log (σ α)‖ 0.16) :=
  (rfl)

/-- `PaperLib.NumberField.complexMatveevHeight D σ α` is always at least `0.16`. -/
theorem zero_point_one_six_le_complexMatveevHeight {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (σ : L →+* ℂ) (α : L) :
    0.16 ≤ complexMatveevHeight D σ α :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Strict positivity of `PaperLib.NumberField.complexMatveevHeight`. -/
theorem complexMatveevHeight_pos {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (σ : L →+* ℂ) (α : L) :
    0 < complexMatveevHeight D σ α :=
  (by norm_num : (0 : ℝ) < 0.16).trans_le (zero_point_one_six_le_complexMatveevHeight D σ α)

/-- Lower bound $D\, h(\alpha) \le h''_{D,\sigma}(\alpha)$. -/
theorem finrank_mul_absLogHeight₁_le_complexMatveevHeight {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (σ : L →+* ℂ) (α : L) :
    (D : ℝ) * absLogHeight₁ α ≤ complexMatveevHeight D σ α :=
  le_max_left _ _

/-- Complex-embedding Matveev lower-bound magnitude
$M_{\mathbb{C}}(t, D, B, A) =
C_{\mathrm{Mat},\mathbb{C}}(t, D) (\log(e t) + \log B) \prod_{i=1}^t A_i$. -/
noncomputable def complexMatveevLowerBoundRHS (t D : ℕ) (B : ℝ) (A : Fin t → ℝ) : ℝ :=
  complexMatveevConst t D * (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i, A i

/-- Defining formula for `PaperLib.NumberField.complexMatveevLowerBoundRHS`. -/
theorem complexMatveevLowerBoundRHS_def (t D : ℕ) (B : ℝ) (A : Fin t → ℝ) :
    complexMatveevLowerBoundRHS t D B A =
      complexMatveevConst t D * (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i, A i :=
  (rfl)

/-- At degree $D = 0$, `PaperLib.NumberField.complexMatveevLowerBoundRHS t 0 B A` equals `0`. -/
@[simp, grind =]
theorem complexMatveevLowerBoundRHS_zero_degree (t : ℕ) (B : ℝ) (A : Fin t → ℝ) :
    complexMatveevLowerBoundRHS t 0 B A = 0 := by
  simp [complexMatveevLowerBoundRHS_def]

/-- Positivity of `PaperLib.NumberField.complexMatveevLowerBoundRHS` for `1 ≤ t`, `1 ≤ D`,
`1 ≤ B`, and `∀ i, 0 < A i`. -/
theorem complexMatveevLowerBoundRHS_pos {t D : ℕ} (ht : 1 ≤ t) (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B)
    {A : Fin t → ℝ} (hA : ∀ i, 0 < A i) :
    0 < complexMatveevLowerBoundRHS t D B A := by
  rw [complexMatveevLowerBoundRHS_def]
  have hc := complexMatveevConst_pos t hD
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hloget : 0 < Real.log (Real.exp 1 * (t : ℝ)) :=
    Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hprod : 0 < ∏ i : Fin t, A i := Finset.prod_pos fun i _ ↦ hA i
  positivity

/-- Nonnegativity of `PaperLib.NumberField.complexMatveevLowerBoundRHS` for `1 ≤ t`, `1 ≤ D`,
`1 ≤ B`, and `∀ i, 0 ≤ A i`. -/
theorem complexMatveevLowerBoundRHS_nonneg {t D : ℕ} (ht : 1 ≤ t) (hD : 1 ≤ D) {B : ℝ}
    (hB : 1 ≤ B) {A : Fin t → ℝ} (hA : ∀ i, 0 ≤ A i) :
    0 ≤ complexMatveevLowerBoundRHS t D B A := by
  rw [complexMatveevLowerBoundRHS_def]
  have hc := (complexMatveevConst_pos t hD).le
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hloget : 0 ≤ Real.log (Real.exp 1 * (t : ℝ)) :=
    Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9])
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hprod : 0 ≤ ∏ i : Fin t, A i := Finset.prod_nonneg fun i _ ↦ hA i
  positivity

/-- Single-tuple complex Matveev lower-bound predicate
$-M_{\mathbb{C}}(t, D, B, A) < \log \lVert \sigma(\prod_{i=1}^t \alpha_i^{b_i} - 1) \rVert$. -/
def SatisfiesComplexMatveevBound {L : Type*} [Field L] (t D : ℕ) (σ : L →+* ℂ)
    (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ) : Prop :=
  -complexMatveevLowerBoundRHS t D B A < Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖

/-- Unfolding characterization of `PaperLib.NumberField.SatisfiesComplexMatveevBound`. -/
@[simp, grind =]
theorem satisfiesComplexMatveevBound_iff {L : Type*} [Field L] (t D : ℕ) (σ : L →+* ℂ)
    (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ) :
    SatisfiesComplexMatveevBound t D σ α b B A ↔
      -complexMatveevLowerBoundRHS t D B A < Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖ :=
  Iff.rfl

/-- Over every number field `L` of degree `D = [L : ℚ]`, for every complex embedding
`σ : L →+* ℂ` and every `α : L`,
$h''_{D,\sigma}(\alpha) \le D \sqrt{h(\alpha)^2 + \pi^2 / D^2}$. -/
theorem complexMatveevHeight_le_finrank_mul_sqrt {L : Type*} [Field L] [NumberField L]
    (σ : L →+* ℂ) (α : L) :
    complexMatveevHeight (Module.finrank ℚ L) σ α ≤
      (Module.finrank ℚ L : ℝ) *
        Real.sqrt (absLogHeight₁ α ^ 2 + Real.pi ^ 2 / (Module.finrank ℚ L : ℝ) ^ 2) := by
  set D : ℕ := Module.finrank ℚ L
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have h_eq :
      (D : ℝ) * Real.sqrt (absLogHeight₁ α ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) =
        Real.sqrt (((D : ℝ) * absLogHeight₁ α) ^ 2 + Real.pi ^ 2) := by
    calc (D : ℝ) * Real.sqrt (absLogHeight₁ α ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2)
        = Real.sqrt ((D : ℝ) ^ 2) *
            Real.sqrt (absLogHeight₁ α ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hD_pos.le]
      _ = Real.sqrt ((D : ℝ) ^ 2 * (absLogHeight₁ α ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (((D : ℝ) * absLogHeight₁ α) ^ 2 + Real.pi ^ 2) := by
          congr 1
          field_simp [hD_pos.ne']
  rw [complexMatveevHeight_def, h_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · have hnn : 0 ≤ (D : ℝ) * absLogHeight₁ α := by
      rw [absLogHeight₁_eq_div, mul_div_cancel₀ _ hD_pos.ne']
      exact Height.zero_le_logHeight₁ α
    calc (D : ℝ) * absLogHeight₁ α
        = Real.sqrt (((D : ℝ) * absLogHeight₁ α) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (((D : ℝ) * absLogHeight₁ α) ^ 2 + Real.pi ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rcases eq_or_ne α 0 with rfl | hα
    · simp only [map_zero, Complex.log_zero, norm_zero]
      exact Real.sqrt_nonneg _
    · have hlog_abs : |Real.log ‖σ α‖| ≤ (D : ℝ) * absLogHeight₁ α := by
        let w : InfinitePlace L := InfinitePlace.mk σ
        have hw : w α = ‖σ α‖ := rfl
        have hliouv := InfinitePlace.abs_log_le_logHeight₁ w α
        rw [hw] at hliouv
        rw [absLogHeight₁_eq_div, mul_div_cancel₀ _ hD_pos.ne']
        exact hliouv
      have hre_sq : (Complex.log (σ α)).re ^ 2 ≤ ((D : ℝ) * absLogHeight₁ α) ^ 2 := by
        rw [Complex.log_re, ← sq_abs (Real.log ‖σ α‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlog_abs 2
      have him_sq : (Complex.log (σ α)).im ^ 2 ≤ Real.pi ^ 2 := by
        rw [Complex.log_im, ← sq_abs (Complex.arg (σ α))]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi _) 2
      rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
      exact Real.sqrt_le_sqrt (add_le_add hre_sq him_sq)
  · calc (0.16 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      _ = Real.sqrt (Real.pi ^ 2) := (Real.sqrt_sq Real.pi_pos.le).symm
      _ ≤ Real.sqrt (((D : ℝ) * absLogHeight₁ α) ^ 2 + Real.pi ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- **Liouville's archimedean height lower bound at any complex embedding**: for any number field
`L`, any `σ : L →+* ℂ`, and any multiplicative form $\prod_{i \in \iota} \alpha_i^{b_i} - 1 \ne 0$,
$-D \bigl(\sum_i \lvert b_i \rvert h(\alpha_i) + \log 2\bigr) \le
\log \lVert \sigma(\prod_i \alpha_i^{b_i} - 1) \rVert$. -/
theorem liouville_log_norm_embedding_sub_one_ge
    {L : Type*} [Field L] [NumberField L] {ι : Type*} [Fintype ι]
    (σ : L →+* ℂ) (α : ι → L) (b : ι → ℤ)
    (hne : (∏ i : ι, α i ^ b i) - 1 ≠ 0) :
    -(Module.finrank ℚ L : ℝ) * ((∑ i : ι, |(b i : ℝ)| * absLogHeight₁ (α i)) + Real.log 2) ≤
      Real.log ‖σ ((∏ i : ι, α i ^ b i) - 1)‖ := by
  let w : InfinitePlace L := InfinitePlace.mk σ
  let ξ : L := (∏ i : ι, α i ^ b i) - 1
  have hw : w ξ = ‖σ ξ‖ := rfl
  have hfund : (Height.mulHeight₁ ξ)⁻¹ ≤ ‖σ ξ‖ := by
    rw [← hw]
    exact (w.inv_mulHeight₁_le_min_one_apply hne).trans (min_le_right _ _)
  have hlog_inv : -Height.logHeight₁ ξ ≤ Real.log ‖σ ξ‖ := by
    have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos ξ)) hfund
    rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
  have hD0 : (Module.finrank ℚ L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have hht_term : ∀ i : ι,
      Height.logHeight₁ (α i ^ b i) =
        (Module.finrank ℚ L : ℝ) * (|(b i : ℝ)| * absLogHeight₁ (α i)) := by
    intro i
    rw [Height.logHeight₁_zpow, absLogHeight₁_eq_div, Nat.cast_natAbs, Int.cast_abs]
    field_simp [hD0]
  have hht_ξ :
      Height.logHeight₁ ξ ≤
        (Module.finrank ℚ L : ℝ) * ((∑ i : ι, |(b i : ℝ)| * absLogHeight₁ (α i)) + Real.log 2) := by
    calc Height.logHeight₁ ξ
        ≤ Height.totalWeight L * Real.log 2 +
            Height.logHeight₁ (∏ i : ι, α i ^ b i) + Height.logHeight₁ (1 : L) :=
          Height.logHeight₁_sub_le _ _
      _ = (Module.finrank ℚ L : ℝ) * Real.log 2 + Height.logHeight₁ (∏ i : ι, α i ^ b i) := by
          rw [totalWeight_eq_finrank L, Height.logHeight₁_one, add_zero]
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log 2 + ∑ i : ι, Height.logHeight₁ (α i ^ b i) := by
          gcongr
          exact Height.logHeight₁_prod_le Finset.univ (fun i ↦ α i ^ b i)
      _ = (Module.finrank ℚ L : ℝ) *
            ((∑ i : ι, |(b i : ℝ)| * absLogHeight₁ (α i)) + Real.log 2) := by
          simp_rw [hht_term]
          rw [← Finset.mul_sum]
          ring
  linarith

/-! ### Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

private lemma log_two_lt_one_complex : Real.log 2 < 1 := by
  have hhalf3 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf3 2
  rw [← Real.exp_nat_mul] at hsq
  have h2e : (2 : ℝ) < Real.exp 1 := by
    norm_num at hsq
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2e
    _ = 1 := Real.log_exp 1

/-- **Unit-exponent rank-1 base case (under standard Lean axioms)**: over every number field `L`,
  every complex
embedding `σ : L →+* ℂ`, every `α : Fin 1 → L` with `α 0 ^ b 0 - 1 ≠ 0`, and any exponent
`b : Fin 1 → ℤ` with `|b 0| = 1`, `SatisfiesComplexMatveevBound 1 [L : ℚ] σ α b B A` holds
unconditionally whenever `|(b i : ℝ)| ≤ B` and `complexMatveevHeight [L : ℚ] σ (α i) ≤ A i`. -/
theorem complexMatveev_unit_exp_base {L : Type*} [Field L] [NumberField L]
    (σ : L →+* ℂ) (α : Fin 1 → L) (b : Fin 1 → ℤ) (B : ℝ) (A : Fin 1 → ℝ)
    (hb1 : |b 0| = 1) (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin 1, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin 1, complexMatveevHeight (Module.finrank ℚ L) σ (α i) ≤ A i) :
    SatisfiesComplexMatveevBound 1 (Module.finrank ℚ L) σ α b B A := by
  rw [satisfiesComplexMatveevBound_iff]
  set D : ℕ := Module.finrank ℚ L
  have hD : 1 ≤ D := Module.finrank_pos
  have hliouv := liouville_log_norm_embedding_sub_one_ge σ α b hΛ
  have hb0_abs : |(b 0 : ℝ)| = 1 := by exact_mod_cast hb1
  rw [Fin.sum_univ_one, hb0_abs, one_mul] at hliouv
  have h1B : (1 : ℝ) ≤ B := by simpa [hb0_abs] using hB 0
  have hA_ht : (D : ℝ) * absLogHeight₁ (α 0) ≤ A 0 :=
    (finrank_mul_absLogHeight₁_le_complexMatveevHeight D σ (α 0)).trans (hA 0)
  have hA16 : (0.16 : ℝ) ≤ A 0 :=
    (zero_point_one_six_le_complexMatveevHeight D σ (α 0)).trans (hA 0)
  have hD_log2 : (D : ℝ) * Real.log 2 < (D : ℝ) := by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    nlinarith [log_two_lt_one_complex]
  have hliouv_lt : -(A 0 + (D : ℝ)) < Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖ := by linarith
  have hlogD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
  have hlogB : 1 ≤ Real.log (Real.exp 1 * ((1 : ℕ) : ℝ)) + Real.log B := by
    have he : 1 ≤ Real.log (Real.exp 1 * ((1 : ℕ) : ℝ)) := by
      simp [Nat.cast_one, Real.log_exp]
    have hb : 0 ≤ Real.log B := Real.log_nonneg h1B
    linarith
  have h2rpow : (1 : ℝ) ≤ (((1 + 1 : ℕ) : ℝ) ^ (5.5 : ℝ)) := by
    norm_num
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hD2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hrhs_gt : A 0 + (D : ℝ) < complexMatveevLowerBoundRHS 1 D B A := by
    rw [complexMatveevLowerBoundRHS_def, complexMatveevConst_def, Fin.prod_univ_one]
    have hc_ge : 3 * 30 ^ (1 + 4) * (1 : ℝ) * (D : ℝ) ^ 2 * 1 ≤
        3 * 30 ^ (1 + 4) * ((1 + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) := by
      gcongr
    have hc_mul : 3 * 30 ^ (1 + 4) * (1 : ℝ) * (D : ℝ) ^ 2 * 1 * 1 * A 0 ≤
        3 * 30 ^ (1 + 4) * ((1 + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * ((1 : ℕ) : ℝ)) + Real.log B) * A 0 := by
      refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
      exact mul_le_mul hc_ge hlogB (by norm_num) (by positivity)
    nlinarith
  linarith

/-- **Concrete $t = 2$ complex Matveev witness (under standard Lean axioms)**: over $\mathbb{Q}$
  with the canonical
embedding `Rat.castHom ℂ`, $\alpha = (2, 3)$, $b = (1, -1)$, $B = 1$, and $A = (10, 10)$,
`SatisfiesComplexMatveevBound` holds unconditionally. -/
theorem complexMatveev_two_three :
    SatisfiesComplexMatveevBound 2 (Module.finrank ℚ ℚ) (Rat.castHom ℂ)
      ![(2 : ℚ), 3] ![(1 : ℤ), -1] 1 ![10, 10] := by
  rw [satisfiesComplexMatveevBound_iff, Module.finrank_self]
  have hprod : ((∏ i : Fin 2, (![(2 : ℚ), 3] i) ^ (![(1 : ℤ), -1] i)) - 1 : ℚ) = -(1 / 3 : ℚ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hnorm : ‖(Rat.castHom ℂ) ((∏ i : Fin 2, (![(2 : ℚ), 3] i) ^ (![(1 : ℤ), -1] i)) - 1)‖ =
      (1 / 3 : ℝ) := by
    rw [hprod]
    have hcast : (Rat.castHom ℂ) (-(1 / 3 : ℚ)) = ((-1 / 3 : ℝ) : ℂ) := by
      simp only [eq_ratCast]
      norm_num
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hlog_ge : -2 ≤ Real.log ‖(Rat.castHom ℂ)
      ((∏ i : Fin 2, (![(2 : ℚ), 3] i) ^ (![(1 : ℤ), -1] i)) - 1)‖ := by
    rw [hnorm, one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hrhs_gt : 2 < complexMatveevLowerBoundRHS 2 1 1 ![10, 10] := by
    rw [complexMatveevLowerBoundRHS_def, complexMatveevConst_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_one, one_pow, mul_one, Real.log_one, add_zero, Real.log_exp]
    have hlog2 : (1 : ℝ) ≤ Real.log (Real.exp 1 * ((2 : ℕ) : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * ((2 : ℕ) : ℝ)) :=
            Real.log_le_log (Real.exp_pos 1) (by norm_num; linarith [Real.exp_one_gt_d9])
    have h3rpow : (1 : ℝ) ≤ ((2 + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) := by
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    have h1 : 3 * 30 ^ (2 + 4) * (1 : ℝ) * 1 * 1 * 1 * (10 * 10) ≤
        3 * 30 ^ (2 + 4) * ((2 + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * 1 * 1 *
          Real.log (Real.exp 1 * ((2 : ℕ) : ℝ)) * (10 * 10) := by
      gcongr
    nlinarith
  linarith

/-- Non-vacuity witness for `PaperLib.NumberField.SatisfiesComplexMatveevBound` with nonvanishing,
bounded exponents, and valid complex Matveev heights over $\mathbb{Q}$. -/
theorem exists_satisfiesComplexMatveevBound :
    ∃ (t D : ℕ) (α : Fin t → ℚ) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ),
      1 ≤ t ∧ 1 ≤ D ∧ (∀ i, α i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      (∏ i, α i ^ b i) - 1 ≠ 0 ∧ (∀ i, |(b i : ℝ)| ≤ B) ∧
      (∀ i, complexMatveevHeight D (Rat.castHom ℂ) (α i) ≤ A i) ∧
      SatisfiesComplexMatveevBound t D (Rat.castHom ℂ) α b B A := by
  refine ⟨2, Module.finrank ℚ ℚ, ![2, 3], ![1, -1], 1, ![10, 10],
    by decide, Module.finrank_pos, ?_, ?_, ?_, ?_, ?_, complexMatveev_two_three⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i
    rw [Module.finrank_self, complexMatveevHeight_def, Nat.cast_one, one_mul]
    have hlog2 : |Real.log 2| ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg one_le_two)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : |Real.log 3| ≤ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    fin_cases i
    · refine max_le ?_ (max_le ?_ (by norm_num))
      · change absLogHeight₁ (2 : ℚ) ≤ 10
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, absLogHeight₁_natCast]
        have hlt := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at hlt ⊢
        linarith
      · change ‖Complex.log ((Rat.castHom ℂ) (2 : ℚ))‖ ≤ 10
        have harg : ‖Complex.log ((Rat.castHom ℂ) (2 : ℚ))‖ = |Real.log 2| := by
          have h2 : (Rat.castHom ℂ) (2 : ℚ) = ((2 : ℝ) : ℂ) := by norm_num
          rw [h2, ← Complex.ofReal_log zero_le_two, Complex.norm_real, Real.norm_eq_abs]
        rw [harg]
        exact hlog2.trans (by norm_num)
    · refine max_le ?_ (max_le ?_ (by norm_num))
      · change absLogHeight₁ (3 : ℚ) ≤ 10
        rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, absLogHeight₁_natCast]
        have hlt := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        norm_num at hlt ⊢
        linarith
      · change ‖Complex.log ((Rat.castHom ℂ) (3 : ℚ))‖ ≤ 10
        have harg : ‖Complex.log ((Rat.castHom ℂ) (3 : ℚ))‖ = |Real.log 3| := by
          have h3 : (Rat.castHom ℂ) (3 : ℚ) = ((3 : ℝ) : ℂ) := by norm_num
          rw [h3, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3),
            Complex.norm_real, Real.norm_eq_abs]
        rw [harg]
        exact hlog3.trans (by norm_num)

/-- **Sharpness counterexample (under standard Lean axioms) (nonvanishing $\Lambda \ne 0$)**: over
  $\mathbb{Q}$, the
pair $\alpha = (2, 4)$ and nonzero exponents $b = (2, -1)$ satisfy $\alpha_i \ne 0, 1$ and
$b_i \ne 0$, yet $\prod_i \alpha_i^{b_i} - 1 = 0$ and Matveev's lower bound fails for all
$(D, B, A)$. -/
theorem exists_complexMatveev_prod_zpow_sub_one_eq_zero :
    ∃ (α : Fin 2 → ℚ) (b : Fin 2 → ℤ),
      (∀ i, α i ≠ 0) ∧ (∀ i, α i ≠ 1) ∧ (∀ i, b i ≠ 0) ∧ (∏ i, α i ^ b i) - 1 = 0 ∧
      ∀ D B A, ¬ Real.exp (-complexMatveevLowerBoundRHS 2 D B A) <
        ‖(Rat.castHom ℂ) ((∏ i, α i ^ b i) - 1)‖ := by
  have hzero :
      ((∏ i : Fin 2, (![(2 : ℚ), 4] i) ^ (![(2 : ℤ), -1] i)) - 1 : ℚ) = 0 := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨![2, 4], ![2, -1], ?_, ?_, ?_, hzero, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro D B A
    rw [hzero, map_zero, norm_zero, not_lt]
    exact (Real.exp_pos _).le

/-- **Sharpness counterexample (under standard Lean axioms) (unit-circle transcendental
  obstruction)**: algebraicity of
the bases $\alpha_i \in L^\times$ cannot be dropped, witnessed over $\mathbb{C}$ by the unit-circle
pair $z_1 = e^i, z_2 = e^{i(1 + \delta)}$ with $b = (1, -1)$ and
$\delta = \exp(-(\max(M_{\mathbb{C}}(2, D, B, A), 0) + 1))$. -/
theorem exists_not_satisfiesComplexMatveevBound_of_params (D : ℕ) (B : ℝ) (A : Fin 2 → ℝ) :
    ∃ (z : Fin 2 → ℂ),
      (∀ i, z i ≠ 0) ∧ z 0 ≠ z 1 ∧ (∏ i, z i ^ (![(1 : ℤ), -1] i)) - 1 ≠ 0 ∧
      (∀ i, max ‖Complex.log (z i)‖ 0.16 ≤ 2) ∧
      ¬ -complexMatveevLowerBoundRHS 2 D B A <
        Real.log ‖(∏ i, z i ^ (![(1 : ℤ), -1] i)) - 1‖ := by
  set M : ℝ := max (complexMatveevLowerBoundRHS 2 D B A) 0
  set δ : ℝ := Real.exp (-(M + 1))
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt_one : δ < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hδ_lt_pi : 1 + δ ≤ Real.pi := by linarith [Real.pi_gt_three]
  let z : Fin 2 → ℂ := ![Complex.exp Complex.I, Complex.exp (((1 + δ : ℝ) : ℂ) * Complex.I)]
  have hΛ : (∏ i, z i ^ (![(1 : ℤ), -1] i)) - 1 = Complex.exp (-((δ : ℂ) * Complex.I)) - 1 := by
    rw [Fin.prod_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zpow_one, zpow_neg_one, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  have hnorm_le : ‖Complex.exp (-((δ : ℂ) * Complex.I)) - 1‖ ≤ δ := by
    have h1 : Complex.exp (-((δ : ℂ) * Complex.I)) - 1 =
        Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1 := by
      congr 1; push_cast; ring_nf
    rw [h1]
    have h2 : ‖Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |-δ| := by
      have hsq : ‖Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ (-δ) ^ 2 := by
        have hid : 2 * (1 - Real.cos (-δ)) = 4 * Real.sin ((-δ) / 2) ^ 2 := by
          have hcos := Real.cos_two_mul_eq_one_sub ((-δ) / 2)
          ring_nf at hcos ⊢
          linarith
        have hsin : |Real.sin ((-δ) / 2)| ≤ |(-δ) / 2| := Real.abs_sin_le_abs
        have hsin2 : Real.sin ((-δ) / 2) ^ 2 ≤ ((-δ) / 2) ^ 2 := by
          rw [← sq_abs (Real.sin _), ← sq_abs ((-δ) / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        calc ‖Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2
            = (Real.cos (-δ) - 1) ^ 2 + Real.sin (-δ) ^ 2 := by
              rw [Complex.exp_ofReal_mul_I]
              have hre : ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * Complex.I - 1).re =
                  Real.cos (-δ) - 1 := by
                simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
                ring
              have him : ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * Complex.I - 1).im =
                  Real.sin (-δ) := by
                simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
                ring
              rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply,
                hre, him, sq, sq]
          _ = 2 * (1 - Real.cos (-δ)) := by
              have hsc := Real.sin_sq_add_cos_sq (-δ)
              linarith [show (Real.cos (-δ) - 1) ^ 2 = Real.cos (-δ) ^ 2 - 2 * Real.cos (-δ) + 1 by
                ring]
          _ = 4 * Real.sin ((-δ) / 2) ^ 2 := hid
          _ ≤ 4 * ((-δ) / 2) ^ 2 := by linarith
          _ = (-δ) ^ 2 := by ring
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hroot
    exact h2.trans_eq (by rw [abs_neg, abs_of_pos hδ_pos])
  have hΛ_ne : (∏ i, z i ^ (![(1 : ℤ), -1] i)) - 1 ≠ 0 := by
    rw [hΛ, sub_ne_zero, ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    have him' : -(δ : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have hL : (-((δ : ℂ) * Complex.I)).im = -δ := by simp
      have hR : ((n : ℤ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
      linarith
    rcases le_or_gt (n : ℤ) (-1) with hn_neg | hn_pos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn_neg
      have : (n : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_gt_three]
      linarith [Real.pi_gt_three]
    · have hn0 : 0 ≤ n := by omega
      have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      have : 0 ≤ (n : ℝ) * (2 * Real.pi) := mul_nonneg this (by positivity [Real.pi_pos])
      linarith
  refine ⟨z, ?_, ?_, hΛ_ne, ?_, ?_⟩
  · intro i; fin_cases i <;> exact Complex.exp_ne_zero _
  · intro h01
    have hlog := congrArg Complex.normSq (congrArg Complex.log h01)
    change Complex.normSq (Complex.log (Complex.exp Complex.I)) =
        Complex.normSq (Complex.log (Complex.exp (((1 + δ : ℝ) : ℂ) * Complex.I))) at hlog
    rw [Complex.log_exp (by simp; linarith [Real.pi_gt_three])
        (by simp; linarith [Real.pi_gt_three]),
      Complex.log_exp
        (by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          linarith [Real.pi_pos])
        (by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          exact hδ_lt_pi)] at hlog
    simp only [Complex.normSq_apply, Complex.I_re, Complex.I_im, mul_zero, add_zero,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_one] at hlog
    nlinarith
  · intro i
    fin_cases i
    · change max ‖Complex.log (Complex.exp Complex.I)‖ 0.16 ≤ 2
      rw [Complex.log_exp (by simp; linarith [Real.pi_gt_three])
          (by simp; linarith [Real.pi_gt_three]),
        Complex.norm_I]
      norm_num
    · change max ‖Complex.log (Complex.exp (((1 + δ : ℝ) : ℂ) * Complex.I))‖ 0.16 ≤ 2
      rw [Complex.log_exp
        (by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          linarith [Real.pi_pos])
        (by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          exact hδ_lt_pi)]
      have hnorm : ‖(((1 + δ : ℝ) : ℂ) * Complex.I)‖ = 1 + δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          Complex.norm_I, mul_one]
      rw [hnorm]
      exact max_le (by linarith) (by norm_num)
  · rw [not_lt, hΛ]
    have hΛ_ne' : Complex.exp (-((δ : ℂ) * Complex.I)) - 1 ≠ 0 := by rwa [← hΛ]
    have hnorm_pos : 0 < ‖Complex.exp (-((δ : ℂ) * Complex.I)) - 1‖ := norm_pos_iff.mpr hΛ_ne'
    have hlog_le : Real.log ‖Complex.exp (-((δ : ℂ) * Complex.I)) - 1‖ ≤ -(M + 1) := by
      calc Real.log ‖Complex.exp (-((δ : ℂ) * Complex.I)) - 1‖
          ≤ Real.log δ := Real.log_le_log hnorm_pos hnorm_le
        _ = -(M + 1) := Real.log_exp _
    have hleM : complexMatveevLowerBoundRHS 2 D B A ≤ M := le_max_left _ _
    linarith

/-- Non-tautology witness showing that algebraicity cannot be dropped even at $D = 1$, $B = 1$,
$A = (2, 2)$, $b = (1, -1)$, and $\Lambda \ne 0$. -/
theorem exists_not_satisfiesComplexMatveevBound :
    ∃ (z : Fin 2 → ℂ) (b : Fin 2 → ℤ),
      (∀ i, z i ≠ 0) ∧ z 0 ≠ z 1 ∧ (∀ i, b i ≠ 0) ∧ (∏ i, z i ^ b i) - 1 ≠ 0 ∧
      (∀ i, |(b i : ℝ)| ≤ 1) ∧ (∀ i, max ‖Complex.log (z i)‖ 0.16 ≤ 2) ∧
      ¬ -complexMatveevLowerBoundRHS 2 1 1 ![2, 2] < Real.log ‖(∏ i, z i ^ b i) - 1‖ := by
  obtain ⟨z, hz, h01, hΛ, hlog, hnot⟩ :=
    exists_not_satisfiesComplexMatveevBound_of_params 1 1 ![2, 2]
  refine ⟨z, ![1, -1], hz, h01, ?_, hΛ, ?_, hlog, hnot⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num

/-! ### General Complex-Embedding Matveev Theorem and Corollaries -/

private lemma absLogHeight₁_neg_one_eq_zero {L : Type*} [Field L] [CharZero L] :
    absLogHeight₁ (-1 : L) = 0 := by
  have hsq := absLogHeight₁_pow (-1 : L) 2
  rw [neg_one_sq, absLogHeight₁_one, Nat.cast_ofNat] at hsq
  linarith

private lemma exp_sum_int_mul_log_eq_prod {L : Type*} [Field L]
    (σ : L →+* ℂ) {t : ℕ} {α : Fin t → L} (hα : ∀ i : Fin t, α i ≠ 0) (b : Fin t → ℤ) :
    Complex.exp (∑ i : Fin t, (b i : ℂ) * Complex.log (σ (α i))) = ∏ i : Fin t, σ (α i) ^ b i := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_int_mul, Complex.exp_log ((map_ne_zero σ).mpr (hα i))]

private lemma thirty_pow_mul_prod_ge {t : ℕ} {A : Fin t → ℝ}
    (ht : 1 ≤ t) (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    (4.8 : ℝ) ≤ (30 : ℝ) ^ t * ∏ i : Fin t, A i := by
  have hprod_ge : (4.8 : ℝ) ^ t ≤ ∏ i : Fin t, (30 * A i) := by
    calc (4.8 : ℝ) ^ t = ∏ _i : Fin t, (4.8 : ℝ) := by simp
      _ ≤ ∏ i : Fin t, (30 * A i) := by
          gcongr with i
          linarith [hA i]
  have hpow_ge : (4.8 : ℝ) ≤ (4.8 : ℝ) ^ t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4.8) ht
  calc (4.8 : ℝ) ≤ (4.8 : ℝ) ^ t := hpow_ge
    _ ≤ ∏ i : Fin t, (30 * A i) := hprod_ge
    _ = (30 : ℝ) ^ t * ∏ i : Fin t, A i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **General Complex-Embedding Matveev Theorem**: for every number field `L` of degree
$D = [L : \mathbb{Q}]$, every complex embedding $\sigma : L \hookrightarrow \mathbb{C}$, $t \ge 1$,
nonzero algebraic bases $\alpha_1, \dots, \alpha_t \in L^\times$, nonzero integer exponents
$b_1, \dots, b_t \in \mathbb{Z} \setminus \{0\}$ such that
$\Lambda = \prod_{i=1}^t \alpha_i^{b_i} - 1 \ne 0$, and real bounds $B, A_1, \dots, A_t$ with
$\lvert b_i \rvert \le B$ and
$\max\{D\, h(\alpha_i), \lVert \log \sigma(\alpha_i) \rVert, 0.16\} \le A_i$ for all $i$,
\[
  \log \lVert \sigma(\Lambda) \rVert >
    -3 \cdot 30^{t+4} (t+1)^{5.5} D^2 \log(e D) \bigl(\log(e t) + \log B\bigr) \prod_{i=1}^t A_i.
\] -/
-- References: E. M. Matveev (2000), Izv. Math. 64(6), 1217–1269, Corollary 2.3;
-- Y. Bugeaud, M. Mignotte, and S. Siksek (2006), Ann. of Math. 163(3), 969–1018,
-- Theorem 9.4 (χ = 2).
@[megatheorem_corollary]
theorem complexMatveev_linearForm_log
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {t : ℕ} (ht : 1 ≤ t) (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hα : ∀ i : Fin t, α i ≠ 0)
    (hb_ne : ∀ i : Fin t, b i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t, complexMatveevHeight (Module.finrank ℚ L) σ (α i) ≤ A i) :
    -complexMatveevLowerBoundRHS t (Module.finrank ℚ L) B A <
      Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖ := by
  set D : ℕ := Module.finrank ℚ L
  have hD : 1 ≤ D := Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  let i₀ : Fin t := ⟨0, by omega⟩
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs (hb_ne i₀) : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  have hA16 : ∀ i : Fin t, 0.16 ≤ A i := fun i ↦
    (zero_point_one_six_le_complexMatveevHeight D σ (α i)).trans (hA i)
  set P : ℂ := ∏ i : Fin t, σ (α i) ^ b i
  have hσ_eq : σ ((∏ i, α i ^ b i) - 1) = P - 1 := by
    simp [P, map_sub, map_prod, map_zpow₀]
  rw [hσ_eq]
  have hP_sub_ne : P - 1 ≠ 0 := hσ_eq ▸ (map_ne_zero σ).mpr hΛ
  have hP_ne1 : P ≠ 1 := sub_ne_zero.mp hP_sub_ne
  have hlogD_ge1 : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
  have hlogetB_ge1 : 1 ≤ Real.log (Real.exp 1 * (t : ℝ)) + Real.log B := by
    have hloget : 1 ≤ Real.log (Real.exp 1 * (t : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * (t : ℝ)) :=
            Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_gt_d9])
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg h1B
    linarith
  have hrpow_ge1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ t + 1)) (by norm_num)
  have h30_prod : (4.8 : ℝ) ≤ (30 : ℝ) ^ t * ∏ i : Fin t, A i := thirty_pow_mul_prod_ge ht hA16
  have hcore_ge :
      (30 : ℝ) ^ 4 * 4.8 ≤
        (30 : ℝ) ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i := by
    have h30_split :
        (30 : ℝ) ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
            Real.log (Real.exp 1 * (D : ℝ)) *
            (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i =
          (30 : ℝ) ^ 4 * (((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
            (((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
              Real.log (Real.exp 1 * (D : ℝ)) *
              (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B))) := by
      rw [pow_add]
      ring
    rw [h30_split]
    have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hrest_ge1 :
        1 ≤ ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) := by
      refine one_le_mul_of_one_le_of_one_le ?_ hlogetB_ge1
      refine one_le_mul_of_one_le_of_one_le ?_ hlogD_ge1
      exact one_le_mul_of_one_le_of_one_le hrpow_ge1 hD2_ge1
    have hprod_ge :
        4.8 ≤ ((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
          (((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
            Real.log (Real.exp 1 * (D : ℝ)) *
            (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B)) := by
      calc (4.8 : ℝ) = 4.8 * 1 := (mul_one _).symm
        _ ≤ ((30 : ℝ) ^ t * ∏ i : Fin t, A i) *
            (((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
              Real.log (Real.exp 1 * (D : ℝ)) *
              (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B)) :=
            mul_le_mul h30_prod hrest_ge1 zero_le_one (by linarith)
    nlinarith
  rcases lt_or_ge (1 / 2 : ℝ) ‖P - 1‖ with hbig | hsmall
  · have hlog_ge : -Real.log 2 < Real.log ‖P - 1‖ := by
      have h1 := Real.log_lt_log (by norm_num) hbig
      rwa [one_div, Real.log_inv] at h1
    rw [complexMatveevLowerBoundRHS_def, complexMatveevConst_def]
    linarith [log_two_lt_one_complex]
  · have hP_ne0 : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ ((map_ne_zero σ).mpr (hα i))
    have hlogP_le : ‖Complex.log P‖ ≤ (3 / 2 : ℝ) * ‖P - 1‖ := by
      have h := Complex.norm_log_one_add_half_le_self hsmall
      rwa [add_sub_cancel] at h
    have hlogP_ne0 : Complex.log P ≠ 0 := by
      intro h0
      apply hP_ne1
      rw [← Complex.exp_log hP_ne0, h0, Complex.exp_zero]
    set S₀ : ℂ := ∑ i : Fin t, (b i : ℂ) * Complex.log (σ (α i))
    have hexp_eq : Complex.exp (Complex.log P) = Complex.exp S₀ := by
      rw [Complex.exp_log hP_ne0, exp_sum_int_mul_log_eq_prod σ hα b]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    let α' : Fin (t + 1) → L := Fin.cons (-1 : L) α
    let b' : Fin (t + 1) → ℤ := Fin.cons (2 * k) b
    let A' : Fin (t + 1) → ℝ := Fin.cons Real.pi A
    have hα' : ∀ j : Fin (t + 1), α' j ≠ 0 := Fin.cases (neg_ne_zero.mpr one_ne_zero) hα
    have hΛ'_eq : (∑ j : Fin (t + 1), (b' j : ℂ) * Complex.log (σ (α' j))) = Complex.log P := by
      rw [Fin.sum_univ_succ]
      simp only [α', b', Fin.cons_zero, Fin.cons_succ, map_neg, map_one, Complex.log_neg_one]
      change ((2 * k : ℤ) : ℂ) * (↑Real.pi * Complex.I) + S₀ = Complex.log P
      rw [hk]
      push_cast
      ring
    have hχ' : matveevRealityIndex σ α' = 2 := by
      apply matveevRealityIndex_eq_two_of_im_ne_zero
      refine ⟨0, ?_⟩
      simp only [α', Fin.cons_zero, map_neg, map_one, Complex.log_neg_one, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero]
      exact Real.pi_pos.ne'
    set Mnat : ℕ := Finset.univ.sup fun i : Fin t ↦ (b i).natAbs
    have hMnat_le_B : (Mnat : ℝ) ≤ B := by
      have hne_univ : (Finset.univ : Finset (Fin t)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨im, -, him⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ
        (fun i : Fin t ↦ (b i).natAbs)
      change ((Finset.univ.sup fun i : Fin t ↦ (b i).natAbs : ℕ) : ℝ) ≤ B
      rw [him, Nat.cast_natAbs, Int.cast_abs]
      exact hB im
    have h2k_le : |(2 * k : ℝ)| ≤ (t : ℝ) * B := by
      have him_eq : (Complex.log P).im = S₀.im + (2 * k : ℝ) * Real.pi := by
        have h := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat] at h
        linarith
      have hlogP_im : |(Complex.log P).im| < Real.pi / 2 := by
        have h1 : |(Complex.log P).im| ≤ ‖Complex.log P‖ := Complex.abs_im_le_norm _
        linarith [Real.pi_gt_three]
      have hS₀_im : |S₀.im| ≤ (t : ℝ) * (Mnat : ℝ) * Real.pi := by
        have him_sum : S₀.im = ∑ i : Fin t, (b i : ℝ) * (Complex.log (σ (α i))).im := by
          simp [S₀, Complex.im_sum]
        rw [him_sum]
        calc |∑ i : Fin t, (b i : ℝ) * (Complex.log (σ (α i))).im|
          _ ≤ ∑ i : Fin t, |(b i : ℝ) * (Complex.log (σ (α i))).im| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin t, (Mnat : ℝ) * Real.pi := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, Complex.log_im]
              have hbi : |(b i : ℝ)| ≤ (Mnat : ℝ) := by
                rw [← Int.cast_abs, ← Nat.cast_natAbs]
                exact_mod_cast Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i)
              exact mul_le_mul hbi (Complex.abs_arg_le_pi _) (abs_nonneg _) (Nat.cast_nonneg Mnat)
          _ = (t : ℝ) * (Mnat : ℝ) * Real.pi := by simp [mul_assoc]
      have hmul_pi : |(2 * k : ℝ)| * Real.pi < ((t : ℝ) * (Mnat : ℝ) + 1 / 2) * Real.pi := by
        have hdiff : (2 * k : ℝ) * Real.pi = (Complex.log P).im - S₀.im := by linarith
        calc |(2 * k : ℝ)| * Real.pi
          _ = |(2 * k : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
          _ = |(2 * k : ℝ) * Real.pi| := (abs_mul _ _).symm
          _ = |(Complex.log P).im - S₀.im| := by rw [hdiff]
          _ ≤ |(Complex.log P).im| + |S₀.im| := abs_sub _ _
          _ < Real.pi / 2 + (t : ℝ) * (Mnat : ℝ) * Real.pi := add_lt_add_of_lt_of_le hlogP_im hS₀_im
          _ = ((t : ℝ) * (Mnat : ℝ) + 1 / 2) * Real.pi := by ring
      have hlt_half : |(2 * k : ℝ)| < (t : ℝ) * (Mnat : ℝ) + 1 / 2 :=
        lt_of_mul_lt_mul_right hmul_pi Real.pi_pos.le
      have hnat_twice : ((2 * (2 * k).natAbs : ℕ) : ℝ) < ((2 * (t * Mnat) + 1 : ℕ) : ℝ) := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat]
        linarith
      have hnat_le : (2 * k).natAbs ≤ t * Mnat := by
        have := Nat.cast_lt (α := ℝ).mp hnat_twice
        omega
      have hreal_le : |(2 * k : ℝ)| ≤ (t : ℝ) * (Mnat : ℝ) := by
        have hc : ((2 * k).natAbs : ℝ) ≤ ((t * Mnat : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
        rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul] at hc
      exact hreal_le.trans (mul_le_mul_of_nonneg_left hMnat_le_B (Nat.cast_nonneg t))
    have hB' : ∀ j : Fin (t + 1), |(b' j : ℝ)| ≤ (t : ℝ) * B := by
      refine Fin.cases ?_ ?_
      · simp only [b', Fin.cons_zero, Int.cast_mul, Int.cast_ofNat]
        exact h2k_le
      · intro i
        simp only [b', Fin.cons_succ]
        exact (hB i).trans (le_mul_of_one_le_left (by linarith) ht1)
    have hA' : ∀ j : Fin (t + 1),
        max ((D : ℝ) * absLogHeight₁ (α' j)) (max ‖Complex.log (σ (α' j))‖ 0.16) ≤ A' j := by
      refine Fin.cases ?_ ?_
      · simp only [α', A', Fin.cons_zero, absLogHeight₁_neg_one_eq_zero, mul_zero, map_neg,
          map_one, Complex.log_neg_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
        exact max_le Real.pi_pos.le (max_le le_rfl (by linarith [Real.pi_gt_three]))
      · intro i
        simpa only [α', A', Fin.cons_succ, complexMatveevHeight_def] using hA i
    have hmat := matveev_linearForm_log σ (Nat.succ_pos t) α' b' ((t : ℝ) * B) A'
      hα' (hΛ'_eq ▸ hlogP_ne0) hB' hA'
    rw [hΛ'_eq, hχ'] at hmat
    have hPsub_pos : 0 < ‖P - 1‖ := norm_pos_iff.mpr hP_sub_ne
    have hlog_Psub : -1 + Real.log ‖Complex.log P‖ ≤ Real.log ‖P - 1‖ := by
      have hmul : (2 / 3 : ℝ) * ‖Complex.log P‖ ≤ ‖P - 1‖ := by linarith
      have h1 := Real.log_le_log (mul_pos (by norm_num) (norm_pos_iff.mpr hlogP_ne0)) hmul
      rw [Real.log_mul (by norm_num) (norm_pos_iff.mpr hlogP_ne0).ne'] at h1
      have hlog23 : -1 ≤ Real.log (2 / 3 : ℝ) := by
        rw [← Real.log_exp (-1)]
        apply Real.log_le_log (Real.exp_pos _)
        rw [Real.exp_neg]
        have : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) this
        norm_num at hinv
        exact hinv
      linarith
    have hrhs_rel :
        matveevAdditiveLowerBoundRHS (t + 1) 2 D ((t : ℝ) * B) A' =
          ((Real.exp 1) ^ 2 * Real.pi / 8) *
            ((30 : ℝ) ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
              Real.log (Real.exp 1 * (D : ℝ)) *
              (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i) := by
      rw [matveevAdditiveLowerBoundRHS_def, matveevAdditiveConst_def, Fin.prod_univ_succ]
      simp only [A', Fin.cons_zero, Fin.cons_succ, Nat.cast_ofNat]
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrpow_eq :
          ((t + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((t + 1 : ℕ) : ℝ) ^ (3.5 : ℝ) =
            ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht1_pos]
        norm_num
      have hlog_tB :
          Real.log (Real.exp 1 * ((t : ℝ) * B)) =
            Real.log (Real.exp 1 * (t : ℝ)) + Real.log B := by
        rw [← mul_assoc, Real.log_mul (by positivity) (by positivity)]
      rw [show (t + 1) + 3 = t + 4 by omega, hlog_tB]
      calc (2 : ℝ)⁻¹ * (Real.exp 1 * ((t + 1 : ℕ) : ℝ) / 2) ^ 2 * 30 ^ (t + 4) *
              ((t + 1 : ℕ) : ℝ) ^ (3.5 : ℝ) * (D : ℝ) ^ 2 *
              Real.log (Real.exp 1 * (D : ℝ)) *
              (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) *
              (Real.pi * ∏ i : Fin t, A i)
          = ((Real.exp 1) ^ 2 * Real.pi / 8) *
              ((30 : ℝ) ^ (t + 4) *
                (((t + 1 : ℕ) : ℝ) ^ (2 : ℕ) * ((t + 1 : ℕ) : ℝ) ^ (3.5 : ℝ)) *
                (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)) *
                (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i) := by
            ring
        _ = _ := by rw [hrpow_eq]
    have hconst_lt : (Real.exp 1) ^ 2 * Real.pi / 8 ≤ 2.91 := by
      have he_pos := Real.exp_pos 1
      have he_lt := Real.exp_one_lt_d9
      have hpi_pos := Real.pi_pos
      have hpi_lt := Real.pi_lt_d4
      nlinarith
    have hcore_nn :
        0 ≤ (30 : ℝ) ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i :=
      le_trans (by norm_num) hcore_ge
    have hmat_le :
        matveevAdditiveLowerBoundRHS (t + 1) 2 D ((t : ℝ) * B) A' + 1 <
          complexMatveevLowerBoundRHS t D B A := by
      rw [hrhs_rel, complexMatveevLowerBoundRHS_def, complexMatveevConst_def]
      have hle291 := mul_le_mul_of_nonneg_right hconst_lt hcore_nn
      nlinarith
    linarith

private lemma prod_orderEmbOfFin_eq {t : ℕ} (S : Finset (Fin t)) (f : Fin t → ℝ) :
    (∏ j : Fin S.card, f (S.orderEmbOfFin rfl j)) = ∏ i ∈ S, f i := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext; simp
  conv_rhs => rw [← hmap, Finset.prod_map]
  rfl

private lemma thirty_pow_mul_prod_subfinset_le {t : ℕ} (S : Finset (Fin t)) {A : Fin t → ℝ}
    (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    (30 : ℝ) ^ (S.card + 4) * (∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)) ≤
      (30 : ℝ) ^ (t + 4) * ∏ i : Fin t, A i := by
  rw [prod_orderEmbOfFin_eq]
  have hA_pos : ∀ i : Fin t, 0 ≤ A i := fun i ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have hcard : S.card + Sᶜ.card + 4 = t + 4 := by
    have hc : S.card + Sᶜ.card = t := by simp
    omega
  have hsplit_prod : (∏ i : Fin t, A i) = (∏ i ∈ S, A i) * ∏ i ∈ Sᶜ, A i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), Finset.sdiff_eq_inter_compl,
      Finset.univ_inter, mul_comm]
  have hcompl_ge_one : 1 ≤ (30 : ℝ) ^ Sᶜ.card * ∏ i ∈ Sᶜ, A i := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const_one (s := Sᶜ)]
    gcongr with i
    linarith [hA i]
  have hpow : (30 : ℝ) ^ (t + 4) = (30 : ℝ) ^ (S.card + 4) * (30 : ℝ) ^ Sᶜ.card := by
    rw [← hcard, add_right_comm, pow_add]
  have hbase_nn : 0 ≤ (30 : ℝ) ^ (S.card + 4) * ∏ i ∈ S, A i :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hA_pos i)
  calc (30 : ℝ) ^ (S.card + 4) * ∏ i ∈ S, A i
      = ((30 : ℝ) ^ (S.card + 4) * ∏ i ∈ S, A i) * 1 := (mul_one _).symm
    _ ≤ ((30 : ℝ) ^ (S.card + 4) * ∏ i ∈ S, A i) * ((30 : ℝ) ^ Sᶜ.card * ∏ i ∈ Sᶜ, A i) :=
        mul_le_mul_of_nonneg_left hcompl_ge_one hbase_nn
    _ = (30 : ℝ) ^ (t + 4) * ∏ i : Fin t, A i := by rw [hpow, hsplit_prod]; ring

private lemma complexMatveevLowerBoundRHS_subfinset_le {t D : ℕ} (hD : 1 ≤ D) {B : ℝ}
    (hB : 1 ≤ B) {S : Finset (Fin t)} (hS : 1 ≤ S.card) {A : Fin t → ℝ}
    (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    complexMatveevLowerBoundRHS S.card D B (fun j ↦ A (S.orderEmbOfFin rfl j)) ≤
      complexMatveevLowerBoundRHS t D B A := by
  rw [complexMatveevLowerBoundRHS_def, complexMatveevLowerBoundRHS_def,
    complexMatveevConst_def, complexMatveevConst_def]
  have hScard_le : S.card ≤ t := by simpa using S.card_le_univ
  have hrpow : ((S.card + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num)
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hlogD : 0 ≤ Real.log (Real.exp 1 * (D : ℝ)) :=
    Real.log_nonneg (by nlinarith [Real.exp_one_gt_d9])
  have hS1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hS
  have hlogS : 0 < Real.exp 1 * (S.card : ℝ) := by positivity [Real.exp_pos 1]
  have hloget : Real.log (Real.exp 1 * (S.card : ℝ)) ≤ Real.log (Real.exp 1 * (t : ℝ)) :=
    Real.log_le_log hlogS (by gcongr)
  have hlog_sub : Real.log (Real.exp 1 * (S.card : ℝ)) + Real.log B ≤
      Real.log (Real.exp 1 * (t : ℝ)) + Real.log B := by linarith
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (S.card : ℝ)) + Real.log B := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 * (S.card : ℝ) := by nlinarith [Real.exp_one_gt_d9]
    exact add_nonneg (Real.log_nonneg h1) (Real.log_nonneg hB)
  have hthirty :
      3 * 30 ^ (S.card + 4) * ∏ j : Fin S.card, A (S.orderEmbOfFin rfl j) ≤
        3 * 30 ^ (t + 4) * ∏ i : Fin t, A i := by
    linarith [thirty_pow_mul_prod_subfinset_le S hA]
  have hA_pos : ∀ i : Fin t, 0 ≤ A i := fun i ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have hmain :
      (3 * 30 ^ (S.card + 4) * ∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)) *
          ((S.card + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) *
          (Real.log (Real.exp 1 * (S.card : ℝ)) + Real.log B) ≤
        (3 * 30 ^ (t + 4) * ∏ i : Fin t, A i) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) := by
    have hstep1 :
        (3 * 30 ^ (S.card + 4) * ∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)) *
            ((S.card + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) ≤
          (3 * 30 ^ (t + 4) * ∏ i : Fin t, A i) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) :=
      mul_le_mul hthirty hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hA_pos i))
    exact mul_le_mul hstep1 hlog_sub hlog_nn
      (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hA_pos i))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hK : 0 ≤ (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)) := by positivity
  calc 3 * 30 ^ (S.card + 4) * ((S.card + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * (S.card : ℝ)) + Real.log B) *
          ∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)
      = ((3 * 30 ^ (S.card + 4) * ∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)) *
            ((S.card + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) *
            (Real.log (Real.exp 1 * (S.card : ℝ)) + Real.log B)) *
          ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) := by ring
    _ ≤ ((3 * 30 ^ (t + 4) * ∏ i : Fin t, A i) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) *
            (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B)) *
          ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) :=
        mul_le_mul_of_nonneg_right hmain hK
    _ = 3 * 30 ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 *
          Real.log (Real.exp 1 * (D : ℝ)) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) * ∏ i : Fin t, A i := by ring

/-- **Support-reduced general Matveev bound**: `PaperLib.NumberField.complexMatveev_linearForm_log`
extends to arbitrary integer tuples `b : Fin t → ℤ` (dropping `b i ≠ 0` and `1 ≤ t`) whenever
`(∏ i, α i ^ b i) - 1 ≠ 0`, by restricting to the nonempty support $S = \{i \mid b_i \ne 0\}$. -/
@[megatheorem_corollary]
theorem complexMatveev_linearForm_log_of_ne_zero
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {t : ℕ} (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hα : ∀ i : Fin t, α i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t, complexMatveevHeight (Module.finrank ℚ L) σ (α i) ≤ A i) :
    -complexMatveevLowerBoundRHS t (Module.finrank ℚ L) B A <
      Real.log ‖σ ((∏ i, α i ^ b i) - 1)‖ := by
  let S : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ b i ≠ 0
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS_empty
    refine hΛ ?_
    rw [sub_eq_zero]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hb0 : b i = 0 := by
      by_contra hbi
      exact Finset.notMem_empty i (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
    simp [hb0]
  have hS_card : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
  obtain ⟨i₀, hi₀⟩ := hS_nonempty
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp hi₀).2 :
      (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  let α' : Fin S.card → L := fun j ↦ α (S.orderEmbOfFin rfl j)
  let b' : Fin S.card → ℤ := fun j ↦ b (S.orderEmbOfFin rfl j)
  let A' : Fin S.card → ℝ := fun j ↦ A (S.orderEmbOfFin rfl j)
  have hprod_eq : (∏ j : Fin S.card, α' j ^ b' j) - 1 = (∏ i : Fin t, α i ^ b i) - 1 := by
    congr 1
    have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext; simp
    change (∏ j : Fin S.card, (fun i ↦ α i ^ b i) (S.orderEmbOfFin rfl j)) = _
    have hs : (∏ j : Fin S.card, (fun i ↦ α i ^ b i) (S.orderEmbOfFin rfl j)) =
        ∏ i ∈ S, α i ^ b i := by
      conv_rhs => rw [← hmap, Finset.prod_map]
      rfl
    rw [hs]
    refine Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hb0 : b i = 0 := by
      by_contra hbi
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
    simp [hb0]
  have hb'_ne : ∀ j : Fin S.card, b' j ≠ 0 := fun j ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  have hres := complexMatveev_linearForm_log σ hS_card α' b' B A'
    (fun j ↦ hα _) hb'_ne (hprod_eq.symm ▸ hΛ) (fun j ↦ hB _) (fun j ↦ hA _)
  rw [hprod_eq] at hres
  have hA16 : ∀ i : Fin t, 0.16 ≤ A i := fun i ↦
    (zero_point_one_six_le_complexMatveevHeight _ _ _).trans (hA i)
  linarith [complexMatveevLowerBoundRHS_subfinset_le (Module.finrank_pos (R := ℚ) (M := L))
    h1B hS_card hA16]

/-- Predicate form of `PaperLib.NumberField.complexMatveev_linearForm_log_of_ne_zero`. -/
@[megatheorem_corollary]
theorem satisfiesComplexMatveevBound_of_ne_zero
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {t : ℕ} (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hα : ∀ i : Fin t, α i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t, complexMatveevHeight (Module.finrank ℚ L) σ (α i) ≤ A i) :
    SatisfiesComplexMatveevBound t (Module.finrank ℚ L) σ α b B A :=
  complexMatveev_linearForm_log_of_ne_zero σ α b B A hα hΛ hB hA

/-- **Infinite-place general Matveev bound**: for any infinite place `w : InfinitePlace L` (`real`
or `complex`), any `α : Fin t → L` with `α i ≠ 0`, and any `b : Fin t → ℤ` with
`Λ = (∏ i, α i ^ b i) - 1 ≠ 0` and `|b i| ≤ B`,
$-M_{\mathbb{C}}(t, D, B, h''_{D, w.\mathrm{embedding}}(\alpha)) < \log (w \Lambda)$. -/
@[megatheorem_corollary]
theorem complexMatveev_infinitePlace_linearForm_log
    {L : Type*} [Field L] [NumberField L] (w : InfinitePlace L)
    {t : ℕ} (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ)
    (hα : ∀ i : Fin t, α i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B) :
    -complexMatveevLowerBoundRHS t (Module.finrank ℚ L) B
        (fun i ↦ complexMatveevHeight (Module.finrank ℚ L) w.embedding (α i)) <
      Real.log (w ((∏ i, α i ^ b i) - 1)) := by
  have hw : w ((∏ i, α i ^ b i) - 1) = ‖w.embedding ((∏ i, α i ^ b i) - 1)‖ :=
    (w.norm_embedding_eq _).symm
  rw [hw]
  exact complexMatveev_linearForm_log_of_ne_zero w.embedding α b B _ hα hΛ hB fun _ ↦ le_rfl

/-- **Normalized archimedean inverse bound**: at every infinite place `w : InfinitePlace L` with
local multiplicity `w.mult ∈ {1, 2}`, for nonzero `α : Fin t → L` and `b : Fin t → ℤ` with
`Λ = (∏ i, α i ^ b i) - 1 ≠ 0` and `|(b i : ℝ)| ≤ B`,
\[
  \log \bigl(w(\Lambda^{-1})^{w.\mathrm{mult}}\bigr)
  \le 6 \cdot 30^{t+4} (t+1)^{5.5} D^{t+2} \log(e D) \bigl(\log(e t) + \log B\bigr)
      \prod_{i=1}^t \sqrt{h(\alpha_i)^2 + \pi^2 / D^2}.
\] -/
@[megatheorem_corollary]
theorem log_pow_infinitePlace_inv_le_of_complexMatveev
    {L : Type*} [Field L] [NumberField L] (w : InfinitePlace L)
    {t : ℕ} (α : Fin t → L) (b : Fin t → ℤ) (B : ℝ)
    (hα : ∀ i : Fin t, α i ≠ 0)
    (hΛ : (∏ i, α i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B) :
    Real.log (w ((∏ i, α i ^ b i) - 1)⁻¹ ^ w.mult) ≤
      6 * 30 ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) *
          (Module.finrank ℚ L : ℝ) ^ (t + 2) *
          Real.log (Real.exp 1 * (Module.finrank ℚ L : ℝ)) *
          (∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 +
            Real.pi ^ 2 / (Module.finrank ℚ L : ℝ) ^ 2)) *
          (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) := by
  set D : ℕ := Module.finrank ℚ L
  set Λ : L := (∏ i, α i ^ b i) - 1
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    subst this
    apply hΛ
    dsimp only [Λ]
    rw [Fin.prod_univ_zero, sub_self]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, b i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hΛ
    rw [sub_eq_zero]
    exact Finset.prod_eq_one fun i _ ↦ by simp [h0 i]
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  have hlogB_nn : 0 ≤ Real.log (Real.exp 1 * (t : ℝ)) + Real.log B := by
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
    have h1 : (1 : ℝ) ≤ Real.exp 1 * (t : ℝ) := by nlinarith [Real.exp_one_gt_d9]
    exact add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h1B)
  have hD : 1 ≤ D := Module.finrank_pos
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlogD_pos : 0 < Real.log (Real.exp 1 * (D : ℝ)) := by
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
    exact Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  have hsqrt_pos : ∀ i : Fin t,
      0 < Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) := fun i ↦
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hD_pos)))
  have hprod_sqrt_nn : 0 ≤ ∏ i : Fin t,
      Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) :=
    Finset.prod_nonneg fun i _ ↦ (hsqrt_pos i).le
  have hinv_eq : Real.log (w Λ⁻¹ ^ w.mult) = (w.mult : ℝ) * (-Real.log (w Λ)) := by
    rw [Real.log_pow, map_inv₀, Real.log_inv, mul_neg]
  rw [hinv_eq]
  rcases le_or_gt 0 (Real.log (w Λ)) with hpos | hneg
  · have hle0 : (w.mult : ℝ) * (-Real.log (w Λ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hpos)
    exact hle0.trans (by positivity)
  · have hw_mult : (w.mult : ℝ) ≤ 2 := by
      rcases w.isReal_or_isComplex with hr | hc
      · rw [hr.mult_eq_one]; norm_num
      · rw [hc.mult_eq_two]; norm_num
    have hneg_pos : 0 < -Real.log (w Λ) := neg_pos.mpr hneg
    have hmat := complexMatveev_infinitePlace_linearForm_log w α b B hα hΛ hB
    have hprod_le :
        (∏ i, complexMatveevHeight D w.embedding (α i)) ≤
          (D : ℝ) ^ t *
            ∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) := by
      calc (∏ i, complexMatveevHeight D w.embedding (α i))
          ≤ ∏ i, ((D : ℝ) *
              Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2)) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ (complexMatveevHeight_pos D w.embedding (α i)).le)
              (fun i _ ↦ complexMatveevHeight_le_finrank_mul_sqrt w.embedding (α i))
        _ = (D : ℝ) ^ t *
              ∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2c : 2 * complexMatveevConst t D *
        ((D : ℝ) ^ t *
          ∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2)) =
        6 * 30 ^ (t + 4) * ((t + 1 : ℕ) : ℝ) ^ (5.5 : ℝ) * (D : ℝ) ^ (t + 2) *
          Real.log (Real.exp 1 * (D : ℝ)) *
          ∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2) := by
      rw [complexMatveevConst_def, show t + 2 = 2 + t by omega, pow_add]
      ring
    calc (w.mult : ℝ) * (-Real.log (w Λ))
        ≤ 2 * (-Real.log (w Λ)) := mul_le_mul_of_nonneg_right hw_mult hneg_pos.le
      _ ≤ 2 * complexMatveevLowerBoundRHS t D B
            (fun i ↦ complexMatveevHeight D w.embedding (α i)) := by
          linarith
      _ = 2 * complexMatveevConst t D *
            (∏ i, complexMatveevHeight D w.embedding (α i)) *
            (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) := by
          rw [complexMatveevLowerBoundRHS_def]; ring
      _ ≤ 2 * complexMatveevConst t D *
            ((D : ℝ) ^ t *
              ∏ i, Real.sqrt (absLogHeight₁ (α i) ^ 2 + Real.pi ^ 2 / (D : ℝ) ^ 2)) *
            (Real.log (Real.exp 1 * (t : ℝ)) + Real.log B) := by
          have hhc := (complexMatveevConst_pos t hD).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hlogB_nn
      _ = _ := by
          rw [h2c]

end PaperLib.NumberField

end
