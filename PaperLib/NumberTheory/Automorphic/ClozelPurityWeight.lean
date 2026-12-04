module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField

/-!
# Clozel's Purity Lemma, Archimedean $C$-Algebraic Weights, and CM Unit Rigidity

Formalizes the archimedean and global unit-group foundations of Clozel's purity theorem for
regular algebraic cuspidal automorphic parameters on $\mathrm{GL}_n$ over totally real and CM
number fields, following L. Clozel (1990), *Motifs et formes automorphes: applications du
principe de fonctorialité*, in *Automorphic Forms, Shimura Varieties, and L-Functions*, Vol. I
(Ann Arbor, 1988), Perspect. Math. 10, Academic Press, pp. 77–159 (Def. 3.12 and Lem. 4.9);
K. Buzzard and T. Gee (2014), *The conjectural connections between automorphic representations
and Galois representations*, LMS Lect. Note Ser. 414, Cambridge Univ. Press, pp. 135–187
(Sec. 2); and H. Jacquet and J. A. Shalika (1981), *On Euler products and the classification
of automorphic representations I*, Amer. J. Math. 103, pp. 499–558.

Covers: (1) $C$-algebraic Weil exponent pairs, integrality of total weight $p + q$, closure
operations, and diagonal matrix dilations on $\mathrm{GL}_n(\mathbb{C})$; (2) Dirichlet
unit-rank equality, unit norm-ratio rigidity, and log-lattice fullness forcing conjugate-pair
weight constancy over `NumberField` and `IsCMField`; (3) Jacquet–Shalika cuspidal strip bounds,
Clozel's purity theorem, contragredient and Rankin–Selberg purity, and weight-zero rigidity for
conjugate-self-dual parameters; (4) concrete `n = 2` and `n = 3` ground producers and cyclotomic
CM witnesses; and (5) Eisenstein boundary, non-algebraic, and split-real sharpness obstructions.

## Main declarations

- Section 1: `archHalfShift`, `archHalfShift_zero`, `archHalfShift_one`, `archHalfShift_two`,
  `archHalfShift_three`, `two_mul_archHalfShift`, `archHalfShift_add_self`,
  `archHalfShift_succ`, `IsCAlgebraic`, `isCAlgebraic_weight_formula`,
  `isCAlgebraic_int_weight`, `isCAlgebraic_diff_int`, `isCAlgebraic_one_iff`,
  `isCAlgebraic_swap`, `isCAlgebraic_neg`, `isCAlgebraic_int_shift`, `isCAlgebraic_add_conv`,
  `isCAlgebraic_tensor_odd`, `archDilation`, `archDilation_one`, `archDilation_pos`,
  `archDilation_mul`, `archDilation_rpow_inv`, `archDilation_zpow_pure`, `archDiagMat`,
  `archDiagMat_apply_diag`, `archDiagMat_apply_off`, `archDiagMat_one`, `archDiagMat_mul`,
  `archDiagMat_trace`, `archDiagMat_det`, `archDiagMat_det_rpow`, `archDiagMat_trace_pure`
- Section 2: `HasRealSig`, `HasComplexSig`, `real_sig_places_and_finrank`,
  `complex_sig_places_and_finrank`, `cm_dirichlet_unit_rank`, `cm_modTorsion_finrank_eq`,
  `isCMField_sig_and_rank`, `pow_eq_imp_eq_of_pos`, `cm_norm_power_log_eq`,
  `unit_embed_norm_pos`, `cm_unit_norm_rigidity`, `dirichlet_log_orthog_const`,
  `dirichlet_unit_weight_const`, `totallyComplex_weight_sum_const`,
  `cm_real_units_weight_sum_const`
- Section 3: `ArchimedeanParam`, `weightAt`, `weightAt_apply`, `traceWeight`,
  `traceWeight_apply`, `paramDiagMat`, `dualParam`, `dualParam_weightAt`, `tensorParam`,
  `tensorParam_weightAt`, `IsInvolutiveCM`, `IsConjSymmetric`, `InCuspidalStrip`,
  `InClosedStrip`, `IsClozelPure`, `IsConjDual`, `int_eq_of_rat_abs_sub_lt_one`,
  `inCuspidalStrip_iff_half`, `inClosedStrip_of_cuspidal`, `clozel_purity_central`,
  `clozel_pure_unique`, `clozel_purity_theorem`, `clozel_pure_place_transfer`,
  `clozel_pure_traceWeight`, `clozel_pure_eq_centralWeight`, `clozel_pure_paramDiagMat`,
  `clozel_pure_trace_and_det`, `dualParam_conjSymmetric`, `dualParam_cuspidalStrip`,
  `dualParam_clozelPure`, `tensorParam_clozelPure`, `tensorParam_cuspidalStrip`,
  `tensorParam_conjSymmetric_odd`, `conjDual_traceWeight_neg`,
  `conjDual_centralWeight_zero`, `conjDual_clozelPure_zero`
- Section 4: `instCycFourExt`, `instCycFiveExt`, `instCycFourCM`, `instCycFiveCM`,
  `bianchiWeightTwo`, `bianchi_involutive_cm`, `bianchi_cAlgebraic_zero`,
  `bianchiWeightTwo_conjSymmetric`, `bianchiWeightTwo_cuspidalStrip`,
  `bianchiWeightTwo_closedStrip`, `bianchiWeightTwo_clozelPure`,
  `bianchiWeightTwo_nonconstant`, `bianchiWeightTwo_diagMat_two`, `unitaryThreePure`,
  `unitary_involutive_cm`, `unitary_cAlgebraic_zero`, `unitaryThreePure_conjSymmetric`,
  `unitaryThreePure_cuspidalStrip`, `unitaryThreePure_conjDual`,
  `unitaryThreePure_clozelPure`, `unitaryThreePure_nonconstant`,
  `unitaryThreePure_diagMat_three`, `rat_hasRealSig`, `rat_units_rank_zero`,
  `gaussian_hasComplexSig`, `gaussian_cm_unit_rank`, `cycFive_hasComplexSig`,
  `cycFiveReal_hasRealSig`, `cycFive_cm_unit_rank`
- Section 5: `eisensteinTwoParam`, `eisenstein_conjSymmetric`, `eisenstein_closedStrip`,
  `eisenstein_strip_obstruction`, `eisenstein_purity_obstruction`, `nonAlgebraicParam`,
  `nonAlgebraic_cuspidalStrip`, `nonAlgebraic_not_cAlgebraic`,
  `nonAlgebraic_purity_obstruction`, `split_real_rank_obstruction`, `real_unit_exp_skew`,
  `skewRealParam`, `skewReal_involutive_and_alg`, `skewReal_purity_obstruction`
-/

@[expose] public section

namespace NumberTheory.Automorphic.ClozelPurityWeight

open Module NumberField NumberField.InfinitePlace

/-! ### Section 1: Archimedean Weil-group $C$-algebraic parameters on $\mathrm{GL}_n(\mathbb{C})$ -/

/-- Half-sum shift `(n - 1) / 2` in `ℚ` on $\mathrm{GL}_n$ (Clozel 1990, Def. 3.12). -/
def archHalfShift (n : ℕ) : ℚ := ((n : ℚ) - 1) / 2
/-- At `n = 0`, `archHalfShift 0 = -1 / 2`. -/
@[scoped simp] theorem archHalfShift_zero : archHalfShift 0 = -(1 / 2) := by
  norm_num [archHalfShift]
/-- At rank `n = 1` ($\mathrm{GL}_1$), the half-integer shift vanishes. -/
@[scoped simp] theorem archHalfShift_one : archHalfShift 1 = 0 := by norm_num [archHalfShift]
/-- At rank `n = 2` ($\mathrm{GL}_2$), the half-integer shift equals `1 / 2`. -/
@[scoped simp] theorem archHalfShift_two : archHalfShift 2 = 1 / 2 := by norm_num [archHalfShift]
/-- At rank `n = 3` ($\mathrm{GL}_3$), the half-integer shift equals `1`. -/
@[scoped simp] theorem archHalfShift_three : archHalfShift 3 = 1 := by norm_num [archHalfShift]
/-- Twice `archHalfShift n` recovers `(n : ℚ) - 1`. -/
theorem two_mul_archHalfShift (n : ℕ) : 2 * archHalfShift n = (n : ℚ) - 1 := by
  unfold archHalfShift
  ring
/-- Adding `archHalfShift n` to itself yields `(n : ℚ) - 1`. -/
theorem archHalfShift_add_self (n : ℕ) : archHalfShift n + archHalfShift n = (n : ℚ) - 1 := by
  unfold archHalfShift
  ring
/-- Stepping from rank `n` to `n + 1` increments `archHalfShift` by `1 / 2`. -/
theorem archHalfShift_succ (n : ℕ) : archHalfShift (n + 1) = archHalfShift n + 1 / 2 := by
  unfold archHalfShift
  push_cast
  ring
/-- Clozel's $C$-algebraicity predicate: `p, q ∈ ℤ + (n - 1) / 2` (Clozel 1990, Def. 3.12). -/
def IsCAlgebraic (n : ℕ) (p q : ℚ) : Prop :=
  ∃ a b : ℤ, p = (a : ℚ) + archHalfShift n ∧ q = (b : ℚ) + archHalfShift n
/-- Integer formula `a + b + (n - 1)` for `p + q` of a $C$-algebraic pair. -/
theorem isCAlgebraic_weight_formula {n : ℕ} {p q : ℚ} {a b : ℤ}
    (hp : p = (a : ℚ) + archHalfShift n) (hq : q = (b : ℚ) + archHalfShift n) :
    p + q = ((a + b + ((n : ℤ) - 1) : ℤ) : ℚ) := by
  rw [hp, hq]
  unfold archHalfShift
  push_cast
  ring
/-- **Integrality of Total Archimedean Weight**: `IsCAlgebraic n p q` implies `p + q ∈ ℤ`. -/
theorem isCAlgebraic_int_weight {n : ℕ} {p q : ℚ} (h : IsCAlgebraic n p q) :
    ∃ w : ℤ, p + q = (w : ℚ) := by
  rcases h with ⟨a, b, hp, hq⟩
  exact ⟨a + b + ((n : ℤ) - 1), isCAlgebraic_weight_formula hp hq⟩
/-- For every $C$-algebraic pair `(p, q)`, the Hodge difference `p - q` lies in `ℤ`. -/
theorem isCAlgebraic_diff_int {n : ℕ} {p q : ℚ} (h : IsCAlgebraic n p q) :
    ∃ k : ℤ, p - q = (k : ℚ) := by
  rcases h with ⟨a, b, hp, hq⟩
  refine ⟨a - b, ?_⟩
  rw [hp, hq]
  push_cast
  ring
/-- At rank `n = 1`, $C$-algebraicity is equivalent to integrality of both `p` and `q`. -/
theorem isCAlgebraic_one_iff (p q : ℚ) :
    IsCAlgebraic 1 p q ↔ ∃ a b : ℤ, p = (a : ℚ) ∧ q = (b : ℚ) := by
  unfold IsCAlgebraic
  simp only [archHalfShift_one, add_zero]
/-- $C$-algebraicity is preserved under complex-conjugate swapping `(p, q) ↦ (q, p)`. -/
theorem isCAlgebraic_swap {n : ℕ} {p q : ℚ} (h : IsCAlgebraic n p q) : IsCAlgebraic n q p := by
  rcases h with ⟨a, b, hp, hq⟩
  exact ⟨b, a, hq, hp⟩
/-- $C$-algebraicity at rank `n` is preserved under negation `(p, q) ↦ (-p, -q)`. -/
theorem isCAlgebraic_neg {n : ℕ} {p q : ℚ} (h : IsCAlgebraic n p q) :
    IsCAlgebraic n (-p) (-q) := by
  rcases h with ⟨a, b, hp, hq⟩
  refine ⟨-a - ((n : ℤ) - 1), -b - ((n : ℤ) - 1), ?_, ?_⟩
  · rw [hp]
    unfold archHalfShift
    push_cast
    ring
  · rw [hq]
    unfold archHalfShift
    push_cast
    ring
/-- Twisting a $C$-algebraic pair by integers `(c, d)` preserves $C$-algebraicity. -/
theorem isCAlgebraic_int_shift {n : ℕ} {p q : ℚ} (h : IsCAlgebraic n p q) (c d : ℤ) :
    IsCAlgebraic n (p + (c : ℚ)) (q + (d : ℚ)) := by
  rcases h with ⟨a, b, hp, hq⟩
  refine ⟨a + c, b + d, ?_, ?_⟩
  · rw [hp]
    push_cast
    ring
  · rw [hq]
    push_cast
    ring
/-- Additive convolution of $C$-algebraic pairs (`m, n ≥ 1`) at rank `m + n - 1`. -/
theorem isCAlgebraic_add_conv {m n : ℕ} {p₁ q₁ p₂ q₂ : ℚ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h₁ : IsCAlgebraic m p₁ q₁) (h₂ : IsCAlgebraic n p₂ q₂) :
    1 ≤ m + n - 1 ∧ IsCAlgebraic (m + n - 1) (p₁ + p₂) (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hp₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hp₂, hq₂⟩
  have hmn : 1 ≤ m + n := Nat.le_add_right_of_le hm
  have hpos : 1 ≤ m + n - 1 := by omega
  have hcast : ((m + n - 1 : ℕ) : ℚ) = (m : ℚ) + (n : ℚ) - 1 := by
    rw [Nat.cast_sub hmn, Nat.cast_add, Nat.cast_one]
  refine ⟨hpos, a₁ + a₂, b₁ + b₂, ?_, ?_⟩
  · rw [hp₁, hp₂]
    unfold archHalfShift
    rw [hcast]
    push_cast
    ring
  · rw [hq₁, hq₂]
    unfold archHalfShift
    rw [hcast]
    push_cast
    ring
/-- Rankin–Selberg convolution at odd rank `m` is $C$-algebraic at rank `m * n`. -/
theorem isCAlgebraic_tensor_odd {m n : ℕ} {p₁ q₁ p₂ q₂ : ℚ}
    (hm : Odd m) (h₁ : IsCAlgebraic m p₁ q₁) (h₂ : IsCAlgebraic n p₂ q₂) :
    IsCAlgebraic (m * n) (p₁ + p₂) (q₁ + q₂) := by
  rcases hm with ⟨k, rfl⟩
  rcases h₁ with ⟨a₁, b₁, hp₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hp₂, hq₂⟩
  refine ⟨a₁ + a₂ + (k : ℤ) - (k : ℤ) * (n : ℤ), b₁ + b₂ + (k : ℤ) - (k : ℤ) * (n : ℤ), ?_, ?_⟩
  · rw [hp₁, hp₂]
    unfold archHalfShift
    push_cast
    ring
  · rw [hq₁, hq₂]
    unfold archHalfShift
    push_cast
    ring
/-- Real dilation factor `r ^ (-(p + q))` of $\chi_{p, q}$ on `r > 0`. -/
noncomputable def archDilation (p q : ℚ) (r : ℝ) : ℝ := r ^ (-((p + q : ℚ) : ℝ))
/-- At `r = 1`, the real archimedean dilation equals `1`. -/
@[scoped simp] theorem archDilation_one (p q : ℚ) : archDilation p q 1 = 1 := Real.one_rpow _
/-- For every `0 < r`, `archDilation p q r` is strictly positive. -/
theorem archDilation_pos (p q : ℚ) (r : ℝ) (hr : 0 < r) : 0 < archDilation p q r :=
  Real.rpow_pos_of_pos hr _
/-- Multiplicativity of `archDilation p q` on positive real dilations `r, s > 0`. -/
theorem archDilation_mul (p q : ℚ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    archDilation p q (r * s) = archDilation p q r * archDilation p q s :=
  Real.mul_rpow hr.le hs.le
/-- Multiplicative inverse identity `archDilation p q r * archDilation p q (r⁻¹) = 1` (`0 < r`). -/
theorem archDilation_rpow_inv (p q : ℚ) (r : ℝ) (hr : 0 < r) :
    archDilation p q r * archDilation p q r⁻¹ = 1 := by
  rw [← archDilation_mul p q r r⁻¹ hr (inv_pos.mpr hr), mul_inv_cancel₀ hr.ne', archDilation_one]
/-- When `p + q = w` (`w : ℤ`) and `0 < r`, `archDilation p q r` equals `r ^ (-w)`. -/
theorem archDilation_zpow_pure {p q : ℚ} {w : ℤ} (hw : p + q = (w : ℚ)) (r : ℝ) (hr : 0 < r) :
    archDilation p q r = r ^ (-w) := by
  unfold archDilation
  rw [Real.rpow_def_of_pos hr, hw, Rat.cast_intCast, ← Int.cast_neg, ← Real.rpow_def_of_pos hr,
    Real.rpow_intCast]
/-- Diagonal $n \times n$ complex archimedean dilation matrix on $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def archDiagMat {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun j => ((archDilation (p j) (q j) r : ℝ) : ℂ))
/-- Diagonal entry `(j, j)` of `archDiagMat p q r`. -/
@[scoped simp] theorem archDiagMat_apply_diag {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) (j : Fin n) :
    archDiagMat p q r j j = ((archDilation (p j) (q j) r : ℝ) : ℂ) := Matrix.diagonal_apply_eq _ j
/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `archDiagMat p q r` vanishes. -/
theorem archDiagMat_apply_off {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) {i j : Fin n} (hij : i ≠ j) :
    archDiagMat p q r i j = 0 := Matrix.diagonal_apply_ne _ hij
/-- At `r = 1`, `archDiagMat p q 1` is the $n \times n$ identity matrix. -/
@[scoped simp] theorem archDiagMat_one {n : ℕ} (p q : Fin n → ℚ) : archDiagMat p q 1 = 1 := by
  simp only [archDiagMat, archDilation_one, Complex.ofReal_one, Matrix.diagonal_one]
/-- Multiplicative homomorphism law for `archDiagMat p q` on positive real dilations `r, s > 0`. -/
theorem archDiagMat_mul {n : ℕ} (p q : Fin n → ℚ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    archDiagMat p q (r * s) = archDiagMat p q r * archDiagMat p q s := by
  unfold archDiagMat
  rw [Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  rw [archDilation_mul (p j) (q j) r s hr hs, Complex.ofReal_mul]
/-- Trace of `archDiagMat p q r` as the sum of the $n$ spectral dilation factors. -/
theorem archDiagMat_trace {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) :
    Matrix.trace (archDiagMat p q r) = ∑ j : Fin n, ((archDilation (p j) (q j) r : ℝ) : ℂ) :=
  Matrix.trace_diagonal _
/-- Determinant of `archDiagMat p q r` as the product of the $n$ spectral dilation factors. -/
theorem archDiagMat_det {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) :
    Matrix.det (archDiagMat p q r) = ∏ j : Fin n, ((archDilation (p j) (q j) r : ℝ) : ℂ) :=
  Matrix.det_diagonal
/-- For `0 < r`, `det (archDiagMat p q r) = r ^ (-(∑ j, (p j + q j)))`. -/
theorem archDiagMat_det_rpow {n : ℕ} (p q : Fin n → ℚ) (r : ℝ) (hr : 0 < r) :
    Matrix.det (archDiagMat p q r) =
      ((r ^ (-((∑ j : Fin n, (p j + q j) : ℚ) : ℝ)) : ℝ) : ℂ) := by
  rw [archDiagMat_det, ← Complex.ofReal_prod]
  refine congrArg Complex.ofReal ?_
  have hprod : ∏ j : Fin n, archDilation (p j) (q j) r =
        ∏ j : Fin n, Real.exp ((-((p j + q j : ℚ) : ℝ)) * Real.log r) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold archDilation
    rw [Real.rpow_def_of_pos hr, mul_comm]
  rw [hprod, ← Real.exp_sum, Real.rpow_def_of_pos hr]
  congr 1
  rw [Rat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm]
/-- Under `p j + q j = w` and `0 < r`, `trace (archDiagMat p q r) = n * r ^ (-w)`. -/
theorem archDiagMat_trace_pure {n : ℕ} (p q : Fin n → ℚ) (w : ℤ)
    (hpure : ∀ j : Fin n, p j + q j = (w : ℚ)) (r : ℝ) (hr : 0 < r) :
    Matrix.trace (archDiagMat p q r) = (n : ℂ) * ((r ^ (-w) : ℝ) : ℂ) := by
  rw [archDiagMat_trace]
  have hterm : ∀ j : Fin n, ((archDilation (p j) (q j) r : ℝ) : ℂ) = ((r ^ (-w) : ℝ) : ℂ) :=
    fun j => by rw [archDilation_zpow_pure (hpure j) r hr]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 2: Dirichlet unit-rank equality & log-unit balance on `[NumberField]` -/

/-- Totally real signature predicate: `nrComplexPlaces K = 0 ∧ nrRealPlaces K = d`. -/
def HasRealSig (K : Type*) [Field K] [NumberField K] (d : ℕ) : Prop :=
  nrComplexPlaces K = 0 ∧ nrRealPlaces K = d
/-- Totally complex signature predicate: `nrRealPlaces K = 0 ∧ nrComplexPlaces K = d`. -/
def HasComplexSig (K : Type*) [Field K] [NumberField K] (d : ℕ) : Prop :=
  nrRealPlaces K = 0 ∧ nrComplexPlaces K = d
/-- Totally real signature `d` implies `card (InfinitePlace F) = d` and `[F : ℚ] = d`. -/
theorem real_sig_places_and_finrank {F : Type*} [Field F] [NumberField F] {d : ℕ}
    (hF : HasRealSig F d) : Fintype.card (InfinitePlace F) = d ∧ finrank ℚ F = d := by
  rcases hF with ⟨hc, hr⟩
  have hcard := card_eq_nrRealPlaces_add_nrComplexPlaces F
  have hdeg := card_add_two_mul_card_eq_rank F
  rw [hc, hr] at hcard hdeg
  exact ⟨by omega, by omega⟩
/-- Totally complex signature `d` gives `card (InfinitePlace E) = d` and `[E : ℚ] = 2 * d`. -/
theorem complex_sig_places_and_finrank {E : Type*} [Field E] [NumberField E] {d : ℕ}
    (hE : HasComplexSig E d) : Fintype.card (InfinitePlace E) = d ∧ finrank ℚ E = 2 * d := by
  rcases hE with ⟨hr, hc⟩
  have hcard := card_eq_nrRealPlaces_add_nrComplexPlaces E
  have hdeg := card_add_two_mul_card_eq_rank E
  rw [hr, hc] at hcard hdeg
  exact ⟨by omega, by omega⟩
/-- **CM Dirichlet Unit-Rank Theorem**: `Units.rank E = Units.rank F = d - 1`. -/
theorem cm_dirichlet_unit_rank {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] {d : ℕ} (hd : 1 ≤ d)
    (hF : HasRealSig F d) (hE : HasComplexSig E d) :
    NumberField.Units.rank E = NumberField.Units.rank F ∧ NumberField.Units.rank F = d - 1 ∧
      NumberField.Units.rank F + 1 = d ∧ finrank ℚ E = 2 * finrank ℚ F := by
  obtain ⟨hcardF, hdegF⟩ := real_sig_places_and_finrank hF
  obtain ⟨hcardE, hdegE⟩ := complex_sig_places_and_finrank hE
  have hrankF : NumberField.Units.rank F = d - 1 := by rw [NumberField.Units.rank, hcardF]
  have hrankE : NumberField.Units.rank E = d - 1 := by rw [NumberField.Units.rank, hcardE]
  exact ⟨hrankE.trans hrankF.symm, hrankF, by omega, by omega⟩
/-- Equality of `ℤ`-ranks of `unitLattice E` and `unitLattice F` under matching `d`. -/
theorem cm_modTorsion_finrank_eq {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] {d : ℕ} (hF : HasRealSig F d) (hE : HasComplexSig E d) :
    finrank ℤ (NumberField.Units.unitLattice E) =
      finrank ℤ (NumberField.Units.unitLattice F) := by
  obtain ⟨hcardF, _⟩ := real_sig_places_and_finrank hF
  obtain ⟨hcardE, _⟩ := complex_sig_places_and_finrank hE
  rw [NumberField.Units.unitLattice_rank, NumberField.Units.unitLattice_rank,
    NumberField.Units.rank, NumberField.Units.rank, hcardE, hcardF]
/-- Every `IsCMField K` has `HasComplexSig K (nrRealPlaces K⁺)` and equal unit rank. -/
theorem isCMField_sig_and_rank (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    HasComplexSig K (nrRealPlaces (maximalRealSubfield K)) ∧
      NumberField.Units.rank K = NumberField.Units.rank (maximalRealSubfield K) := by
  refine ⟨⟨IsTotallyComplex.nrRealPlaces_eq_zero K, ?_⟩,
    (IsCMField.units_rank_eq_units_rank K).symm⟩
  have hcard := IsCMField.card_infinitePlace_eq_card_infinitePlace K
  have hc1 := card_eq_nrRealPlaces_add_nrComplexPlaces (maximalRealSubfield K)
  have hc2 := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have hz1 := IsTotallyReal.nrComplexPlaces_eq_zero (maximalRealSubfield K)
  have hz2 := IsTotallyComplex.nrRealPlaces_eq_zero K
  omega
/-- Positive real power injectivity: `r₁ ^ m = r₂ ^ m` (`m ≥ 1`, `r₁, r₂ > 0`) gives `r₁ = r₂`. -/
theorem pow_eq_imp_eq_of_pos (r₁ r₂ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hpow : r₁ ^ m = r₂ ^ m) : r₁ = r₂ :=
  (pow_left_inj₀ hr₁.le hr₂.le (by omega : m ≠ 0)).mp hpow
/-- Norm-power equality (`m ≥ 1`) implies `r₁ = r₂` and `Real.log r₁ = Real.log r₂`. -/
theorem cm_norm_power_log_eq (r₁ r₂ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hpow : r₁ ^ m = r₂ ^ m) :
    r₁ = r₂ ∧ Real.log r₁ = Real.log r₂ := by
  have heq : r₁ = r₂ := pow_eq_imp_eq_of_pos r₁ r₂ hm hr₁ hr₂ hpow
  exact ⟨heq, congrArg Real.log heq⟩
/-- Every integral unit `u ∈ (𝓞 E)ˣ` of a field `E` satisfies `0 < ‖τ u‖` at `τ : E →+* ℂ`. -/
theorem unit_embed_norm_pos {E : Type*} [Field E]
    (τ : E →+* ℂ) (u : (𝓞 E)ˣ) : 0 < ‖τ (u : E)‖ := by
  have hne : (u : E) ≠ 0 := NumberField.Units.coe_ne_zero u
  exact norm_pos_iff.mpr fun hz => hne (τ.injective (hz.trans (map_zero τ).symm))
/-- **CM Unit Norm Rigidity**: `c (u ^ m) = u ^ m` (`m ≥ 1`) forces `‖τ u‖ = ‖τ (c u)‖`. -/
theorem cm_unit_norm_rigidity {E : Type*} [Field E]
    (τ : E →+* ℂ) (c : E →+* E) {u : (𝓞 E)ˣ} {m : ℕ} (hm : 1 ≤ m)
    (hfix : c ((u : E) ^ m) = (u : E) ^ m) :
    0 < ‖τ (u : E)‖ ∧ 0 < ‖τ (c (u : E))‖ ∧ ‖τ (u : E)‖ = ‖τ (c (u : E))‖ := by
  have hpos1 : 0 < ‖τ (u : E)‖ := unit_embed_norm_pos τ u
  have hpos2 : 0 < ‖τ (c (u : E))‖ := unit_embed_norm_pos (τ.comp c) u
  have hpow : ‖τ (u : E)‖ ^ m = ‖τ (c (u : E))‖ ^ m := by
    calc
      ‖τ (u : E)‖ ^ m = ‖τ ((u : E) ^ m)‖ := by rw [map_pow, norm_pow]
      _ = ‖τ (c ((u : E) ^ m))‖ := by rw [hfix]
      _ = ‖τ (c (u : E) ^ m)‖ := by rw [map_pow c]
      _ = ‖τ (c (u : E))‖ ^ m := by rw [map_pow τ, norm_pow]
  exact ⟨hpos1, hpos2, pow_eq_imp_eq_of_pos _ _ hm hpos1 hpos2 hpow⟩

private theorem log_orthog_eq_w0 {F : Type*} [Field F] [NumberField F]
    (c : InfinitePlace F → ℝ)
    (horth : ∀ u : (𝓞 F)ˣ,
      ∑ v : InfinitePlace F, c v * ((v.mult : ℝ) * Real.log (v (u : F))) = 0)
    (v : InfinitePlace F) :
    c v = c (NumberField.Units.dirichletUnitTheorem.w₀ (K := F)) := by
  classical
  let w0 : InfinitePlace F := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  by_cases hv : v = w0
  · exact congrArg c hv
  · let L : NumberField.Units.dirichletUnitTheorem.logSpace F →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∑ w : {w : InfinitePlace F // w ≠ w0}, (c w.1 - c w0) * f w
        map_add' := fun f g => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring }
    have hker : ∀ g ∈ NumberField.Units.unitLattice F, L g = 0 := by
      rintro g ⟨u_add, _, rfl⟩
      let u : (𝓞 F)ˣ := Additive.toMul u_add
      have hu0 := horth u
      have hsplit : ∑ w : InfinitePlace F, c w * ((w.mult : ℝ) * Real.log (w (u : F))) =
            c w0 * ((w0.mult : ℝ) * Real.log (w0 (u : F))) +
              ∑ w : {w : InfinitePlace F // w ≠ w0},
                c w.1 * ((w.1.mult : ℝ) * Real.log (w.1 (u : F))) :=
        Fintype.sum_eq_add_sum_subtype_ne _ w0
      have hsum0 := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component (K := F) u
      have hw0 : (w0.mult : ℝ) * Real.log (w0 (u : F)) =
            - ∑ w : {w : InfinitePlace F // w ≠ w0},
                NumberField.Units.logEmbedding F (Additive.ofMul u) w := by linarith
      change ∑ w : {w : InfinitePlace F // w ≠ w0},
          (c w.1 - c w0) * (NumberField.Units.logEmbedding F (Additive.ofMul u) w) = 0
      have hcalc : ∑ w : {w : InfinitePlace F // w ≠ w0},
              (c w.1 - c w0) * (NumberField.Units.logEmbedding F (Additive.ofMul u) w) =
            ∑ w : InfinitePlace F, c w * ((w.mult : ℝ) * Real.log (w (u : F))) := by
        rw [hsplit, hw0]
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
        ring
      rw [hcalc, hu0]
    have hspan : Submodule.span ℝ (NumberField.Units.unitLattice F :
          Set (NumberField.Units.dirichletUnitTheorem.logSpace F)) ≤ LinearMap.ker L :=
      Submodule.span_le.mpr fun g hg => hker g hg
    rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top (K := F)] at hspan
    let ev : NumberField.Units.dirichletUnitTheorem.logSpace F :=
      fun w => if w.1 = v then 1 else 0
    have hev : L ev = c v - c w0 := by
      change ∑ w : {w : InfinitePlace F // w ≠ w0},
          (c w.1 - c w0) * (if w.1 = v then (1 : ℝ) else 0) = c v - c w0
      rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · intro b _ hne
        have hb : b.1 ≠ v := fun hbv => hne (Subtype.ext hbv)
        simp [hb]
      · exact fun habs => False.elim (habs (Finset.mem_univ _))
    have hzero : L ev = 0 := hspan (Submodule.mem_top : ev ∈ ⊤)
    linarith [hzero, hev]
/-- **Dirichlet Log Orthogonality**: vanishing of `c - c₀` on `logEmbedding F` gives `c = c₀`. -/
theorem dirichlet_log_orthog_const {F : Type*} [Field F] [NumberField F]
    [DecidableEq (InfinitePlace F)]
    (c : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀ (K := F)} → ℝ)
    (c₀ : ℝ)
    (horth : ∀ u : (𝓞 F)ˣ,
      ∑ w : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀ (K := F)},
        (c w - c₀) * NumberField.Units.logEmbedding F (Additive.ofMul u) w = 0) :
    ∀ w, c w = c₀ := by
  let w0 : InfinitePlace F := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  let cFull : InfinitePlace F → ℝ := fun v => if hv : v = w0 then c₀ else c ⟨v, hv⟩
  have hc0 : cFull w0 = c₀ := by
    dsimp [cFull]
    split_ifs with hv
    · rfl
    · exact False.elim (hv rfl)
  have hcw : ∀ w : {w : InfinitePlace F // w ≠ w0}, cFull w.1 = c w := by
    intro w
    dsimp [cFull]
    split_ifs with hv
    · exact False.elim (w.2 hv)
    · rfl
  have hfull : ∀ u : (𝓞 F)ˣ,
        ∑ v : InfinitePlace F, cFull v * ((v.mult : ℝ) * Real.log (v (u : F))) = 0 := by
    intro u
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w0, hc0]
    have hsum0 := NumberField.Units.sum_mult_mul_log u
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w0] at hsum0
    simp only [← NumberField.Units.dirichletUnitTheorem.logEmbedding_component] at hsum0
    have hw0 : (w0.mult : ℝ) * Real.log (w0 (u : F)) = - ∑ w : {w : InfinitePlace F // w ≠ w0},
              NumberField.Units.logEmbedding F (Additive.ofMul u) w := by linarith
    have hsub : ∑ w : {w : InfinitePlace F // w ≠ w0},
            cFull w.1 * ((w.1.mult : ℝ) * Real.log (w.1 (u : F))) =
          ∑ w : {w : InfinitePlace F // w ≠ w0},
            c w * NumberField.Units.logEmbedding F (Additive.ofMul u) w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hcw w, NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
    rw [hw0, hsub]
    have hu := horth u
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
    linarith
  intro w
  have hw := log_orthog_eq_w0 cFull hfull w.1
  rw [hcw w, hc0] at hw
  exact hw

private theorem real_eq_zero_of_exp_zmul_bdd {s B : ℝ}
    (hbdd : ∀ k : ℤ, Real.exp ((k : ℝ) * s) ≤ B) : s = 0 := by
  by_contra hs
  have hex : ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, Real.exp ((n : ℝ) * t) ≤ B := by
    rcases lt_or_gt_of_ne (Ne.symm hs) with hpos | hneg
    · exact ⟨s, hpos, fun n => by simpa using hbdd (n : ℤ)⟩
    · refine ⟨-s, neg_pos.mpr hneg, fun n => ?_⟩
      have h := hbdd (-(n : ℤ))
      have heq : ((-(n : ℤ) : ℤ) : ℝ) * s = (n : ℝ) * (-s) := by
        push_cast
        ring
      rwa [heq] at h
  rcases hex with ⟨t, ht, hnbdd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / t)
  have hgt : B < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
  linarith [Real.add_one_le_exp ((n : ℝ) * t), hnbdd n]
/-- **Dirichlet Unit Boundedness Rigidity**: bounded unit product forces `c v₁ = c v₂`. -/
theorem dirichlet_unit_weight_const {F : Type*} [Field F] [NumberField F]
    (c : InfinitePlace F → ℝ)
    (hbdd : ∃ B : ℝ, ∀ u : (𝓞 F)ˣ,
      ∏ v : InfinitePlace F, (v (u : F)) ^ (c v * (v.mult : ℝ)) ≤ B)
    (v₁ v₂ : InfinitePlace F) : c v₁ = c v₂ := by
  classical
  rcases hbdd with ⟨B, hB⟩
  have horth : ∀ u : (𝓞 F)ˣ,
        ∑ v : InfinitePlace F, c v * ((v.mult : ℝ) * Real.log (v (u : F))) = 0 := by
    intro u
    let S : ℝ := ∑ v : InfinitePlace F, c v * ((v.mult : ℝ) * Real.log (v (u : F)))
    refine real_eq_zero_of_exp_zmul_bdd (B := B) fun k => ?_
    have hprod := hB (u ^ k)
    have hexp : Real.exp ((k : ℝ) * S) =
          ∏ v : InfinitePlace F, (v ((u ^ k : (𝓞 F)ˣ) : F)) ^ (c v * (v.mult : ℝ)) := by
      have hterm : ∀ v : InfinitePlace F, (v ((u ^ k : (𝓞 F)ˣ) : F)) ^ (c v * (v.mult : ℝ)) =
              Real.exp ((k : ℝ) * (c v * ((v.mult : ℝ) * Real.log (v (u : F))))) := by
        intro v
        rw [Real.rpow_def_of_pos (NumberField.Units.pos_at_place (u ^ k) v)]
        congr 1
        let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
        have hcoe : algebraMap (𝓞 F) F ↑(u ^ k) = (algebraMap (𝓞 F) F ↑u) ^ k := by
          change ((Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ k) : Fˣ) : F) = (uF : F) ^ k
          rw [map_zpow, Units.val_zpow_eq_zpow_val]
        rw [hcoe, map_zpow₀, Real.log_zpow]
        ring
      simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]
      rfl
    rwa [hexp]
  exact (log_orthog_eq_w0 c horth v₁).trans (log_orthog_eq_w0 c horth v₂).symm

private theorem complex_place_fiber {E : Type*} [Field E] [NumberField E]
    [DecidableEq (InfinitePlace E)] [DecidableEq (E →+* ℂ)] (w : InfinitePlace E) :
    Finset.univ.filter (fun φ : E →+* ℂ => InfinitePlace.mk φ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  nth_rw 1 [← mk_embedding w]
  rw [mk_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [← h, (ComplexEmbedding.involutive_conjugate E) φ])
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ((ComplexEmbedding.involutive_conjugate E) w.embedding)

private theorem prod_embeddings_as_places {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] (wt : (E →+* ℂ) → ℝ) (x : E) (hx : x ≠ 0) :
    ∏ φ : (E →+* ℂ), ‖φ x‖ ^ (wt φ) = ∏ w : InfinitePlace E,
        (w x) ^ (((wt w.embedding + wt (ComplexEmbedding.conjugate w.embedding)) / 2) *
          (w.mult : ℝ)) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : E →+* ℂ => ‖φ x‖ ^ (wt φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [complex_place_fiber w]
  have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun heq =>
    IsTotallyComplex.complexEmbedding_not_isReal w.embedding
      (ComplexEmbedding.isReal_iff.mpr heq.symm)
  rw [Finset.prod_pair hne, norm_embedding_eq w x]
  have h2 : ‖ComplexEmbedding.conjugate w.embedding x‖ = w x := by
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, norm_embedding_eq]
  have hmult : (w.mult : ℝ) = 2 := by
    rw [IsTotallyComplex.mult_eq w]
    norm_num
  rw [h2, ← Real.rpow_add (InfinitePlace.pos_iff.mpr hx), hmult]
  congr 1
  ring
/-- **Totally Complex Weight Constancy**: bounded unit product fixes `wt φ + wt (conj φ)`. -/
theorem totallyComplex_weight_sum_const {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    (wt : (E →+* ℂ) → ℝ)
    (hbdd : ∃ B : ℝ, ∀ u : (𝓞 E)ˣ, ∏ φ : (E →+* ℂ), ‖φ (u : E)‖ ^ (wt φ) ≤ B)
    (φ ψ : E →+* ℂ) :
    wt φ + wt (ComplexEmbedding.conjugate φ) = wt ψ + wt (ComplexEmbedding.conjugate ψ) := by
  let c : InfinitePlace E → ℝ :=
    fun w => (wt w.embedding + wt (ComplexEmbedding.conjugate w.embedding)) / 2
  have hbdd_place : ∃ B : ℝ, ∀ u : (𝓞 E)ˣ,
        ∏ w : InfinitePlace E, (w (u : E)) ^ (c w * (w.mult : ℝ)) ≤ B := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B, fun u => ?_⟩
    rw [← prod_embeddings_as_places wt (u : E) (NumberField.Units.coe_ne_zero u)]
    exact hB u
  have hconst := dirichlet_unit_weight_const c hbdd_place (InfinitePlace.mk φ) (InfinitePlace.mk ψ)
  have hφ : 2 * c (InfinitePlace.mk φ) = wt φ + wt (ComplexEmbedding.conjugate φ) := by
    dsimp [c]
    rcases embedding_mk_eq φ with h | h
    · rw [h]
      ring
    · rw [h, (ComplexEmbedding.involutive_conjugate E) φ]
      ring
  have hψ : 2 * c (InfinitePlace.mk ψ) = wt ψ + wt (ComplexEmbedding.conjugate ψ) := by
    dsimp [c]
    rcases embedding_mk_eq ψ with h | h
    · rw [h]
      ring
    · rw [h, (ComplexEmbedding.involutive_conjugate E) ψ]
      ring
  linarith
/-- **CM Real-Unit Rigidity (Clozel Lem. 4.9)**: boundedness on `(𝓞 E⁺)ˣ` fixes `wt + conj`. -/
theorem cm_real_units_weight_sum_const {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (wt : (E →+* ℂ) → ℝ)
    (hbdd : ∃ B : ℝ, ∀ u : (𝓞 (maximalRealSubfield E))ˣ,
      ∏ φ : (E →+* ℂ), ‖φ (algebraMap (𝓞 (maximalRealSubfield E)) E u)‖ ^ (wt φ) ≤ B)
    (φ ψ : E →+* ℂ) :
    wt φ + wt (ComplexEmbedding.conjugate φ) = wt ψ + wt (ComplexEmbedding.conjugate ψ) := by
  let e := IsCMField.equivInfinitePlace E
  let cE : InfinitePlace E → ℝ :=
    fun w => wt w.embedding + wt (ComplexEmbedding.conjugate w.embedding)
  let cF : InfinitePlace (maximalRealSubfield E) → ℝ := fun v => cE (e.symm v)
  have hbddF : ∃ B : ℝ, ∀ u : (𝓞 (maximalRealSubfield E))ˣ,
        ∏ v : InfinitePlace (maximalRealSubfield E),
          (v (u : maximalRealSubfield E)) ^ (cF v * (v.mult : ℝ)) ≤ B := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B, fun u => ?_⟩
    have hx_ne : algebraMap (𝓞 (maximalRealSubfield E)) E u ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) E u]
      exact (algebraMap (maximalRealSubfield E) E).injective.ne (NumberField.Units.coe_ne_zero u)
    have hrewrite : ∏ v : InfinitePlace (maximalRealSubfield E),
            (v (u : maximalRealSubfield E)) ^ (cF v * (v.mult : ℝ)) =
          ∏ w : InfinitePlace E, (w (algebraMap (𝓞 (maximalRealSubfield E)) E u)) ^
              ((cE w / 2) * (w.mult : ℝ)) := by
      rw [← Equiv.prod_comp e.symm]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hvmult : (v.mult : ℝ) = 1 := by
        rw [IsTotallyReal.mult_eq v]
        norm_num
      have hwmult : ((e.symm v).mult : ℝ) = 2 := by
        rw [IsTotallyComplex.mult_eq (e.symm v)]
        norm_num
      have hval : (e.symm v) (algebraMap (𝓞 (maximalRealSubfield E)) E u) =
            v (u : maximalRealSubfield E) := by
        rw [IsScalarTower.algebraMap_apply
          (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) E u]
        exact IsCMField.equivInfinitePlace_symm_apply E v (u : maximalRealSubfield E)
      rw [hval, hvmult, hwmult]
      dsimp [cF]
      congr 1
      ring
    rw [hrewrite, ← prod_embeddings_as_places wt _ hx_ne]
    exact hB u
  have hconst := dirichlet_unit_weight_const cF hbddF
    (e (InfinitePlace.mk φ)) (e (InfinitePlace.mk ψ))
  have h1 : cF (e (InfinitePlace.mk φ)) = wt φ + wt (ComplexEmbedding.conjugate φ) := by
    dsimp [cF, cE]
    rw [Equiv.symm_apply_apply]
    rcases embedding_mk_eq φ with h | h
    · rw [h]
    · rw [h, (ComplexEmbedding.involutive_conjugate E) φ, add_comm]
  have h2 : cF (e (InfinitePlace.mk ψ)) = wt ψ + wt (ComplexEmbedding.conjugate ψ) := by
    dsimp [cF, cE]
    rw [Equiv.symm_apply_apply]
    rcases embedding_mk_eq ψ with h | h
    · rw [h]
    · rw [h, (ComplexEmbedding.involutive_conjugate E) ψ, add_comm]
  linarith

/-! ### Section 3: Jacquet–Shalika cuspidal strip bound and Clozel's purity lemma -/

/-- Archimedean Weil-parameter carrier (`conj`, `pExp`, `qExp`, `centralWeight`). -/
structure ArchimedeanParam (Emb : Type*) (n : ℕ) where
  /-- Action of complex conjugation on the index type of embeddings. -/
  conj : Emb → Emb
  /-- Holomorphic-type rational Weil exponent $p_{\tau, j}$ at $(\tau, j)$. -/
  pExp : Emb → Fin n → ℚ
  /-- Antiholomorphic-type rational Weil exponent $q_{\tau, j}$ at $(\tau, j)$. -/
  qExp : Emb → Fin n → ℚ
  /-- Global integer central weight $w$ determined by the central character on real units. -/
  centralWeight : ℤ
/-- Pointwise archimedean weight $p_{\tau, j} + q_{\tau, j}$ of `P` at `(τ, j)`. -/
def weightAt {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) (τ : Emb) (j : Fin n) : ℚ :=
  P.pExp τ j + P.qExp τ j
/-- Unfolding simp theorem for `weightAt`. -/
@[scoped simp] theorem weightAt_apply {Emb : Type*} {n : ℕ}
    (P : ArchimedeanParam Emb n) (τ : Emb) (j : Fin n) :
    weightAt P τ j = P.pExp τ j + P.qExp τ j := rfl
/-- Total spectral weight trace $\sum_{j = 0}^{n - 1} (p_{\tau, j} + q_{\tau, j})$ at `τ`. -/
def traceWeight {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) (τ : Emb) : ℚ :=
  ∑ j : Fin n, weightAt P τ j
/-- Unfolding simp theorem for `traceWeight`. -/
@[scoped simp] theorem traceWeight_apply {Emb : Type*} {n : ℕ}
    (P : ArchimedeanParam Emb n) (τ : Emb) :
    traceWeight P τ = ∑ j : Fin n, (P.pExp τ j + P.qExp τ j) := rfl
/-- Diagonal $n \times n$ complex dilation matrix of `P` at `(τ, r)`. -/
noncomputable def paramDiagMat {Emb : Type*} {n : ℕ}
    (P : ArchimedeanParam Emb n) (τ : Emb) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  archDiagMat (P.pExp τ) (P.qExp τ) r
/-- Contragredient parameter $P^\vee$, reversing indices via `Fin.rev` and negating weights. -/
def dualParam {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) : ArchimedeanParam Emb n where
  conj := P.conj
  pExp := fun τ j => -P.pExp τ (Fin.rev j)
  qExp := fun τ j => -P.qExp τ (Fin.rev j)
  centralWeight := -P.centralWeight
/-- Pointwise weight of `dualParam P` at `(τ, j)` negates `weightAt P τ (Fin.rev j)`. -/
@[scoped simp] theorem dualParam_weightAt {Emb : Type*} {n : ℕ}
    (P : ArchimedeanParam Emb n) (τ : Emb) (j : Fin n) :
    weightAt (dualParam P) τ j = -weightAt P τ (Fin.rev j) := by
  unfold dualParam weightAt
  ring
/-- Rankin–Selberg parameter $P_1 \boxtimes P_2$ on $\mathrm{GL}_{mn}$ via `finProdFinEquiv`. -/
def tensorParam {Emb : Type*} {m n : ℕ}
    (P₁ : ArchimedeanParam Emb m) (P₂ : ArchimedeanParam Emb n) :
    ArchimedeanParam Emb (m * n) where
  conj := P₁.conj
  pExp := fun τ k =>
    P₁.pExp τ (finProdFinEquiv.symm k).1 + P₂.pExp τ (finProdFinEquiv.symm k).2
  qExp := fun τ k =>
    P₁.qExp τ (finProdFinEquiv.symm k).1 + P₂.qExp τ (finProdFinEquiv.symm k).2
  centralWeight := P₁.centralWeight + P₂.centralWeight
/-- Pointwise weight of `tensorParam P₁ P₂` adds the component weights of `P₁` and `P₂`. -/
@[scoped simp] theorem tensorParam_weightAt {Emb : Type*} {m n : ℕ}
    (P₁ : ArchimedeanParam Emb m) (P₂ : ArchimedeanParam Emb n)
    (τ : Emb) (k : Fin (m * n)) :
    weightAt (tensorParam P₁ P₂) τ k = weightAt P₁ τ (finProdFinEquiv.symm k).1 +
        weightAt P₂ τ (finProdFinEquiv.symm k).2 := by
  unfold tensorParam weightAt
  ring
/-- Involutivity predicate for complex conjugation on embeddings (`conj (conj τ) = τ`). -/
def IsInvolutiveCM {Emb : Type*} (conj : Emb → Emb) : Prop := ∀ τ : Emb, conj (conj τ) = τ
/-- Conjugate-symmetric $C$-algebraic parameter with central-weight spectral trace. -/
def IsConjSymmetric {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) : Prop :=
  IsInvolutiveCM P.conj ∧ (∀ (τ : Emb) (j : Fin n), IsCAlgebraic n (P.pExp τ j) (P.qExp τ j)) ∧
    (∀ (τ : Emb) (j : Fin n), weightAt P (P.conj τ) j = weightAt P τ j) ∧
    (∀ τ : Emb, traceWeight P τ = (n : ℚ) * (P.centralWeight : ℚ))
/-- Strict Jacquet–Shalika cuspidal strip bound `|weightAt P τ j - centralWeight| < 1`. -/
def InCuspidalStrip {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) : Prop :=
  ∀ (τ : Emb) (j : Fin n), |weightAt P τ j - (P.centralWeight : ℚ)| < 1
/-- Closed unitary strip bound `|weightAt P τ j - centralWeight| ≤ 1`. -/
def InClosedStrip {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) : Prop :=
  ∀ (τ : Emb) (j : Fin n), |weightAt P τ j - (P.centralWeight : ℚ)| ≤ 1
/-- **Clozel Purity Predicate**: `pExp τ j + qExp τ j = w` across all `(τ, j)`. -/
def IsClozelPure {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) (w : ℤ) : Prop :=
  ∀ (τ : Emb) (j : Fin n), P.pExp τ j + P.qExp τ j = (w : ℚ)

/-- Conjugate self-duality: `p_{c(τ), rev(j)} = -q_{τ, j}` and `q_{c(τ), rev(j)} = -p_{τ, j}`. -/
def IsConjDual {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) : Prop :=
  ∀ (τ : Emb) (j : Fin n), P.pExp (P.conj τ) (Fin.rev j) = -P.qExp τ j ∧
      P.qExp (P.conj τ) (Fin.rev j) = -P.pExp τ j

/-- Discrete integer rigidity: `|(m : ℚ) - (w : ℚ)| < 1` forces `m = w`. -/
theorem int_eq_of_rat_abs_sub_lt_one {m w : ℤ} (h : |(m : ℚ) - (w : ℚ)| < 1) : m = w := by
  have hcast : (((|m - w| : ℤ) : ℚ)) < (1 : ℚ) := by simpa [Int.cast_abs, Int.cast_sub] using h
  have hint : |m - w| < 1 := Int.cast_lt.mp hcast
  have hnonneg : 0 ≤ |m - w| := abs_nonneg (m - w)
  exact sub_eq_zero.mp (abs_eq_zero.mp (by omega : |m - w| = 0))

/-- Equivalence of `InCuspidalStrip P` with Jacquet–Shalika's half-unit strip `< 1 / 2`. -/
theorem inCuspidalStrip_iff_half {Emb : Type*} {n : ℕ} (P : ArchimedeanParam Emb n) :
    InCuspidalStrip P ↔
      ∀ (τ : Emb) (j : Fin n),
        |(P.pExp τ j + P.qExp τ j) / 2 - (P.centralWeight : ℚ) / 2| < 1 / 2 := by
  unfold InCuspidalStrip weightAt
  constructor
  · intro h τ j
    have hτj := h τ j
    have heq : (P.pExp τ j + P.qExp τ j) / 2 - (P.centralWeight : ℚ) / 2 =
          ((P.pExp τ j + P.qExp τ j) - (P.centralWeight : ℚ)) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    linarith
  · intro h τ j
    have hτj := h τ j
    have heq : (P.pExp τ j + P.qExp τ j) / 2 - (P.centralWeight : ℚ) / 2 =
          ((P.pExp τ j + P.qExp τ j) - (P.centralWeight : ℚ)) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at hτj
    linarith

/-- Every parameter in the open cuspidal strip lies in the closed unitary strip. -/
theorem inClosedStrip_of_cuspidal {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n}
    (h : InCuspidalStrip P) : InClosedStrip P := fun τ j => (h τ j).le

/-- **Clozel's Purity Lemma (Central Form)**: `IsConjSymmetric` + `InCuspidalStrip` gives purity. -/
theorem clozel_purity_central {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n}
    (hsym : IsConjSymmetric P) (hcusp : InCuspidalStrip P) :
    IsClozelPure P P.centralWeight := by
  intro τ j
  obtain ⟨m, hm⟩ := isCAlgebraic_int_weight (hsym.2.1 τ j)
  have hlt : |(m : ℚ) - (P.centralWeight : ℚ)| < 1 := by
    have hc := hcusp τ j
    rwa [weightAt_apply, hm] at hc
  have hmw : m = P.centralWeight := int_eq_of_rat_abs_sub_lt_one hlt
  rwa [hmw] at hm

/-- Uniqueness of the purity weight `w : ℤ` whenever `Emb` is nonempty and `1 ≤ n`. -/
theorem clozel_pure_unique {Emb : Type*} [Nonempty Emb] {n : ℕ} (hn : 1 ≤ n)
    {P : ArchimedeanParam Emb n} {w₁ w₂ : ℤ}
    (h₁ : IsClozelPure P w₁) (h₂ : IsClozelPure P w₂) : w₁ = w₂ := by
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty Emb)
  exact Int.cast_injective ((h₁ τ₀ ⟨0, hn⟩).symm.trans (h₂ τ₀ ⟨0, hn⟩))

/-- **Clozel's Purity Theorem (Clozel 1990, Lem. 4.9)**: unique global integer purity weight. -/
theorem clozel_purity_theorem {Emb : Type*} [Nonempty Emb] {n : ℕ} (hn : 1 ≤ n)
    (P : ArchimedeanParam Emb n)
    (hsym : IsConjSymmetric P) (hcusp : InCuspidalStrip P) :
    ∃! w : ℤ, IsClozelPure P w :=
  ⟨P.centralWeight, clozel_purity_central hsym hcusp,
    fun _ hw' => clozel_pure_unique hn hw' (clozel_purity_central hsym hcusp)⟩

/-- Place-transfer invariance of `p + q` across all `(τ₁, j₁)` and `(τ₂, j₂)`. -/
theorem clozel_pure_place_transfer {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n} {w : ℤ}
    (hpure : IsClozelPure P w) (τ₁ τ₂ : Emb) (j₁ j₂ : Fin n) :
    P.pExp τ₁ j₁ + P.qExp τ₁ j₁ = P.pExp τ₂ j₂ + P.qExp τ₂ j₂ := by
  rw [hpure τ₁ j₁, hpure τ₂ j₂]

/-- If `IsClozelPure P w`, then `traceWeight P τ = (n : ℚ) * w` at every embedding `τ`. -/
theorem clozel_pure_traceWeight {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n} {w : ℤ}
    (hpure : IsClozelPure P w) (τ : Emb) :
    traceWeight P τ = (n : ℚ) * (w : ℚ) := by
  rw [traceWeight_apply]
  simp only [hpure τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Any purity weight `w` of a conjugate-symmetric parameter (`1 ≤ n`) equals `centralWeight`. -/
theorem clozel_pure_eq_centralWeight {Emb : Type*} [Nonempty Emb] {n : ℕ} (hn : 1 ≤ n)
    {P : ArchimedeanParam Emb n} {w : ℤ}
    (hsym : IsConjSymmetric P) (hpure : IsClozelPure P w) : w = P.centralWeight := by
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty Emb)
  have hnz : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact Int.cast_injective
    (mul_left_cancel₀ hnz ((clozel_pure_traceWeight hpure τ₀).symm.trans (hsym.2.2.2 τ₀)))

/-- Under `IsClozelPure P w` (`0 < r`), `paramDiagMat P τ r` equals `diag(r ^ (-w))`. -/
theorem clozel_pure_paramDiagMat {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n} {w : ℤ}
    (hpure : IsClozelPure P w) (τ : Emb) (r : ℝ) (hr : 0 < r) :
    paramDiagMat P τ r = Matrix.diagonal (fun _ : Fin n => ((r ^ (-w) : ℝ) : ℂ)) := by
  unfold paramDiagMat archDiagMat
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  rw [archDilation_zpow_pure (hpure τ j) r hr]

/-- Under `IsClozelPure P w` (`0 < r`), trace is `n * r ^ (-w)` and det is `r ^ (-(n * w))`. -/
theorem clozel_pure_trace_and_det {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n} {w : ℤ}
    (hpure : IsClozelPure P w) (τ : Emb) (r : ℝ) (hr : 0 < r) :
    Matrix.trace (paramDiagMat P τ r) = (n : ℂ) * ((r ^ (-w) : ℝ) : ℂ) ∧
      Matrix.det (paramDiagMat P τ r) = ((r ^ (-((n : ℤ) * w)) : ℝ) : ℂ) := by
  refine ⟨archDiagMat_trace_pure (P.pExp τ) (P.qExp τ) w (hpure τ) r hr, ?_⟩
  unfold paramDiagMat
  rw [archDiagMat_det_rpow (P.pExp τ) (P.qExp τ) r hr]
  have hsum : (∑ j : Fin n, (P.pExp τ j + P.qExp τ j)) = (((n : ℤ) * w : ℤ) : ℚ) := by
    simp only [hpure τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
  rw [hsum, Rat.cast_intCast, ← Int.cast_neg, Real.rpow_intCast]

/-- Contragredient preservation: `IsConjSymmetric P` implies `IsConjSymmetric (dualParam P)`. -/
theorem dualParam_conjSymmetric {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n}
    (hsym : IsConjSymmetric P) : IsConjSymmetric (dualParam P) := by
  rcases hsym with ⟨hinv, halg, hconj, htr⟩
  refine ⟨hinv, fun τ j => isCAlgebraic_neg (halg τ (Fin.rev j)), ?_, ?_⟩
  · intro τ j
    simp only [dualParam_weightAt]
    change -weightAt P (P.conj τ) (Fin.rev j) = -weightAt P τ (Fin.rev j)
    rw [hconj τ (Fin.rev j)]
  · intro τ
    unfold traceWeight
    simp only [dualParam_weightAt, Finset.sum_neg_distrib]
    have hrev : (∑ j : Fin n, weightAt P τ (Fin.rev j)) = ∑ j : Fin n, weightAt P τ j :=
      Equiv.sum_comp Fin.revPerm (fun j => weightAt P τ j)
    rw [hrev]
    change -(traceWeight P τ) = (n : ℚ) * ((dualParam P).centralWeight : ℚ)
    rw [htr τ]
    unfold dualParam
    push_cast
    ring

/-- Contragredient preservation: `InCuspidalStrip P` implies `InCuspidalStrip (dualParam P)`. -/
theorem dualParam_cuspidalStrip {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n}
    (hcusp : InCuspidalStrip P) : InCuspidalStrip (dualParam P) := by
  intro τ j
  have h := hcusp τ (Fin.rev j)
  have heq : weightAt (dualParam P) τ j - ((dualParam P).centralWeight : ℚ) =
        -(weightAt P τ (Fin.rev j) - (P.centralWeight : ℚ)) := by
    rw [dualParam_weightAt]
    unfold dualParam
    push_cast
    ring
  rwa [heq, abs_neg]

/-- Contragredient purity: `IsClozelPure P w` implies `IsClozelPure (dualParam P) (-w)`. -/
theorem dualParam_clozelPure {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n} {w : ℤ}
    (hpure : IsClozelPure P w) : IsClozelPure (dualParam P) (-w) := by
  intro τ j
  have h := hpure τ (Fin.rev j)
  unfold dualParam
  dsimp
  linarith

/-- Rankin–Selberg purity: `tensorParam P₁ P₂` has purity weight `w₁ + w₂`. -/
theorem tensorParam_clozelPure {Emb : Type*} {m n : ℕ}
    {P₁ : ArchimedeanParam Emb m} {P₂ : ArchimedeanParam Emb n} {w₁ w₂ : ℤ}
    (h₁ : IsClozelPure P₁ w₁) (h₂ : IsClozelPure P₂ w₂) :
    IsClozelPure (tensorParam P₁ P₂) (w₁ + w₂) := by
  intro τ k
  have hk := tensorParam_weightAt P₁ P₂ τ k
  rw [weightAt_apply, weightAt_apply, weightAt_apply] at hk
  rw [hk, h₁ τ (finProdFinEquiv.symm k).1, h₂ τ (finProdFinEquiv.symm k).2, Int.cast_add]

/-- Pure Rankin–Selberg parameters lie inside `InCuspidalStrip`. -/
theorem tensorParam_cuspidalStrip {Emb : Type*} {m n : ℕ}
    {P₁ : ArchimedeanParam Emb m} {P₂ : ArchimedeanParam Emb n}
    (h₁ : IsClozelPure P₁ P₁.centralWeight) (h₂ : IsClozelPure P₂ P₂.centralWeight) :
    InCuspidalStrip (tensorParam P₁ P₂) := by
  have hpure := tensorParam_clozelPure h₁ h₂
  intro τ k
  rw [weightAt_apply, hpure τ k]
  unfold tensorParam
  dsimp
  simp

/-- For odd `m` and `P₁.conj = P₂.conj`, `tensorParam P₁ P₂` preserves `IsConjSymmetric`. -/
theorem tensorParam_conjSymmetric_odd {Emb : Type*} {m n : ℕ}
    {P₁ : ArchimedeanParam Emb m} {P₂ : ArchimedeanParam Emb n}
    (hm : Odd m) (hconj_eq : P₁.conj = P₂.conj)
    (h₁ : IsConjSymmetric P₁) (h₂ : IsConjSymmetric P₂) :
    IsConjSymmetric (tensorParam P₁ P₂) := by
  rcases h₁ with ⟨hinv₁, halg₁, hsym₁, htr₁⟩
  rcases h₂ with ⟨_, halg₂, hsym₂, htr₂⟩
  refine ⟨hinv₁, fun τ k => isCAlgebraic_tensor_odd hm
    (halg₁ τ (finProdFinEquiv.symm k).1) (halg₂ τ (finProdFinEquiv.symm k).2), ?_, ?_⟩
  · intro τ k
    simp only [tensorParam_weightAt]
    change weightAt P₁ (P₁.conj τ) (finProdFinEquiv.symm k).1 +
        weightAt P₂ (P₁.conj τ) (finProdFinEquiv.symm k).2 =
      weightAt P₁ τ (finProdFinEquiv.symm k).1 + weightAt P₂ τ (finProdFinEquiv.symm k).2
    rw [hsym₁ τ _, hconj_eq, hsym₂ τ _]
  · intro τ
    unfold traceWeight
    simp only [tensorParam_weightAt]
    have hbij : (∑ k : Fin (m * n), (weightAt P₁ τ (finProdFinEquiv.symm k).1 +
              weightAt P₂ τ (finProdFinEquiv.symm k).2)) =
          ∑ ij : Fin m × Fin n, (weightAt P₁ τ ij.1 + weightAt P₂ τ ij.2) :=
      Equiv.sum_comp finProdFinEquiv.symm
        (fun ij : Fin m × Fin n => weightAt P₁ τ ij.1 + weightAt P₂ τ ij.2)
    rw [hbij, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs1 : (∑ i : Fin m, weightAt P₁ τ i) = (m : ℚ) * (P₁.centralWeight : ℚ) := htr₁ τ
    have hs2 : (∑ j : Fin n, weightAt P₂ τ j) = (n : ℚ) * (P₂.centralWeight : ℚ) := htr₂ τ
    rw [← Finset.mul_sum, hs1, hs2]
    unfold tensorParam
    dsimp
    push_cast
    ring

/-- Under `IsConjDual P`, `traceWeight P (P.conj τ) = -traceWeight P τ`. -/
theorem conjDual_traceWeight_neg {Emb : Type*} {n : ℕ} {P : ArchimedeanParam Emb n}
    (hdual : IsConjDual P) (τ : Emb) :
    traceWeight P (P.conj τ) = -traceWeight P τ := by
  unfold traceWeight weightAt
  have hrev : (∑ j : Fin n, (P.pExp (P.conj τ) j + P.qExp (P.conj τ) j)) =
        ∑ j : Fin n, (P.pExp (P.conj τ) (Fin.rev j) + P.qExp (P.conj τ) (Fin.rev j)) :=
    (Equiv.sum_comp Fin.revPerm (fun j => P.pExp (P.conj τ) j + P.qExp (P.conj τ) j)).symm
  rw [hrev, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hp, hq⟩ := hdual τ j
  rw [hp, hq]
  ring

/-- **Conjugate Self-Duality Weight Vanishing**: `IsConjSymmetric` + `IsConjDual` gives `0`. -/
theorem conjDual_centralWeight_zero {Emb : Type*} [Nonempty Emb] {n : ℕ} (hn : 1 ≤ n)
    {P : ArchimedeanParam Emb n}
    (hsym : IsConjSymmetric P) (hdual : IsConjDual P) : P.centralWeight = 0 := by
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty Emb)
  have h1 : traceWeight P (P.conj τ₀) = (n : ℚ) * (P.centralWeight : ℚ) :=
    hsym.2.2.2 (P.conj τ₀)
  have h2 : traceWeight P τ₀ = (n : ℚ) * (P.centralWeight : ℚ) := hsym.2.2.2 τ₀
  have hneg := conjDual_traceWeight_neg hdual τ₀
  rw [h1, h2] at hneg
  have hsum0 : (n : ℚ) * (P.centralWeight : ℚ) = 0 := by linarith
  have hnz : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_left hnz)

/-- **Weight-Zero Purity**: conjugate-self-dual cuspidal parameters satisfy `IsClozelPure P 0`. -/
theorem conjDual_clozelPure_zero {Emb : Type*} [Nonempty Emb] {n : ℕ} (hn : 1 ≤ n)
    {P : ArchimedeanParam Emb n}
    (hsym : IsConjSymmetric P) (hcusp : InCuspidalStrip P) (hdual : IsConjDual P) :
    IsClozelPure P 0 := by
  have hw0 : P.centralWeight = 0 := conjDual_centralWeight_zero hn hsym hdual
  have hpure := clozel_purity_central hsym hcusp
  rwa [hw0] at hpure

/-! ### Section 4: Concrete ground producers (`n = 2`, `n = 3`) and `[NumberField]` witnesses -/

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem isCAlgebraic_two_of_int {p q : ℚ} (a b : ℤ)
    (h : p = (a : ℚ) + 1 / 2 ∧ q = (b : ℚ) + 1 / 2) : IsCAlgebraic 2 p q :=
  ⟨a, b, by rw [archHalfShift_two, h.1], by rw [archHalfShift_two, h.2]⟩

private theorem isCAlgebraic_three_of_int {p q : ℚ} (a b : ℤ)
    (h : p = (a : ℚ) ∧ q = (b : ℚ)) : IsCAlgebraic 3 p q := by
  refine ⟨a - 1, b - 1, ?_, ?_⟩
  · rw [archHalfShift_three, h.1]
    push_cast
    ring
  · rw [archHalfShift_three, h.2]
    push_cast
    ring

/-- Scoped `IsCyclotomicExtension {4} ℚ` instance for the Gaussian rationals. -/
scoped instance instCycFourExt : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  @CyclotomicField.isCyclotomicExtension 4 inferInstance ℚ _
    (NeZero.of_pos (by norm_num : (0 : ℚ) < (4 : ℕ)))

/-- Scoped `IsCyclotomicExtension {5} ℚ` instance for the quintic cyclotomic field. -/
scoped instance instCycFiveExt : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
  @CyclotomicField.isCyclotomicExtension 5 inferInstance ℚ _
    (NeZero.of_pos (by norm_num : (0 : ℚ) < (5 : ℕ)))

/-- Scoped `IsCMField` instance on the Gaussian rationals `CyclotomicField 4 ℚ`. -/
scoped instance instCycFourCM : IsCMField (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.Rat.isCMField (K := CyclotomicField 4 ℚ)
    (S := {4}) ⟨4, Set.mem_singleton 4, by norm_num⟩

/-- Scoped `IsCMField` instance on the quintic cyclotomic field `CyclotomicField 5 ℚ`. -/
scoped instance instCycFiveCM : IsCMField (CyclotomicField 5 ℚ) :=
  IsCyclotomicExtension.Rat.isCMField (K := CyclotomicField 5 ℚ)
    (S := {5}) ⟨5, Set.mem_singleton 5, by norm_num⟩

/-- Non-parallel Bianchi-type regular $C$-algebraic cuspidal parameter on $\mathrm{GL}_2$
(`Emb = Fin 2`, `centralWeight = 1`) with varying half-integral exponents across embeddings. -/
def bianchiWeightTwo : ArchimedeanParam (Fin 2) 2 where
  conj := ![1, 0]
  pExp := ![![3 / 2, -(1 / 2)], ![5 / 2, -(3 / 2)]]
  qExp := ![![-(1 / 2), 3 / 2], ![-(3 / 2), 5 / 2]]
  centralWeight := 1

/-- Standalone witness: `bianchiWeightTwo.conj` satisfies `IsInvolutiveCM`. -/
theorem bianchi_involutive_cm : IsInvolutiveCM bianchiWeightTwo.conj := forall_fin_two rfl rfl

/-- Standalone witness: `(pExp 0 0, qExp 0 0)` of `bianchiWeightTwo` is `IsCAlgebraic 2`. -/
theorem bianchi_cAlgebraic_zero :
    IsCAlgebraic 2 (bianchiWeightTwo.pExp 0 0) (bianchiWeightTwo.qExp 0 0) :=
  isCAlgebraic_two_of_int 1 (-1) (by norm_num [bianchiWeightTwo])

/-- Standalone witness: `bianchiWeightTwo` satisfies `IsConjSymmetric`. -/
theorem bianchiWeightTwo_conjSymmetric : IsConjSymmetric bianchiWeightTwo := by
  refine ⟨bianchi_involutive_cm, ?_, ?_, ?_⟩
  · exact forall_fin_two
      (forall_fin_two (isCAlgebraic_two_of_int 1 (-1) (by norm_num [bianchiWeightTwo]))
        (isCAlgebraic_two_of_int (-1) 1 (by norm_num [bianchiWeightTwo])))
      (forall_fin_two (isCAlgebraic_two_of_int 2 (-2) (by norm_num [bianchiWeightTwo]))
        (isCAlgebraic_two_of_int (-2) 2 (by norm_num [bianchiWeightTwo])))
  · exact forall_fin_two
      (forall_fin_two (by norm_num [bianchiWeightTwo, weightAt])
        (by norm_num [bianchiWeightTwo, weightAt]))
      (forall_fin_two (by norm_num [bianchiWeightTwo, weightAt])
        (by norm_num [bianchiWeightTwo, weightAt]))
  · exact forall_fin_two
      (by norm_num [bianchiWeightTwo, traceWeight, weightAt, Fin.sum_univ_two])
      (by norm_num [bianchiWeightTwo, traceWeight, weightAt, Fin.sum_univ_two])

/-- Standalone witness: `bianchiWeightTwo` satisfies `InCuspidalStrip`. -/
theorem bianchiWeightTwo_cuspidalStrip : InCuspidalStrip bianchiWeightTwo := forall_fin_two
    (forall_fin_two (by norm_num [bianchiWeightTwo, weightAt])
      (by norm_num [bianchiWeightTwo, weightAt]))
    (forall_fin_two (by norm_num [bianchiWeightTwo, weightAt])
      (by norm_num [bianchiWeightTwo, weightAt]))

/-- Standalone witness: `bianchiWeightTwo` satisfies `InClosedStrip`. -/
theorem bianchiWeightTwo_closedStrip : InClosedStrip bianchiWeightTwo :=
  inClosedStrip_of_cuspidal bianchiWeightTwo_cuspidalStrip

/-- Standalone witness: `bianchiWeightTwo` satisfies `IsClozelPure` of weight `1`. -/
theorem bianchiWeightTwo_clozelPure : IsClozelPure bianchiWeightTwo 1 :=
  clozel_purity_central bianchiWeightTwo_conjSymmetric bianchiWeightTwo_cuspidalStrip

/-- Non-degeneracy of `bianchiWeightTwo` across both conjugate embeddings and spectral indices. -/
theorem bianchiWeightTwo_nonconstant : bianchiWeightTwo.pExp 0 0 ≠ bianchiWeightTwo.pExp 1 0 ∧
      bianchiWeightTwo.pExp 0 0 ≠ bianchiWeightTwo.pExp 0 1 ∧
      weightAt bianchiWeightTwo 0 0 = 1 := by
  norm_num [bianchiWeightTwo, weightAt]

/-- Concrete $M_2(\mathbb{C})$ evaluation of `bianchiWeightTwo` at dilation `r = 2`. -/
theorem bianchiWeightTwo_diagMat_two : paramDiagMat bianchiWeightTwo 0 2 =
        Matrix.diagonal (fun _ : Fin 2 => (2⁻¹ : ℂ)) ∧
      Matrix.trace (paramDiagMat bianchiWeightTwo 0 2) = 1 ∧
      Matrix.det (paramDiagMat bianchiWeightTwo 0 2) = (4⁻¹ : ℂ) := by
  have hpure := bianchiWeightTwo_clozelPure
  have htd := clozel_pure_trace_and_det hpure 0 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [clozel_pure_paramDiagMat hpure 0 2 (by norm_num)]
    exact congrArg Matrix.diagonal (funext fun _ => by norm_num)
  · rw [htd.1]
    norm_num
  · rw [htd.2]
    norm_num

/-- Conjugate-self-dual regular $C$-algebraic cuspidal parameter on $\mathrm{GL}_3$ over four CM
embeddings (`conj = ![1, 0, 3, 2]`, `centralWeight = 0`). -/
def unitaryThreePure : ArchimedeanParam (Fin 4) 3 where
  conj := ![1, 0, 3, 2]
  pExp := ![![2, 0, -1], ![-1, 0, 2], ![3, 0, -2], ![-2, 0, 3]]
  qExp := ![![-2, 0, 1], ![1, 0, -2], ![-3, 0, 2], ![2, 0, -3]]
  centralWeight := 0

/-- Standalone witness: `unitaryThreePure.conj` satisfies `IsInvolutiveCM`. -/
theorem unitary_involutive_cm : IsInvolutiveCM unitaryThreePure.conj :=
  forall_fin_four rfl rfl rfl rfl

/-- Standalone witness: `(pExp 0 0, qExp 0 0)` of `unitaryThreePure` is `IsCAlgebraic 3`. -/
theorem unitary_cAlgebraic_zero :
    IsCAlgebraic 3 (unitaryThreePure.pExp 0 0) (unitaryThreePure.qExp 0 0) :=
  isCAlgebraic_three_of_int 2 (-2) (by norm_num [unitaryThreePure])

private theorem unitaryThreePure_sum_zero :
    ∀ (τ : Fin 4) (j : Fin 3), unitaryThreePure.pExp τ j + unitaryThreePure.qExp τ j = 0 :=
  forall_fin_four
    (forall_fin_three (by norm_num [unitaryThreePure]) (by norm_num [unitaryThreePure])
      (by norm_num [unitaryThreePure]))
    (forall_fin_three (by norm_num [unitaryThreePure]) (by norm_num [unitaryThreePure])
      (by norm_num [unitaryThreePure]))
    (forall_fin_three (by norm_num [unitaryThreePure]) (by norm_num [unitaryThreePure])
      (by norm_num [unitaryThreePure]))
    (forall_fin_three (by norm_num [unitaryThreePure]) (by norm_num [unitaryThreePure])
      (by norm_num [unitaryThreePure]))

/-- Standalone witness: `unitaryThreePure` satisfies `IsConjSymmetric`. -/
theorem unitaryThreePure_conjSymmetric : IsConjSymmetric unitaryThreePure := by
  refine ⟨unitary_involutive_cm, ?_, ?_, ?_⟩
  · exact forall_fin_four
      (forall_fin_three (isCAlgebraic_three_of_int 2 (-2) (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 0 0 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int (-1) 1 (by norm_num [unitaryThreePure])))
      (forall_fin_three (isCAlgebraic_three_of_int (-1) 1 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 0 0 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 2 (-2) (by norm_num [unitaryThreePure])))
      (forall_fin_three (isCAlgebraic_three_of_int 3 (-3) (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 0 0 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int (-2) 2 (by norm_num [unitaryThreePure])))
      (forall_fin_three (isCAlgebraic_three_of_int (-2) 2 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 0 0 (by norm_num [unitaryThreePure]))
        (isCAlgebraic_three_of_int 3 (-3) (by norm_num [unitaryThreePure])))
  · intro τ j
    simp only [weightAt_apply, unitaryThreePure_sum_zero]
  · intro τ
    simp only [traceWeight_apply, unitaryThreePure_sum_zero, Finset.sum_const_zero]
    norm_num [unitaryThreePure]

/-- Standalone witness: `unitaryThreePure` satisfies `InCuspidalStrip`. -/
theorem unitaryThreePure_cuspidalStrip : InCuspidalStrip unitaryThreePure := by
  intro τ j
  rw [weightAt_apply, unitaryThreePure_sum_zero τ j]
  norm_num [unitaryThreePure]

/-- Standalone witness: `unitaryThreePure` satisfies `IsConjDual`. -/
theorem unitaryThreePure_conjDual : IsConjDual unitaryThreePure := forall_fin_four
    (forall_fin_three (by norm_num [unitaryThreePure, Fin.rev])
      (by norm_num [unitaryThreePure, Fin.rev]) (by norm_num [unitaryThreePure, Fin.rev]))
    (forall_fin_three (by norm_num [unitaryThreePure, Fin.rev])
      (by norm_num [unitaryThreePure, Fin.rev]) (by norm_num [unitaryThreePure, Fin.rev]))
    (forall_fin_three (by norm_num [unitaryThreePure, Fin.rev])
      (by norm_num [unitaryThreePure, Fin.rev]) (by norm_num [unitaryThreePure, Fin.rev]))
    (forall_fin_three (by norm_num [unitaryThreePure, Fin.rev])
      (by norm_num [unitaryThreePure, Fin.rev]) (by norm_num [unitaryThreePure, Fin.rev]))

/-- Standalone witness: `unitaryThreePure` satisfies `IsClozelPure` of weight `0`. -/
theorem unitaryThreePure_clozelPure : IsClozelPure unitaryThreePure 0 :=
  conjDual_clozelPure_zero (by omega)
    unitaryThreePure_conjSymmetric unitaryThreePure_cuspidalStrip unitaryThreePure_conjDual

/-- Non-constancy of `unitaryThreePure` across embeddings and spectral indices. -/
theorem unitaryThreePure_nonconstant : unitaryThreePure.pExp 0 0 ≠ unitaryThreePure.pExp 2 0 ∧
      unitaryThreePure.pExp 0 1 < unitaryThreePure.pExp 0 0 ∧
      unitaryThreePure.pExp 0 2 < unitaryThreePure.pExp 0 1 := by
  norm_num [unitaryThreePure]

/-- Concrete $M_3(\mathbb{C})$ evaluation of `unitaryThreePure` at dilation `r = 3`. -/
theorem unitaryThreePure_diagMat_three : paramDiagMat unitaryThreePure 0 3 = 1 ∧
      Matrix.trace (paramDiagMat unitaryThreePure 0 3) = 3 ∧
      Matrix.det (paramDiagMat unitaryThreePure 0 3) = 1 := by
  have hpure := unitaryThreePure_clozelPure
  have htd := clozel_pure_trace_and_det hpure 0 3 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [clozel_pure_paramDiagMat hpure 0 3 (by norm_num)]
    simp [Matrix.diagonal_one]
  · rw [htd.1]
    norm_num
  · rw [htd.2]
    norm_num

/-- Standalone witness: `ℚ` has totally real signature `1` (`HasRealSig ℚ 1`). -/
theorem rat_hasRealSig : HasRealSig ℚ 1 := by
  refine ⟨IsTotallyReal.nrComplexPlaces_eq_zero ℚ, ?_⟩
  have h := IsTotallyReal.finrank ℚ
  have h1 : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  omega

/-- Concrete unit rank of `ℚ`: `NumberField.Units.rank ℚ = 0`. -/
theorem rat_units_rank_zero : NumberField.Units.rank ℚ = 0 := by
  obtain ⟨hcard, _⟩ := real_sig_places_and_finrank rat_hasRealSig
  rw [NumberField.Units.rank, hcard]

/-- Standalone witness: `HasComplexSig (CyclotomicField 4 ℚ) 1`. -/
theorem gaussian_hasComplexSig : HasComplexSig (CyclotomicField 4 ℚ) 1 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero
    (n := 4) (CyclotomicField 4 ℚ) (by norm_num), ?_⟩
  have h := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 (CyclotomicField 4 ℚ)
  have ht : Nat.totient 4 = 2 := by decide
  omega

/-- Gaussian rationals `CyclotomicField 4 ℚ` over `ℚ`: unit rank `0 = 0` and degree `2`. -/
theorem gaussian_cm_unit_rank :
    NumberField.Units.rank (CyclotomicField 4 ℚ) = NumberField.Units.rank ℚ ∧
      NumberField.Units.rank (CyclotomicField 4 ℚ) = 0 ∧
      finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have hcm := cm_dirichlet_unit_rank (by omega : 1 ≤ 1) rat_hasRealSig gaussian_hasComplexSig
  have hrat1 : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  exact ⟨hcm.1, hcm.1.trans rat_units_rank_zero, by omega⟩

/-- Standalone witness: `HasComplexSig (CyclotomicField 5 ℚ) 2`. -/
theorem cycFive_hasComplexSig : HasComplexSig (CyclotomicField 5 ℚ) 2 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero
    (n := 5) (CyclotomicField 5 ℚ) (by norm_num), ?_⟩
  have h := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 (CyclotomicField 5 ℚ)
  have ht : Nat.totient 5 = 4 := by decide
  omega

/-- Standalone witness: `HasRealSig (maximalRealSubfield (CyclotomicField 5 ℚ)) 2`. -/
theorem cycFiveReal_hasRealSig : HasRealSig (maximalRealSubfield (CyclotomicField 5 ℚ)) 2 := by
  refine ⟨IsTotallyReal.nrComplexPlaces_eq_zero _, ?_⟩
  have hcard := IsCMField.card_infinitePlace_eq_card_infinitePlace (CyclotomicField 5 ℚ)
  have hc1 := card_eq_nrRealPlaces_add_nrComplexPlaces
    (maximalRealSubfield (CyclotomicField 5 ℚ))
  have hc2 := card_eq_nrRealPlaces_add_nrComplexPlaces (CyclotomicField 5 ℚ)
  obtain ⟨h5r, h5c⟩ := cycFive_hasComplexSig
  have hz : nrComplexPlaces (maximalRealSubfield (CyclotomicField 5 ℚ)) = 0 :=
    IsTotallyReal.nrComplexPlaces_eq_zero _
  omega

/-- Quintic cyclotomic CM field `CyclotomicField 5 ℚ`: unit rank `1 = 1` and degree `4`. -/
theorem cycFive_cm_unit_rank : NumberField.Units.rank (CyclotomicField 5 ℚ) =
        NumberField.Units.rank (maximalRealSubfield (CyclotomicField 5 ℚ)) ∧
      NumberField.Units.rank (CyclotomicField 5 ℚ) = 1 ∧
      finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
  have hcm := cm_dirichlet_unit_rank (by omega : 1 ≤ 2)
    cycFiveReal_hasRealSig cycFive_hasComplexSig
  obtain ⟨_, hdegF⟩ := real_sig_places_and_finrank cycFiveReal_hasRealSig
  exact ⟨hcm.1, hcm.1.trans hcm.2.1, by omega⟩

/-! ### Section 5: Hypothesis sharpness obstructions -/

/-- **Sharpness Obstruction 1**: Eisenstein parameter $|\cdot|^{1/2} \boxplus |\cdot|^{-1/2}$ on
$\mathrm{GL}_2$, with $C$-algebraic weights `+1` at `j = 0`, `-1` at `j = 1`, and `w = 0`. -/
def eisensteinTwoParam : ArchimedeanParam (Fin 2) 2 where
  conj := ![1, 0]
  pExp := ![![1 / 2, -(1 / 2)], ![1 / 2, -(1 / 2)]]
  qExp := ![![1 / 2, -(1 / 2)], ![1 / 2, -(1 / 2)]]
  centralWeight := 0

/-- Standalone theorem: `eisensteinTwoParam` satisfies `IsConjSymmetric`. -/
theorem eisenstein_conjSymmetric : IsConjSymmetric eisensteinTwoParam := by
  refine ⟨forall_fin_two rfl rfl, ?_, ?_, ?_⟩
  · exact forall_fin_two
      (forall_fin_two (isCAlgebraic_two_of_int 0 0 (by norm_num [eisensteinTwoParam]))
        (isCAlgebraic_two_of_int (-1) (-1) (by norm_num [eisensteinTwoParam])))
      (forall_fin_two (isCAlgebraic_two_of_int 0 0 (by norm_num [eisensteinTwoParam]))
        (isCAlgebraic_two_of_int (-1) (-1) (by norm_num [eisensteinTwoParam])))
  · exact forall_fin_two
      (forall_fin_two (by norm_num [eisensteinTwoParam, weightAt])
        (by norm_num [eisensteinTwoParam, weightAt]))
      (forall_fin_two (by norm_num [eisensteinTwoParam, weightAt])
        (by norm_num [eisensteinTwoParam, weightAt]))
  · exact forall_fin_two
      (by norm_num [eisensteinTwoParam, traceWeight, weightAt, Fin.sum_univ_two])
      (by norm_num [eisensteinTwoParam, traceWeight, weightAt, Fin.sum_univ_two])

/-- Standalone theorem: `eisensteinTwoParam` satisfies `InClosedStrip`. -/
theorem eisenstein_closedStrip : InClosedStrip eisensteinTwoParam := forall_fin_two
    (forall_fin_two (by norm_num [eisensteinTwoParam, weightAt])
      (by norm_num [eisensteinTwoParam, weightAt]))
    (forall_fin_two (by norm_num [eisensteinTwoParam, weightAt])
      (by norm_num [eisensteinTwoParam, weightAt]))

/-- `eisensteinTwoParam` violates `InCuspidalStrip` at the boundary `|1 - 0| = 1`. -/
theorem eisenstein_strip_obstruction : ¬ InCuspidalStrip eisensteinTwoParam := by
  intro hcusp
  have h0 := hcusp 0 0
  norm_num [eisensteinTwoParam, weightAt] at h0

/-- **Sharpness Theorem 1**: at the Eisenstein boundary `≤ 1`, `eisensteinTwoParam` fails
`IsClozelPure` for every integer `w : ℤ`. -/
theorem eisenstein_purity_obstruction : ¬ ∃ w : ℤ, IsClozelPure eisensteinTwoParam w := by
  rintro ⟨w, hpure⟩
  have h0 := hpure 0 0
  have h1 := hpure 0 1
  norm_num [eisensteinTwoParam] at h0 h1
  linarith

/-- **Sharpness Obstruction 2**: continuous Maass-type parameter $|\cdot|^{1/6} \boxplus
|\cdot|^{-1/6}$ on $\mathrm{GL}_2$, with weights `±1/3` strictly inside `|p + q - 0| < 1`. -/
def nonAlgebraicParam : ArchimedeanParam (Fin 2) 2 where
  conj := ![1, 0]
  pExp := ![![1 / 6, -(1 / 6)], ![1 / 6, -(1 / 6)]]
  qExp := ![![1 / 6, -(1 / 6)], ![1 / 6, -(1 / 6)]]
  centralWeight := 0

/-- Standalone theorem: `nonAlgebraicParam` satisfies `InCuspidalStrip`. -/
theorem nonAlgebraic_cuspidalStrip : InCuspidalStrip nonAlgebraicParam := forall_fin_two
    (forall_fin_two (by norm_num [nonAlgebraicParam, weightAt])
      (by norm_num [nonAlgebraicParam, weightAt]))
    (forall_fin_two (by norm_num [nonAlgebraicParam, weightAt])
      (by norm_num [nonAlgebraicParam, weightAt]))

/-- `nonAlgebraicParam` is not $C$-algebraic at `(0, 0)` since `1 / 3` is non-integral. -/
theorem nonAlgebraic_not_cAlgebraic :
    ¬ IsCAlgebraic 2 (nonAlgebraicParam.pExp 0 0) (nonAlgebraicParam.qExp 0 0) := by
  intro halg
  obtain ⟨w, hw⟩ := isCAlgebraic_int_weight halg
  norm_num [nonAlgebraicParam] at hw
  have hmul : (3 : ℚ) * ((w : ℚ)) = 1 := by linarith
  have hint : 3 * w = 1 := by exact_mod_cast hmul
  omega

/-- **Sharpness Theorem 2**: inside `InCuspidalStrip`, dropping `IsCAlgebraic` allows
`nonAlgebraicParam` to fail `IsClozelPure` for every `w : ℤ`. -/
theorem nonAlgebraic_purity_obstruction : ¬ ∃ w : ℤ, IsClozelPure nonAlgebraicParam w := by
  rintro ⟨w, hpure⟩
  have h0 := hpure 0 0
  have h1 := hpure 0 1
  norm_num [nonAlgebraicParam] at h0 h1
  linarith

/-- **Sharpness Theorem 3A**: split real quadratic `maximalRealSubfield (CyclotomicField 5 ℚ)`
has strictly larger Dirichlet unit rank `1 ≠ 0` than `ℚ`. -/
theorem split_real_rank_obstruction : HasRealSig ℚ 1 ∧
      HasRealSig (maximalRealSubfield (CyclotomicField 5 ℚ)) 2 ∧ NumberField.Units.rank ℚ ≠
        NumberField.Units.rank (maximalRealSubfield (CyclotomicField 5 ℚ)) := by
  refine ⟨rat_hasRealSig, cycFiveReal_hasRealSig, ?_⟩
  rw [rat_units_rank_zero]
  have h5 := cycFive_cm_unit_rank
  omega

/-- **Sharpness Theorem 3B**: for `t ≠ 0`, real moduli `exp t` and `exp (-t)` satisfy
`exp t * exp (-t) = 1` yet violate `exp t = exp (-t)` and skew-weight invariance. -/
theorem real_unit_exp_skew (t : ℝ) (ht : t ≠ 0) : Real.exp t * Real.exp (-t) = 1 ∧
      Real.exp t ≠ Real.exp (-t) ∧ (Real.exp t) ^ (1 : ℤ) * (Real.exp (-t)) ^ (-1 : ℤ) ≠ 1 := by
  refine ⟨by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero], ?_, ?_⟩
  · intro heq
    have hlog : t = -t := Real.exp_injective heq
    exact ht (by linarith)
  · rw [zpow_one, zpow_neg_one, Real.exp_neg, inv_inv, ← Real.exp_add]
    intro heq
    have h1 : Real.exp (t + t) = Real.exp 0 := by
      rw [Real.exp_zero]
      exact heq
    have hzero : t + t = 0 := Real.exp_injective h1
    exact ht (by linarith)

/-- Skew totally real $\mathrm{GL}_2$ parameter (`conj = id`) with locally pure weights `+1` at
`τ = 0` and `-1` at `τ = 1`. -/
def skewRealParam : ArchimedeanParam (Fin 2) 2 where
  conj := id
  pExp := ![![1 / 2, 1 / 2], ![-(1 / 2), -(1 / 2)]]
  qExp := ![![1 / 2, 1 / 2], ![-(1 / 2), -(1 / 2)]]
  centralWeight := 0

/-- `skewRealParam` has involutive `conj = id`, $C$-algebraic exponents, and `conj`-invariance. -/
theorem skewReal_involutive_and_alg : IsInvolutiveCM skewRealParam.conj ∧
      (∀ (τ : Fin 2) (j : Fin 2),
        IsCAlgebraic 2 (skewRealParam.pExp τ j) (skewRealParam.qExp τ j)) ∧
      (∀ (τ : Fin 2) (j : Fin 2),
        weightAt skewRealParam (skewRealParam.conj τ) j = weightAt skewRealParam τ j) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
  exact forall_fin_two
    (forall_fin_two (isCAlgebraic_two_of_int 0 0 (by norm_num [skewRealParam]))
      (isCAlgebraic_two_of_int 0 0 (by norm_num [skewRealParam])))
    (forall_fin_two (isCAlgebraic_two_of_int (-1) (-1) (by norm_num [skewRealParam]))
      (isCAlgebraic_two_of_int (-1) (-1) (by norm_num [skewRealParam])))

/-- **Sharpness Theorem 3C**: `skewRealParam` is locally pure at each place yet fails global
`IsClozelPure` for every `w : ℤ`. -/
theorem skewReal_purity_obstruction : (∀ j : Fin 2, weightAt skewRealParam 0 j = 1) ∧
      (∀ j : Fin 2, weightAt skewRealParam 1 j = -1) ∧
      ¬ ∃ w : ℤ, IsClozelPure skewRealParam w := by
  refine ⟨forall_fin_two (by norm_num [skewRealParam, weightAt])
      (by norm_num [skewRealParam, weightAt]),
    forall_fin_two (by norm_num [skewRealParam, weightAt])
      (by norm_num [skewRealParam, weightAt]), ?_⟩
  rintro ⟨w, hpure⟩
  have h0 := hpure 0 0
  have h1 := hpure 1 0
  norm_num [skewRealParam] at h0 h1
  linarith

end NumberTheory.Automorphic.ClozelPurityWeight
