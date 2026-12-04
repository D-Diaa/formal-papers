module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Sparse-Place Isolation for Automorphic Rankin–Selberg Dirichlet Series

Develops the analytic and combinatorial Dirichlet-series machinery isolating local Hecke / Satake
trace discrepancies outside a sparse set of places $T$, following D. Ramakrishnan (1994),
*Pure motives and automorphic forms*, in *Motives* (Seattle, 1991), Proc. Sympos. Pure Math. 55,
Part 2, Amer. Math. Soc., 411–446, Theorem 4.1.2, together with H. Jacquet and J. A. Shalika
(1981), *On Euler products and the classification of automorphic representations II*, Amer. J.
Math. 103, 777–815, Corollary 4.10, and W. Luo, Z. Rudnick, and P. Sarnak (1995), *On Selberg's
eigenvalue conjecture*, Geom. Funct. Anal. 5, 387–401:

1. **Admissible place-norm families, Dirichlet weights, and the logarithmic pole gauge**:
   `IsAdmissiblePlaceNorm`, `IsConvergentPlaceNorm`, `dirichletWeight`, `poleLog`, and
   `lrsExponent`, with domain-guarded positivity, monotonicity, and $\sigma \to 1^+$ divergence.
2. **Bilinear polarization, parallelogram bounds, and pointwise trace bounds**:
   `TracePair`, `traceDiffSq`, `crossTraceRe`, `traceDiffSq_eq_bilinear`,
   `traceDiffSq_le_two_mul_add`, fourth-moment bound `traceDiffSq_sq_le_eight_mul_add`,
   `IsUnitarilyBoundedTrace`, and `IsExponentBoundedTrace`.
3. **Partial Dirichlet sums and upper Dirichlet density**:
   `weightedPlaceSum`, `partialDirichletSum`, `traceDiscrepancySum`, `discrepancySet`,
   `upperDirichletDensity`, and `lowerLogNormalizedRate`, including complement splitting,
   monotonicity, and finite-set vanishing.
4. **Rankin–Selberg pole separation and sparse-place discrepancy isolation**:
   `HasSimpleSelfPole`, `HasBoundedCrossSum`, quantitative unitary isolation for
   $\overline{\delta}(T) < 1 / (2 n^2)$ with discrepancy density lower bound
   $(1 - 2 n^2 \delta) / (2 n^2)$, and LRS finite-set isolation.
5. **Dyadic-shell realizations and sharpness counterexamples**:
   General-rank ($n \ge 2$, plus specialized $n = 2$ and $n = 3$) explicit realizations on
   `ShellPlace`, proving abstract threshold sharpness at $\overline{\delta}(T) = 1 / (2 n^2)$
   and quadratic-twist sharpness at $\overline{\delta}(T) = 1 / 2$.
-/

@[expose] public section

open Complex Filter Finset Set
open scoped ComplexConjugate Topology

namespace NumberTheory.Automorphic.SparsePlaceIsolation

/-! ### 1. Place-Norm Families, Dirichlet Weights, and the Logarithmic Pole Gauge -/

section PlaceNormsAndPoleGauge

/-- A place-norm family $N : V \to \mathbb{R}$ is *admissible* if every place has norm at least $2$,
matching absolute norms $N(v) = |\mathcal{O}_F / \mathfrak{p}_v| \ge 2$ of finite places. -/
def IsAdmissiblePlaceNorm {V : Type*} (norm : V → ℝ) : Prop := ∀ v : V, 2 ≤ norm v

/-- Definitional characterization of `IsAdmissiblePlaceNorm`. -/
theorem isAdmissiblePlaceNorm_iff {V : Type*} {norm : V → ℝ} :
    IsAdmissiblePlaceNorm norm ↔ ∀ v : V, 2 ≤ norm v := Iff.rfl

/-- Every place in an admissible place-norm family has norm strictly greater than $1$. -/
theorem IsAdmissiblePlaceNorm.one_lt {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (v : V) : 1 < norm v := lt_of_lt_of_le one_lt_two (hN v)

/-- Every place in an admissible place-norm family has strictly positive norm. -/
theorem IsAdmissiblePlaceNorm.pos {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (v : V) : 0 < norm v := lt_of_lt_of_le zero_lt_two (hN v)

/-- Local Dirichlet series weight $N(v)^{-\sigma}$ at real abscissa $\sigma \in \mathbb{R}$. -/
noncomputable def dirichletWeight {V : Type*} (norm : V → ℝ) (σ : ℝ) (v : V) : ℝ := (norm v) ^ (-σ)

/-- Strict positivity of $N(v)^{-\sigma}$ for an admissible place-norm family. -/
theorem dirichletWeight_pos {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (σ : ℝ) (v : V) : 0 < dirichletWeight norm σ v :=
  Real.rpow_pos_of_pos (hN.pos v) (-σ)

/-- Non-negativity of $N(v)^{-\sigma}$ for an admissible place-norm family. -/
theorem dirichletWeight_nonneg {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (σ : ℝ) (v : V) : 0 ≤ dirichletWeight norm σ v :=
  le_of_lt (dirichletWeight_pos hN σ v)

/-- Antitonicity of $N(v)^{-\sigma}$ in $\sigma$ when $N(v) \ge 2$. -/
theorem dirichletWeight_anti {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (v : V) :
    dirichletWeight norm σ₂ v ≤ dirichletWeight norm σ₁ v :=
  Real.rpow_le_rpow_of_exponent_le (le_of_lt (hN.one_lt v)) (neg_le_neg hσ)

/-- Uniform dyadic upper bound $N(v)^{-\sigma} \le 2^{-\sigma}$ when $\sigma \ge 0$. -/
theorem dirichletWeight_le_two_rpow_neg {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {σ : ℝ} (hσ : 0 ≤ σ) (v : V) :
    dirichletWeight norm σ v ≤ (2 : ℝ) ^ (-σ) :=
  Real.rpow_le_rpow_of_nonpos two_pos (hN v) (neg_nonpos.mpr hσ)

/-- An admissible place-norm family is *convergent* if $\sum_v N(v)^{-\sigma}$ converges for every
$\sigma > 1$. -/
def IsConvergentPlaceNorm {V : Type*} (norm : V → ℝ) : Prop :=
  IsAdmissiblePlaceNorm norm ∧ ∀ σ : ℝ, 1 < σ → Summable (dirichletWeight norm σ)

/-- Logarithmic simple-pole gauge $\log(1 / (\sigma - 1))$ as $\sigma \to 1^+$. -/
noncomputable def poleLog (σ : ℝ) : ℝ := Real.log (1 / (σ - 1))

/-- Strict positivity of $\log(1 / (\sigma - 1))$ on the near-pole strip $1 < \sigma < 2$. -/
theorem poleLog_pos {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 2) : 0 < poleLog σ :=
  Real.log_pos (one_lt_one_div (sub_pos.mpr hσ₁) (by linarith))

/-- Rewriting $\log(1 / (\sigma - 1)) = -\log(\sigma - 1)$ for $\sigma > 1$. -/
theorem poleLog_eq_neg_log_sub_one {σ : ℝ} (hσ : 1 < σ) : poleLog σ = -Real.log (σ - 1) := by
  rw [poleLog, Real.log_div one_ne_zero (ne_of_gt (sub_pos.mpr hσ)), Real.log_one, zero_sub]

/-- Membership of the open strip $(1, 2)$ in the right punctured filter $\mathcal{N}_{>}(1)$. -/
theorem Ioo_one_two_mem_nhdsGT_one : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_lt_two)] with σ h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Logarithmic pole divergence $\log(1 / (\sigma - 1)) \to +\infty$ as $\sigma \to 1^+$. -/
theorem tendsto_poleLog_nhdsWithin_one : Filter.Tendsto poleLog (𝓝[>] (1 : ℝ)) Filter.atTop := by
  refine Real.tendsto_log_atTop.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  let M : ℝ := max b 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hδ : (1 : ℝ) < 1 + 1 / M := by linarith [one_div_pos.mpr hMpos]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with σ hgt hlt
  have hlt' : σ < 1 + 1 / M := hlt
  exact le_trans (le_max_left b 1) ((le_one_div hMpos (sub_pos.mpr hgt)).mpr (by linarith))

/-- Any constant $c \in \mathbb{R}$ divided by $\log(1 / (\sigma - 1))$ tends to $0$ as
$\sigma \to 1^+$. -/
theorem tendsto_const_div_poleLog_nhdsWithin_one (c : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ c / poleLog σ) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hmul : Filter.Tendsto (fun σ : ℝ ↦ c * (poleLog σ)⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_poleLog_nhdsWithin_one)
  rw [mul_zero] at hmul
  exact hmul.congr fun σ ↦ (div_eq_mul_inv c (poleLog σ)).symm

/-- Luo–Rudnick–Sarnak exponent $\theta_{\mathrm{LRS}}(n) = \frac{1}{2} - \frac{1}{n^2 + 1}$. -/
noncomputable def lrsExponent (n : ℕ) : ℝ := 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)

/-- Rank-$2$ and rank-$3$ Luo–Rudnick–Sarnak exponents: $3 / 10$ and $2 / 5$. -/
theorem lrsExponent_two_and_three : lrsExponent 2 = 3 / 10 ∧ lrsExponent 3 = 2 / 5 :=
  ⟨by norm_num [lrsExponent], by norm_num [lrsExponent]⟩

/-- Strict positivity $0 < \theta_{\mathrm{LRS}}(n)$ for all ranks $n \ge 2$. -/
theorem lrsExponent_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lrsExponent n := by
  unfold lrsExponent
  rw [sub_pos]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact one_div_lt_one_div_of_lt zero_lt_two (by nlinarith)

/-- Sub-triviality $\theta_{\mathrm{LRS}}(n) < 1 / 2$ and $0 < 1 - 2 \theta_{\mathrm{LRS}}(n)$. -/
theorem lrsExponent_lt_half_and_gap_pos (n : ℕ) :
    lrsExponent n < 1 / 2 ∧ 0 < 1 - 2 * lrsExponent n := by
  have hlt : lrsExponent n < 1 / 2 := sub_lt_self _ (one_div_pos.mpr (by positivity))
  exact ⟨hlt, by linarith⟩

end PlaceNormsAndPoleGauge

/-! ### 2. Satake Trace Discrepancies, Bilinear Polarization, and Pointwise Bounds -/

section TraceDiscrepancyAlgebra

/-- Rank $n$ of $\mathrm{GL}_n$ together with a pair of unramified local trace functions
$a_1, a_2 : V \to \mathbb{C}$ on a place index type $V$. -/
@[ext]
structure TracePair (V : Type*) where
  /-- Rank $n$ of the ambient general linear group $\mathrm{GL}_n$. -/
  rank : ℕ
  /-- First unramified local trace map $a_1 : V \to \mathbb{C}$. -/
  firstTrace : V → ℂ
  /-- Second unramified local trace map $a_2 : V \to \mathbb{C}$. -/
  secondTrace : V → ℂ

/-- Squared local Satake trace discrepancy $|a_1(v) - a_2(v)|^2$. -/
noncomputable def traceDiffSq {V : Type*} (a₁ a₂ : V → ℂ) (v : V) : ℝ :=
  Complex.normSq (a₁ v - a₂ v)

/-- Unfolding formula for `traceDiffSq`. -/
theorem traceDiffSq_apply {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    traceDiffSq a₁ a₂ v = Complex.normSq (a₁ v - a₂ v) := rfl

/-- Real part $\mathrm{Re}(a_1(v) \overline{a_2(v)})$ of the cross-Rankin–Selberg coefficient. -/
noncomputable def crossTraceRe {V : Type*} (a₁ a₂ : V → ℂ) (v : V) : ℝ := (a₁ v * conj (a₂ v)).re

/-- Vanishing of `traceDiffSq` along the diagonal $a_1 = a_2$. -/
@[scoped simp]
theorem traceDiffSq_self {V : Type*} (a : V → ℂ) (v : V) : traceDiffSq a a v = 0 := by
  simp [traceDiffSq]

/-- Diagonal evaluation $\mathrm{Re}(a(v)\overline{a(v)}) = |a(v)|^2$. -/
@[scoped simp]
theorem crossTraceRe_self {V : Type*} (a : V → ℂ) (v : V) :
    crossTraceRe a a v = Complex.normSq (a v) := by
  rw [crossTraceRe, Complex.mul_conj, Complex.ofReal_re]

/-- Symmetry $|a_1(v) - a_2(v)|^2 = |a_2(v) - a_1(v)|^2$. -/
theorem traceDiffSq_comm {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    traceDiffSq a₁ a₂ v = traceDiffSq a₂ a₁ v := by
  rw [traceDiffSq, traceDiffSq, ← Complex.normSq_neg, neg_sub]

/-- Symmetry $\mathrm{Re}(a_1(v)\overline{a_2(v)}) = \mathrm{Re}(a_2(v)\overline{a_1(v)})$. -/
theorem crossTraceRe_comm {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    crossTraceRe a₁ a₂ v = crossTraceRe a₂ a₁ v := by
  have hconj : conj (a₁ v * conj (a₂ v)) = a₂ v * conj (a₁ v) := by simp [mul_comm]
  rw [crossTraceRe, crossTraceRe, ← hconj, Complex.conj_re]

/-- Non-negativity of $|a_1(v) - a_2(v)|^2$. -/
theorem traceDiffSq_nonneg {V : Type*} (a₁ a₂ : V → ℂ) (v : V) : 0 ≤ traceDiffSq a₁ a₂ v :=
  Complex.normSq_nonneg (a₁ v - a₂ v)

/-- Bilinear Rankin–Selberg polarization identity
$|a_1(v) - a_2(v)|^2 = |a_1(v)|^2 + |a_2(v)|^2 - 2\mathrm{Re}(a_1(v)\overline{a_2(v)})$. -/
theorem traceDiffSq_eq_bilinear {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    traceDiffSq a₁ a₂ v =
      Complex.normSq (a₁ v) + Complex.normSq (a₂ v) - 2 * crossTraceRe a₁ a₂ v := by
  rw [traceDiffSq, crossTraceRe, Complex.normSq_sub]

/-- Cauchy–Schwarz / parallelogram bound $|a_1(v) - a_2(v)|^2 \le 2(|a_1(v)|^2 + |a_2(v)|^2)$. -/
theorem traceDiffSq_le_two_mul_add {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    traceDiffSq a₁ a₂ v ≤ 2 * (Complex.normSq (a₁ v) + Complex.normSq (a₂ v)) := by
  have hpar : traceDiffSq a₁ a₂ v + Complex.normSq (a₁ v + a₂ v) =
      2 * (Complex.normSq (a₁ v) + Complex.normSq (a₂ v)) := by
    rw [traceDiffSq, Complex.normSq_sub, Complex.normSq_add]
    ring
  linarith [Complex.normSq_nonneg (a₁ v + a₂ v)]

/-- Fourth-moment Cauchy–Schwarz bound $|a_1(v) - a_2(v)|^4 \le 8(|a_1(v)|^4 + |a_2(v)|^4)$. -/
theorem traceDiffSq_sq_le_eight_mul_add {V : Type*} (a₁ a₂ : V → ℂ) (v : V) :
    (traceDiffSq a₁ a₂ v) ^ 2 ≤
      8 * ((Complex.normSq (a₁ v)) ^ 2 + (Complex.normSq (a₂ v)) ^ 2) := by
  have hsq := pow_le_pow_left₀ (traceDiffSq_nonneg a₁ a₂ v) (traceDiffSq_le_two_mul_add a₁ a₂ v) 2
  nlinarith [sq_nonneg (Complex.normSq (a₁ v) - Complex.normSq (a₂ v))]

/-- Pointwise unitary / Ramanujan-type trace bound $\|a(v)\| \le n$. -/
def IsUnitarilyBoundedTrace {V : Type*} (n : ℕ) (a : V → ℂ) : Prop := ∀ v : V, ‖a v‖ ≤ (n : ℝ)

/-- Definitional characterization of `IsUnitarilyBoundedTrace`. -/
theorem isUnitarilyBoundedTrace_iff {V : Type*} {n : ℕ} {a : V → ℂ} :
    IsUnitarilyBoundedTrace n a ↔ ∀ v : V, ‖a v‖ ≤ (n : ℝ) := Iff.rfl

/-- Under `IsUnitarilyBoundedTrace n a`, $|a(v)|^2 \le n^2$. -/
theorem IsUnitarilyBoundedTrace.normSq_le {V : Type*} {n : ℕ} {a : V → ℂ}
    (ha : IsUnitarilyBoundedTrace n a) (v : V) : Complex.normSq (a v) ≤ (n : ℝ) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg (a v)) (ha v) 2

/-- Under `IsUnitarilyBoundedTrace n` on both $a_1$ and $a_2$, $|a_1(v) - a_2(v)|^2 \le 4 n^2$. -/
theorem traceDiffSq_le_four_mul_sq {V : Type*} {n : ℕ} {a₁ a₂ : V → ℂ}
    (ha₁ : IsUnitarilyBoundedTrace n a₁) (ha₂ : IsUnitarilyBoundedTrace n a₂) (v : V) :
    traceDiffSq a₁ a₂ v ≤ 4 * (n : ℝ) ^ 2 := by
  linarith [ha₁.normSq_le v, ha₂.normSq_le v, traceDiffSq_le_two_mul_add a₁ a₂ v]

/-- Pointwise exponent-$\theta$ trace bound $\|a(v)\| \le n N(v)^\theta$. -/
def IsExponentBoundedTrace {V : Type*} (norm : V → ℝ) (n : ℕ) (θ : ℝ) (a : V → ℂ) : Prop :=
  ∀ v : V, ‖a v‖ ≤ (n : ℝ) * (norm v) ^ θ

/-- Monotonicity of `IsExponentBoundedTrace` from $\theta = 0$ to any $\theta \ge 0$. -/
theorem IsUnitarilyBoundedTrace.isExponentBounded {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {a : V → ℂ}
    (ha : IsUnitarilyBoundedTrace n a) : IsExponentBoundedTrace norm n θ a := fun v ↦
  le_trans (by simpa using ha v)
    (mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_of_lt (hN.one_lt v)) hθ) (Nat.cast_nonneg n))

/-- Bound $|a_1(v) - a_2(v)|^2 N(v)^{-\sigma} \le 4 n^2 N(v)^{2\theta - 1}$ for $\sigma > 1$. -/
theorem traceDiffSq_mul_dirichletWeight_le_at_one {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {n : ℕ} {θ : ℝ} {a₁ a₂ : V → ℂ}
    (ha₁ : IsExponentBoundedTrace norm n θ a₁) (ha₂ : IsExponentBoundedTrace norm n θ a₂)
    {σ : ℝ} (hσ : 1 < σ) (v : V) :
    traceDiffSq a₁ a₂ v * dirichletWeight norm σ v ≤
      4 * (n : ℝ) ^ 2 * (norm v) ^ (2 * θ - 1) := by
  have hpos : 0 < norm v := hN.pos v
  have hsq₁ := (Complex.normSq_eq_norm_sq (a₁ v)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (ha₁ v) 2)
  have hsq₂ := (Complex.normSq_eq_norm_sq (a₂ v)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (ha₂ v) 2)
  have hcs : traceDiffSq a₁ a₂ v ≤ 4 * ((n : ℝ) * (norm v) ^ θ) ^ 2 := by
    linarith [traceDiffSq_le_two_mul_add a₁ a₂ v]
  have htwo_mul : θ * ((2 : ℕ) : ℝ) = 2 * θ := by
    push_cast
    ring
  calc
    traceDiffSq a₁ a₂ v * dirichletWeight norm σ v ≤
        4 * ((n : ℝ) * (norm v) ^ θ) ^ 2 * (norm v) ^ (-σ) :=
      mul_le_mul_of_nonneg_right hcs (dirichletWeight_nonneg hN σ v)
    _ = 4 * (n : ℝ) ^ 2 * (((norm v) ^ θ) ^ 2 * (norm v) ^ (-σ)) := by ring
    _ = 4 * (n : ℝ) ^ 2 * (norm v) ^ (2 * θ - σ) := by
      rw [← Real.rpow_natCast ((norm v) ^ θ) 2, ← Real.rpow_mul (le_of_lt hpos),
        htwo_mul, ← Real.rpow_add hpos, sub_eq_add_neg]
    _ ≤ 4 * (n : ℝ) ^ 2 * (norm v) ^ (2 * θ - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt (hN.one_lt v)) (by linarith)) (by positivity)

end TraceDiscrepancyAlgebra

/-! ### 3. Partial Dirichlet Sums and Upper Dirichlet Density -/

section PartialDirichletSumsAndDensity

private theorem indicator_nonneg_of_nonneg {V : Type*} (T : Set V) {g : V → ℝ}
    (hg : ∀ v : V, 0 ≤ g v) (v : V) : 0 ≤ T.indicator g v := by
  by_cases hv : v ∈ T
  · simp [hv, hg v]
  · simp [hv]

/-- Partial weighted Dirichlet sum $\sum_{v \in T} f(v) N(v)^{-\sigma}$. -/
noncomputable def weightedPlaceSum {V : Type*}
    (norm : V → ℝ) (f : V → ℝ) (T : Set V) (σ : ℝ) : ℝ :=
  ∑' v : V, T.indicator (fun w ↦ f w * dirichletWeight norm σ w) v

/-- Unfolding formula for `weightedPlaceSum`. -/
theorem weightedPlaceSum_apply {V : Type*} (norm : V → ℝ) (f : V → ℝ) (T : Set V) (σ : ℝ) :
    weightedPlaceSum norm f T σ =
      ∑' v : V, T.indicator (fun w ↦ f w * dirichletWeight norm σ w) v := rfl

/-- Partial unweighted Dirichlet sum $\sum_{v \in T} N(v)^{-\sigma}$. -/
noncomputable def partialDirichletSum {V : Type*}
    (norm : V → ℝ) (T : Set V) (σ : ℝ) : ℝ := weightedPlaceSum norm (fun _ ↦ 1) T σ

/-- Partial Satake trace-discrepancy Dirichlet sum $\sum_{v \in T} |a_1(v) - a_2(v)|^2
N(v)^{-\sigma}$. -/
noncomputable def traceDiscrepancySum {V : Type*}
    (norm : V → ℝ) (a₁ a₂ : V → ℂ) (T : Set V) (σ : ℝ) : ℝ :=
  weightedPlaceSum norm (traceDiffSq a₁ a₂) T σ

/-- Set of places where the two local traces disagree: $\{v \in V : a_1(v) \ne a_2(v)\}$. -/
def discrepancySet {V : Type*} (a₁ a₂ : V → ℂ) : Set V := {v : V | a₁ v ≠ a₂ v}

/-- Membership characterization for `discrepancySet`. -/
@[scoped simp]
theorem mem_discrepancySet_iff {V : Type*} {a₁ a₂ : V → ℂ} {v : V} :
    v ∈ discrepancySet a₁ a₂ ↔ a₁ v ≠ a₂ v := Iff.rfl

/-- Vanishing of `weightedPlaceSum` over the empty set. -/
@[scoped simp]
theorem weightedPlaceSum_empty {V : Type*} (norm : V → ℝ) (f : V → ℝ) (σ : ℝ) :
    weightedPlaceSum norm f ∅ σ = 0 := by simp [weightedPlaceSum]

/-- Vanishing of `partialDirichletSum` over the empty set. -/
@[scoped simp]
theorem partialDirichletSum_empty {V : Type*} (norm : V → ℝ) (σ : ℝ) :
    partialDirichletSum norm ∅ σ = 0 := by simp [partialDirichletSum]

/-- Vanishing of `traceDiscrepancySum` along equal trace families $a_1 = a_2$. -/
@[scoped simp]
theorem traceDiscrepancySum_self {V : Type*} (norm : V → ℝ) (a : V → ℂ) (T : Set V) (σ : ℝ) :
    traceDiscrepancySum norm a a T σ = 0 := by simp [traceDiscrepancySum, weightedPlaceSum]

/-- Rewriting `partialDirichletSum` directly as the indicator sum of `dirichletWeight`. -/
theorem partialDirichletSum_eq_tsum {V : Type*} (norm : V → ℝ) (T : Set V) (σ : ℝ) :
    partialDirichletSum norm T σ = ∑' v : V, T.indicator (dirichletWeight norm σ) v := by
  unfold partialDirichletSum weightedPlaceSum
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ T
  · simp [hv]
  · simp [hv]

/-- Non-negativity of `weightedPlaceSum` for non-negative weights on an admissible norm family. -/
theorem weightedPlaceSum_nonneg {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v)
    (T : Set V) (σ : ℝ) : 0 ≤ weightedPlaceSum norm f T σ :=
  tsum_nonneg fun v ↦ indicator_nonneg_of_nonneg T
    (fun w ↦ mul_nonneg (hf w) (dirichletWeight_nonneg hN σ w)) v

/-- Non-negativity of `partialDirichletSum` on an admissible norm family. -/
theorem partialDirichletSum_nonneg {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (T : Set V) (σ : ℝ) : 0 ≤ partialDirichletSum norm T σ :=
  weightedPlaceSum_nonneg hN (fun _ ↦ zero_le_one) T σ

/-- Summability of indicator-restricted Dirichlet series from absolute summability. -/
theorem summable_indicator_weighted {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {f : V → ℝ} {σ : ℝ}
    (hsum : Summable (fun v : V ↦ |f v| * dirichletWeight norm σ v)) (T : Set V) :
    Summable (T.indicator (fun w : V ↦ f w * dirichletWeight norm σ w)) := by
  refine Summable.of_norm_bounded hsum fun v ↦ ?_
  by_cases hv : v ∈ T
  · simp only [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul,
      abs_of_pos (dirichletWeight_pos hN σ v), le_rfl]
  · simp only [Set.indicator_of_notMem hv, norm_zero]
    exact mul_nonneg (abs_nonneg (f v)) (dirichletWeight_nonneg hN σ v)

/-- Summability of `T.indicator (dirichletWeight norm σ)` from summability of `dirichletWeight`. -/
theorem summable_indicator_dirichletWeight {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {σ : ℝ}
    (hsum : Summable (dirichletWeight norm σ)) (T : Set V) :
    Summable (T.indicator (dirichletWeight norm σ)) := by
  have hs1 : Summable (fun v : V ↦ |(1 : ℝ)| * dirichletWeight norm σ v) :=
    hsum.congr fun v ↦ by simp
  refine (summable_indicator_weighted hN hs1 T).congr fun v ↦ ?_
  by_cases hv : v ∈ T
  · simp [hv]
  · simp [hv]

/-- Complement decomposition $\sum_{v \in T} f(v) N(v)^{-\sigma} + \sum_{v \notin T} f(v)
N(v)^{-\sigma} = \sum_{v \in V} f(v) N(v)^{-\sigma}$. -/
theorem weightedPlaceSum_add_compl {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {f : V → ℝ} {σ : ℝ}
    (hsum : Summable (fun v : V ↦ |f v| * dirichletWeight norm σ v)) (T : Set V) :
    weightedPlaceSum norm f T σ + weightedPlaceSum norm f Tᶜ σ =
      weightedPlaceSum norm f Set.univ σ := by
  unfold weightedPlaceSum
  rw [← (summable_indicator_weighted hN hsum T).tsum_add
    (summable_indicator_weighted hN hsum Tᶜ)]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ T
  · simp [hv]
  · simp [hv]

/-- Monotonicity of `weightedPlaceSum` in the place subset $T_1 \subseteq T_2$. -/
theorem weightedPlaceSum_mono_set {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) {σ : ℝ}
    (hsum : Summable (fun v : V ↦ f v * dirichletWeight norm σ v))
    {T₁ T₂ : Set V} (hsub : T₁ ⊆ T₂) :
    weightedPlaceSum norm f T₁ σ ≤ weightedPlaceSum norm f T₂ σ := by
  have hsab : Summable (fun v : V ↦ |f v| * dirichletWeight norm σ v) :=
    hsum.congr fun v ↦ congrArg (· * dirichletWeight norm σ v) (abs_of_nonneg (hf v)).symm
  refine (summable_indicator_weighted hN hsab T₁).tsum_le_tsum (fun v ↦ ?_)
    (summable_indicator_weighted hN hsab T₂)
  by_cases hv : v ∈ T₁
  · simp [hv, hsub hv]
  · simp only [Set.indicator_of_notMem hv]
    exact indicator_nonneg_of_nonneg T₂
      (fun w ↦ mul_nonneg (hf w) (dirichletWeight_nonneg hN σ w)) v

/-- Because $|a_1(v) - a_2(v)|^2 = 0$ wherever $a_1(v) = a_2(v)$, the discrepancy Dirichlet sum
outside $T$ equals the discrepancy sum over $\{v \notin T : a_1(v) \ne a_2(v)\}$. -/
theorem traceDiscrepancySum_compl_eq_diff {V : Type*} (norm : V → ℝ)
    (a₁ a₂ : V → ℂ) (T : Set V) (σ : ℝ) :
    traceDiscrepancySum norm a₁ a₂ Tᶜ σ =
      traceDiscrepancySum norm a₁ a₂ (discrepancySet a₁ a₂ \ T) σ := by
  unfold traceDiscrepancySum weightedPlaceSum
  refine tsum_congr fun v ↦ ?_
  by_cases hvT : v ∈ T
  · have h2 : v ∉ discrepancySet a₁ a₂ \ T := fun h ↦ h.2 hvT
    simp [hvT, h2]
  · by_cases hne : a₁ v = a₂ v
    · have h2 : v ∉ discrepancySet a₁ a₂ \ T := fun h ↦ h.1 hne
      simp [hvT, h2, traceDiffSq, hne]
    · have h2 : v ∈ discrepancySet a₁ a₂ \ T := ⟨hne, hvT⟩
      simp [hvT, h2]

/-- Pointwise unitary bound transfer to partial Dirichlet sums: under $\|a_1(v)\| \le n$ and
$\|a_2(v)\| \le n$, $\sum_{v \in S} |a_1(v) - a_2(v)|^2 N(v)^{-\sigma} \le 4 n^2 \sum_{v \in S}
N(v)^{-\sigma}$. -/
theorem traceDiscrepancySum_le_four_sq_mul_partial {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {n : ℕ} {a₁ a₂ : V → ℂ}
    (ha₁ : IsUnitarilyBoundedTrace n a₁) (ha₂ : IsUnitarilyBoundedTrace n a₂)
    {σ : ℝ} (hsum : Summable (dirichletWeight norm σ)) (S : Set V) :
    traceDiscrepancySum norm a₁ a₂ S σ ≤ 4 * (n : ℝ) ^ 2 * partialDirichletSum norm S σ := by
  rw [traceDiscrepancySum, weightedPlaceSum, partialDirichletSum_eq_tsum, ← tsum_mul_left]
  have hdom := (summable_indicator_dirichletWeight hN hsum S).mul_left (4 * (n : ℝ) ^ 2)
  have hpoint : ∀ v : V,
      S.indicator (fun w ↦ traceDiffSq a₁ a₂ w * dirichletWeight norm σ w) v ≤
        4 * (n : ℝ) ^ 2 * S.indicator (dirichletWeight norm σ) v := fun v ↦ by
    by_cases hv : v ∈ S
    · simp only [Set.indicator_of_mem hv]
      exact mul_le_mul_of_nonneg_right (traceDiffSq_le_four_mul_sq ha₁ ha₂ v)
        (dirichletWeight_nonneg hN σ v)
    · simp [hv]
  have hnn : ∀ v : V,
      0 ≤ S.indicator (fun w ↦ traceDiffSq a₁ a₂ w * dirichletWeight norm σ w) v :=
    fun v ↦ indicator_nonneg_of_nonneg S
      (fun w ↦ mul_nonneg (traceDiffSq_nonneg a₁ a₂ w) (dirichletWeight_nonneg hN σ w)) v
  exact (Summable.of_nonneg_of_le hnn hpoint hdom).tsum_le_tsum hpoint hdom

/-- Upper Dirichlet density $\overline{\delta}(T) = \limsup_{\sigma \to 1^+} \frac{\sum_{v \in T}
N(v)^{-\sigma}}{\log(1 / (\sigma - 1))}$ valued in $\mathrm{EReal}$. -/
noncomputable def upperDirichletDensity {V : Type*} (norm : V → ℝ) (T : Set V) : EReal :=
  Filter.limsup (fun σ : ℝ ↦ ((partialDirichletSum norm T σ / poleLog σ : ℝ) : EReal)) (𝓝[>] 1)

/-- Lower log-normalized rate $\liminf_{\sigma \to 1^+} \frac{g(\sigma)}{\log(1 / (\sigma - 1))}$
valued in $\mathrm{EReal}$. -/
noncomputable def lowerLogNormalizedRate (g : ℝ → ℝ) : EReal :=
  Filter.liminf (fun σ : ℝ ↦ ((g σ / poleLog σ : ℝ) : EReal)) (𝓝[>] 1)

/-- The empty set has upper Dirichlet density $0$. -/
@[scoped simp]
theorem upperDirichletDensity_empty {V : Type*} (norm : V → ℝ) :
    upperDirichletDensity norm ∅ = 0 := by
  unfold upperDirichletDensity
  simp only [partialDirichletSum_empty, zero_div, EReal.coe_zero, Filter.limsup_const]

/-- Non-negativity $\overline{\delta}(T) \ge 0$ on any admissible place-norm family. -/
theorem upperDirichletDensity_nonneg {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (T : Set V) :
    (0 : EReal) ≤ upperDirichletDensity norm T := by
  refine (Filter.limsup_const (f := 𝓝[>] (1 : ℝ)) (0 : EReal)).symm.trans_le
    (Filter.limsup_le_limsup ?_)
  filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
  exact EReal.coe_nonneg.mpr
    (div_nonneg (partialDirichletSum_nonneg hN T σ) (le_of_lt (poleLog_pos hσ.1 hσ.2)))

/-- Monotonicity $\overline{\delta}(T_1) \le \overline{\delta}(T_2)$ for $T_1 \subseteq T_2$ on a
convergent place-norm family. -/
theorem upperDirichletDensity_mono {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {T₁ T₂ : Set V} (hsub : T₁ ⊆ T₂) :
    upperDirichletDensity norm T₁ ≤ upperDirichletDensity norm T₂ := by
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
  exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
    (weightedPlaceSum_mono_set hconv.1 (fun _ ↦ zero_le_one)
      ((hconv.2 σ hσ.1).congr fun _ ↦ (one_mul _).symm) hsub)
    (le_of_lt (poleLog_pos hσ.1 hσ.2)))

/-- Real-threshold characterization of strict upper Dirichlet density bounds:
$\overline{\delta}(T) < \kappa \iff \exists c < \kappa$, eventually $\sum_{v \in T} N(v)^{-\sigma}
\le c \log(1 / (\sigma - 1))$. -/
theorem upperDirichletDensity_lt_coe_iff {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) (T : Set V) (κ : ℝ) :
    upperDirichletDensity norm T < (κ : EReal) ↔
      ∃ c : ℝ, c < κ ∧ ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        partialDirichletSum norm T σ ≤ c * poleLog σ := by
  constructor
  · intro hlt
    have hnn := upperDirichletDensity_nonneg hN T
    generalize hd : upperDirichletDensity norm T = d at hlt hnn
    induction d using EReal.rec with
    | bot => exact False.elim (not_le_of_gt EReal.bot_lt_zero hnn)
    | top => exact False.elim (not_lt_of_ge le_top hlt)
    | coe r =>
      have hrκ : r < κ := EReal.coe_lt_coe_iff.mp hlt
      have hrc : r < (r + κ) / 2 := by linarith
      have hlim_lt : upperDirichletDensity norm T < (((r + κ) / 2 : ℝ) : EReal) := by
        rw [hd]
        exact EReal.coe_lt_coe_iff.mpr hrc
      refine ⟨(r + κ) / 2, by linarith, ?_⟩
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlim_lt,
        Ioo_one_two_mem_nhdsGT_one] with σ hσc hσ
      exact (div_le_iff₀ (poleLog_pos hσ.1 hσ.2)).mp (le_of_lt (EReal.coe_lt_coe_iff.mp hσc))
  · rintro ⟨c, hcκ, hev⟩
    refine lt_of_le_of_lt (Filter.limsup_le_of_le (h := ?_)) (EReal.coe_lt_coe_iff.mpr hcκ)
    filter_upwards [hev, Ioo_one_two_mem_nhdsGT_one] with σ hσ_le hσ
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (poleLog_pos hσ.1 hσ.2)).mpr hσ_le)

/-- Real-threshold characterization of `lowerLogNormalizedRate`. -/
theorem coe_le_lowerLogNormalizedRate_iff (g : ℝ → ℝ) (μ : ℝ) :
    (μ : EReal) ≤ lowerLogNormalizedRate g ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (μ - ε) * poleLog σ ≤ g σ := by
  constructor
  · intro hle ε hε
    have hlt := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : μ - ε < μ)) hle
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt,
      Ioo_one_two_mem_nhdsGT_one] with σ hσ_lt hσ
    exact (le_div_iff₀ (poleLog_pos hσ.1 hσ.2)).mp (le_of_lt (EReal.coe_lt_coe_iff.mp hσ_lt))
  · intro hall
    have h_all_eps : ∀ ε : ℝ, 0 < ε → ((μ - ε : ℝ) : EReal) ≤ lowerLogNormalizedRate g :=
      fun ε hε ↦ Filter.le_liminf_of_le (h := by
        filter_upwards [hall ε hε, Ioo_one_two_mem_nhdsGT_one] with σ hσ_le hσ
        exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (poleLog_pos hσ.1 hσ.2)).mpr hσ_le))
    generalize hL : lowerLogNormalizedRate g = L at h_all_eps
    induction L using EReal.rec with
    | top => exact le_top
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe (μ - 1)) (h_all_eps 1 zero_lt_one))
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hnot
      have hgt : r < μ := lt_of_not_ge hnot
      linarith [EReal.coe_le_coe_iff.mp (h_all_eps ((μ - r) / 2) (by linarith))]

/-- Bounding a partial weighted Dirichlet sum supported inside a finite set $F$. -/
theorem weightedPlaceSum_le_sum_of_support_subset {V : Type*} (norm : V → ℝ)
    {f : V → ℝ} (T : Set V) (F : Finset V) {σ : ℝ}
    (hsupp : Function.support (T.indicator (fun w ↦ f w * dirichletWeight norm σ w)) ⊆
      (F : Set V))
    {g : V → ℝ} (hg : ∀ v ∈ F, T.indicator (fun w ↦ f w * dirichletWeight norm σ w) v ≤ g v) :
    weightedPlaceSum norm f T σ ≤ ∑ v ∈ F, g v := by
  rw [weightedPlaceSum,
    tsum_eq_sum (s := F) (fun v hv ↦ Function.notMem_support.mp fun hs ↦ hv (hsupp hs))]
  exact Finset.sum_le_sum hg

/-- Every finite set of places $T$ has upper Dirichlet density $\overline{\delta}(T) = 0$. -/
theorem upperDirichletDensity_eq_zero_of_finite {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {T : Set V} (hT : T.Finite) :
    upperDirichletDensity norm T = 0 := by
  let F : Finset V := hT.toFinset
  have htend : Filter.Tendsto
      (fun σ : ℝ ↦ partialDirichletSum norm T σ / poleLog σ) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_poleLog_nhdsWithin_one (F.card : ℝ)) ?_ ?_
    · filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
      exact div_nonneg (partialDirichletSum_nonneg hN T σ) (le_of_lt (poleLog_pos hσ.1 hσ.2))
    · filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (poleLog_pos hσ.1 hσ.2))
      refine (weightedPlaceSum_le_sum_of_support_subset norm T F (fun v hv ↦ ?_)
        (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ ?_).trans_eq (by simp)
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hnot
        exact hv (Set.indicator_of_notMem hnot _)
      · by_cases hv : v ∈ T
        · simp only [Set.indicator_of_mem hv, one_mul]
          exact le_trans (dirichletWeight_le_two_rpow_neg hN (by linarith [hσ.1]) v)
            (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [hσ.1]))
        · simp [hv]
  simpa [upperDirichletDensity] using (EReal.tendsto_coe.mpr htend).limsup_eq

/-- Any subset $S \subseteq V$ with $\overline{\delta}(S) > 0$ is infinite. -/
theorem infinite_of_upperDirichletDensity_pos {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {S : Set V}
    (hpos : (0 : EReal) < upperDirichletDensity norm S) : S.Infinite := by
  intro hfin
  rw [upperDirichletDensity_eq_zero_of_finite hN hfin] at hpos
  exact lt_irrefl (0 : EReal) hpos

end PartialDirichletSumsAndDensity

/-! ### 4. Rankin–Selberg Pole Separation and Sparse-Place Discrepancy Isolation -/

section RankinSelbergIsolation

/-- Simple-pole asymptotic condition at $s = 1$ for a self-Rankin–Selberg trace Dirichlet series:
$\sum_{v \in V} |a(v)|^2 N(v)^{-\sigma} = \log(1 / (\sigma - 1)) + O(1)$ on $1 < \sigma < 2$. -/
def HasSimpleSelfPole {V : Type*} (norm : V → ℝ) (a : V → ℂ) : Prop :=
  (∀ σ : ℝ, 1 < σ → Summable (fun v : V ↦ Complex.normSq (a v) * dirichletWeight norm σ v)) ∧
    ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ < 2 →
      |weightedPlaceSum norm (fun v ↦ Complex.normSq (a v)) Set.univ σ - poleLog σ| ≤ C

/-- Upper $O(1)$ boundedness as $\sigma \to 1^+$ of the cross-Rankin–Selberg Dirichlet sum
$\sum_{v \in V} \mathrm{Re}(a_1(v)\overline{a_2(v)}) N(v)^{-\sigma}$. -/
def HasBoundedCrossSum {V : Type*} (norm : V → ℝ) (a₁ a₂ : V → ℂ) : Prop :=
  (∀ σ : ℝ, 1 < σ → Summable (fun v : V ↦ |crossTraceRe a₁ a₂ v| * dirichletWeight norm σ v)) ∧
    ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ < 2 →
      weightedPlaceSum norm (crossTraceRe a₁ a₂) Set.univ σ ≤ C

/-- Summability of the full-universe trace-discrepancy Dirichlet series from self-poles. -/
theorem summable_traceDiffSq_of_selfPoles {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {a₁ a₂ : V → ℂ}
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun v : V ↦ traceDiffSq a₁ a₂ v * dirichletWeight norm σ v) := by
  refine Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (traceDiffSq_nonneg a₁ a₂ v) (dirichletWeight_nonneg hN σ v))
    (fun v ↦ ?_) (Summable.mul_left 2 ((hp₁.1 σ hσ).add (hp₂.1 σ hσ)))
  calc
    traceDiffSq a₁ a₂ v * dirichletWeight norm σ v ≤
        2 * (Complex.normSq (a₁ v) + Complex.normSq (a₂ v)) * dirichletWeight norm σ v :=
      mul_le_mul_of_nonneg_right (traceDiffSq_le_two_mul_add a₁ a₂ v)
        (dirichletWeight_nonneg hN σ v)
    _ = 2 * (Complex.normSq (a₁ v) * dirichletWeight norm σ v +
          Complex.normSq (a₂ v) * dirichletWeight norm σ v) := by ring

/-- Exact bilinear expansion of the full-universe trace-discrepancy Dirichlet sum. -/
theorem traceDiscrepancySum_univ_eq_bilinear {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {a₁ a₂ : V → ℂ}
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂) {σ : ℝ} (hσ : 1 < σ) :
    traceDiscrepancySum norm a₁ a₂ Set.univ σ =
      weightedPlaceSum norm (fun v ↦ Complex.normSq (a₁ v)) Set.univ σ +
        weightedPlaceSum norm (fun v ↦ Complex.normSq (a₂ v)) Set.univ σ -
        2 * weightedPlaceSum norm (crossTraceRe a₁ a₂) Set.univ σ := by
  unfold traceDiscrepancySum weightedPlaceSum
  simp only [Set.indicator_univ]
  have hs₁ := hp₁.1 σ hσ
  have hs₂ := hp₂.1 σ hσ
  have hsc : Summable (fun w ↦ crossTraceRe a₁ a₂ w * dirichletWeight norm σ w) := by
    refine Summable.of_norm_bounded (hcross.1 σ hσ) fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dirichletWeight_pos hN σ v)]
  rw [← hs₁.tsum_add hs₂, ← tsum_mul_left, ← (hs₁.add hs₂).tsum_sub (Summable.mul_left 2 hsc)]
  refine tsum_congr fun v ↦ ?_
  rw [traceDiffSq_eq_bilinear]
  ring

/-- Bound $\mathcal{D}_N(a_1, a_2, V, \sigma) \ge 2 \log(1 / (\sigma - 1)) - K$ on $(1, 2)$. -/
theorem exists_univ_discrepancySum_ge_two_poleLog {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {a₁ a₂ : V → ℂ}
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂) :
    ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → σ < 2 →
      2 * poleLog σ - K ≤ traceDiscrepancySum norm a₁ a₂ Set.univ σ := by
  rcases hp₁.2 with ⟨C₁, hC₁⟩
  rcases hp₂.2 with ⟨C₂, hC₂⟩
  rcases hcross.2 with ⟨C₃, hC₃⟩
  refine ⟨C₁ + C₂ + 2 * C₃, fun σ hσ₁ hσ₂ ↦ ?_⟩
  rw [traceDiscrepancySum_univ_eq_bilinear hN hp₁ hp₂ hcross hσ₁]
  linarith [(abs_le.mp (hC₁ σ hσ₁ hσ₂)).1, (abs_le.mp (hC₂ σ hσ₁ hσ₂)).1, hC₃ σ hσ₁ hσ₂]

/-- **Quantitative Unitary Sparse-Place Liminf Lower Bound**: under unitary trace bounds, simple
self-poles, bounded cross-sum, and $\overline{\delta}(T) \le \delta$, the $T^{\mathrm{c}}$ rate is
$\ge 2 - 4 n^2 \delta$. -/
theorem liminfRate_compl_ge_two_sub_four_sq_mul {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {n : ℕ} {a₁ a₂ : V → ℂ}
    (ha₁ : IsUnitarilyBoundedTrace n a₁) (ha₂ : IsUnitarilyBoundedTrace n a₂)
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂)
    {T : Set V} {δ : ℝ} (hT : upperDirichletDensity norm T ≤ (δ : EReal)) :
    ((2 - 4 * (n : ℝ) ^ 2 * δ : ℝ) : EReal) ≤
      lowerLogNormalizedRate (traceDiscrepancySum norm a₁ a₂ Tᶜ) := by
  rw [coe_le_lowerLogNormalizedRate_iff]
  intro ε hε
  rcases exists_univ_discrepancySum_ge_two_poleLog hconv.1 hp₁ hp₂ hcross with ⟨K, hK⟩
  let η : ℝ := ε / (8 * (n : ℝ) ^ 2 + 2)
  have hden_pos : 0 < 8 * (n : ℝ) ^ 2 + 2 := by positivity
  have hT_lt : upperDirichletDensity norm T < ((δ + η : ℝ) : EReal) :=
    lt_of_le_of_lt hT (EReal.coe_lt_coe_iff.mpr (by linarith [div_pos hε hden_pos]))
  rcases (upperDirichletDensity_lt_coe_iff hconv.1 T (δ + η)).mp hT_lt with ⟨c, hc_lt, hev_T⟩
  filter_upwards [hev_T,
    (tendsto_const_div_poleLog_nhdsWithin_one K).eventually (Iio_mem_nhds (half_pos hε)),
    Ioo_one_two_mem_nhdsGT_one] with σ hσT hσK hσ
  have hp_pos : 0 < poleLog σ := poleLog_pos hσ.1 hσ.2
  have hs_abs : Summable (fun v : V ↦ |traceDiffSq a₁ a₂ v| * dirichletWeight norm σ v) :=
    (summable_traceDiffSq_of_selfPoles hconv.1 hp₁ hp₂ hσ.1).congr fun v ↦
      congrArg (· * dirichletWeight norm σ v) (abs_of_nonneg (traceDiffSq_nonneg a₁ a₂ v)).symm
  have hsplit := weightedPlaceSum_add_compl hconv.1 hs_abs T
  have hT_bound : traceDiscrepancySum norm a₁ a₂ T σ ≤ 4 * (n : ℝ) ^ 2 * ((δ + η) * poleLog σ) :=
    (traceDiscrepancySum_le_four_sq_mul_partial hconv.1 ha₁ ha₂ (hconv.2 σ hσ.1) T).trans
      (mul_le_mul_of_nonneg_left
        (hσT.trans (mul_le_mul_of_nonneg_right hc_lt.le hp_pos.le)) (by positivity))
  have hη_mul : 4 * (n : ℝ) ^ 2 * η ≤ ε / 2 := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_div_iff₀ hden_pos zero_lt_two]
    nlinarith
  change traceDiscrepancySum norm a₁ a₂ T σ + traceDiscrepancySum norm a₁ a₂ Tᶜ σ =
    traceDiscrepancySum norm a₁ a₂ Set.univ σ at hsplit
  linarith [hK σ hσ.1 hσ.2, (div_lt_iff₀ hp_pos).mp hσK,
    mul_le_mul_of_nonneg_right hη_mul (le_of_lt hp_pos)]

/-- **Quantitative Separation-Density Lower Bound Outside $T$**: for $n \ge 2$ and
$\overline{\delta}(T) \le \delta$, $\mathrm{Disc}(a_1, a_2) \setminus T$ has upper density
$\ge (1 - 2 n^2 \delta) / (2 n^2)$. -/
theorem upperDirichletDensity_discrepancy_diff_ge {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : V → ℂ}
    (ha₁ : IsUnitarilyBoundedTrace n a₁) (ha₂ : IsUnitarilyBoundedTrace n a₂)
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂)
    {T : Set V} {δ : ℝ} (hT : upperDirichletDensity norm T ≤ (δ : EReal)) :
    (((1 - 2 * (n : ℝ) ^ 2 * δ) / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) ≤
      upperDirichletDensity norm (discrepancySet a₁ a₂ \ T) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hfour_pos : 0 < 4 * (n : ℝ) ^ 2 := by nlinarith
  have htwo_pos : 0 < 2 * (n : ℝ) ^ 2 := by nlinarith
  have hle_liminf : lowerLogNormalizedRate (traceDiscrepancySum norm a₁ a₂ Tᶜ) ≤
      Filter.liminf (fun σ : ℝ ↦ ((4 * (n : ℝ) ^ 2 : ℝ) : EReal) *
        ((partialDirichletSum norm (discrepancySet a₁ a₂ \ T) σ /
          poleLog σ : ℝ) : EReal)) (𝓝[>] (1 : ℝ)) := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
    rw [← EReal.coe_mul, ← mul_div_assoc, traceDiscrepancySum_compl_eq_diff]
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (traceDiscrepancySum_le_four_sq_mul_partial
        hconv.1 ha₁ ha₂ (hconv.2 σ hσ.1) (discrepancySet a₁ a₂ \ T))
      (le_of_lt (poleLog_pos hσ.1 hσ.2)))
  have hscale := EReal.limsup_const_mul_of_nonneg_of_ne_top (f := 𝓝[>] (1 : ℝ))
    (u := fun σ : ℝ ↦ ((partialDirichletSum norm (discrepancySet a₁ a₂ \ T) σ / poleLog σ : ℝ) :
      EReal)) (EReal.coe_nonneg.mpr hfour_pos.le) (EReal.coe_ne_top _)
  have hcomb : ((2 - 4 * (n : ℝ) ^ 2 * δ : ℝ) : EReal) ≤
      ((4 * (n : ℝ) ^ 2 : ℝ) : EReal) * upperDirichletDensity norm (discrepancySet a₁ a₂ \ T) :=
    (liminfRate_compl_ge_two_sub_four_sq_mul hconv ha₁ ha₂ hp₁ hp₂ hcross hT).trans
      (hle_liminf.trans (hscale ▸ Filter.liminf_le_limsup))
  generalize hd : upperDirichletDensity norm (discrepancySet a₁ a₂ \ T) = d at hcomb
  induction d using EReal.rec with
  | top => exact le_top
  | bot =>
    have hnn := upperDirichletDensity_nonneg hconv.1 (discrepancySet a₁ a₂ \ T)
    rw [hd] at hnn
    exact False.elim (not_le_of_gt EReal.bot_lt_zero hnn)
  | coe r =>
    rw [← EReal.coe_mul] at hcomb
    refine EReal.coe_le_coe_iff.mpr ((div_le_iff₀ htwo_pos).mpr ?_)
    nlinarith [EReal.coe_le_coe_iff.mp hcomb]

/-- **Sparse-Place Isolation Theorem ($\overline{\delta}(T) < 1 / (2 n^2)$, Unitary Bound)**: for
$n \ge 2$ and $\overline{\delta}(T) < 1 / (2 n^2)$, the discrepancy rate and upper density outside
$T$ are strictly positive and $\mathrm{Disc}(a_1, a_2) \setminus T$ is infinite. -/
theorem sparse_place_isolation_of_density_lt {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : V → ℂ}
    (ha₁ : IsUnitarilyBoundedTrace n a₁) (ha₂ : IsUnitarilyBoundedTrace n a₂)
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂)
    {T : Set V} (hT : upperDirichletDensity norm T < ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal)) :
    (0 : EReal) < lowerLogNormalizedRate (traceDiscrepancySum norm a₁ a₂ Tᶜ) ∧
      (0 : EReal) < upperDirichletDensity norm (discrepancySet a₁ a₂ \ T) ∧
      (discrepancySet a₁ a₂ \ T).Infinite := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have htwo_pos : 0 < 2 * (n : ℝ) ^ 2 := by nlinarith
  rcases (upperDirichletDensity_lt_coe_iff hconv.1 T (1 / (2 * (n : ℝ) ^ 2))).mp hT with
    ⟨δ, hδ_lt, hev_δ⟩
  have hT_le_δ : upperDirichletDensity norm T ≤ (δ : EReal) := Filter.limsup_le_of_le (h := by
    filter_upwards [hev_δ, Ioo_one_two_mem_nhdsGT_one] with σ hσ_le hσ
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (poleLog_pos hσ.1 hσ.2)).mpr hσ_le))
  have hmul_lt : 2 * (n : ℝ) ^ 2 * δ < 1 := by
    have hm := mul_lt_mul_of_pos_left hδ_lt htwo_pos
    rwa [mul_one_div_cancel (ne_of_gt htwo_pos)] at hm
  have h₁ : (0 : EReal) < lowerLogNormalizedRate (traceDiscrepancySum norm a₁ a₂ Tᶜ) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith))
      (liminfRate_compl_ge_two_sub_four_sq_mul hconv ha₁ ha₂ hp₁ hp₂ hcross hT_le_δ)
  have h₂ : (0 : EReal) < upperDirichletDensity norm (discrepancySet a₁ a₂ \ T) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (div_pos (by linarith) htwo_pos))
      (upperDirichletDensity_discrepancy_diff_ge hconv hn ha₁ ha₂ hp₁ hp₂ hcross hT_le_δ)
  exact ⟨h₁, h₂, infinite_of_upperDirichletDensity_pos hconv.1 h₂⟩

/-- Contrapositive agreement refutation for a `TracePair` $P$ of rank $P.\mathrm{rank} \ge 2$
under $\overline{\delta}(T) < 1 / (2 P.\mathrm{rank}^2)$. -/
theorem not_forall_eq_outside_of_density_lt {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {P : TracePair V} (hn : 2 ≤ P.rank)
    (ha₁ : IsUnitarilyBoundedTrace P.rank P.firstTrace)
    (ha₂ : IsUnitarilyBoundedTrace P.rank P.secondTrace)
    (hp₁ : HasSimpleSelfPole norm P.firstTrace) (hp₂ : HasSimpleSelfPole norm P.secondTrace)
    (hcross : HasBoundedCrossSum norm P.firstTrace P.secondTrace) {T : Set V}
    (hT : upperDirichletDensity norm T < ((1 / (2 * (P.rank : ℝ) ^ 2) : ℝ) : EReal)) :
    ¬ ∀ v : V, v ∉ T → P.firstTrace v = P.secondTrace v := fun hagree ↦ by
  rcases (sparse_place_isolation_of_density_lt hconv hn ha₁ ha₂ hp₁ hp₂ hcross hT).2.2.nonempty
    with ⟨v, hv⟩
  exact hv.1 (hagree v hv.2)

/-- **Luo–Rudnick–Sarnak Finite-Set Isolation**: under `IsExponentBoundedTrace` at `lrsExponent n`,
`HasSimpleSelfPole`, and `HasBoundedCrossSum`, $\mathrm{Disc}(a_1, a_2) \setminus T$ is infinite for
every finite $T$. -/
theorem infinite_discrepancy_outside_finite_of_lrs {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {n : ℕ} {a₁ a₂ : V → ℂ}
    (ha₁ : IsExponentBoundedTrace norm n (lrsExponent n) a₁)
    (ha₂ : IsExponentBoundedTrace norm n (lrsExponent n) a₂)
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂) {T : Set V} (hT : T.Finite) :
    (discrepancySet a₁ a₂ \ T).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset V := (hT.union hfin).toFinset
  let M : ℝ := ∑ v ∈ F, 4 * (n : ℝ) ^ 2 * (norm v) ^ (2 * lrsExponent n - 1)
  rcases exists_univ_discrepancySum_ge_two_poleLog hN hp₁ hp₂ hcross with ⟨K, hK⟩
  have hev := (tendsto_const_div_poleLog_nhdsWithin_one (M + K)).eventually
    (Iio_mem_nhds zero_lt_one)
  rcases (hev.and Ioo_one_two_mem_nhdsGT_one).exists with ⟨σ, hσ_lt, hσ⟩
  have hp_pos : 0 < poleLog σ := poleLog_pos hσ.1 hσ.2
  have huniv_le_M : traceDiscrepancySum norm a₁ a₂ Set.univ σ ≤ M := by
    refine weightedPlaceSum_le_sum_of_support_subset norm Set.univ F (fun v hv ↦ ?_) fun v _ ↦ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_cases hvT : v ∈ T
      · exact Or.inl hvT
      · refine Or.inr ⟨fun heq ↦ hv ?_, hvT⟩
        simp [traceDiffSq, heq]
    · simp only [Set.indicator_univ]
      exact traceDiffSq_mul_dirichletWeight_le_at_one hN ha₁ ha₂ hσ.1 v
  linarith [(div_lt_iff₀ hp_pos).mp hσ_lt, hK σ hσ.1 hσ.2]

end RankinSelbergIsolation

/-! ### 5. Concrete Dyadic-Shell Realizations and Sharpness Counterexamples -/

section DyadicShellRealizationsAndSharpness

/-- Per-block shell quota $q_m(d) = \lfloor \frac{2^{m + 1}}{\max(d, 1) (m + 1)} \rfloor + 1$. -/
def shellBlockQuota (d m : ℕ) : ℕ := 2 ^ (m + 1) / (max d 1 * (m + 1)) + 1

/-- Strict positivity $1 \le q_m(d)$ for all $d, m \in \mathbb{N}$. -/
theorem one_le_shellBlockQuota (d m : ℕ) : 1 ≤ shellBlockQuota d m := Nat.le_add_left 1 _

/-- Countable place space with $m$-th shell size $d \cdot q_m(d)$ and norm $2^{m + 1}$. -/
def ShellPlace (d : ℕ) : Type := Σ m : ℕ, Fin (d * shellBlockQuota d m)

/-- Dyadic shell norm $N(m, j) = 2^{m + 1} \ge 2$ on `ShellPlace d`. -/
noncomputable def shellNorm (d : ℕ) (v : ShellPlace d) : ℝ := (2 : ℝ) ^ (v.1 + 1)

/-- Evaluation of `shellNorm`. -/
@[scoped simp]
theorem shellNorm_apply (d : ℕ) (m : ℕ) (j : Fin (d * shellBlockQuota d m)) :
    shellNorm d ⟨m, j⟩ = (2 : ℝ) ^ (m + 1) := rfl

/-- `shellNorm d` is an admissible place-norm family ($N(v) \ge 2$) for every $d \in \mathbb{N}$. -/
theorem isAdmissiblePlaceNorm_shellNorm (d : ℕ) : IsAdmissiblePlaceNorm (shellNorm d) := by
  rintro ⟨m, _⟩
  simpa [shellNorm_apply] using pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 m)

/-- Bounds $\frac{2^{m + 1}}{m + 1} \le d q_m(d) \le \frac{2^{m + 1}}{m + 1} + d$ for $d \ge 1$. -/
theorem shell_multiplicity_bounds {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ((2 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) ≤ ((d * shellBlockQuota d m : ℕ) : ℝ) ∧
      ((d * shellBlockQuota d m : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) + (d : ℝ) := by
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hd_pos : 0 < d * (m + 1) := Nat.mul_pos hd (Nat.succ_pos m)
  have hq : shellBlockQuota d m = 2 ^ (m + 1) / (d * (m + 1)) + 1 := by
    simp [shellBlockQuota, max_eq_left hd]
  have hdiv_lt : 2 ^ (m + 1) < (d * (m + 1)) * shellBlockQuota d m := by
    rw [hq]
    nlinarith [Nat.div_add_mod (2 ^ (m + 1)) (d * (m + 1)), Nat.mod_lt (2 ^ (m + 1)) hd_pos]
  have hdiv_le := Nat.mul_div_le (2 ^ (m + 1)) (d * (m + 1))
  constructor
  · rw [div_le_iff₀ hm_pos]
    have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (((d * (m + 1)) * shellBlockQuota d m : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_of_lt hdiv_lt)
    push_cast at hcast ⊢
    nlinarith
  · rw [div_add' _ _ _ (ne_of_gt hm_pos), le_div_iff₀ hm_pos]
    have hcast : (((d * (m + 1)) * (2 ^ (m + 1) / (d * (m + 1))) : ℕ) : ℝ) ≤
        ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_le
    rw [hq]
    push_cast at hcast ⊢
    nlinarith

private theorem abs_neg_log_one_sub_two_rpow_sub_poleLog_le {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 2) :
    |-Real.log (1 - (2 : ℝ) ^ (1 - σ)) - poleLog σ| ≤ |Real.log (Real.log 2)| + Real.log 2 := by
  let t : ℝ := (σ - 1) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : 0 < t := mul_pos (sub_pos.mpr hσ₁) hlog2_pos
  have ht_lt_one : t < 1 := by
    dsimp [t]
    nlinarith [Real.log_le_sub_one_of_pos (x := 2) two_pos]
  have hexp_eq : (2 : ℝ) ^ (1 - σ) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    dsimp [t]
    ring
  have hupper : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hlower : t / 2 ≤ 1 - Real.exp (-t) := by
    have hmul : (t + 1) * Real.exp (-t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (le_of_lt (Real.exp_pos (-t)))).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    have ht1_pos : 0 < t + 1 := by linarith
    have hexp_le := (le_div_iff₀ ht1_pos).mpr (by rwa [mul_comm] : Real.exp (-t) * (t + 1) ≤ 1)
    have hrw : 1 - 1 / (t + 1) = t / (t + 1) := by
      field_simp [ne_of_gt ht1_pos]
      ring
    linarith [hrw ▸ div_le_div_of_nonneg_left (le_of_lt ht_pos) ht1_pos (by linarith : t + 1 ≤ 2)]
  have hlog_up : Real.log (1 - Real.exp (-t)) ≤ Real.log (σ - 1) + Real.log (Real.log 2) :=
    (Real.log_le_log (lt_of_lt_of_le (half_pos ht_pos) hlower) hupper).trans_eq
      (Real.log_mul (ne_of_gt (sub_pos.mpr hσ₁)) (ne_of_gt hlog2_pos))
  have hlog_lo :
      Real.log (σ - 1) + Real.log (Real.log 2) - Real.log 2 ≤ Real.log (1 - Real.exp (-t)) := by
    calc
      Real.log (σ - 1) + Real.log (Real.log 2) - Real.log 2 = Real.log (t / 2) := by
        rw [Real.log_div (ne_of_gt ht_pos) two_ne_zero,
          Real.log_mul (ne_of_gt (sub_pos.mpr hσ₁)) (ne_of_gt hlog2_pos)]
      _ ≤ Real.log (1 - Real.exp (-t)) := Real.log_le_log (half_pos ht_pos) hlower
  rw [hexp_eq, poleLog_eq_neg_log_sub_one hσ₁, abs_le]
  exact ⟨by linarith [le_abs_self (Real.log (Real.log 2))],
    by linarith [neg_le_abs (Real.log (Real.log 2))]⟩

/-- For every $d \ge 1$, `shellNorm d` is convergent on `ShellPlace d` AND satisfies
$\sum_{v} N(v)^{-\sigma} = \log(1 / (\sigma - 1)) + O(d)$ on $1 < \sigma < 2$. -/
theorem isConvergentPlaceNorm_and_pole_shellNorm {d : ℕ} (hd : 1 ≤ d) :
    IsConvergentPlaceNorm (shellNorm d) ∧
      ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ < 2 →
        |partialDirichletSum (shellNorm d) Set.univ σ - poleLog σ| ≤ C := by
  have hadm := isAdmissiblePlaceNorm_shellNorm d
  have hser : ∀ {σ : ℝ}, 1 < σ →
      HasSum (fun m : ℕ ↦ ((2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) * (((2 : ℝ) ^ (m + 1)) ^ (-σ)))
        (-Real.log (1 - (2 : ℝ) ^ (1 - σ))) := fun {σ} hσ ↦ by
    let x : ℝ := (2 : ℝ) ^ (1 - σ)
    have habs : |x| < 1 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos two_pos (1 - σ))]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine (Real.hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun m ↦ ?_
    have hpow : x ^ (m + 1) = ((2 : ℝ) ^ (m + 1)) * (((2 : ℝ) ^ (m + 1)) ^ (-σ)) := by
      dsimp [x]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - σ)) (m + 1), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    rw [hpow, div_mul_eq_mul_div, mul_div_right_comm]
  have hrem : ∀ {σ : ℝ}, 1 < σ →
      Summable (fun m : ℕ ↦ ((2 : ℝ) ^ (m + 1)) ^ (-σ)) ∧
        (∑' m : ℕ, ((2 : ℝ) ^ (m + 1)) ^ (-σ)) ≤ 1 := fun {σ} hσ ↦ by
    let r : ℝ := (2 : ℝ) ^ (-σ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos (-σ)
    have hr_le_half : r ≤ 1 / 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le_of_lt hσ))
      have hinv : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num [Real.rpow_neg]
      exact hinv ▸ h
    have heq : ∀ m : ℕ, ((2 : ℝ) ^ (m + 1)) ^ (-σ) = r * r ^ m := fun m ↦ by
      dsimp [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) m, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    have hhas : HasSum (fun m : ℕ ↦ ((2 : ℝ) ^ (m + 1)) ^ (-σ)) (r * (1 - r)⁻¹) :=
      ((hasSum_geometric_of_lt_one (le_of_lt hr_pos) (by linarith)).mul_left r).congr_fun heq
    refine ⟨hhas.summable, ?_⟩
    rw [hhas.tsum_eq, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have hrpow_nn : ∀ (m : ℕ) (σ : ℝ), 0 ≤ ((2 : ℝ) ^ (m + 1)) ^ (-σ) :=
    fun m σ ↦ Real.rpow_nonneg (pow_nonneg two_pos.le (m + 1)) (-σ)
  have hshell_fn : ∀ {σ : ℝ}, 1 < σ →
      Summable (fun m : ℕ ↦ ((d * shellBlockQuota d m : ℕ) : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ))) ∧
        Summable (dirichletWeight (shellNorm d) σ) ∧
        (∑' v : ShellPlace d, dirichletWeight (shellNorm d) σ v) =
          ∑' m : ℕ, ((d * shellBlockQuota d m : ℕ) : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ)) :=
    fun {σ} hσ ↦ by
      have hout : Summable (fun m : ℕ ↦
          ((d * shellBlockQuota d m : ℕ) : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ))) :=
        Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (hrpow_nn m σ))
          (fun m ↦ mul_le_mul_of_nonneg_right (shell_multiplicity_bounds hd m).2 (hrpow_nn m σ))
          (((hser hσ).summable.add ((hrem hσ).1.mul_left (d : ℝ))).congr fun _ ↦ by ring)
      have hsig : Summable (dirichletWeight (shellNorm d) σ) :=
        (summable_sigma_of_nonneg (fun v ↦ dirichletWeight_nonneg hadm σ v)).mpr
          ⟨fun _ ↦ hasSum_fintype _ |>.summable,
            hout.congr fun m ↦ by simp [tsum_fintype, dirichletWeight, shellNorm_apply]⟩
      exact ⟨hout, hsig, (hsig.tsum_sigma' (fun _ ↦ hasSum_fintype _ |>.summable)).trans
        (tsum_congr fun m ↦ by simp [tsum_fintype, dirichletWeight, shellNorm_apply])⟩
  refine ⟨⟨hadm, fun _ hσ ↦ (hshell_fn hσ).2.1⟩,
    |Real.log (Real.log 2)| + Real.log 2 + (d : ℝ), fun σ hσ₁ hσ₂ ↦ ?_⟩
  rcases hshell_fn hσ₁ with ⟨hshell_sum, _, huniv_raw⟩
  have huniv : partialDirichletSum (shellNorm d) Set.univ σ =
      ∑' m : ℕ, ((d * shellBlockQuota d m : ℕ) : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ)) := by
    rw [partialDirichletSum_eq_tsum]
    simpa only [Set.indicator_univ] using huniv_raw
  have hmain := hser hσ₁
  rcases hrem hσ₁ with ⟨hrem_sum, hrem_le⟩
  have hlo : -Real.log (1 - (2 : ℝ) ^ (1 - σ)) ≤ partialDirichletSum (shellNorm d) Set.univ σ := by
    rw [huniv, ← hmain.tsum_eq]
    exact hmain.summable.tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_right (shell_multiplicity_bounds hd m).1 (hrpow_nn m σ))
      hshell_sum
  have hhi : partialDirichletSum (shellNorm d) Set.univ σ ≤
      -Real.log (1 - (2 : ℝ) ^ (1 - σ)) + (d : ℝ) := by
    rw [huniv]
    calc
      (∑' m : ℕ, ((d * shellBlockQuota d m : ℕ) : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ))) ≤
          ∑' m : ℕ, (((2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) * (((2 : ℝ) ^ (m + 1)) ^ (-σ)) +
            (d : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (-σ))) :=
        hshell_sum.tsum_le_tsum (fun m ↦ by
          linarith [mul_le_mul_of_nonneg_right (shell_multiplicity_bounds hd m).2 (hrpow_nn m σ)])
          (hmain.summable.add (hrem_sum.mul_left (d : ℝ)))
      _ = -Real.log (1 - (2 : ℝ) ^ (1 - σ)) +
            (d : ℝ) * ∑' m : ℕ, (((2 : ℝ) ^ (m + 1)) ^ (-σ)) := by
        rw [hmain.summable.tsum_add (hrem_sum.mul_left (d : ℝ)), hmain.tsum_eq, tsum_mul_left]
      _ ≤ -Real.log (1 - (2 : ℝ) ^ (1 - σ)) + (d : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hrem_le (Nat.cast_nonneg d)]
  have hlog_cmp := abs_neg_log_one_sub_two_rpow_sub_poleLog_le hσ₁ hσ₂
  rw [abs_le] at hlog_cmp ⊢
  exact ⟨by linarith, by linarith⟩

/-- Parameter-free closed ground realization: `shellNorm 2` is a convergent place-norm family. -/
theorem isConvergentPlaceNorm_shellNorm_two : IsConvergentPlaceNorm (shellNorm 2) :=
  (isConvergentPlaceNorm_and_pole_shellNorm (by norm_num : 1 ≤ 2)).1

private theorem card_filter_lt_fin (M r : ℕ) (hr : r ≤ M) :
    (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)).card = r := by
  have hbij : (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)).card =
      (Finset.univ : Finset (Fin r)).card :=
    Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
  simpa using hbij

private def threeBlockShellFn (d k : ℕ) (c₁ c₂ : ℝ) (v : ShellPlace d) : ℝ :=
  let q := shellBlockQuota d v.1
  if v.2.1 < q then c₁ else if v.2.1 < (k + 1) * q then c₂ else 0

private theorem sum_threeBlockShellFn {d k : ℕ} (hkd : k + 1 ≤ d) (c₁ c₂ : ℝ) (m : ℕ) :
    (∑ j : Fin (d * shellBlockQuota d m), threeBlockShellFn d k c₁ c₂ ⟨m, j⟩) =
      (shellBlockQuota d m : ℝ) * (c₁ + (k : ℝ) * c₂) := by
  let q := shellBlockQuota d m
  have hc₁ := card_filter_lt_fin (d * q) q
    (le_trans (Nat.le_mul_of_pos_left q (Nat.succ_pos k)) (Nat.mul_le_mul_right q hkd))
  have hcard_tot := card_filter_lt_fin (d * q) ((k + 1) * q) (Nat.mul_le_mul_right q hkd)
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (d * q) ↦ j.1 < q))
      (Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q ∧ j.1 < (k + 1) * q)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1
  have hunion : Finset.univ.filter (fun j : Fin (d * q) ↦ j.1 < q) ∪
      Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q ∧ j.1 < (k + 1) * q) =
      Finset.univ.filter (fun j : Fin (d * q) ↦ j.1 < (k + 1) * q) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by nlinarith) And.right,
      fun hlt ↦ if h1 : j.1 < q then Or.inl h1 else Or.inr ⟨h1, hlt⟩⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, hc₁, hcard_tot] at hcard_u
  have hc₂ : (Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q ∧ j.1 < (k + 1) * q)).card =
      k * q := by nlinarith
  let g : Fin (d * q) → ℝ := fun j ↦ threeBlockShellFn d k c₁ c₂ ⟨m, j⟩
  change ∑ j : Fin (d * q), g j = (q : ℝ) * (c₁ + (k : ℝ) * c₂)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (d * q) ↦ j.1 < q) g,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q))
      (fun j : Fin (d * q) ↦ j.1 < (k + 1) * q) g, Finset.filter_filter]
  have hs₁ : ∑ j ∈ Finset.univ.filter (fun j : Fin (d * q) ↦ j.1 < q), g j = (q : ℝ) * c₁ := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c₁) fun j hj ↦ by
      simp [g, threeBlockShellFn, q, (Finset.mem_filter.mp hj).2]]
    simp [hc₁]
  have hs₂ : ∑ j ∈ Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q ∧ j.1 < (k + 1) * q),
      g j = ((k * q : ℕ) : ℝ) * c₂ := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c₂) fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨hge, hlt⟩
      simp [g, threeBlockShellFn, q, hge, hlt]]
    rw [Finset.sum_const, hc₂, nsmul_eq_mul]
  have hs₃ : ∑ j ∈ (Finset.univ.filter (fun j : Fin (d * q) ↦ ¬ j.1 < q)).filter
      (fun j : Fin (d * q) ↦ ¬ j.1 < (k + 1) * q), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hm₁, hge₂⟩
      simp [g, threeBlockShellFn, q, (Finset.mem_filter.mp hm₁).2, hge₂]
  rw [hs₁, hs₂, hs₃, add_zero]
  push_cast
  ring

private theorem summable_and_weightedPlaceSum_threeBlock {d k : ℕ} (hkd : k + 1 ≤ d)
    (c₁ c₂ : ℝ) {f : ShellPlace d → ℝ} (hf : ∀ v, f v = threeBlockShellFn d k c₁ c₂ v)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun v : ShellPlace d ↦ |f v| * dirichletWeight (shellNorm d) σ v) ∧
      weightedPlaceSum (shellNorm d) f Set.univ σ =
        ((c₁ + (k : ℝ) * c₂) / (d : ℝ)) * partialDirichletSum (shellNorm d) Set.univ σ := by
  have hd : 1 ≤ d := le_trans (Nat.succ_pos k) hkd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconv := (isConvergentPlaceNorm_and_pole_shellNorm hd).1
  let B : ℝ := max |c₁| |c₂|
  have hfB : ∀ v : ShellPlace d, |f v| ≤ B := fun v ↦ by
    rw [hf v]
    dsimp [threeBlockShellFn, B]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [abs_zero]
      exact le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hs_abs : Summable (fun v : ShellPlace d ↦ |f v| * dirichletWeight (shellNorm d) σ v) :=
    Summable.of_nonneg_of_le
      (fun v ↦ mul_nonneg (abs_nonneg _) (dirichletWeight_nonneg hconv.1 σ v))
      (fun v ↦ mul_le_mul_of_nonneg_right (hfB v) (dirichletWeight_nonneg hconv.1 σ v))
      ((hconv.2 σ hσ).mul_left B)
  have hs : Summable (fun v : ShellPlace d ↦ f v * dirichletWeight (shellNorm d) σ v) := by
    refine Summable.of_norm_bounded hs_abs fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dirichletWeight_pos hconv.1 σ v)]
  refine ⟨hs_abs, ?_⟩
  rw [weightedPlaceSum, partialDirichletSum_eq_tsum]
  simp only [Set.indicator_univ]
  erw [hs.tsum_sigma' (fun _ ↦ hasSum_fintype _ |>.summable),
    (hconv.2 σ hσ).tsum_sigma' (fun _ ↦ hasSum_fintype _ |>.summable)]
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [tsum_fintype, dirichletWeight, shellNorm_apply, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfg : (∑ j : Fin (d * shellBlockQuota d m), f ⟨m, j⟩) =
      ∑ j : Fin (d * shellBlockQuota d m), threeBlockShellFn d k c₁ c₂ ⟨m, j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ hf ⟨m, j⟩
  rw [hfg, sum_threeBlockShellFn hkd c₁ c₂ m]
  push_cast
  field_simp [hd_ne]

private theorem hasSimpleSelfPole_of_threeBlock {d k : ℕ} (hkd : k + 1 ≤ d) {c₁ c₂ : ℝ}
    (hsum_eq : c₁ + (k : ℝ) * c₂ = (d : ℝ)) {a : ShellPlace d → ℂ}
    (ha : ∀ v, Complex.normSq (a v) = threeBlockShellFn d k c₁ c₂ v) :
    HasSimpleSelfPole (shellNorm d) a := by
  have hd : 1 ≤ d := le_trans (Nat.succ_pos k) hkd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases isConvergentPlaceNorm_and_pole_shellNorm hd with ⟨_, C₀, hC₀⟩
  refine ⟨fun σ hσ ↦ ((summable_and_weightedPlaceSum_threeBlock hkd c₁ c₂ ha hσ).1).congr
    fun v ↦ congrArg (· * dirichletWeight (shellNorm d) σ v)
      (abs_of_nonneg (Complex.normSq_nonneg _)), C₀, fun σ hσ₁ hσ₂ ↦ ?_⟩
  rw [(summable_and_weightedPlaceSum_threeBlock hkd c₁ c₂ ha hσ₁).2, hsum_eq, div_self hd_ne,
    one_mul]
  exact hC₀ σ hσ₁ hσ₂

private theorem hasBoundedCrossSum_of_threeBlock {d k : ℕ} (hkd : k + 1 ≤ d) {c₁ c₂ : ℝ}
    (hsum_zero : c₁ + (k : ℝ) * c₂ = 0) {a₁ a₂ : ShellPlace d → ℂ}
    (hcr : ∀ v, crossTraceRe a₁ a₂ v = threeBlockShellFn d k c₁ c₂ v) :
    HasBoundedCrossSum (shellNorm d) a₁ a₂ := by
  refine ⟨fun σ hσ ↦ (summable_and_weightedPlaceSum_threeBlock hkd c₁ c₂ hcr hσ).1, 0,
    fun σ hσ₁ _ ↦ ?_⟩
  rw [(summable_and_weightedPlaceSum_threeBlock hkd c₁ c₂ hcr hσ₁).2, hsum_zero, zero_div, zero_mul]

/-- Exact upper Dirichlet density $1 / d$ of the first-block subset
$\{(m, j) \in \mathrm{ShellPlace}(d) : j < q_m(d)\}$ for every $d \ge 1$. -/
theorem upperDirichletDensity_firstBlockShellSet {d : ℕ} (hd : 1 ≤ d) :
    upperDirichletDensity (shellNorm d)
        {v : ShellPlace d | v.2.1 < shellBlockQuota d v.1} =
      ((1 / (d : ℝ) : ℝ) : EReal) := by
  let S : Set (ShellPlace d) := {v : ShellPlace d | v.2.1 < shellBlockQuota d v.1}
  let α₀ : ℝ := 1 / (d : ℝ)
  have hα₀ : 0 ≤ α₀ := le_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr hd))
  rcases isConvergentPlaceNorm_and_pole_shellNorm hd with ⟨_, C₀, hC₀⟩
  have hprop : ∀ σ : ℝ, 1 < σ →
      partialDirichletSum (shellNorm d) S σ =
        α₀ * partialDirichletSum (shellNorm d) Set.univ σ := fun σ hσ ↦ by
    have hfn : ∀ v : ShellPlace d,
        S.indicator (fun _ ↦ (1 : ℝ)) v = threeBlockShellFn d 0 1 0 v := fun v ↦ by
      by_cases hj : v.2.1 < shellBlockQuota d v.1
      · have hmS : v ∈ S := hj
        simp [hmS, threeBlockShellFn, hj]
      · have hmS : v ∉ S := hj
        simp [hmS, threeBlockShellFn, hj]
    have hws : partialDirichletSum (shellNorm d) S σ =
        weightedPlaceSum (shellNorm d) (S.indicator fun _ ↦ (1 : ℝ)) Set.univ σ := by
      unfold partialDirichletSum weightedPlaceSum
      refine tsum_congr fun v ↦ ?_
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv]
    rw [hws, (summable_and_weightedPlaceSum_threeBlock (k := 0) (by omega) 1 0 hfn hσ).2]
    simp [α₀]
  have htend_lo : Filter.Tendsto (fun σ : ℝ ↦ α₀ - (α₀ * |C₀|) / poleLog σ)
      (𝓝[>] (1 : ℝ)) (𝓝 α₀) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_poleLog_nhdsWithin_one (α₀ * |C₀|))
  have htend_hi : Filter.Tendsto (fun σ : ℝ ↦ α₀ + (α₀ * |C₀|) / poleLog σ)
      (𝓝[>] (1 : ℝ)) (𝓝 α₀) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_poleLog_nhdsWithin_one (α₀ * |C₀|))
  have htend : Filter.Tendsto
      (fun σ : ℝ ↦ partialDirichletSum (shellNorm d) S σ / poleLog σ)
      (𝓝[>] (1 : ℝ)) (𝓝 α₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
    · filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
      have hp_pos := poleLog_pos hσ.1 hσ.2
      have hge : poleLog σ - |C₀| ≤ partialDirichletSum (shellNorm d) Set.univ σ := by
        linarith [(abs_le.mp (hC₀ σ hσ.1 hσ.2)).1, le_abs_self C₀]
      rw [hprop σ hσ.1]
      exact (by field_simp [ne_of_gt hp_pos] :
        α₀ - (α₀ * |C₀|) / poleLog σ = α₀ * (poleLog σ - |C₀|) / poleLog σ).trans_le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hge hα₀) (le_of_lt hp_pos))
    · filter_upwards [Ioo_one_two_mem_nhdsGT_one] with σ hσ
      have hp_pos := poleLog_pos hσ.1 hσ.2
      have hle : partialDirichletSum (shellNorm d) Set.univ σ ≤ poleLog σ + |C₀| := by
        linarith [(abs_le.mp (hC₀ σ hσ.1 hσ.2)).2, le_abs_self C₀]
      rw [hprop σ hσ.1]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hα₀)
        (le_of_lt hp_pos)).trans_eq (by field_simp [ne_of_gt hp_pos])
  simpa [upperDirichletDensity, S, α₀] using (EReal.tendsto_coe.mpr htend).limsup_eq

/-- First-half shell set $T_{\mathrm{half}} = \{(m, j) : j < q_m(2)\}$ on `ShellPlace 2`. -/
def halfShellSet : Set (ShellPlace 2) := {v : ShellPlace 2 | v.2.1 < shellBlockQuota 2 v.1}

/-- Quadratic sign $\chi_{\mathrm{half}}(v) \in \{-1, +1\}$ equal to $-1$ on `halfShellSet`. -/
def halfShellSign (v : ShellPlace 2) : ℂ := if v.2.1 < shellBlockQuota 2 v.1 then -1 else 1

/-- Unfolding formula for `halfShellSign`. -/
theorem halfShellSign_apply (v : ShellPlace 2) :
    halfShellSign v = if v.2.1 < shellBlockQuota 2 v.1 then -1 else 1 := rfl

/-- Closed ground producer #1 for `TracePair`: shell-flipped rank-$2$ quadratic-twist pair. -/
def rankTwoTwistPair : TracePair (ShellPlace 2) :=
  ⟨2, fun v ↦ if v.1 = 0 then -1 else 1,
    fun v ↦ (if v.1 = 0 then -1 else 1) * halfShellSign v⟩

/-- Closed ground producer #2 for `TracePair`: rotated rank-$3$ pair varying all three fields. -/
def rankThreeTwistPair : TracePair (ShellPlace 2) :=
  ⟨3, fun v ↦ I * halfShellSign v, fun v ↦ if v.1 = 0 then -I else I⟩

/-- General-rank ($n \in \mathbb{N}$) quadratic-twist trace pair on `ShellPlace 2`. -/
def generalRankTwistPair (n : ℕ) : TracePair (ShellPlace 2) := ⟨n, fun _ ↦ 1, halfShellSign⟩

/-- Unfolding formula for `generalRankTwistPair`. -/
theorem generalRankTwistPair_def (n : ℕ) :
    generalRankTwistPair n = ⟨n, fun _ ↦ 1, halfShellSign⟩ := rfl

/-- Ground realization for trace bounds, self-poles, and cross-sum across all ranks $n \ge 2$. -/
theorem generalRankTwistPair_satisfies_all_predicates {n : ℕ} (hn : 2 ≤ n) :
    IsUnitarilyBoundedTrace (generalRankTwistPair n).rank (generalRankTwistPair n).firstTrace ∧
      IsUnitarilyBoundedTrace (generalRankTwistPair n).rank (generalRankTwistPair n).secondTrace ∧
      IsExponentBoundedTrace (shellNorm 2) (generalRankTwistPair n).rank
        (lrsExponent (generalRankTwistPair n).rank) (generalRankTwistPair n).firstTrace ∧
      HasSimpleSelfPole (shellNorm 2) (generalRankTwistPair n).firstTrace ∧
      HasSimpleSelfPole (shellNorm 2) (generalRankTwistPair n).secondTrace ∧
      HasBoundedCrossSum (shellNorm 2)
        (generalRankTwistPair n).firstTrace (generalRankTwistPair n).secondTrace := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hconv := isConvergentPlaceNorm_shellNorm_two
  have hub₁ : IsUnitarilyBoundedTrace n (generalRankTwistPair n).firstTrace := fun _ ↦ by
    simpa [generalRankTwistPair] using hn_cast
  have hub₂ : IsUnitarilyBoundedTrace n (generalRankTwistPair n).secondTrace := fun v ↦ by
    dsimp [generalRankTwistPair, halfShellSign]
    split_ifs
    · simpa using hn_cast
    · simpa using hn_cast
  have hpole₁ : HasSimpleSelfPole (shellNorm 2) (generalRankTwistPair n).firstTrace :=
    hasSimpleSelfPole_of_threeBlock (k := 1) le_rfl (by norm_num : (1 : ℝ) + (1 : ℕ) * 1 = (2 : ℕ))
      fun v ↦ by
        have hj2 : v.2.1 < (1 + 1) * shellBlockQuota 2 v.1 := v.2.2
        by_cases hj : v.2.1 < shellBlockQuota 2 v.1
        · simp [generalRankTwistPair, threeBlockShellFn, hj]
        · simp [generalRankTwistPair, threeBlockShellFn, hj, hj2]
  have hpole₂ : HasSimpleSelfPole (shellNorm 2) (generalRankTwistPair n).secondTrace :=
    hasSimpleSelfPole_of_threeBlock (k := 1) le_rfl (by norm_num : (1 : ℝ) + (1 : ℕ) * 1 = (2 : ℕ))
      fun v ↦ by
        have hj2 : v.2.1 < (1 + 1) * shellBlockQuota 2 v.1 := v.2.2
        by_cases hj : v.2.1 < shellBlockQuota 2 v.1
        · simp [generalRankTwistPair, halfShellSign, threeBlockShellFn, hj]
        · simp [generalRankTwistPair, halfShellSign, threeBlockShellFn, hj, hj2]
  have hcross : HasBoundedCrossSum (shellNorm 2)
      (generalRankTwistPair n).firstTrace (generalRankTwistPair n).secondTrace :=
    hasBoundedCrossSum_of_threeBlock (k := 1) le_rfl (by norm_num : (-1 : ℝ) + (1 : ℕ) * 1 = 0)
      fun v ↦ by
        have hj2 : v.2.1 < (1 + 1) * shellBlockQuota 2 v.1 := v.2.2
        by_cases hj : v.2.1 < shellBlockQuota 2 v.1
        · simp [generalRankTwistPair, crossTraceRe, halfShellSign, threeBlockShellFn, hj]
        · simp [generalRankTwistPair, crossTraceRe, halfShellSign, threeBlockShellFn, hj, hj2]
  exact ⟨hub₁, hub₂, hub₁.isExponentBounded hconv.1 (le_of_lt (lrsExponent_pos hn)),
    hpole₁, hpole₂, hcross⟩

/-- Ground realization and field separation for `rankTwoTwistPair` and `rankThreeTwistPair`. -/
theorem rankTwoTwistPair_satisfies_all_predicates :
    upperDirichletDensity (shellNorm 2) halfShellSet = ((1 / 2 : ℝ) : EReal) ∧
      IsUnitarilyBoundedTrace rankTwoTwistPair.rank rankTwoTwistPair.firstTrace ∧
      IsUnitarilyBoundedTrace rankThreeTwistPair.rank rankThreeTwistPair.secondTrace ∧
      HasSimpleSelfPole (shellNorm 2) rankTwoTwistPair.firstTrace ∧
      HasBoundedCrossSum (shellNorm 2)
        rankTwoTwistPair.firstTrace rankTwoTwistPair.secondTrace ∧
      rankTwoTwistPair.firstTrace ≠ rankThreeTwistPair.firstTrace ∧
      rankTwoTwistPair.secondTrace ≠ rankThreeTwistPair.secondTrace := by
  rcases generalRankTwistPair_satisfies_all_predicates (by norm_num : 2 ≤ 2) with
    ⟨_, _, _, h₄, _, h₆⟩
  have hub₁ : IsUnitarilyBoundedTrace 2 rankTwoTwistPair.firstTrace := fun v ↦ by
    dsimp [rankTwoTwistPair]
    split_ifs
    · norm_num
    · norm_num
  have hub₃ : IsUnitarilyBoundedTrace 3 rankThreeTwistPair.secondTrace := fun v ↦ by
    dsimp [rankThreeTwistPair]
    split_ifs
    · norm_num
    · norm_num
  have hnsq (v : ShellPlace 2) : Complex.normSq (rankTwoTwistPair.firstTrace v) =
      Complex.normSq ((generalRankTwistPair 2).firstTrace v) := by
    by_cases hv : v.1 = 0
    · simp [rankTwoTwistPair, generalRankTwistPair, hv]
    · simp [rankTwoTwistPair, generalRankTwistPair, hv]
  have hcr : crossTraceRe rankTwoTwistPair.firstTrace rankTwoTwistPair.secondTrace =
      crossTraceRe (generalRankTwistPair 2).firstTrace (generalRankTwistPair 2).secondTrace := by
    ext v
    by_cases hv : v.1 = 0
    · simp [crossTraceRe, rankTwoTwistPair, generalRankTwistPair, hv]
    · simp [crossTraceRe, rankTwoTwistPair, generalRankTwistPair, hv]
  let hv₀ : ShellPlace 2 := ⟨0, ⟨0, Nat.mul_pos zero_lt_two (one_le_shellBlockQuota 2 0)⟩⟩
  have hlt : hv₀.2.1 < shellBlockQuota 2 hv₀.1 := one_le_shellBlockQuota 2 0
  have hne₁ : rankTwoTwistPair.firstTrace ≠ rankThreeTwistPair.firstTrace := fun h ↦ by
    have h0 := congrArg Complex.im (congrFun h hv₀)
    simp [rankTwoTwistPair, rankThreeTwistPair, halfShellSign, hv₀, hlt] at h0
  have hne₂ : rankTwoTwistPair.secondTrace ≠ rankThreeTwistPair.secondTrace := fun h ↦ by
    have h0 := congrArg Complex.im (congrFun h hv₀)
    simp [rankTwoTwistPair, rankThreeTwistPair, halfShellSign, hv₀, hlt] at h0
  exact ⟨by
      simpa [halfShellSet] using upperDirichletDensity_firstBlockShellSet (d := 2) (by norm_num),
    hub₁, hub₃, by simpa only [HasSimpleSelfPole, hnsq] using h₄,
    by simpa only [HasBoundedCrossSum, hcr] using h₆, hne₁, hne₂⟩

/-- Density $\overline{\delta}(T_{\mathrm{half}}) = 1 / 2$ and twist sharpness for $n \ge 2$. -/
theorem quadraticTwist_halfShell_sharpness {n : ℕ} (hn : 2 ≤ n) :
    upperDirichletDensity (shellNorm 2) halfShellSet = ((1 / 2 : ℝ) : EReal) ∧
      (∀ v : ShellPlace 2, v ∉ halfShellSet →
        (generalRankTwistPair n).firstTrace v = (generalRankTwistPair n).secondTrace v) ∧
      (generalRankTwistPair n).firstTrace ≠ (generalRankTwistPair n).secondTrace ∧
      1 / (2 * (n : ℝ) ^ 2) < 1 / 2 := by
  have hagree : ∀ v : ShellPlace 2, v ∉ halfShellSet →
      (generalRankTwistPair n).firstTrace v = (generalRankTwistPair n).secondTrace v :=
    fun v hv ↦ by
      have hv' : ¬ v.2.1 < shellBlockQuota 2 v.1 := hv
      simp [generalRankTwistPair, halfShellSign, hv']
  have hne : (generalRankTwistPair n).firstTrace ≠ (generalRankTwistPair n).secondTrace := by
    intro heq
    have hpos : 0 < shellBlockQuota 2 0 := one_le_shellBlockQuota 2 0
    have hv₀ := congrFun heq (⟨0, ⟨0, by omega⟩⟩ : ShellPlace 2)
    dsimp [generalRankTwistPair, halfShellSign] at hv₀
    simp only [hpos, ↓reduceIte] at hv₀
    norm_num at hv₀
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact ⟨rankTwoTwistPair_satisfies_all_predicates.1, hagree, hne,
    one_div_lt_one_div_of_lt zero_lt_two (by nlinarith)⟩

/-- Subset $T_{\mathrm{crit}}(n) = \{(m, j) : j < q_m(2 n^2)\}$ of density $1 / (2 n^2)$. -/
def criticalShellSet (n : ℕ) : Set (ShellPlace (2 * n ^ 2)) :=
  {v : ShellPlace (2 * n ^ 2) | v.2.1 < shellBlockQuota (2 * n ^ 2) v.1}

/-- Critical trace pair taking $(n, -n)$, $(1, 1)$, and $(0, 0)$ on `ShellPlace (2 * n ^ 2)`. -/
def criticalBoundaryPair (n : ℕ) : TracePair (ShellPlace (2 * n ^ 2)) where
  rank := n
  firstTrace := fun v ↦
    let q := shellBlockQuota (2 * n ^ 2) v.1
    if v.2.1 < q then (n : ℂ) else if v.2.1 < (n ^ 2 + 1) * q then 1 else 0
  secondTrace := fun v ↦
    let q := shellBlockQuota (2 * n ^ 2) v.1
    if v.2.1 < q then -(n : ℂ) else if v.2.1 < (n ^ 2 + 1) * q then 1 else 0

/-- Admissibility of `criticalBoundaryPair n` across unitary bounds, self-poles, and cross-sum. -/
theorem criticalBoundaryPair_satisfies_hypotheses {n : ℕ} (hn : 2 ≤ n) :
    IsUnitarilyBoundedTrace n (criticalBoundaryPair n).firstTrace ∧
      IsUnitarilyBoundedTrace n (criticalBoundaryPair n).secondTrace ∧
      HasSimpleSelfPole (shellNorm (2 * n ^ 2)) (criticalBoundaryPair n).firstTrace ∧
      HasSimpleSelfPole (shellNorm (2 * n ^ 2)) (criticalBoundaryPair n).secondTrace ∧
      HasBoundedCrossSum (shellNorm (2 * n ^ 2))
        (criticalBoundaryPair n).firstTrace (criticalBoundaryPair n).secondTrace := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hkd : n ^ 2 + 1 ≤ 2 * n ^ 2 := by nlinarith
  have hsum_d : (n : ℝ) ^ 2 + ((n ^ 2 : ℕ) : ℝ) * 1 = ((2 * n ^ 2 : ℕ) : ℝ) := by
    push_cast
    ring
  have hsum_z : -((n : ℝ) ^ 2) + ((n ^ 2 : ℕ) : ℝ) * 1 = 0 := by
    push_cast
    ring
  have hub₁ : IsUnitarilyBoundedTrace n (criticalBoundaryPair n).firstTrace := fun v ↦ by
    dsimp [criticalBoundaryPair]
    split_ifs
    · simp
    · simpa using (by linarith : (1 : ℝ) ≤ n)
    · simp
  have hub₂ : IsUnitarilyBoundedTrace n (criticalBoundaryPair n).secondTrace := fun v ↦ by
    dsimp [criticalBoundaryPair]
    split_ifs
    · simp
    · simpa using (by linarith : (1 : ℝ) ≤ n)
    · simp
  refine ⟨hub₁, hub₂,
    hasSimpleSelfPole_of_threeBlock hkd hsum_d fun v ↦ ?_,
    hasSimpleSelfPole_of_threeBlock hkd hsum_d fun v ↦ ?_,
    hasBoundedCrossSum_of_threeBlock hkd hsum_z fun v ↦ ?_⟩
  · dsimp [criticalBoundaryPair, threeBlockShellFn]
    split_ifs
    · simp [sq]
    · simp
    · simp
  · dsimp [criticalBoundaryPair, threeBlockShellFn]
    split_ifs
    · simp [sq]
    · simp
    · simp
  · dsimp [criticalBoundaryPair, crossTraceRe, threeBlockShellFn]
    split_ifs
    · simp [sq]
    · simp
    · simp

/-- **Abstract Threshold Sharpness at $\overline{\delta}(T) = 1 / (2 n^2)$**: for $n \ge 2$,
`criticalBoundaryPair n` agrees outside `criticalShellSet n` yet has distinct components. -/
theorem criticalBoundary_sharpness_at_inv_two_sq {n : ℕ} (hn : 2 ≤ n) :
    upperDirichletDensity (shellNorm (2 * n ^ 2)) (criticalShellSet n) =
        ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) ∧
      (∀ v : ShellPlace (2 * n ^ 2), v ∉ criticalShellSet n →
        (criticalBoundaryPair n).firstTrace v = (criticalBoundaryPair n).secondTrace v) ∧
      (criticalBoundaryPair n).firstTrace ≠ (criticalBoundaryPair n).secondTrace := by
  let d : ℕ := 2 * n ^ 2
  have hd_ge : 1 ≤ d := Nat.mul_pos zero_lt_two (pow_pos (by omega) 2)
  have hdens : upperDirichletDensity (shellNorm d) (criticalShellSet n) =
      ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) := by
    have hraw := upperDirichletDensity_firstBlockShellSet (d := d) hd_ge
    have hd_cast : ((d : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 := by simp [d]
    simpa [criticalShellSet, d, hd_cast] using hraw
  have hagree : ∀ v : ShellPlace d, v ∉ criticalShellSet n →
      (criticalBoundaryPair n).firstTrace v = (criticalBoundaryPair n).secondTrace v :=
    fun v hv ↦ by
      have hv' : ¬ v.2.1 < shellBlockQuota (2 * n ^ 2) v.1 := hv
      dsimp [criticalBoundaryPair]
      simp only [hv', ↓reduceIte]
  have hne : (criticalBoundaryPair n).firstTrace ≠ (criticalBoundaryPair n).secondTrace := by
    intro heq
    have hpos : 0 < shellBlockQuota d 0 := one_le_shellBlockQuota d 0
    have hv₀ := congrFun heq (⟨0, ⟨0, Nat.mul_pos hd_ge hpos⟩⟩ : ShellPlace d)
    dsimp [criticalBoundaryPair] at hv₀
    have hpos' : 0 < shellBlockQuota (2 * n ^ 2) 0 := hpos
    simp only [hpos', ↓reduceIte] at hv₀
    have htwo_z : (2 : ℂ) * (n : ℂ) = 0 := by linear_combination hv₀
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)) htwo_z
  exact ⟨hdens, hagree, hne⟩

end DyadicShellRealizationsAndSharpness

end NumberTheory.Automorphic.SparsePlaceIsolation
