module

public import PaperLib.Analysis.NormedSpace.FullRotundity
public import PaperLib.Analysis.NormedSpace.NearlyUniformConvexity
public import PaperLib.Analysis.ValleePoussin.Space

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.PSeries

/-!
# Modular Calculus, Truncations, and Strict Convexity on `ValleePoussinLp`

This module develops coordinate head/tail truncations (`coordHead`, `coordTail`), head/tail
modulars (`vpHeadModular`, `vpTailModular`), uniform continuity of `vpTailModular` and `vpModular`,
Shue's `p = 1` degeneracy on `CesaroLp`, Cantor--Tychonoff coordinatewise subsequence extraction,
and strict convexity (`StrictConvexSpace ℝ`) of `ValleePoussinLp` for `1 < p`.

## Main declarations

* `coordHead`, `coordTail`, `coordHead_add_coordTail`, `coordHead_eq_sum_single`: coordinate head
  and tail truncations on `ℕ → E`.
* `vpHeadModular`, `vpTailModular`, `vpHeadModular_add_vpTailModular_eq_vpModular`,
  `vpTailModular_add_rpow_le`, `rpow_vpTailModular_sub_le`: head and tail modulars, splitting, and
  Minkowski inequalities on tail blocks.
* `ValleePoussinLp.coordHead`, `ValleePoussinLp.coordTail`,
  `ValleePoussinLp.tendsto_vpTailModular_zero`, `ValleePoussinLp.tendsto_norm_coordTail_zero`,
  `ValleePoussinLp.tendsto_coordHead`, `ValleePoussinLp.coordHead_eq_sum_single`: bundled
  truncations and tail convergence.
* `ValleePoussinLp.exists_vpTailModular_add_sub_lt`, `ValleePoussinLp.exists_vpModular_add_sub_lt`:
  uniform continuity of `vpTailModular` (uniformly in `M`) and `vpModular` on modular-bounded sets.
* `memVpLp_cesaroWeight_one_iff`: Shue's `p = 1` degeneracy (`ces₁ = {0}`).
* `ValleePoussinLp.exists_strictMono_tendsto_apply_of_norm_le`,
  `ValleePoussinLp.eq_of_vpAbsMean_eq_and_norm_add_eq`, `ValleePoussinLp.strictConvexSpace`:
  Cantor--Tychonoff diagonal extraction and strict convexity (`StrictConvexSpace ℝ`).
-/

@[expose] public section

open Filter Finset Metric
open scoped Topology

/-! ### Coordinate head and tail truncations on `ℕ → E` -/

section CoordTrunc

variable {E : Type*}

/-- Coordinate head truncation keeping indices `j < m`. -/
def coordHead [Zero E] (m : ℕ) (x : ℕ → E) (j : ℕ) : E :=
  if j < m then x j else 0

/-- Coordinate tail truncation keeping indices `m ≤ j`. -/
def coordTail [Zero E] (m : ℕ) (x : ℕ → E) (j : ℕ) : E :=
  if m ≤ j then x j else 0

@[simp, grind =]
theorem coordHead_apply [Zero E] (m : ℕ) (x : ℕ → E) (j : ℕ) :
    coordHead m x j = if j < m then x j else 0 :=
  rfl

@[simp, grind =]
theorem coordTail_apply [Zero E] (m : ℕ) (x : ℕ → E) (j : ℕ) :
    coordTail m x j = if m ≤ j then x j else 0 :=
  rfl

@[simp, grind =]
theorem coordHead_zero [Zero E] (m : ℕ) : coordHead m (0 : ℕ → E) = 0 := by
  ext j; simp

@[simp, grind =]
theorem coordTail_zero [Zero E] (m : ℕ) : coordTail m (0 : ℕ → E) = 0 := by
  ext j; simp

section GroupSMul

variable [AddCommGroup E]

@[simp, grind =]
theorem coordHead_neg (m : ℕ) (x : ℕ → E) : coordHead m (-x) = -coordHead m x := by
  ext j; by_cases hj : j < m <;> simp [hj]

@[simp, grind =]
theorem coordTail_neg (m : ℕ) (x : ℕ → E) : coordTail m (-x) = -coordTail m x := by
  ext j; by_cases hj : m ≤ j <;> simp [hj]

@[simp, grind =]
theorem coordHead_add (m : ℕ) (x y : ℕ → E) :
    coordHead m (x + y) = coordHead m x + coordHead m y := by
  ext j; by_cases hj : j < m <;> simp [hj]

@[simp, grind =]
theorem coordTail_add (m : ℕ) (x y : ℕ → E) :
    coordTail m (x + y) = coordTail m x + coordTail m y := by
  ext j; by_cases hj : m ≤ j <;> simp [hj]

@[simp, grind =]
theorem coordHead_sub (m : ℕ) (x y : ℕ → E) :
    coordHead m (x - y) = coordHead m x - coordHead m y := by
  ext j; by_cases hj : j < m <;> simp [hj]

@[simp, grind =]
theorem coordTail_sub (m : ℕ) (x y : ℕ → E) :
    coordTail m (x - y) = coordTail m x - coordTail m y := by
  ext j; by_cases hj : m ≤ j <;> simp [hj]

@[simp, grind =]
theorem coordHead_add_coordTail (m : ℕ) (x : ℕ → E) :
    coordHead m x + coordTail m x = x := by
  ext j
  by_cases hj : j < m
  · have hge : ¬ m ≤ j := not_le.2 hj
    simp [hj, hge]
  · have hge : m ≤ j := not_lt.1 hj
    simp [hj, hge]

/-- Head truncation equals the finite sum of single-coordinate sequences over `j < m`. -/
theorem coordHead_eq_sum_single (m : ℕ) (x : ℕ → E) :
    coordHead m x = ∑ i ∈ Finset.range m, (Pi.single i (x i) : ℕ → E) := by
  classical
  ext j
  rw [coordHead_apply, Finset.sum_apply]
  have hterm : ∀ i ∈ Finset.range m, (Pi.single i (x i) : ℕ → E) j = if i = j then x j else 0 :=
    fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

end GroupSMul

/-- Head truncation commutes with scalar multiplication. -/
theorem coordHead_smul {R : Type*} [AddZeroClass E] [SMulZeroClass R E]
    (m : ℕ) (c : R) (x : ℕ → E) :
    coordHead m (c • x) = c • coordHead m x := by
  ext j; by_cases hj : j < m <;> simp [hj]

/-- Tail truncation commutes with scalar multiplication. -/
theorem coordTail_smul {R : Type*} [AddZeroClass E] [SMulZeroClass R E]
    (m : ℕ) (c : R) (x : ℕ → E) :
    coordTail m (c • x) = c • coordTail m x := by
  ext j; by_cases hj : m ≤ j <;> simp [hj]

section Seminormed

variable [SeminormedAddCommGroup E]

/-- Pointwise norm bound `‖coordHead m x j‖ ≤ ‖x j‖`. -/
theorem norm_coordHead_le (m : ℕ) (x : ℕ → E) (j : ℕ) : ‖coordHead m x j‖ ≤ ‖x j‖ := by
  rw [coordHead_apply]; split_ifs <;> simp [norm_nonneg]

/-- Pointwise norm bound `‖coordTail m x j‖ ≤ ‖x j‖`. -/
theorem norm_coordTail_le (m : ℕ) (x : ℕ → E) (j : ℕ) : ‖coordTail m x j‖ ≤ ‖x j‖ := by
  rw [coordTail_apply]; split_ifs <;> simp [norm_nonneg]

/-- Head truncations preserve `MemVpLp` membership. -/
theorem memVpLp_coordHead {lam : ℕ → ℝ} {p : ℝ} (hlam : ∀ k, 0 ≤ lam k) (hp : 0 ≤ p)
    (m : ℕ) {x : ℕ → E} (hx : MemVpLp lam p x) : MemVpLp lam p (coordHead m x) :=
  hx.of_norm_le hlam hp (norm_coordHead_le m x)

/-- Tail truncations preserve `MemVpLp` membership. -/
theorem memVpLp_coordTail {lam : ℕ → ℝ} {p : ℝ} (hlam : ∀ k, 0 ≤ lam k) (hp : 0 ≤ p)
    (m : ℕ) {x : ℕ → E} (hx : MemVpLp lam p x) : MemVpLp lam p (coordTail m x) :=
  hx.of_norm_le hlam hp (norm_coordTail_le m x)

end Seminormed

end CoordTrunc

/-! ### Head and tail modulars -/

section HeadTailModular

variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ} {x y : ℕ → E}

/-- Finite head partial sum `∑ k < M, (vpAbsMean lam x k) ^ p`. -/
noncomputable def vpHeadModular (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) : ℝ :=
  ∑ k ∈ Finset.range M, (vpAbsMean lam x k) ^ p

/-- Infinite tail series `∑' k, (vpAbsMean lam x (M + k)) ^ p`. -/
noncomputable def vpTailModular (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) : ℝ :=
  ∑' k, (vpAbsMean lam x (M + k)) ^ p

/-- Definitional unfolding of `vpHeadModular`. -/
theorem vpHeadModular_def (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    vpHeadModular lam p M x = ∑ k ∈ Finset.range M, (vpAbsMean lam x k) ^ p :=
  rfl

/-- Definitional unfolding of `vpTailModular`. -/
theorem vpTailModular_def (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    vpTailModular lam p M x = ∑' k, (vpAbsMean lam x (M + k)) ^ p :=
  rfl

/-- Nonnegativity of the head modular `vpHeadModular` under nonnegative weights. -/
theorem vpHeadModular_nonneg (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    0 ≤ vpHeadModular lam p M x :=
  Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam k) x) p

/-- Nonnegativity of the tail modular `vpTailModular` under nonnegative weights. -/
theorem vpTailModular_nonneg (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    0 ≤ vpTailModular lam p M x :=
  tsum_nonneg fun k ↦ Real.rpow_nonneg (vpAbsMean_nonneg (hlam (M + k)) x) p

@[simp, grind =]
theorem vpHeadModular_zero_cutoff (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    vpHeadModular lam p 0 x = 0 := by
  simp [vpHeadModular]

@[simp, grind =]
theorem vpTailModular_zero_cutoff (lam : ℕ → ℝ) (p : ℝ) (x : ℕ → E) :
    vpTailModular lam p 0 x = vpModular lam p x := by
  rw [vpTailModular_def, vpModular_def]
  simp only [zero_add]

@[simp, grind =]
theorem vpHeadModular_zero (lam : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) (M : ℕ) :
    vpHeadModular lam p M (0 : ℕ → E) = 0 := by
  simp [vpHeadModular, Real.zero_rpow hp]

@[simp, grind =]
theorem vpTailModular_zero (lam : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) (M : ℕ) :
    vpTailModular lam p M (0 : ℕ → E) = 0 := by
  simp [vpTailModular, Real.zero_rpow hp]

@[simp, grind =]
theorem vpHeadModular_neg (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    vpHeadModular lam p M (-x) = vpHeadModular lam p M x := by
  simp [vpHeadModular]

@[simp, grind =]
theorem vpTailModular_neg (lam : ℕ → ℝ) (p : ℝ) (M : ℕ) (x : ℕ → E) :
    vpTailModular lam p M (-x) = vpTailModular lam p M x := by
  rw [vpTailModular_def, vpTailModular_def]
  simp only [vpAbsMean_neg]

/-- Positive homogeneity of `vpHeadModular` of degree `p`. -/
theorem vpHeadModular_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (M : ℕ) (c : 𝕜) (x : ℕ → E) :
    vpHeadModular lam p M (c • x) = ‖c‖ ^ p * vpHeadModular lam p M x := by
  rw [vpHeadModular_def, vpHeadModular_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vpAbsMean_smul, Real.mul_rpow (norm_nonneg c) (vpAbsMean_nonneg (hlam k) x)]

/-- Positive homogeneity of `vpTailModular` of degree `p`. -/
theorem vpTailModular_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hlam : ∀ k, 0 ≤ lam k) (p : ℝ) (M : ℕ) (c : 𝕜) (x : ℕ → E) :
    vpTailModular lam p M (c • x) = ‖c‖ ^ p * vpTailModular lam p M x := by
  rw [vpTailModular_def, vpTailModular_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [vpAbsMean_smul, Real.mul_rpow (norm_nonneg c) (vpAbsMean_nonneg (hlam (M + k)) x)]

/-- Difference of two head modulars equals the interval block sum over `Ico M₁ M₂`. -/
theorem vpHeadModular_sub_eq_sum_Ico {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (lam : ℕ → ℝ) (p : ℝ)
    (x : ℕ → E) :
    vpHeadModular lam p M₂ x - vpHeadModular lam p M₁ x =
      ∑ k ∈ Finset.Ico M₁ M₂, (vpAbsMean lam x k) ^ p :=
  (Finset.sum_Ico_eq_sub _ hM).symm

/-- Modular splitting identity `vpHeadModular lam p M x + vpTailModular lam p M x = vpModular`. -/
theorem vpHeadModular_add_vpTailModular_eq_vpModular {M : ℕ} (hx : MemVpLp lam p x) :
    vpHeadModular lam p M x + vpTailModular lam p M x = vpModular lam p x := by
  rw [vpHeadModular_def, vpTailModular_def, vpModular_def]
  simpa only [add_comm M] using hx.sum_add_tsum_nat_add M

/-- Decomposition of a tail modular at cutoff `M₁` across a second cutoff `M₂`. -/
theorem vpTailModular_eq_sub_add_vpTailModular {M₁ M₂ : ℕ} (hx : MemVpLp lam p x) :
    vpTailModular lam p M₁ x =
      (vpHeadModular lam p M₂ x - vpHeadModular lam p M₁ x) + vpTailModular lam p M₂ x := by
  have h1 := vpHeadModular_add_vpTailModular_eq_vpModular (M := M₁) hx
  have h2 := vpHeadModular_add_vpTailModular_eq_vpModular (M := M₂) hx
  linarith

/-- The head modular is bounded above by the full modular. -/
theorem vpHeadModular_le_vpModular (hlam : ∀ k, 0 ≤ lam k) (M : ℕ) (hx : MemVpLp lam p x) :
    vpHeadModular lam p M x ≤ vpModular lam p x := by
  have h := vpHeadModular_add_vpTailModular_eq_vpModular (M := M) hx
  linarith [vpTailModular_nonneg hlam p M x]

/-- The tail modular is bounded above by the full modular. -/
theorem vpTailModular_le_vpModular (hlam : ∀ k, 0 ≤ lam k) (M : ℕ) (hx : MemVpLp lam p x) :
    vpTailModular lam p M x ≤ vpModular lam p x := by
  have h := vpHeadModular_add_vpTailModular_eq_vpModular (M := M) hx
  linarith [vpHeadModular_nonneg hlam p M x]

/-- Continuity of the finite head modular under coordinatewise convergence on indices `j < M`. -/
theorem tendsto_vpHeadModular_of_pointwise {ι : Type*} {F : Filter ι} (lam : ℕ → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (M : ℕ) {u : ι → ℕ → E} {y : ℕ → E}
    (h : ∀ j < M, Tendsto (fun n ↦ u n j) F (𝓝 (y j))) :
    Tendsto (fun n ↦ vpHeadModular lam p M (u n)) F (𝓝 (vpHeadModular lam p M y)) := by
  refine tendsto_finsetSum (Finset.range M) fun k hk ↦ ?_
  have hk_lt : k < M := Finset.mem_range.1 hk
  have hmean := tendsto_vpAbsMean_of_pointwise lam k fun j hj ↦
    h j ((le_of_mem_vpBlock hj).trans_lt hk_lt)
  exact ((Real.continuous_rpow_const hp).tendsto _).comp hmean

/-- The `k`-th absolute mean of `coordTail M x` vanishes whenever `k < M`. -/
theorem vpAbsMean_coordTail_eq_zero_of_lt (lam : ℕ → ℝ) {k M : ℕ} (hk : k < M) (x : ℕ → E) :
    vpAbsMean lam (coordTail M x) k = 0 := by
  rw [vpAbsMean_def]
  have hzero : ∑ j ∈ vpBlock lam k, ‖coordTail M x j‖ = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : ¬ M ≤ j := not_le.2 ((le_of_mem_vpBlock hj).trans_lt hk)
    simp [hnot]
  rw [hzero, mul_zero]

/-- The `M`-th head modular of `coordTail M x` vanishes. -/
theorem vpHeadModular_coordTail_eq_zero (lam : ℕ → ℝ) {p : ℝ} (hp : p ≠ 0) (M : ℕ)
    (x : ℕ → E) : vpHeadModular lam p M (coordTail M x) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [vpAbsMean_coordTail_eq_zero_of_lt lam (Finset.mem_range.1 hk) x, Real.zero_rpow hp]

/-- The full modular of `coordTail M x` is bounded above by the `M`-th tail modular of `x`. -/
theorem vpModular_coordTail_le_vpTailModular (hlam : ∀ k, 0 ≤ lam k) {p : ℝ} (hp : 0 < p)
    (M : ℕ) (hx : MemVpLp lam p x) :
    vpModular lam p (coordTail M x) ≤ vpTailModular lam p M x := by
  have htail : MemVpLp lam p (coordTail M x) := memVpLp_coordTail hlam hp.le M hx
  rw [← vpHeadModular_add_vpTailModular_eq_vpModular (M := M) htail,
    vpHeadModular_coordTail_eq_zero lam hp.ne' M x, zero_add, vpTailModular_def, vpTailModular_def]
  have hs1 : Summable (fun k ↦ (vpAbsMean lam (coordTail M x) (M + k)) ^ p) :=
    ((summable_nat_add_iff M).2 htail).congr fun k ↦ by rw [add_comm]
  have hs2 : Summable (fun k ↦ (vpAbsMean lam x (M + k)) ^ p) :=
    ((summable_nat_add_iff M).2 hx).congr fun k ↦ by rw [add_comm]
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
  exact Real.rpow_le_rpow (vpAbsMean_nonneg (hlam (M + k)) _)
    (vpAbsMean_mono (hlam (M + k)) fun j _ ↦ norm_coordTail_le M x j) hp.le

/-- Finite subadditivity of `vpAbsMean` over a `Finset` sum of sequences. -/
theorem vpAbsMean_sum_le {ι : Type*} {k : ℕ} (hlam : 0 ≤ lam k) (s : Finset ι) (f : ι → ℕ → E) :
    vpAbsMean lam (∑ i ∈ s, f i) k ≤ ∑ i ∈ s, vpAbsMean lam (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vpAbsMean_add_le hlam _ _).trans (add_le_add le_rfl ih)

private lemma toLp_tail_memℓp (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p) (M : ℕ)
    (hx : MemVpLp lam p x) : Memℓp (fun k ↦ vpAbsMean lam x (M + k)) (ENNReal.ofReal p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
    exact zero_lt_one.trans_le hp
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  refine (((summable_nat_add_iff M).2 hx).congr fun k ↦ by rw [add_comm]).congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam (M + k)) x)]

private lemma norm_toLp_tail (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p) (M : ℕ)
    (hx : MemVpLp lam p x) :
    ‖(⟨fun k ↦ vpAbsMean lam x (M + k), toLp_tail_memℓp hlam hp M hx⟩ :
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))‖ = (vpTailModular lam p M x) ^ (1 / p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0]
    exact zero_lt_one.trans_le hp
  rw [lp.norm_eq_tsum_rpow hp_pos, ENNReal.toReal_ofReal hp0, vpTailModular_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam (M + k)) x)]

/-- Tail Minkowski inequality via `lp`: `(vpTailModular lam p M (x + y)) ^ (1 / p) ≤ ...`. -/
theorem vpTailModular_add_rpow_le (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p) (M : ℕ)
    (hx : MemVpLp lam p x) (hy : MemVpLp lam p y) :
    (vpTailModular lam p M (x + y)) ^ (1 / p) ≤
      (vpTailModular lam p M x) ^ (1 / p) + (vpTailModular lam p M y) ^ (1 / p) := by
  let q : ENNReal := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let lx : lp (fun _ : ℕ ↦ ℝ) q := ⟨_, toLp_tail_memℓp hlam hp M hx⟩
  let ly : lp (fun _ : ℕ ↦ ℝ) q := ⟨_, toLp_tail_memℓp hlam hp M hy⟩
  let lxy : lp (fun _ : ℕ ↦ ℝ) q := ⟨_, toLp_tail_memℓp hlam hp M (hx.add hlam hp hy)⟩
  have hmono : ‖lxy‖ ≤ ‖lx + ly‖ := by
    refine lp.norm_mono hq0 fun k ↦ ?_
    change ‖vpAbsMean lam (x + y) (M + k)‖ ≤
      ‖vpAbsMean lam x (M + k) + vpAbsMean lam y (M + k)‖
    rw [Real.norm_of_nonneg (vpAbsMean_nonneg (hlam (M + k)) _),
      Real.norm_of_nonneg (add_nonneg (vpAbsMean_nonneg (hlam (M + k)) x)
        (vpAbsMean_nonneg (hlam (M + k)) y))]
    exact vpAbsMean_add_le (hlam (M + k)) x y
  have htri : ‖lxy‖ ≤ ‖lx‖ + ‖ly‖ := hmono.trans (norm_add_le lx ly)
  simpa only [lxy, lx, ly, q, norm_toLp_tail hlam hp M hx, norm_toLp_tail hlam hp M hy,
    norm_toLp_tail hlam hp M (hx.add hlam hp hy)] using htri

/-- Reverse triangle inequality for the `1 / p`-th power of `vpTailModular`. -/
theorem rpow_vpTailModular_sub_le (hlam : ∀ k, 0 ≤ lam k) (hp : 1 ≤ p) (M : ℕ)
    (hx : MemVpLp lam p x) (hy : MemVpLp lam p y) :
    |(vpTailModular lam p M (x + y)) ^ (1 / p) - (vpTailModular lam p M x) ^ (1 / p)| ≤
      (vpTailModular lam p M y) ^ (1 / p) := by
  have h1 : (vpTailModular lam p M (x + y)) ^ (1 / p) ≤
      (vpTailModular lam p M x) ^ (1 / p) + (vpTailModular lam p M y) ^ (1 / p) :=
    vpTailModular_add_rpow_le hlam hp M hx hy
  have h2 : (vpTailModular lam p M x) ^ (1 / p) ≤
      (vpTailModular lam p M (x + y)) ^ (1 / p) + (vpTailModular lam p M y) ^ (1 / p) := by
    have hsum := vpTailModular_add_rpow_le hlam hp M (hx.add hlam hp hy) hy.neg
    have heq : x + y + (-y) = x := by ext j; simp
    rw [heq, vpTailModular_neg (E := E)] at hsum
    exact hsum
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end HeadTailModular

/-! ### Shue's `p = 1` degeneracy on `CesaroLp` -/

section ShueOne

/-- **Shue's `p = 1` degeneracy**: `ces₁ = {0}` in any normed group. -/
theorem memVpLp_cesaroWeight_one_iff {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} :
    MemVpLp cesaroWeight 1 x ↔ x = 0 := by
  constructor
  · intro hx
    rw [memVpLp_iff] at hx
    by_contra hx0
    have hex : ∃ i : ℕ, x i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hx0 (funext hnone)
    obtain ⟨i, hi⟩ := hex
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.2 hi
    have hbound : ∀ k : ℕ, ‖x i‖ * ((k + 1 + i : ℕ) : ℝ)⁻¹ ≤
        (vpAbsMean cesaroWeight x (k + i)) ^ (1 : ℝ) := by
      intro k
      rw [Real.rpow_one, vpAbsMean_def, cesaroWeight_apply, vpBlock_cesaroWeight]
      have hsingle : ‖x i‖ ≤ ∑ j ∈ Finset.range (k + i + 1), ‖x j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_range.2 (by omega))
      have hcast : ((k + i : ℕ) : ℝ) + 1 = ((k + 1 + i : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, mul_comm ‖x i‖]
      exact mul_le_mul_of_nonneg_left hsingle (inv_nonneg.2 (Nat.cast_nonneg _))
    have hshift : Summable (fun k : ℕ ↦ (vpAbsMean cesaroWeight x (k + i)) ^ (1 : ℝ)) :=
      (summable_nat_add_iff i).2 hx
    have hdiv_sum : Summable (fun k : ℕ ↦ ‖x i‖ * ((k + 1 + i : ℕ) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hshift
    have hinv_sum : Summable (fun k : ℕ ↦ ((k + (1 + i) : ℕ) : ℝ)⁻¹) := by
      have h := hdiv_sum.mul_left (‖x i‖⁻¹)
      refine h.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hxi_pos.ne', one_mul, show k + 1 + i = k + (1 + i) by omega]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (1 + i)).1 hinv_sum)
  · rintro rfl
    exact MemVpLp.zero cesaroWeight one_ne_zero

/-- Non-vacuity witness showing single coordinate vector `Pi.single 0 1` fails `ces₁`. -/
theorem not_memVpLp_cesaroWeight_one_single :
    ¬ MemVpLp cesaroWeight 1 (Pi.single (0 : ℕ) (1 : ℝ) : ℕ → ℝ) := by
  rw [memVpLp_cesaroWeight_one_iff]
  intro h
  have h0 : (Pi.single (0 : ℕ) (1 : ℝ) : ℕ → ℝ) 0 = 0 := congrFun h 0
  simp at h0

end ShueOne

namespace ValleePoussinLp

/-! ### Truncations and modular uniform continuity on `ValleePoussinLp` -/

section Truncations

variable {E : Type*} [NormedAddCommGroup E] {lam : ℕ → ℝ} {p : ℝ}
variable [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

/-- Head truncation `coordHead M x` bundled in `ValleePoussinLp E lam p`. -/
def coordHead (M : ℕ) (x : ValleePoussinLp E lam p) : ValleePoussinLp E lam p :=
  mk (_root_.coordHead M x)
    (memVpLp_coordHead hlam.out.nonneg (zero_le_one.trans hp.out) M x.memVpLp)

/-- Tail truncation `coordTail M x` bundled in `ValleePoussinLp E lam p`. -/
def coordTail (M : ℕ) (x : ValleePoussinLp E lam p) : ValleePoussinLp E lam p :=
  mk (_root_.coordTail M x)
    (memVpLp_coordTail hlam.out.nonneg (zero_le_one.trans hp.out) M x.memVpLp)

@[simp]
theorem coe_coordHead (M : ℕ) (x : ValleePoussinLp E lam p) :
    (coordHead M x : ℕ → E) = _root_.coordHead M x :=
  rfl

@[simp]
theorem coe_coordTail (M : ℕ) (x : ValleePoussinLp E lam p) :
    (coordTail M x : ℕ → E) = _root_.coordTail M x :=
  rfl

@[simp]
theorem coordHead_apply (M : ℕ) (x : ValleePoussinLp E lam p) (j : ℕ) :
    coordHead M x j = if j < M then x j else 0 :=
  rfl

@[simp]
theorem coordTail_apply (M : ℕ) (x : ValleePoussinLp E lam p) (j : ℕ) :
    coordTail M x j = if M ≤ j then x j else 0 :=
  rfl

@[simp]
theorem coordHead_sub (M : ℕ) (x y : ValleePoussinLp E lam p) :
    coordHead M (x - y) = coordHead M x - coordHead M y := by
  ext j; simp only [sub_apply, coordHead_apply]; split_ifs <;> simp

@[simp]
theorem coordTail_sub (M : ℕ) (x y : ValleePoussinLp E lam p) :
    coordTail M (x - y) = coordTail M x - coordTail M y := by
  ext j; simp only [sub_apply, coordTail_apply]; split_ifs <;> simp

@[simp]
theorem coordHead_add_coordTail (M : ℕ) (x : ValleePoussinLp E lam p) :
    coordHead M x + coordTail M x = x := by
  ext j
  by_cases hj : j < M
  · have hge : ¬ M ≤ j := not_le.2 hj
    simp [hj, hge]
  · have hge : M ≤ j := not_lt.1 hj
    simp [hj, hge]

/-- The norm of a head truncation does not exceed the norm of the sequence. -/
theorem norm_coordHead_le (M : ℕ) (x : ValleePoussinLp E lam p) :
    ‖coordHead M x‖ ≤ ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0, norm_rpow_eq_vpModular,
    norm_rpow_eq_vpModular, coe_coordHead]
  exact vpModular_mono hlam.out.nonneg hp0.le (_root_.norm_coordHead_le M x) x.memVpLp

/-- The norm of a tail truncation does not exceed the norm of the sequence. -/
theorem norm_coordTail_le (M : ℕ) (x : ValleePoussinLp E lam p) :
    ‖coordTail M x‖ ≤ ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0, norm_rpow_eq_vpModular,
    norm_rpow_eq_vpModular, coe_coordTail]
  exact vpModular_mono hlam.out.nonneg hp0.le (_root_.norm_coordTail_le M x) x.memVpLp

/-- The full modular of `coordTail M x` is bounded above by the `M`-th tail modular of `x`. -/
theorem vpModular_coordTail_le_vpTailModular (M : ℕ) (x : ValleePoussinLp E lam p) :
    vpModular lam p (coordTail M x) ≤ vpTailModular lam p M x :=
  _root_.vpModular_coordTail_le_vpTailModular hlam.out.nonneg (zero_lt_one.trans_le hp.out) M
    x.memVpLp

/-- Norm bound `‖coordTail M x‖ ≤ (vpTailModular lam p M x) ^ (1 / p)`. -/
theorem norm_coordTail_le_rpow_vpTailModular (M : ℕ) (x : ValleePoussinLp E lam p) :
    ‖coordTail M x‖ ≤ (vpTailModular lam p M x) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [norm_def, coe_coordTail]
  exact Real.rpow_le_rpow (vpModular_nonneg hlam.out.nonneg p _)
    (vpModular_coordTail_le_vpTailModular M x) (by positivity)

omit hlam hp in
/-- Modular splitting `vpHeadModular lam p M x + vpTailModular lam p M x = vpModular lam p x`. -/
theorem vpHeadModular_add_vpTailModular_eq_vpModular (x : ValleePoussinLp E lam p) (M : ℕ) :
    vpHeadModular lam p M x + vpTailModular lam p M x = vpModular lam p x :=
  _root_.vpHeadModular_add_vpTailModular_eq_vpModular (M := M) x.memVpLp

omit hlam hp in
/-- Tail modulars `vpTailModular lam p M x` converge to `0` as the cutoff `M → ∞`. -/
theorem tendsto_vpTailModular_zero (x : ValleePoussinLp E lam p) :
    Tendsto (fun M ↦ vpTailModular lam p M x) atTop (𝓝 0) := by
  have hsum : Tendsto (fun M ↦ vpHeadModular lam p M x) atTop (𝓝 (vpModular lam p x)) := by
    rw [vpModular_def]
    exact x.memVpLp.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun M ↦ vpModular lam p x - vpHeadModular lam p M x) atTop
      (𝓝 (vpModular lam p x - vpModular lam p x)) :=
    tendsto_const_nhds.sub hsum
  rw [sub_self] at hdiff
  refine hdiff.congr fun M ↦ ?_
  linarith [vpHeadModular_add_vpTailModular_eq_vpModular x M]

private theorem sum_apply_vp {ι : Type*} (s : Finset ι)
    (f : ι → ValleePoussinLp E lam p) (j : ℕ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Finite-rank expansion of `coordHead M x` as the sum of coordinate unit vectors over `i < M`. -/
theorem coordHead_eq_sum_single (hp1 : 1 < p) (M : ℕ) (x : ValleePoussinLp E lam p) :
    coordHead M x = ∑ i ∈ Finset.range M, single (lam := lam) (p := p) hp1 i (x i) := by
  ext j
  rw [coordHead_apply, sum_apply_vp]
  have heq : (∑ i ∈ Finset.range M, (single hp1 i (x i) : ValleePoussinLp E lam p) j) =
      (∑ i ∈ Finset.range M, (Pi.single i (x i) : ℕ → E)) j := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [heq, ← _root_.coordHead_eq_sum_single M x, _root_.coordHead_apply]

/-- Scalar-valued finite-rank expansion of `coordHead M x` in terms of standard basis vectors. -/
theorem coordHead_eq_sum_smul_single {𝕜 : Type*} [NormedField 𝕜]
    (hp1 : 1 < p) (M : ℕ) (x : ValleePoussinLp 𝕜 lam p) :
    coordHead M x = ∑ i ∈ Finset.range M, x i • single (lam := lam) (p := p) hp1 i (1 : 𝕜) := by
  rw [coordHead_eq_sum_single hp1 M x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext j
  simp only [smul_apply, single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Norm convergence of tail truncations `coordTail M x → 0` as `M → ∞`. -/
theorem tendsto_norm_coordTail_zero (x : ValleePoussinLp E lam p) :
    Tendsto (fun M ↦ ‖coordTail M x‖) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hrpow : Tendsto (fun M ↦ (vpTailModular lam p M x) ^ (1 / p)) atTop (𝓝 0) := by
    have hc := ((Real.continuous_rpow_const (show 0 ≤ 1 / p by positivity)).tendsto 0).comp
      (tendsto_vpTailModular_zero x)
    rwa [Real.zero_rpow (one_div_ne_zero hp0.ne')] at hc
  exact squeeze_zero (fun M ↦ norm_nonneg _) (fun M ↦ norm_coordTail_le_rpow_vpTailModular M x)
    hrpow

/-- Norm convergence of head truncations `coordHead M x → x` as `M → ∞`. -/
theorem tendsto_coordHead (x : ValleePoussinLp E lam p) :
    Tendsto (fun M ↦ coordHead M x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_norm_coordTail_zero x).congr fun M ↦ ?_
  have hsub : coordHead M x - x = -coordTail M x := by
    have h := coordHead_add_coordTail M x
    calc coordHead M x - x = coordHead M x - (coordHead M x + coordTail M x) := by rw [h]
      _ = -coordTail M x := by abel
  rw [hsub, norm_neg]

/-- Uniform continuity of tail modulars `vpTailModular lam p M` on modular-bounded sets, with
modulus `δ > 0` independent of the cutoff `M`. -/
theorem exists_vpTailModular_add_sub_lt {ε L : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : ℕ) (x y : ValleePoussinLp E lam p),
      vpTailModular lam p M x ≤ L → vpTailModular lam p M y ≤ δ →
      |vpTailModular lam p M (x + y) - vpTailModular lam p M x| < ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  obtain ⟨δ, hδ, hunif⟩ :=
    NormedSpace.exists_abs_norm_add_rpow_sub_norm_rpow_lt_of_rpow_le (E := ℝ) hp0 L hε
  refine ⟨δ, hδ, fun M x y hx hy ↦ ?_⟩
  have htx_nn : 0 ≤ vpTailModular lam p M x := vpTailModular_nonneg hlam.out.nonneg p M x
  have hty_nn : 0 ≤ vpTailModular lam p M y := vpTailModular_nonneg hlam.out.nonneg p M y
  have htxy_nn : 0 ≤ vpTailModular lam p M (x + y) :=
    vpTailModular_nonneg hlam.out.nonneg p M (x + y)
  set a : ℝ := (vpTailModular lam p M x) ^ (1 / p)
  set c : ℝ := (vpTailModular lam p M (x + y)) ^ (1 / p)
  set b : ℝ := c - a
  have ha_nn : 0 ≤ a := Real.rpow_nonneg htx_nn _
  have hc_nn : 0 ≤ c := Real.rpow_nonneg htxy_nn _
  have ha_pow : ‖a‖ ^ p = vpTailModular lam p M x := by
    rw [Real.norm_of_nonneg ha_nn, ← Real.rpow_mul htx_nn, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hab_pow : ‖a + b‖ ^ p = vpTailModular lam p M (x + y) := by
    rw [show a + b = c by ring, Real.norm_of_nonneg hc_nn, ← Real.rpow_mul htxy_nn,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hb_le : ‖b‖ ≤ (vpTailModular lam p M y) ^ (1 / p) := by
    rw [Real.norm_eq_abs]
    exact rpow_vpTailModular_sub_le hlam.out.nonneg hp.out M x.memVpLp y.memVpLp
  have hb_pow : ‖b‖ ^ p ≤ δ := by
    calc ‖b‖ ^ p ≤ ((vpTailModular lam p M y) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg b) hb_le hp0.le
      _ = vpTailModular lam p M y := by
          rw [← Real.rpow_mul hty_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ δ := hy
  have hres := hunif (ha_pow.symm ▸ hx) hb_pow
  rwa [hab_pow, ha_pow] at hres

/-- Uniform continuity of the full modular `vpModular lam p` on modular-bounded sets. -/
theorem exists_vpModular_add_sub_lt {ε L : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : ValleePoussinLp E lam p),
      vpModular lam p x ≤ L → vpModular lam p y ≤ δ →
      |vpModular lam p (x + y) - vpModular lam p x| < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_vpTailModular_add_sub_lt (E := E) (lam := lam) (p := p) (L := L) hε
  refine ⟨δ, hδ, fun x y hx hy ↦ ?_⟩
  simpa only [vpTailModular_zero_cutoff] using h 0 x y (by simpa using hx) (by simpa using hy)

/-- **Cantor–Tychonoff diagonal extraction**: in a proper normed space `E`, every norm-bounded
sequence in `ValleePoussinLp E lam p` admits a coordinatewise convergent subsequence whose limit
belongs to `ValleePoussinLp E lam p` with the same norm bound. -/
theorem exists_strictMono_tendsto_apply_of_norm_le [ProperSpace E]
    {u : ℕ → ValleePoussinLp E lam p} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (y : ValleePoussinLp E lam p) (φ : ℕ → ℕ), StrictMono φ ∧ ‖y‖ ≤ C ∧
      ∀ j, Tendsto (fun n ↦ u (φ n) j) atTop (𝓝 (y j)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
  let K : Set (ℕ → E) := Set.univ.pi fun j ↦ closedBall (0 : E) (lam j * C)
  have hK_compact : IsCompact K := isCompact_univ_pi fun j ↦ isCompact_closedBall 0 (lam j * C)
  have hu_mem : ∀ n, (u n : ℕ → E) ∈ K := fun n j _ ↦ by
    rw [mem_closedBall_zero_iff]
    exact (norm_apply_le_lam_mul_norm (u n) j).trans
      (mul_le_mul_of_nonneg_left (hu n) (hlam.out.nonneg j))
  obtain ⟨y0, -, φ, hφ, hy_tend⟩ := hK_compact.isSeqCompact hu_mem
  have hcoord : ∀ j, Tendsto (fun n ↦ u (φ n) j) atTop (𝓝 (y0 j)) :=
    fun j ↦ (continuous_apply j).tendsto y0 |>.comp hy_tend
  obtain ⟨hy_mem, hy_norm⟩ := memVpLp_and_norm_le_of_tendsto (u := u ∘ φ) (y := y0) hC0
    (Eventually.of_forall fun n ↦ hu (φ n)) hcoord
  exact ⟨mk y0 hy_mem, φ, hφ, hy_norm, hcoord⟩

end Truncations

/-! ### Strict convexity (rotundity) of `ValleePoussinLp` for `1 < p` -/

section StrictConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {lam : ℕ → ℝ} {p : ℝ} [hlam : Fact (IsValleePoussinWeight lam)] [hp : Fact (1 ≤ p)]

omit hp in
/-- If two vectors in `ValleePoussinLp E lam p` (for strictly convex `E`) have identical absolute
means `vpAbsMean lam x k = vpAbsMean lam y k` and satisfy `‖x k + y k‖ = ‖x k‖ + ‖y k‖` for every
`k`, then `x = y`. -/
theorem eq_of_vpAbsMean_eq_and_norm_add_eq [StrictConvexSpace ℝ E] {x y : ValleePoussinLp E lam p}
    (hmean : ∀ k, vpAbsMean lam x k = vpAbsMean lam y k)
    (hadd : ∀ k, ‖x k + y k‖ = ‖x k‖ + ‖y k‖) : x = y := by
  have hnorm_eq : ∀ k, ‖x k‖ = ‖y k‖ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hsum : ∑ j ∈ vpBlock lam k, ‖x j‖ = ∑ j ∈ vpBlock lam k, ‖y j‖ := by
        have hmul : lam k * vpAbsMean lam x k = lam k * vpAbsMean lam y k :=
          congrArg (fun t : ℝ ↦ lam k * t) (hmean k)
        rw [vpAbsMean_def, vpAbsMean_def, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (hlam.out.ne_zero k), one_mul, one_mul] at hmul
        exact hmul
      have hk_mem : k ∈ vpBlock lam k := hlam.out.self_mem_vpBlock k
      rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem] at hsum
      have herase : ∑ j ∈ (vpBlock lam k).erase k, ‖x j‖ =
          ∑ j ∈ (vpBlock lam k).erase k, ‖y j‖ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k :=
          lt_of_le_of_ne (le_of_mem_vpBlock (Finset.mem_of_mem_erase hj))
            (Finset.ne_of_mem_erase hj)
        exact ih j hjk
      linarith
  ext k
  exact eq_of_norm_eq_of_norm_add_eq (hnorm_eq k) (hadd k)

/-- **Strict convexity of `ValleePoussinLp`**: whenever `1 < p` and `E` is strictly convex over `ℝ`,
`ValleePoussinLp E lam p` is strictly convex over `ℝ`. -/
theorem strictConvexSpace [StrictConvexSpace ℝ E] (hp1 : 1 < p) :
    StrictConvexSpace ℝ (ValleePoussinLp E lam p) := by
  rw [NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two]
  intro x y hx hy hxy
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hx1 : ‖x‖ = 1 := le_antisymm hx (by linarith [norm_add_le x y])
  have hy1 : ‖y‖ = 1 := le_antisymm hy (by linarith [norm_add_le x y])
  let m : ValleePoussinLp E lam p := (1 / 2 : ℝ) • (x + y)
  have hm1 : ‖m‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), hxy]; norm_num
  have hmod_x : vpModular lam p x = 1 := (vpModular_eq_one_iff_norm_eq_one x).2 hx1
  have hmod_y : vpModular lam p y = 1 := (vpModular_eq_one_iff_norm_eq_one y).2 hy1
  have hmod_m : vpModular lam p m = 1 := (vpModular_eq_one_iff_norm_eq_one m).2 hm1
  have hsmul_m (k : ℕ) :
      vpAbsMean lam m k = (1 / 2 : ℝ) * vpAbsMean lam ((x : ℕ → E) + (y : ℕ → E)) k := by
    have hcoe : (m : ℕ → E) = (1 / 2 : ℝ) • ((x : ℕ → E) + (y : ℕ → E)) := rfl
    rw [hcoe, vpAbsMean_smul, Real.norm_of_nonneg (by positivity)]
  let f : ℕ → ℝ := fun k ↦ (vpAbsMean lam m k) ^ p
  let g : ℕ → ℝ := fun k ↦ ((vpAbsMean lam x k) ^ p + (vpAbsMean lam y k) ^ p) / 2
  have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := strictConvexOn_rpow hp1
  have hle1 (k : ℕ) : f k ≤ ((vpAbsMean lam x k + vpAbsMean lam y k) / 2) ^ p := by
    refine Real.rpow_le_rpow (vpAbsMean_nonneg (hlam.out.nonneg k) m) ?_ hp0.le
    rw [hsmul_m k]
    linarith [vpAbsMean_add_le (hlam.out.nonneg k) (x : ℕ → E) (y : ℕ → E)]
  have hle2 (k : ℕ) : ((vpAbsMean lam x k + vpAbsMean lam y k) / 2) ^ p ≤ g k := by
    have hc := hsc.convexOn.2 (vpAbsMean_nonneg (hlam.out.nonneg k) x)
      (vpAbsMean_nonneg (hlam.out.nonneg k) y) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [g, smul_eq_mul, show (1 / 2 : ℝ) * vpAbsMean lam x k +
      (1 / 2 : ℝ) * vpAbsMean lam y k = (vpAbsMean lam x k + vpAbsMean lam y k) / 2 by ring,
      show (1 / 2 : ℝ) * (vpAbsMean lam x k) ^ p + (1 / 2 : ℝ) * (vpAbsMean lam y k) ^ p =
        ((vpAbsMean lam x k) ^ p + (vpAbsMean lam y k) ^ p) / 2 by ring] using hc
  have hfg (k : ℕ) : f k ≤ g k := (hle1 k).trans (hle2 k)
  have hx_sum : Summable (fun k ↦ (vpAbsMean lam x k) ^ p) := x.memVpLp
  have hy_sum : Summable (fun k ↦ (vpAbsMean lam y k) ^ p) := y.memVpLp
  have hf_sum : Summable f := m.memVpLp
  have hg_sum : Summable g := (hx_sum.add hy_sum).div_const 2
  have htsum_eq : ∑' k, f k = ∑' k, g k := by
    have hg_val : ∑' k, g k = 1 := by
      change ∑' k, ((vpAbsMean lam x k) ^ p + (vpAbsMean lam y k) ^ p) / 2 = 1
      rw [tsum_div_const, hx_sum.tsum_add hy_sum, ← vpModular_def, ← vpModular_def,
        hmod_x, hmod_y]
      norm_num
    rw [← vpModular_def, hmod_m, hg_val]
  have hpt : ∀ k, f k = g k := by
    have hdiff_sum : Summable (fun k ↦ g k - f k) := hg_sum.sub hf_sum
    have hdiff_tsum : ∑' k, (g k - f k) = 0 := by
      rw [hg_sum.tsum_sub hf_sum, htsum_eq, sub_self]
    have hdiff_zero : ∀ k, g k - f k = 0 := fun k ↦
      congrFun ((hasSum_zero_iff_of_nonneg fun j ↦ sub_nonneg.2 (hfg j)).1
        (hdiff_tsum ▸ hdiff_sum.hasSum)) k
    exact fun k ↦ by linarith [hdiff_zero k]
  have hmean : ∀ k, vpAbsMean lam x k = vpAbsMean lam y k := by
    intro k
    by_contra hne
    have hlt := hsc.2 (vpAbsMean_nonneg (hlam.out.nonneg k) x)
      (vpAbsMean_nonneg (hlam.out.nonneg k) y) hne
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    have hlt' : ((vpAbsMean lam x k + vpAbsMean lam y k) / 2) ^ p < g k := by
      simpa only [g, smul_eq_mul, show (1 / 2 : ℝ) * vpAbsMean lam x k +
        (1 / 2 : ℝ) * vpAbsMean lam y k = (vpAbsMean lam x k + vpAbsMean lam y k) / 2 by ring,
        show (1 / 2 : ℝ) * (vpAbsMean lam x k) ^ p + (1 / 2 : ℝ) * (vpAbsMean lam y k) ^ p =
          ((vpAbsMean lam x k) ^ p + (vpAbsMean lam y k) ^ p) / 2 by ring] using hlt
    linarith [hle1 k, hpt k]
  have hadd : ∀ k, ‖x k + y k‖ = ‖x k‖ + ‖y k‖ := by
    intro k
    have hmid_pow : (vpAbsMean lam m k) ^ p =
        ((vpAbsMean lam x k + vpAbsMean lam y k) / 2) ^ p :=
      le_antisymm (hle1 k) ((hle2 k).trans_eq (hpt k).symm)
    have havg_nn : 0 ≤ (vpAbsMean lam x k + vpAbsMean lam y k) / 2 :=
      div_nonneg (add_nonneg (vpAbsMean_nonneg (hlam.out.nonneg k) x)
        (vpAbsMean_nonneg (hlam.out.nonneg k) y)) zero_le_two
    have hmid_eq : vpAbsMean lam m k = (vpAbsMean lam x k + vpAbsMean lam y k) / 2 :=
      Real.rpow_left_injOn hp0.ne' (vpAbsMean_nonneg (hlam.out.nonneg k) m) havg_nn hmid_pow
    have hsum_mean :
        vpAbsMean lam ((x : ℕ → E) + (y : ℕ → E)) k = vpAbsMean lam x k + vpAbsMean lam y k := by
      linarith [hsmul_m k]
    have hsum_eq : ∑ j ∈ vpBlock lam k, ‖x j + y j‖ =
        ∑ j ∈ vpBlock lam k, (‖x j‖ + ‖y j‖) := by
      have hmul : lam k * vpAbsMean lam ((x : ℕ → E) + (y : ℕ → E)) k =
          lam k * (vpAbsMean lam x k + vpAbsMean lam y k) :=
        congrArg (fun t : ℝ ↦ lam k * t) hsum_mean
      rw [vpAbsMean_def, vpAbsMean_def, vpAbsMean_def, mul_add, ← mul_assoc, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ (hlam.out.ne_zero k), one_mul, one_mul, one_mul,
        ← Finset.sum_add_distrib] at hmul
      exact hmul
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ norm_add_le (x j) (y j))).1 hsum_eq k
      (hlam.out.self_mem_vpBlock k)
  exact eq_of_vpAbsMean_eq_and_norm_add_eq hmean hadd

/-- Non-vacuity witness: `ValleePoussinLp ℝ lam p` is strictly convex for every `1 < p`. -/
theorem strictConvexSpace_real (hp1 : 1 < p) :
    StrictConvexSpace ℝ (ValleePoussinLp ℝ lam p) :=
  strictConvexSpace hp1

/-- Non-vacuity witness: `ValleePoussinLp ℂ lam p` is strictly convex over `ℝ` for every `1 < p`. -/
theorem strictConvexSpace_complex (hp1 : 1 < p) :
    StrictConvexSpace ℝ (ValleePoussinLp ℂ lam p) :=
  strictConvexSpace hp1

/-- Non-vacuity witness: the classical Cesàro sequence space `CesaroLp ℝ p` is strictly convex
for every `1 < p`. -/
theorem strictConvexSpace_cesaroLp_real (hp1 : 1 < p) :
    StrictConvexSpace ℝ (CesaroLp ℝ p) :=
  strictConvexSpace hp1

/-- Non-vacuity witness: `CesaroLp ℂ p` is strictly convex over `ℝ` for every `1 < p`. -/
theorem strictConvexSpace_cesaroLp_complex (hp1 : 1 < p) :
    StrictConvexSpace ℝ (CesaroLp ℂ p) :=
  strictConvexSpace hp1

end StrictConvexity

end ValleePoussinLp
