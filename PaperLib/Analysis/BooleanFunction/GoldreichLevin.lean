module

public import PaperLib.Analysis.BooleanFunction.PrefixBucket
public import PaperLib.Computability.Complexity.Probabilistic
public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Moments.SubGaussian

/-!
# The Goldreich–Levin Heavy-Fourier-Coefficient Algorithm on the Boolean Hypercube

The step- and query-counted Goldreich–Levin prefix-tree oracle algorithm over i.i.d. uniform
random tapes, deterministic worst-case polynomial query and running-time bounds, Hoeffding
concentration and high-probability heavy-Fourier-coefficient recovery, Parseval list-size bounds,
uniqueness of Fourier coefficients exceeding $1/2$ for Boolean-valued functions, and sharpness /
non-vacuity witnesses on $(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations

- `BooleanFunction.cubeProbMeasure`, `BooleanFunction.integral_cubeProbMeasure`,
  `BooleanFunction.glTapeMeasure`, `BooleanFunction.glMaxBuckets`,
  `BooleanFunction.glSampleCount`, `BooleanFunction.goldreichLevinOracleAlg`,
  `BooleanFunction.goldreichLevinProbAlg`: uniform hypercube probability measure, countable i.i.d.
  random tape measure, and the step- and query-counted Goldreich–Levin prefix-tree algorithm.
- `BooleanFunction.goldreichLevinOracleAlg_queries_le`,
  `BooleanFunction.goldreichLevinOracleAlg_steps_le`,
  `BooleanFunction.goldreichLevinProbAlg_runsInStrictPolyTime`,
  `BooleanFunction.card_filter_abs_fourierCoeff_ge_le`,
  `BooleanFunction.measurable_goldreichLevinOracleAlg_run`,
  `BooleanFunction.goldreichLevin_spec`: deterministic worst-case polynomial query and step
  complexity bounds, Parseval list-size bound, measurability, and high-probability
  heavy-coefficient recovery.
- `BooleanFunction.isBoolValued_walshChar`, `BooleanFunction.eq_of_half_lt_abs_fourierCoeff`,
  `BooleanFunction.card_filter_half_lt_abs_fourierCoeff_le_one`,
  `BooleanFunction.exists_not_isBoolValued_two_fourierCoeff_gt_half`,
  `BooleanFunction.exists_goldreichLevin_witness_fin2`: uniqueness of Fourier coefficients above
  $1/2$ for Boolean functions, non-Boolean $L^2$-normalized counterexample, and active
  two-variable Goldreich–Levin non-vacuity witnesses.
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction ENNReal NNReal
open MeasureTheory ProbabilityTheory

local notation "Ω[" ι "]" => (ι → Bool)

private lemma sum_eq_sum_equiv {α β M : Type*} [Fintype α] {instβ : Fintype β}
    [AddCommMonoid M] (e : α ≃ β) (f : β → M) :
    (@Finset.univ β instβ).sum f = ∑ y : α, f (e y) :=
  (@Fintype.sum_equiv α β M _ instβ _ e _ _ fun _ ↦ rfl).symm

private lemma sum_fintype_eq {α M : Type*} {inst₁ inst₂ : Fintype α} [AddCommMonoid M]
    (f : α → M) : (@Finset.univ α inst₁).sum f = (@Finset.univ α inst₂).sum f := by
  cases Subsingleton.elim inst₁ inst₂; rfl

/-! ### Uniform Hypercube Product Measure and Goldreich–Levin Algorithm -/

section AlgorithmAndComplexity

/-- Uniform probability measure on the $n$-dimensional Boolean hypercube $\mathrm{Fin}\,n \to
\mathrm{Bool}$. -/
def cubeProbMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))

lemma cubeProbMeasure_def (n : ℕ) :
    cubeProbMeasure n =
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)) := by rfl

@[simp, grind =]
lemma cubeProbMeasure_singleton (n : ℕ) (x : Fin n → Bool) :
    cubeProbMeasure n {x} = ((2 : ENNReal) ^ n)⁻¹ := by
  rw [cubeProbMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
  simp

instance instIsProbabilityMeasureCubeProbMeasure (n : ℕ) :
    IsProbabilityMeasure (cubeProbMeasure n) where
  measure_univ := by
    rw [cubeProbMeasure_def, Measure.uniformOfFinset_apply]
    have hpos : (0 : ENNReal) < (Finset.univ : Finset (Fin n → Bool)).card := by positivity
    have htop : ((Finset.univ : Finset (Fin n → Bool)).card : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    simpa using ENNReal.div_self hpos.ne' htop

/-- Bochner integral against `cubeProbMeasure n` coincides with `cubeExpect`. -/
theorem integral_cubeProbMeasure (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂(cubeProbMeasure n) = cubeExpect g := by
  rw [integral_fintype (μ := cubeProbMeasure n) Integrable.of_finite]
  simp_rw [Measure.real_def, cubeProbMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← Finset.mul_sum, cubeExpect_def, div_eq_inv_mul]
  rw [sum_fintype_eq (inst₁ := Pi.instFintype) g, Fintype.card_fin]

/-- Countable i.i.d. uniform product measure on random tapes $\mathbb{N} \to
(\mathrm{Fin}\,n \to \mathrm{Bool})$. -/
def glTapeMeasure (n : ℕ) : Measure (ℕ → (Fin n → Bool)) :=
  Measure.infinitePi (fun _ : ℕ ↦ cubeProbMeasure n)

lemma glTapeMeasure_def (n : ℕ) :
    glTapeMeasure n = Measure.infinitePi (fun _ : ℕ ↦ cubeProbMeasure n) := by rfl

instance instIsProbabilityMeasureGLTapeMeasure (n : ℕ) :
    IsProbabilityMeasure (glTapeMeasure n) := by rw [glTapeMeasure_def]; infer_instance

/-- Maximum number of active prefix buckets retained per level in Goldreich–Levin:
$M = \lfloor 4 / \gamma^2 \rfloor$. -/
def glMaxBuckets (γ : ℝ) : ℕ := Nat.floor (4 / γ ^ 2)

/-- Sample count per candidate bucket in Goldreich–Levin:
$m = \lceil \frac{32}{\gamma^4} \log\bigl(\frac{2(2nM + 1)}{\delta}\bigr) \rceil + 1$. -/
def glSampleCount (n : ℕ) (γ δ : ℝ) : ℕ :=
  Nat.ceil ((32 / γ ^ 4) * Real.log (2 * (2 * n * glMaxBuckets γ + 1) / δ)) + 1

private lemma four_le_glMaxBuckets {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : 4 ≤ glMaxBuckets γ := by
  rw [glMaxBuckets, Nat.le_floor_iff (by positivity), le_div_iff₀ (sq_pos_of_pos hγ0)]
  have hsq : γ ^ 2 ≤ 1 := by nlinarith
  push_cast; linarith

private lemma glMaxBuckets_le {γ : ℝ} (hγ0 : 0 < γ) :
    glMaxBuckets γ ≤ 4 * Nat.ceil (1 / γ) ^ 2 := by
  have h2 : 4 / γ ^ 2 ≤ ((4 * Nat.ceil (1 / γ) ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith [pow_le_pow_left₀ (by positivity) (Nat.le_ceil (1 / γ)) 2,
      show 4 / γ ^ 2 = 4 * (1 / γ) ^ 2 by ring]
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans h2)

private lemma glSampleCount_le {n : ℕ} {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    glSampleCount n γ δ ≤
      32 * Nat.ceil (1 / γ) ^ 4 *
        (16 * n * Nat.ceil (1 / γ) ^ 2 + 2 + Nat.ceil (Real.log (1 / δ))) + 1 := by
  set M := glMaxBuckets γ; set cγ := Nat.ceil (1 / γ); set cδ := Nat.ceil (Real.log (1 / δ))
  have hpos_num : (0 : ℝ) < 2 * (2 * (n : ℝ) * (M : ℝ) + 1) := by positivity
  have hlog_num : Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1)) ≤ 2 * (2 * (n : ℝ) * (M : ℝ) + 1) :=
    (Real.log_le_sub_one_of_pos hpos_num).trans (by linarith)
  have hlog_eq : Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) =
      Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1)) + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul hpos_num.ne' (one_div_pos.mpr hδ0).ne']
  have hlog_nonneg : 0 ≤ Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) := by
    refine Real.log_nonneg ?_; rw [le_div_iff₀ hδ0]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hδ1]
  have hlog_bound : Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) ≤
      ((16 * n * cγ ^ 2 + 2 + cδ : ℕ) : ℝ) := by
    rw [hlog_eq]; have hMreal : (M : ℝ) ≤ 4 * (cγ : ℝ) ^ 2 := by exact_mod_cast glMaxBuckets_le hγ0
    have hlogδ : Real.log (1 / δ) ≤ (cδ : ℝ) := Nat.le_ceil (Real.log (1 / δ))
    push_cast; nlinarith
  have hcoeff_bound : (32 : ℝ) / γ ^ 4 ≤ ((32 * cγ ^ 4 : ℕ) : ℝ) := by
    push_cast; linarith [pow_le_pow_left₀ (by positivity) (Nat.le_ceil (1 / γ)) 4,
      show (32 : ℝ) / γ ^ 4 = 32 * (1 / γ) ^ 4 by ring]
  have hprod : (32 : ℝ) / γ ^ 4 * Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) ≤
      ((32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_le_mul hcoeff_bound hlog_bound hlog_nonneg (by positivity)
  exact Nat.add_le_add_right (Nat.ceil_le.mpr hprod) 1

private def glQueryPairProd {n : ℕ} (x₁ x₂ : Fin n → Bool) (c : ℝ) :
    QueryComplexity.OracleAlg (Fin n → Bool) (fun _ ↦ ℝ) ℝ :=
  .query x₁ fun y₁ ↦ .query x₂ fun y₂ ↦ .step 1 (.pure (y₁ * y₂ * c))

private def glSamplePairVal {n k : ℕ} (hk : k ≤ n) (U : Finset (Fin k))
    (f : (Fin n → Bool) → ℝ) (u v : Fin n → Bool) : ℝ :=
  let ω : Fin k → Bool := fun i : Fin k ↦ u (Fin.castLE hk i)
  let z : Fin (n - k) → Bool := fun i : Fin (n - k) ↦ u ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩
  let ω' : Fin k → Bool := fun i : Fin k ↦ v (Fin.castLE hk i)
  f (prefixJoin n k hk ω z) * walshChar U ω * f (prefixJoin n k hk ω' z) * walshChar U ω'

private def glEstimateBucket (n k : ℕ) (hk : k ≤ n) (U : Finset (Fin k))
    (m base : ℕ) (tape : ℕ → (Fin n → Bool)) :
    QueryComplexity.OracleAlg (Fin n → Bool) (fun _ ↦ ℝ) ℝ :=
  (QueryComplexity.OracleAlg.forRange fun j : Fin m ↦
    let idx := base + j.1; let u := tape (2 * idx); let v := tape (2 * idx + 1)
    let ω : Fin k → Bool := fun i : Fin k ↦ u (Fin.castLE hk i)
    let z : Fin (n - k) → Bool := fun i : Fin (n - k) ↦ u ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩
    let ω' : Fin k → Bool := fun i : Fin k ↦ v (Fin.castLE hk i)
    glQueryPairProd (prefixJoin n k hk ω z) (prefixJoin n k hk ω' z)
      (walshChar U ω * walshChar U ω')).mapWithCost 1
    (fun vals ↦ (∑ j : Fin m, vals j) / (m : ℝ))

private lemma run_glEstimateBucket (n k : ℕ) (hk : k ≤ n) (U : Finset (Fin k))
    (m base : ℕ) (tape : ℕ → (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    (glEstimateBucket n k hk U m base tape).run f =
      (∑ j : Fin m,
        glSamplePairVal hk U f (tape (2 * (base + j.1))) (tape (2 * (base + j.1) + 1))) /
        (m : ℝ) := by
  simp only [glEstimateBucket, QueryComplexity.OracleAlg.run_mapWithCost,
    QueryComplexity.OracleAlg.run_forRange, glQueryPairProd, QueryComplexity.OracleAlg.run_query,
    QueryComplexity.OracleAlg.run_step, QueryComplexity.OracleAlg.run_pure, glSamplePairVal]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma queries_glEstimateBucket (n k : ℕ) (hk : k ≤ n) (U : Finset (Fin k))
    (m base : ℕ) (tape : ℕ → (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    (glEstimateBucket n k hk U m base tape).queries f = 2 * m := by
  simp [glEstimateBucket, glQueryPairProd, mul_comm]

private lemma steps_glEstimateBucket (n k : ℕ) (hk : k ≤ n) (U : Finset (Fin k))
    (m base : ℕ) (tape : ℕ → (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    (glEstimateBucket n k hk U m base tape).steps f = 3 * m + 1 := by
  simp [glEstimateBucket, glQueryPairProd, mul_comm]

private def glStepCandidates (k : ℕ) (L : List (Finset (Fin k))) :
    List (Finset (Fin (k + 1))) :=
  L.flatMap fun U ↦ [extendPrefix0 k U, extendPrefix1 k U]

private lemma glStepCandidates_length (k : ℕ) (L : List (Finset (Fin k))) :
    (glStepCandidates k L).length = 2 * L.length := by
  induction L with
  | nil => simp [glStepCandidates]
  | cons U L ih =>
    simp only [glStepCandidates, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    rw [← glStepCandidates, ih]; ring

private lemma glStepCandidates_nodup {k : ℕ} {L : List (Finset (Fin k))} (hL : L.Nodup) :
    (glStepCandidates k L).Nodup := by
  induction L with
  | nil => simp [glStepCandidates]
  | cons U L ih =>
    rw [List.nodup_cons] at hL; simp only [glStepCandidates, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨by simp [extendPrefix0_ne_extendPrefix1], ih hL.2,
      fun V hV1 V' hV2 hEq ↦ ?_⟩
    subst hEq; rcases List.mem_flatMap.mp hV2 with ⟨W, hWL, hVW⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV1 hVW
    have hne : U ≠ W := fun h ↦ hL.1 (h ▸ hWL)
    rcases hV1 with rfl | rfl <;> rcases hVW with h | h
    · exact hne (extendPrefix0_injective k h)
    · exact extendPrefix0_ne_extendPrefix1 k U W h
    · exact extendPrefix0_ne_extendPrefix1 k W U h.symm
    · exact hne (extendPrefix1_injective k h)

private def glStepAlg (n k : ℕ) (hk : k + 1 ≤ n) (thresh : ℝ) (M m levelBase : ℕ)
    (tape : ℕ → (Fin n → Bool)) (L : List (Finset (Fin k))) :
    QueryComplexity.OracleAlg (Fin n → Bool) (fun _ ↦ ℝ) (List (Finset (Fin (k + 1)))) :=
  let cands := glStepCandidates k L
  (QueryComplexity.OracleAlg.forRange fun idx : Fin cands.length ↦
    glEstimateBucket n (k + 1) hk (cands[idx]) m (levelBase + idx.1 * m) tape).mapWithCost 1
    (fun ests ↦
      ((List.finRange cands.length).filter (fun idx ↦ decide (thresh ≤ ests idx)) |>.map
        (fun idx ↦ cands[idx])).take M)

private lemma queries_glStepAlg (n k : ℕ) (hk : k + 1 ≤ n) (thresh : ℝ) (M m levelBase : ℕ)
    (tape : ℕ → (Fin n → Bool)) (L : List (Finset (Fin k))) (f : (Fin n → Bool) → ℝ) :
    (glStepAlg n k hk thresh M m levelBase tape L).queries f = 4 * L.length * m := by
  simp only [glStepAlg, QueryComplexity.OracleAlg.queries_mapWithCost,
    QueryComplexity.OracleAlg.queries_forRange, queries_glEstimateBucket,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, glStepCandidates_length]
  ring

private lemma steps_glStepAlg (n k : ℕ) (hk : k + 1 ≤ n) (thresh : ℝ) (M m levelBase : ℕ)
    (tape : ℕ → (Fin n → Bool)) (L : List (Finset (Fin k))) (f : (Fin n → Bool) → ℝ) :
    (glStepAlg n k hk thresh M m levelBase tape L).steps f =
      2 * L.length * (3 * m + 1) + 1 := by
  simp only [glStepAlg, QueryComplexity.OracleAlg.steps_mapWithCost,
    QueryComplexity.OracleAlg.steps_forRange, steps_glEstimateBucket,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, glStepCandidates_length]

private def glTreeLoop (n : ℕ) (thresh : ℝ) (M m : ℕ) (tape : ℕ → (Fin n → Bool)) :
    (k : ℕ) → k ≤ n → QueryComplexity.OracleAlg (Fin n → Bool) (fun _ ↦ ℝ) (List (Finset (Fin k)))
  | 0, _ => .pure [∅]
  | k + 1, hk =>
    (glTreeLoop n thresh M m tape k (Nat.le_of_succ_le hk)).bind
      (glStepAlg n k hk thresh M m (k * (2 * M * m)) tape)

private lemma glTreeLoop_run_length_le (n : ℕ) (thresh : ℝ) {M : ℕ} (hM : 4 ≤ M) (m : ℕ)
    (tape : ℕ → (Fin n → Bool)) (k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    ((glTreeLoop n thresh M m tape k hk).run f).length ≤ M := by
  induction k with
  | zero => simp only [glTreeLoop, QueryComplexity.OracleAlg.run_pure, List.length_singleton]; omega
  | succ k _ =>
    simp only [glTreeLoop, QueryComplexity.OracleAlg.run_bind, glStepAlg,
      QueryComplexity.OracleAlg.run_mapWithCost]
    exact List.length_take_le M _

private lemma glTreeLoop_run_nodup (n : ℕ) (thresh : ℝ) (M m : ℕ)
    (tape : ℕ → (Fin n → Bool)) (k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    ((glTreeLoop n thresh M m tape k hk).run f).Nodup := by
  induction k with
  | zero => simp [glTreeLoop]
  | succ k ih =>
    simp only [glTreeLoop, QueryComplexity.OracleAlg.run_bind, glStepAlg,
      QueryComplexity.OracleAlg.run_mapWithCost]
    exact (List.Nodup.map (fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff
      (glStepCandidates_nodup (ih (Nat.le_of_succ_le hk)))).mp hij))
      (List.Nodup.filter _ (List.nodup_finRange _))).sublist (List.take_sublist _ _)

private lemma glTreeLoop_queries_le (n : ℕ) (thresh : ℝ) {M : ℕ} (hM : 4 ≤ M) (m : ℕ)
    (tape : ℕ → (Fin n → Bool)) (k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    (glTreeLoop n thresh M m tape k hk).queries f ≤ k * (4 * M * m) := by
  induction k with
  | zero => simp [glTreeLoop]
  | succ k ih =>
    rw [glTreeLoop, QueryComplexity.OracleAlg.queries_bind, queries_glStepAlg]
    have hstep := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4
      (glTreeLoop_run_length_le n thresh hM m tape k (Nat.le_of_succ_le hk) f))
    calc (glTreeLoop n thresh M m tape k (Nat.le_of_succ_le hk)).queries f +
          4 * ((glTreeLoop n thresh M m tape k (Nat.le_of_succ_le hk)).run f).length * m
        ≤ k * (4 * M * m) + 4 * M * m := Nat.add_le_add (ih (Nat.le_of_succ_le hk)) hstep
      _ = (k + 1) * (4 * M * m) := by ring

private lemma glTreeLoop_steps_le (n : ℕ) (thresh : ℝ) {M : ℕ} (hM : 4 ≤ M) (m : ℕ)
    (tape : ℕ → (Fin n → Bool)) (k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    (glTreeLoop n thresh M m tape k hk).steps f ≤ k * (2 * M * (3 * m + 1) + 1) := by
  induction k with
  | zero => simp [glTreeLoop]
  | succ k ih =>
    rw [glTreeLoop, QueryComplexity.OracleAlg.steps_bind, steps_glStepAlg]
    have hstep := Nat.add_le_add_right (Nat.mul_le_mul_right (3 * m + 1) (Nat.mul_le_mul_left 2
      (glTreeLoop_run_length_le n thresh hM m tape k (Nat.le_of_succ_le hk) f))) 1
    calc (glTreeLoop n thresh M m tape k (Nat.le_of_succ_le hk)).steps f +
          (2 * ((glTreeLoop n thresh M m tape k (Nat.le_of_succ_le hk)).run f).length *
            (3 * m + 1) + 1)
        ≤ k * (2 * M * (3 * m + 1) + 1) + (2 * M * (3 * m + 1) + 1) :=
          Nat.add_le_add (ih (Nat.le_of_succ_le hk)) hstep
      _ = (k + 1) * (2 * M * (3 * m + 1) + 1) := by ring

/-- Step- and query-counted Goldreich–Levin prefix-tree oracle algorithm returning a finite set
of candidate heavy subsets $S \subseteq \mathrm{Fin}\,n$. -/
def goldreichLevinOracleAlg (n : ℕ) (γ δ : ℝ) (tape : ℕ → (Fin n → Bool)) :
    QueryComplexity.OracleAlg (Fin n → Bool) (fun _ ↦ ℝ) (Finset (Finset (Fin n))) :=
  if _h : 0 < γ ∧ γ ≤ 1 ∧ 0 < δ ∧ δ < 1 then
    (glTreeLoop n (γ ^ 2 / 2) (glMaxBuckets γ) (glSampleCount n γ δ) tape n le_rfl).mapWithCost
      1 List.toFinset
  else .pure ∅

private lemma goldreichLevinOracleAlg_def (n : ℕ) (γ δ : ℝ) (tape : ℕ → (Fin n → Bool)) :
    goldreichLevinOracleAlg n γ δ tape =
      if _h : 0 < γ ∧ γ ≤ 1 ∧ 0 < δ ∧ δ < 1 then
        (glTreeLoop n (γ ^ 2 / 2) (glMaxBuckets γ) (glSampleCount n γ δ)
          tape n le_rfl).mapWithCost 1 List.toFinset
      else .pure ∅ := rfl

/-- Probabilistic algorithm wrapper for the Goldreich–Levin heavy-Fourier-coefficient algorithm
over random tapes in $\mathbb{N} \to (\mathrm{Fin}\,n \to \mathrm{Bool})$. -/
def goldreichLevinProbAlg (n : ℕ) :
    Computability.ProbAlg (((Fin n → Bool) → ℝ) × ℝ × ℝ) (ℕ → (Fin n → Bool))
      (Finset (Finset (Fin n))) where
  out x tape := (goldreichLevinOracleAlg n x.2.1 x.2.2 tape).run x.1
  time x tape := (goldreichLevinOracleAlg n x.2.1 x.2.2 tape).steps x.1

lemma goldreichLevinProbAlg_def (n : ℕ) :
    goldreichLevinProbAlg n =
      { out := fun x tape ↦ (goldreichLevinOracleAlg n x.2.1 x.2.2 tape).run x.1
        time := fun x tape ↦ (goldreichLevinOracleAlg n x.2.1 x.2.2 tape).steps x.1 } := by rfl

/-- Deterministic worst-case query complexity bound for `goldreichLevinOracleAlg` against every
oracle $f$ and every random tape. -/
theorem goldreichLevinOracleAlg_queries_le (n : ℕ) (γ δ : ℝ)
    (tape : ℕ → (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    let cγ := Nat.ceil (1 / γ)
    let cδ := Nat.ceil (Real.log (1 / δ))
    (goldreichLevinOracleAlg n γ δ tape).queries f ≤
      16 * n * cγ ^ 2 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1) := by
  intro cγ cδ; rw [goldreichLevinOracleAlg_def]; split_ifs with h
  · rcases h with ⟨hγ0, hγ1, hδ0, hδ1⟩; rw [QueryComplexity.OracleAlg.queries_mapWithCost]
    refine (glTreeLoop_queries_le n (γ ^ 2 / 2) (four_le_glMaxBuckets hγ0 hγ1)
      (glSampleCount n γ δ) tape n le_rfl f).trans ?_
    calc n * (4 * glMaxBuckets γ * glSampleCount n γ δ)
        ≤ n * (4 * (4 * cγ ^ 2) * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (glMaxBuckets_le hγ0))
            (glSampleCount_le hγ0 hδ0 hδ1))
      _ = 16 * n * cγ ^ 2 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1) := by ring
  · simp

/-- Deterministic worst-case step complexity bound for `goldreichLevinOracleAlg` against every
oracle $f$ and every random tape. -/
theorem goldreichLevinOracleAlg_steps_le (n : ℕ) (γ δ : ℝ)
    (tape : ℕ → (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    let cγ := Nat.ceil (1 / γ)
    let cδ := Nat.ceil (Real.log (1 / δ))
    (goldreichLevinOracleAlg n γ δ tape).steps f ≤
      n * (8 * cγ ^ 2 * (3 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1) + 1) + 1) + 1 := by
  intro cγ cδ; rw [goldreichLevinOracleAlg_def]; split_ifs with h
  · rcases h with ⟨hγ0, hγ1, hδ0, hδ1⟩; rw [QueryComplexity.OracleAlg.steps_mapWithCost]
    refine Nat.add_le_add_right ((glTreeLoop_steps_le n (γ ^ 2 / 2)
      (four_le_glMaxBuckets hγ0 hγ1) (glSampleCount n γ δ) tape n le_rfl f).trans ?_) 1
    refine Nat.mul_le_mul_left n (Nat.add_le_add_right ?_ 1)
    calc 2 * glMaxBuckets γ * (3 * glSampleCount n γ δ + 1)
        ≤ 2 * (4 * cγ ^ 2) * (3 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (glMaxBuckets_le hγ0))
            (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (glSampleCount_le hγ0 hδ0 hδ1)) 1)
      _ = 8 * cγ ^ 2 * (3 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1) + 1) := by ring
  · simp

/-- `goldreichLevinProbAlg n` runs in strict polynomial time with respect to input size
$n + \lceil 1 / \gamma \rceil + \lceil \log(1 / \delta) \rceil$. -/
theorem goldreichLevinProbAlg_runsInStrictPolyTime (n : ℕ) :
    Computability.RunsInStrictPolyTime
      (fun x : ((Fin n → Bool) → ℝ) × ℝ × ℝ ↦
        n + Nat.ceil (1 / x.2.1) + Nat.ceil (Real.log (1 / x.2.2)))
      (goldreichLevinProbAlg n) := by
  refine ⟨Polynomial.X * (Polynomial.C 8 * Polynomial.X ^ 2 *
    (Polynomial.C 3 * (Polynomial.C 32 * Polynomial.X ^ 4 *
      ((Polynomial.C 16 * Polynomial.X) * Polynomial.X ^ 2 + Polynomial.C 2 + Polynomial.X) +
      Polynomial.C 1) + Polynomial.C 1) + Polynomial.C 1) + Polynomial.C 1, fun x tape ↦ ?_⟩
  rcases x with ⟨f, γ, δ⟩; set s := n + Nat.ceil (1 / γ) + Nat.ceil (Real.log (1 / δ))
  have hn : n ≤ s := by omega
  have h16n : 16 * n ≤ 16 * s := Nat.mul_le_mul_left 16 hn
  have hcγ : Nat.ceil (1 / γ) ≤ s := by omega
  have hcδ : Nat.ceil (Real.log (1 / δ)) ≤ s := by omega
  have hsteps := goldreichLevinOracleAlg_steps_le n γ δ tape f
  change (goldreichLevinOracleAlg n γ δ tape).steps f ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  exact hsteps.trans (by gcongr)

/-- Parseval bound on the number of heavy Fourier coefficients of any real-valued function with
$\mathbb{E}[f^2] \le 1$: $|\{S \subseteq \iota : |\widehat{f}(S)| \ge \gamma\}| \le 1 / \gamma^2$
for all $\gamma > 0$. -/
theorem card_filter_abs_fourierCoeff_ge_le {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : cubeExpect (fun x ↦ f x ^ 2) ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ((Finset.univ.filter (fun S : Finset ι ↦ γ ≤ |fourierCoeff f S|)).card : ℝ) ≤ 1 / γ ^ 2 := by
  let H := Finset.univ.filter (fun S : Finset ι ↦ γ ≤ |fourierCoeff f S|)
  have hmul : γ ^ 2 * (H.card : ℝ) ≤ 1 := by
    calc γ ^ 2 * (H.card : ℝ) = ∑ _S ∈ H, γ ^ 2 := by simp [mul_comm]
      _ ≤ ∑ S ∈ H, fourierCoeff f S ^ 2 := Finset.sum_le_sum fun S hS ↦ by
          rw [← sq_abs (fourierCoeff f S)]
          exact pow_le_pow_left₀ hγ.le (Finset.mem_filter.mp hS).2 2
      _ ≤ ∑ S : Finset ι, fourierCoeff f S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S ↦ sq_nonneg (fourierCoeff f S)
      _ = cubeExpect (fun x ↦ f x ^ 2) := (parseval f).symm
      _ ≤ 1 := hf
  rwa [le_div_iff₀' (sq_pos_of_pos hγ)]

end AlgorithmAndComplexity

/-! ### Measurability, Hoeffding Concentration, and High-Probability Correctness -/

section CorrectnessProof

private lemma glTreeLoop_run_eq_of_eqOn (n : ℕ) (thresh : ℝ) {M : ℕ} (hM : 4 ≤ M) (m : ℕ)
    (k : ℕ) (hk : k ≤ n) (f : (Fin n → Bool) → ℝ)
    {tape₁ tape₂ : ℕ → (Fin n → Bool)}
    (heq : ∀ t < 2 * k * (2 * M * m), tape₁ t = tape₂ t) :
    (glTreeLoop n thresh M m tape₁ k hk).run f =
      (glTreeLoop n thresh M m tape₂ k hk).run f := by
  induction k with
  | zero => simp [glTreeLoop]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hL := ih hk' fun t ht ↦ heq t (lt_of_lt_of_le ht
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ k))))
    simp only [glTreeLoop, QueryComplexity.OracleAlg.run_bind]; rw [hL]
    set L := (glTreeLoop n thresh M m tape₂ k hk').run f
    have hL_len := glTreeLoop_run_length_le n thresh hM m tape₂ k hk' f
    have hest :
        (QueryComplexity.OracleAlg.forRange fun idx : Fin (glStepCandidates k L).length ↦
          glEstimateBucket n (k + 1) hk ((glStepCandidates k L)[idx]) m
            (k * (2 * M * m) + idx.1 * m) tape₁).run f =
        (QueryComplexity.OracleAlg.forRange fun idx : Fin (glStepCandidates k L).length ↦
          glEstimateBucket n (k + 1) hk ((glStepCandidates k L)[idx]) m
            (k * (2 * M * m) + idx.1 * m) tape₂).run f := by
      rw [QueryComplexity.OracleAlg.run_forRange, QueryComplexity.OracleAlg.run_forRange]
      ext idx; rw [run_glEstimateBucket, run_glEstimateBucket]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : idx.1 < 2 * M :=
        idx.isLt.trans_le (by rw [glStepCandidates_length]; exact Nat.mul_le_mul_left 2 hL_len)
      have hj : j.1 < m := j.isLt
      have hsub : idx.1 * m + j.1 < 2 * M * m := by nlinarith
      have h1 : 2 * (k * (2 * M * m) + idx.1 * m + j.1) < 2 * (k + 1) * (2 * M * m) := by nlinarith
      have h2 : 2 * (k * (2 * M * m) + idx.1 * m + j.1) + 1 < 2 * (k + 1) * (2 * M * m) := by
        nlinarith
      rw [heq _ h1, heq _ h2]
    simp only [glStepAlg, QueryComplexity.OracleAlg.run_mapWithCost, hest]

private lemma measurable_of_dependsOn_range {n : ℕ} {β : Type*} [MeasurableSpace β]
    (N : ℕ) (G : (ℕ → (Fin n → Bool)) → β)
    (hG : ∀ tape₁ tape₂, (∀ t < N, tape₁ t = tape₂ t) → G tape₁ = G tape₂) :
    Measurable G := by
  let H : (↥(Finset.range N) → (Fin n → Bool)) → β :=
    fun v ↦ G (fun t ↦ if ht : t ∈ Finset.range N then v ⟨t, ht⟩ else fun _ ↦ false)
  have hcomp : G = H ∘ (Finset.range N).restrict := by
    ext tape; exact hG _ _ fun t ht ↦ by simp [ht]
  rw [hcomp]
  exact Measurable.comp (fun s _ ↦ (Set.toFinite (H ⁻¹' s)).measurableSet)
    (Finset.measurable_restrict (Finset.range N))

/-- Measurability of the Goldreich–Levin output with respect to the i.i.d. random tape. -/
theorem measurable_goldreichLevinOracleAlg_run (n : ℕ) (γ δ : ℝ) (f : (Fin n → Bool) → ℝ) :
    Measurable (fun tape ↦ (goldreichLevinOracleAlg n γ δ tape).run f) := by
  simp_rw [goldreichLevinOracleAlg_def]; split_ifs with h
  · rcases h with ⟨hγ0, hγ1, _, _⟩
    refine measurable_of_dependsOn_range
      (2 * n * (2 * glMaxBuckets γ * glSampleCount n γ δ)) _ fun tape₁ tape₂ heq ↦ ?_
    simp only [QueryComplexity.OracleAlg.run_mapWithCost]
    exact congrArg List.toFinset (glTreeLoop_run_eq_of_eqOn n (γ ^ 2 / 2)
      (four_le_glMaxBuckets hγ0 hγ1) (glSampleCount n γ δ) n le_rfl f heq)
  · simp

private lemma integral_glSamplePairVal (n k : ℕ) (hk : k ≤ n) (U : Finset (Fin k))
    (f : (Fin n → Bool) → ℝ) :
    ∫ p : (Fin n → Bool) × (Fin n → Bool), glSamplePairVal hk U f p.1 p.2
      ∂((cubeProbMeasure n).prod (cubeProbMeasure n)) =
      prefixBucketWeight n f k hk U := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_cubeProbMeasure]
  rw [prefixBucketWeight_eq_cubeExpect_twoCopy n k hk f U, cubeExpect_prefixSplitEquiv n k hk]
  refine congrArg cubeExpect (funext fun ω ↦ ?_)
  conv_lhs => enter [1, z]; rw [cubeExpect_prefixSplitEquiv n k hk]
  simp only [glSamplePairVal, prefixJoin_castLE, prefixJoin_add]
  have hconst : ∀ z : Fin (n - k) → Bool,
      cubeExpect (fun ω' : Fin k → Bool ↦
        cubeExpect (fun _z' : Fin (n - k) → Bool ↦
          f (prefixJoin n k hk ω z) * walshChar U ω *
            f (prefixJoin n k hk ω' z) * walshChar U ω')) =
      cubeExpect (fun ω' : Fin k → Bool ↦
        f (prefixJoin n k hk ω z) * walshChar U ω *
          f (prefixJoin n k hk ω' z) * walshChar U ω') := fun z ↦
    congrArg cubeExpect (funext fun _ ↦ cubeExpect_const _)
  simp_rw [hconst, cubeExpect_def]; rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ Fintype.card (Fin k))]

private lemma gl_hoeffding_fixed_bucket {n k : ℕ} (hk : k ≤ n) (U : Finset (Fin k))
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    {γ : ℝ} (hγ0 : 0 < γ) {m : ℕ} (hm : 0 < m) :
    let ν₂ := (cubeProbMeasure n).prod (cubeProbMeasure n)
    Measure.pi (fun _ : Fin m ↦ ν₂)
      {w : Fin m → (Fin n → Bool) × (Fin n → Bool) |
        γ ^ 2 / 4 ≤ |(∑ j : Fin m, glSamplePairVal hk U f (w j).1 (w j).2) / (m : ℝ) -
          prefixBucketWeight n f k hk U|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * γ ^ 4 / 32)) := by
  intro ν₂; set μ := Measure.pi (fun _ : Fin m ↦ ν₂); set W := prefixBucketWeight n f k hk U
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun p ↦ glSamplePairVal hk U f p.1 p.2
  let X : Fin m → (Fin m → (Fin n → Bool) × (Fin n → Bool)) → ℝ := fun j w ↦ g (w j) - W
  have hindep : iIndepFun X μ :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ p ↦ g p - W) fun _ ↦ Measurable.of_discrete
  have hmean : ∀ j : Fin m, ∫ w, g (w j) ∂μ = W := fun j ↦ by
    have hint : ∫ p, g p ∂ν₂ = ∫ w, g (w j) ∂μ := by
      rw [← (measurePreserving_eval (fun _ : Fin m ↦ ν₂) j).map_eq]
      exact integral_map (measurable_pi_apply j).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable
    exact hint.symm.trans (integral_glSamplePairVal n k hk U f)
  have hbound : ∀ (j : Fin m) (w : Fin m → (Fin n → Bool) × (Fin n → Bool)),
      g (w j) ∈ Set.Icc (-1 : ℝ) 1 := fun j w ↦ by
    rw [Set.mem_Icc, ← abs_le]; dsimp only [g, glSamplePairVal]
    rw [abs_mul, abs_mul, abs_mul, abs_walshChar, abs_walshChar]
    have h1 := isBoolValued_iff.mp hf (prefixJoin n k hk (fun i ↦ (w j).1 (Fin.castLE hk i))
      (fun i ↦ (w j).1 ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩))
    have h2 := isBoolValued_iff.mp hf (prefixJoin n k hk (fun i ↦ (w j).2 (Fin.castLE hk i))
      (fun i ↦ (w j).1 ⟨k + i, Nat.add_lt_of_lt_sub' i.isLt⟩))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hsubG : ∀ j : Fin m, HasSubgaussianMGF (X j) 1 μ := fun j ↦ by
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun w ↦ g (w j)) (a := -1) (b := 1)
      Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall (hbound j))
    rw [hmean j] at hsg
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
    rwa [hc] at hsg
  set ε : ℝ := (m : ℝ) * (γ ^ 2 / 4); have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_eq : -ε ^ 2 / (2 * (m : ℝ)) = -(m : ℝ) * γ ^ 4 / 32 := by
    dsimp only [ε]; field_simp [hm_pos.ne']; ring
  have hupper : μ.real {w | ε ≤ ∑ j : Fin m, X j w} ≤ Real.exp (-(m : ℝ) * γ ^ 4 / 32) := by
    simpa [hexp_eq] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (s := Finset.univ) (fun j _ ↦ hsubG j) (ε := ε) (by positivity)
  have hlower : μ.real {w | ε ≤ ∑ j : Fin m, -X j w} ≤ Real.exp (-(m : ℝ) * γ ^ 4 / 32) := by
    simpa [hexp_eq] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
      (s := Finset.univ) (fun j _ ↦ (hsubG j).neg) (ε := ε) (by positivity)
  have hsub : {w : Fin m → (Fin n → Bool) × (Fin n → Bool) |
      γ ^ 2 / 4 ≤ |(∑ j : Fin m, g (w j)) / (m : ℝ) - W|} ⊆
      {w | ε ≤ ∑ j : Fin m, X j w} ∪ {w | ε ≤ ∑ j : Fin m, -X j w} := by
    intro w hw; rw [Set.mem_ofPred_eq] at hw
    have hsum_eq : ∑ j : Fin m, X j w = (∑ j : Fin m, g (w j)) - (m : ℝ) * W := by
      simp [X, Finset.sum_sub_distrib, mul_comm]
    have hsum_neg : ∑ j : Fin m, -X j w = -((∑ j : Fin m, g (w j)) - (m : ℝ) * W) := by
      rw [Finset.sum_neg_distrib, hsum_eq]
    have heq : (m : ℝ) * ((∑ j : Fin m, g (w j)) / (m : ℝ) - W) =
        (∑ j : Fin m, g (w j)) - (m : ℝ) * W := by field_simp [hm_pos.ne']
    have h1 : (m : ℝ) * |(∑ j : Fin m, g (w j)) / (m : ℝ) - W| =
        |(m : ℝ) * ((∑ j : Fin m, g (w j)) / (m : ℝ) - W)| := by rw [abs_mul, abs_of_pos hm_pos]
    rw [heq] at h1
    have habs : ε ≤ |(∑ j : Fin m, g (w j)) - (m : ℝ) * W| :=
      (mul_le_mul_of_nonneg_left hw hm_pos.le).trans_eq h1
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl (by rw [Set.mem_ofPred_eq, hsum_eq]; exact h1)
    · exact Or.inr (by rw [Set.mem_ofPred_eq, hsum_neg]; exact h2)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc μ.real {w | γ ^ 2 / 4 ≤ |(∑ j : Fin m, g (w j)) / (m : ℝ) - W|}
      ≤ μ.real ({w | ε ≤ ∑ j : Fin m, X j w} ∪ {w | ε ≤ ∑ j : Fin m, -X j w}) :=
        measureReal_mono hsub
    _ ≤ μ.real {w | ε ≤ ∑ j : Fin m, X j w} + μ.real {w | ε ≤ ∑ j : Fin m, -X j w} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * γ ^ 4 / 32) + Real.exp (-(m : ℝ) * γ ^ 4 / 32) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-(m : ℝ) * γ ^ 4 / 32) := by ring

private def finsetImageEquiv {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) : s ≃ ↥(s.image f) where
  toFun a := ⟨f a.1, Finset.mem_image_of_mem f a.2⟩
  invFun b := ⟨Classical.choose (Finset.mem_image.mp b.2),
    (Classical.choose_spec (Finset.mem_image.mp b.2)).1⟩
  left_inv a := Subtype.ext (hf (Classical.choose_spec (Finset.mem_image.mp
    (Finset.mem_image_of_mem f a.2))).2)
  right_inv b := Subtype.ext (Classical.choose_spec (Finset.mem_image.mp b.2)).2

private lemma gl_tape_bad_event_le (n : ℕ) {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (k : ℕ) (hk : k + 1 ≤ n) (idx : ℕ) :
    let M := glMaxBuckets γ; let m := glSampleCount n γ δ
    let cands := fun tape ↦ glStepCandidates k
      ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f)
    let E : Set (ℕ → (Fin n → Bool)) := {tape | ∃ h : idx < (cands tape).length,
      γ ^ 2 / 4 ≤ |(glEstimateBucket n (k + 1) hk ((cands tape)[idx]) m
          (k * (2 * M * m) + idx * m) tape).run f -
        prefixBucketWeight n f (k + 1) hk ((cands tape)[idx])|}
    MeasurableSet E ∧ glTapeMeasure n E ≤ ENNReal.ofReal (δ / (2 * n * M + 1)) := by
  intro M m cands E; have hM4 : 4 ≤ M := four_le_glMaxBuckets hγ0 hγ1
  have hm_pos : 0 < m := Nat.succ_pos _
  let N₀ := 2 * k * (2 * M * m); let base := k * (2 * M * m) + idx * m
  have hN₀_le : N₀ ≤ 2 * base := by dsimp only [N₀, base]; nlinarith
  let φ₀ : Fin m → ℕ := fun j ↦ 2 * (base + j.1); let φ₁ : Fin m → ℕ := fun j ↦ 2 * (base + j.1) + 1
  have hφ₀_inj : Function.Injective φ₀ := fun a b h ↦ Fin.ext (by dsimp [φ₀] at h; omega)
  have hφ₁_inj : Function.Injective φ₁ := fun a b h ↦ Fin.ext (by dsimp [φ₁] at h; omega)
  let S_pre : Finset ℕ := Finset.range N₀
  let S₀ : Finset ℕ := Finset.univ.image φ₀; let S₁ : Finset ℕ := Finset.univ.image φ₁
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun t ht0 ht1 ↦ by
    rcases Finset.mem_image.mp ht0 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp ht1 with ⟨b, _, hab⟩; dsimp only [φ₀, φ₁] at hab; omega
  have hdisj_pre : Disjoint S_pre (S₀ ∪ S₁) := Finset.disjoint_left.mpr fun t ht_pre ht_samp ↦ by
    rw [Finset.mem_range] at ht_pre; rcases Finset.mem_union.mp ht_samp with ht0 | ht1
    · rcases Finset.mem_image.mp ht0 with ⟨a, _, rfl⟩; dsimp only [φ₀] at ht_pre; omega
    · rcases Finset.mem_image.mp ht1 with ⟨b, _, rfl⟩; dsimp only [φ₁] at ht_pre; omega
  let T : Finset ℕ := S_pre ∪ (S₀ ∪ S₁); let Ωn := Fin n → Bool; let μ := cubeProbMeasure n
  let univEquiv : Fin m ≃ ↥(Finset.univ : Finset (Fin m)) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, fun j ↦ j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₀ : Fin m ≃ S₀ := univEquiv.trans (finsetImageEquiv φ₀ hφ₀_inj Finset.univ)
  let e₁ : Fin m ≃ S₁ := univEquiv.trans (finsetImageEquiv φ₁ hφ₁_inj Finset.univ)
  let ePre := MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Ωn) hdisj_pre
  let e01 := MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Ωn) hdisj01
  let Φ : (ℕ → Ωn) → (S_pre → Ωn) × (Fin m → Ωn × Ωn) := fun tape ↦
    let p1 := ePre.symm (T.restrict tape); let p2 := e01.symm p1.2
    (p1.1, (MeasurableEquiv.arrowProdEquivProdArrow Ωn Ωn (Fin m)).symm
      ((MeasurableEquiv.piCongrLeft (fun _ : S₀ ↦ Ωn) e₀).symm p2.1,
       (MeasurableEquiv.piCongrLeft (fun _ : S₁ ↦ Ωn) e₁).symm p2.2))
  have hΦ : MeasurePreserving Φ (glTapeMeasure n)
      ((Measure.pi fun _ : S_pre ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ.prod μ)) := by
    have mp_T : MeasurePreserving T.restrict (glTapeMeasure n) (Measure.pi fun _ : T ↦ μ) :=
      ⟨Finset.measurable_restrict T, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)⟩
    refine MeasurePreserving.comp ((MeasurePreserving.id (Measure.pi fun _ : S_pre ↦ μ)).prod
      ((measurePreserving_arrowProdEquivProdArrow Ωn Ωn (Fin m)
        (fun _ : Fin m ↦ μ) (fun _ : Fin m ↦ μ)).symm.comp
        (((measurePreserving_piCongrLeft (fun _ : S₀ ↦ μ) e₀).symm.prod
          (measurePreserving_piCongrLeft (fun _ : S₁ ↦ μ) e₁).symm).comp
          (measurePreserving_piFinsetUnion hdisj01 (fun _ : ℕ ↦ μ)).symm)))
      ((measurePreserving_piFinsetUnion hdisj_pre (fun _ : ℕ ↦ μ)).symm.comp mp_T)
  let Ψ : (ℕ → Ωn) → (S_pre → Ωn) × (Fin m → Ωn × Ωn) :=
    fun tape ↦ (S_pre.restrict tape, fun j ↦ (tape (φ₀ j), tape (φ₁ j)))
  have hΦ_eq : Φ = Ψ := by
    funext tape; set p1 := ePre.symm (T.restrict tape); set p2 := e01.symm p1.2
    refine Prod.ext (funext fun ⟨t, ht⟩ ↦ ?_) (funext fun j ↦ Prod.ext ?_ ?_)
    · have h1 : (ePre.toEquiv p1) ⟨t, Finset.mem_union_left _ ht⟩ = p1.1 ⟨t, ht⟩ :=
        Equiv.piFinsetUnion_left (fun _ : ℕ ↦ Ωn) hdisj_pre ht (Finset.mem_union_left _ ht)
      change p1.1 ⟨t, ht⟩ = tape t; rw [← h1]
      exact congrArg (· ⟨t, Finset.mem_union_left _ ht⟩) (ePre.apply_symm_apply (T.restrict tape))
    · have h0S : φ₀ j ∈ S₀ := Finset.mem_image_of_mem φ₀ (Finset.mem_univ j)
      have h0U : φ₀ j ∈ S₀ ∪ S₁ := Finset.mem_union_left _ h0S
      have h3 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S₀ ↦ Ωn) e₀
        ((MeasurableEquiv.piCongrLeft (fun _ : S₀ ↦ Ωn) e₀).symm p2.1) j
      rw [MeasurableEquiv.apply_symm_apply] at h3
      have ha : (e01.toEquiv p2) ⟨φ₀ j, h0U⟩ = p2.1 ⟨φ₀ j, h0S⟩ :=
        Equiv.piFinsetUnion_left (fun _ : ℕ ↦ Ωn) hdisj01 h0S h0U
      have hb : (ePre.toEquiv p1) ⟨φ₀ j, Finset.mem_union_right _ h0U⟩ = p1.2 ⟨φ₀ j, h0U⟩ :=
        Equiv.piFinsetUnion_right (fun _ : ℕ ↦ Ωn) hdisj_pre h0U (Finset.mem_union_right _ h0U)
      have hc : (e01.toEquiv p2) ⟨φ₀ j, h0U⟩ = p1.2 ⟨φ₀ j, h0U⟩ :=
        congrArg (· ⟨φ₀ j, h0U⟩) (e01.apply_symm_apply p1.2)
      have hd : (ePre.toEquiv p1) ⟨φ₀ j, Finset.mem_union_right _ h0U⟩ = tape (φ₀ j) :=
        congrArg (· ⟨φ₀ j, Finset.mem_union_right _ h0U⟩) (ePre.apply_symm_apply (T.restrict tape))
      change ((MeasurableEquiv.piCongrLeft (fun _ : S₀ ↦ Ωn) e₀).symm p2.1) j = tape (φ₀ j)
      rw [← h3, show e₀ j = ⟨φ₀ j, h0S⟩ from rfl, ← ha, hc, ← hb, hd]
    · have h1S : φ₁ j ∈ S₁ := Finset.mem_image_of_mem φ₁ (Finset.mem_univ j)
      have h1U : φ₁ j ∈ S₀ ∪ S₁ := Finset.mem_union_right _ h1S
      have h3 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S₁ ↦ Ωn) e₁
        ((MeasurableEquiv.piCongrLeft (fun _ : S₁ ↦ Ωn) e₁).symm p2.2) j
      rw [MeasurableEquiv.apply_symm_apply] at h3
      have ha : (e01.toEquiv p2) ⟨φ₁ j, h1U⟩ = p2.2 ⟨φ₁ j, h1S⟩ :=
        Equiv.piFinsetUnion_right (fun _ : ℕ ↦ Ωn) hdisj01 h1S h1U
      have hb : (ePre.toEquiv p1) ⟨φ₁ j, Finset.mem_union_right _ h1U⟩ = p1.2 ⟨φ₁ j, h1U⟩ :=
        Equiv.piFinsetUnion_right (fun _ : ℕ ↦ Ωn) hdisj_pre h1U (Finset.mem_union_right _ h1U)
      have hc : (e01.toEquiv p2) ⟨φ₁ j, h1U⟩ = p1.2 ⟨φ₁ j, h1U⟩ :=
        congrArg (· ⟨φ₁ j, h1U⟩) (e01.apply_symm_apply p1.2)
      have hd : (ePre.toEquiv p1) ⟨φ₁ j, Finset.mem_union_right _ h1U⟩ = tape (φ₁ j) :=
        congrArg (· ⟨φ₁ j, Finset.mem_union_right _ h1U⟩) (ePre.apply_symm_apply (T.restrict tape))
      change ((MeasurableEquiv.piCongrLeft (fun _ : S₁ ↦ Ωn) e₁).symm p2.2) j = tape (φ₁ j)
      rw [← h3, show e₁ j = ⟨φ₁ j, h1S⟩ from rfl, ← ha, hc, ← hb, hd]
  have hΨ : MeasurePreserving Ψ (glTapeMeasure n)
      ((Measure.pi fun _ : S_pre ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ.prod μ)) := hΦ_eq ▸ hΦ
  let candsPre : (S_pre → Ωn) → List (Finset (Fin (k + 1))) := fun v ↦
    cands (fun t ↦ if ht : t ∈ S_pre then v ⟨t, ht⟩ else fun _ ↦ false)
  have hcands_eq : ∀ tape, cands tape = candsPre (S_pre.restrict tape) := fun tape ↦
    congrArg (glStepCandidates k)
      (glTreeLoop_run_eq_of_eqOn n (γ ^ 2 / 2) hM4 m k (Nat.le_of_succ_le hk) f fun t ht ↦ by
        have hmem : t ∈ S_pre := Finset.mem_range.mpr ht; simp [hmem])
  let E' : Set ((S_pre → Ωn) × (Fin m → Ωn × Ωn)) := {p |
    ∃ h : idx < (candsPre p.1).length,
      γ ^ 2 / 4 ≤ |(∑ j : Fin m, glSamplePairVal hk ((candsPre p.1)[idx]) f (p.2 j).1 (p.2 j).2) /
        (m : ℝ) - prefixBucketWeight n f (k + 1) hk ((candsPre p.1)[idx])|}
  have hE_eq : E = Ψ ⁻¹' E' := by
    ext tape; simp only [E, E', Ψ, Set.mem_preimage, Set.mem_ofPred_eq, hcands_eq tape]
    exact exists_congr fun _ ↦ by rw [run_glEstimateBucket]
  have hE'_meas : MeasurableSet E' := (Set.toFinite E').measurableSet
  refine ⟨hE_eq ▸ hE'_meas.preimage hΨ.measurable, ?_⟩
  rw [hE_eq, hΨ.measure_preimage hE'_meas.nullMeasurableSet, Measure.prod_apply hE'_meas]
  have hfiber : ∀ v : S_pre → Ωn,
      (Measure.pi fun _ : Fin m ↦ μ.prod μ) {w | (v, w) ∈ E'} ≤
        ENNReal.ofReal (δ / (2 * n * M + 1)) := by
    intro v; by_cases hidx : idx < (candsPre v).length
    · have hset : {w : Fin m → Ωn × Ωn | (v, w) ∈ E'} =
          {w : Fin m → Ωn × Ωn | γ ^ 2 / 4 ≤
            |(∑ j : Fin m, glSamplePairVal hk ((candsPre v)[idx]) f (w j).1 (w j).2) / (m : ℝ) -
              prefixBucketWeight n f (k + 1) hk ((candsPre v)[idx])|} := by ext w; simp [E', hidx]
      rw [hset]
      refine (gl_hoeffding_fixed_bucket hk ((candsPre v)[idx]) hf hγ0 hm_pos).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hm_ge : (32 / γ ^ 4) * Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) ≤ (m : ℝ) := by
        refine (Nat.le_ceil _).trans ?_; dsimp only [m, glSampleCount]; exact_mod_cast Nat.le_succ _
      have hexp_le : -(m : ℝ) * γ ^ 4 / 32 ≤
          -Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) := by
        have hmul := mul_le_mul_of_nonneg_right hm_ge (by positivity : 0 ≤ γ ^ 4 / 32)
        have heq : (32 / γ ^ 4) * Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) * (γ ^ 4 / 32) =
            Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ) := by field_simp [hγ0.ne']
        linarith
      have harg_pos : 0 < 2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ := by positivity
      calc 2 * Real.exp (-(m : ℝ) * γ ^ 4 / 32)
          ≤ 2 * Real.exp (-Real.log (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 2 * (2 * (2 * (n : ℝ) * (M : ℝ) + 1) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log harg_pos]
        _ = δ / (2 * (n : ℝ) * (M : ℝ) + 1) := by
            field_simp [hδ0.ne', show (2 * (n : ℝ) * (M : ℝ) + 1) ≠ 0 by positivity]
    · have hemp : {w : Fin m → Ωn × Ωn | (v, w) ∈ E'} = ∅ := by ext w; simp [E', hidx]
      rw [hemp]; simp
  calc ∫⁻ v, (Measure.pi fun _ : Fin m ↦ μ.prod μ) {w | (v, w) ∈ E'} ∂(Measure.pi fun _ : S_pre ↦ μ)
      ≤ ∫⁻ _v, ENNReal.ofReal (δ / (2 * n * M + 1)) ∂(Measure.pi fun _ : S_pre ↦ μ) :=
        lintegral_mono hfiber
    _ = ENNReal.ofReal (δ / (2 * n * M + 1)) := by simp

/-- Measurability and high-probability heavy-Fourier-coefficient recovery for the Goldreich–Levin
algorithm on Boolean-valued functions. -/
theorem goldreichLevin_spec (n : ℕ) {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Measurable (fun tape ↦ (goldreichLevinOracleAlg n γ δ tape).run f) ∧
    ENNReal.ofReal (1 - δ) ≤
      glTapeMeasure n {tape |
        let L := (goldreichLevinOracleAlg n γ δ tape).run f
        (∀ S : Finset (Fin n), γ ≤ |fourierCoeff f S| → S ∈ L) ∧
        (∀ S ∈ L, γ / 2 ≤ |fourierCoeff f S|) ∧
        ((L.card : ℝ) ≤ 4 / γ ^ 2)} := by
  refine ⟨measurable_goldreichLevinOracleAlg_run n γ δ f, ?_⟩
  by_cases hregime : 0 < γ ∧ γ ≤ 1 ∧ 0 < δ ∧ δ < 1
  · have hγ0 := hregime.1; have hγ1 := hregime.2.1; have hδ0 := hregime.2.2.1
    set M := glMaxBuckets γ; set m := glSampleCount n γ δ
    have hM4 : 4 ≤ M := four_le_glMaxBuckets hγ0 hγ1
    let BadK : ℕ → ℕ → Set (ℕ → (Fin n → Bool)) := fun k idx ↦
      if hk : k + 1 ≤ n then
        let cands := fun tape ↦ glStepCandidates k
          ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f)
        {tape | ∃ h : idx < (cands tape).length,
          γ ^ 2 / 4 ≤ |(glEstimateBucket n (k + 1) hk ((cands tape)[idx]) m
              (k * (2 * M * m) + idx * m) tape).run f -
            prefixBucketWeight n f (k + 1) hk ((cands tape)[idx])|}
      else ∅
    have hBadK : ∀ k < n, ∀ idx < 2 * M, MeasurableSet (BadK k idx) ∧
        glTapeMeasure n (BadK k idx) ≤ ENNReal.ofReal (δ / (2 * n * M + 1)) := fun k hk idx _ ↦ by
      have hk1 : k + 1 ≤ n := hk; dsimp only [BadK]; rw [dite_eq_left hk1]
      exact gl_tape_bad_event_le n hf hγ0 hγ1 hδ0 k hk1 idx
    let Bad : Set (ℕ → (Fin n → Bool)) :=
      ⋃ k ∈ Finset.range n, ⋃ idx ∈ Finset.range (2 * M), BadK k idx
    have hBad_meas : MeasurableSet Bad :=
      Finset.measurableSet_biUnion (Finset.range n) fun k hk ↦
        Finset.measurableSet_biUnion (Finset.range (2 * M)) fun idx hidx ↦
          (hBadK k (Finset.mem_range.mp hk) idx (Finset.mem_range.mp hidx)).1
    have hBad_le : glTapeMeasure n Bad ≤ ENNReal.ofReal δ := by
      calc glTapeMeasure n Bad
          ≤ ∑ k ∈ Finset.range n, glTapeMeasure n (⋃ idx ∈ Finset.range (2 * M), BadK k idx) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range n, ∑ idx ∈ Finset.range (2 * M), glTapeMeasure n (BadK k idx) :=
            Finset.sum_le_sum fun k _ ↦ measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, ∑ _idx ∈ Finset.range (2 * M),
              ENNReal.ofReal (δ / (2 * n * M + 1)) :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun idx hidx ↦
              (hBadK k (Finset.mem_range.mp hk) idx (Finset.mem_range.mp hidx)).2
        _ = ((n * (2 * M) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * n * M + 1)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
        _ = ENNReal.ofReal (((n * (2 * M) : ℕ) : ℝ) * (δ / (2 * n * M + 1))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by
            push_cast; rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm δ]
            exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le)
    have hGood_ge : ENNReal.ofReal (1 - δ) ≤ glTapeMeasure n Badᶜ := by
      rw [measure_compl hBad_meas (measure_ne_top _ _), measure_univ,
        ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hBad_le 1
    refine hGood_ge.trans (measure_mono fun tape htape ↦ ?_)
    rw [Set.mem_compl_iff] at htape
    have hgood : ∀ (k : ℕ) (hk : k + 1 ≤ n)
        (idx : Fin (glStepCandidates k
          ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f)).length),
        |(glEstimateBucket n (k + 1) hk
            ((glStepCandidates k
              ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f))[idx])
            m (k * (2 * M * m) + idx.1 * m) tape).run f -
          prefixBucketWeight n f (k + 1) hk
            ((glStepCandidates k
              ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f))[idx])| <
          γ ^ 2 / 4 := by
      intro k hk idx
      have hlen : (glStepCandidates k
          ((glTreeLoop n (γ ^ 2 / 2) M m tape k (Nat.le_of_succ_le hk)).run f)).length ≤ 2 * M := by
        rw [glStepCandidates_length]
        exact Nat.mul_le_mul_left 2
          (glTreeLoop_run_length_le n (γ ^ 2 / 2) hM4 m tape k (Nat.le_of_succ_le hk) f)
      have hnot : tape ∉ BadK k idx.1 := fun hmem ↦
        htape (Set.mem_biUnion (Finset.mem_range.mpr hk)
          (Set.mem_biUnion (Finset.mem_range.mpr (lt_of_lt_of_le idx.isLt hlen)) hmem))
      simp only [BadK, dite_eq_left hk, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      exact hnot idx.isLt
    have hinv : ∀ (k : ℕ) (hk : k ≤ n),
        (∀ U ∈ (glTreeLoop n (γ ^ 2 / 2) M m tape k hk).run f,
          γ ^ 2 / 4 ≤ prefixBucketWeight n f k hk U) ∧
        (∀ S : Finset (Fin n), γ ≤ |fourierCoeff f S| →
          prefixProj n k hk S ∈ (glTreeLoop n (γ ^ 2 / 2) M m tape k hk).run f) := by
      intro k; induction k with
      | zero =>
        intro hk; refine ⟨fun U hU ↦ ?_, fun S _ ↦ ?_⟩
        · simp only [glTreeLoop, QueryComplexity.OracleAlg.run_pure, List.mem_cons,
            List.not_mem_nil, or_false] at hU
          subst hU; rw [prefixBucketWeight_zero, hf.cubeExpect_sq]; nlinarith
        · simp [glTreeLoop, prefixProj_zero n hk S]
      | succ k ih =>
        intro hk; have hk' : k ≤ n := Nat.le_of_succ_le hk; obtain ⟨_, ih_comp⟩ := ih hk'
        set Lprev := (glTreeLoop n (γ ^ 2 / 2) M m tape k hk').run f
        set cands := glStepCandidates k Lprev
        let est : Fin cands.length → ℝ := fun idx ↦
          (glEstimateBucket n (k + 1) hk (cands[idx]) m
            (k * (2 * M * m) + idx.1 * m) tape).run f
        let kept := (List.finRange cands.length).filter (fun idx ↦ decide (γ ^ 2 / 2 ≤ est idx))
          |>.map (fun idx ↦ cands[idx])
        have hrun_eq : (glTreeLoop n (γ ^ 2 / 2) M m tape (k + 1) hk).run f = kept.take M := by
          simp only [glTreeLoop, QueryComplexity.OracleAlg.run_bind, glStepAlg,
            QueryComplexity.OracleAlg.run_mapWithCost]
          congr 1; ext idx; rw [QueryComplexity.OracleAlg.run_forRange]
        have hkept_sound : ∀ V ∈ kept, γ ^ 2 / 4 ≤ prefixBucketWeight n f (k + 1) hk V := by
          intro V hV; rcases List.mem_map.mp hV with ⟨idx, hidx, rfl⟩
          have hest : γ ^ 2 / 2 ≤ est idx := of_decide_eq_true (List.mem_filter.mp hidx).2
          have herr := abs_lt.mp (hgood k hk idx); linarith
        have hkept_nodup : kept.Nodup :=
          List.Nodup.map (fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff
            (glStepCandidates_nodup (glTreeLoop_run_nodup n (γ ^ 2 / 2) M m tape k hk' f))).mp
            hij)) (List.Nodup.filter _ (List.nodup_finRange _))
        have hkept_len : kept.length ≤ M := by
          rw [← List.toFinset_card_of_nodup hkept_nodup]
          have hsub : kept.toFinset ⊆
              Finset.univ.filter (fun V ↦ γ ^ 2 / 4 ≤ prefixBucketWeight n f (k + 1) hk V) :=
            fun V hV ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hkept_sound V (List.mem_toFinset.mp hV)⟩
          have hcard : (kept.toFinset.card : ℝ) ≤ 4 / γ ^ 2 := by
            calc (kept.toFinset.card : ℝ)
                ≤ ((Finset.univ.filter
                    (fun V ↦ γ ^ 2 / 4 ≤ prefixBucketWeight n f (k + 1) hk V)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ ≤ 1 / (γ ^ 2 / 4) :=
                  card_filter_prefixBucketWeight_ge_le n (k + 1) hk hf.cubeExpect_sq.le
                    (by positivity)
              _ = 4 / γ ^ 2 := by ring
          exact Nat.le_floor hcard
        rw [hrun_eq, List.take_of_length_le hkept_len]; refine ⟨hkept_sound, fun S hS ↦ ?_⟩
        have hV_cands : prefixProj n (k + 1) hk S ∈ cands := by
          dsimp only [cands, glStepCandidates]; rw [List.mem_flatMap]
          refine ⟨prefixProj n k hk' S, ih_comp S hS, ?_⟩
          rw [prefixProj_succ_eq_ite n k hk S]; split_ifs <;> simp
        rcases List.mem_iff_getElem.mp hV_cands with ⟨idxVal, hidxLt, hget⟩
        let idx : Fin cands.length := ⟨idxVal, hidxLt⟩
        have hV_eq : cands[idx] = prefixProj n (k + 1) hk S := hget
        have hw_ge : γ ^ 2 ≤ prefixBucketWeight n f (k + 1) hk (cands[idx]) := by
          rw [hV_eq]
          calc γ ^ 2 ≤ |fourierCoeff f S| ^ 2 := pow_le_pow_left₀ hγ0.le hS 2
            _ = fourierCoeff f S ^ 2 := sq_abs _
            _ ≤ prefixBucketWeight n f (k + 1) hk (prefixProj n (k + 1) hk S) :=
                fourierCoeff_sq_le_prefixBucketWeight n (k + 1) hk f S
        have herr := abs_lt.mp (hgood k hk idx)
        have hest_ge : γ ^ 2 / 2 ≤ est idx := by nlinarith
        exact List.mem_map.mpr ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange idx,
          decide_eq_true hest_ge⟩, hV_eq⟩
    obtain ⟨hsound, hcomp⟩ := hinv n le_rfl
    have hrun : (goldreichLevinOracleAlg n γ δ tape).run f =
        ((glTreeLoop n (γ ^ 2 / 2) M m tape n le_rfl).run f).toFinset := by
      rw [goldreichLevinOracleAlg_def, dite_eq_left hregime,
        QueryComplexity.OracleAlg.run_mapWithCost]
    rw [Set.mem_ofPred_eq]; dsimp only; rw [hrun]
    refine ⟨fun S hS ↦ List.mem_toFinset.mpr (by simpa using hcomp S hS), fun S hS ↦ ?_, ?_⟩
    · have hw := hsound S (List.mem_toFinset.mp hS); rw [prefixBucketWeight_self] at hw
      exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith : (γ / 2) ^ 2 ≤ |fourierCoeff f S| ^ 2)
        (abs_nonneg _)).2
    · exact (Nat.cast_le.mpr ((List.toFinset_card_le _).trans
        (glTreeLoop_run_length_le n (γ ^ 2 / 2) hM4 m tape n le_rfl f))).trans
        (Nat.floor_le (by positivity))
  · have hcases : 1 < γ ∨ 1 ≤ δ := by
      by_contra hnot; rw [not_or, not_lt, not_le] at hnot
      exact hregime ⟨hγ, hnot.1, hδ, hnot.2⟩
    have hemp_run : ∀ tape, (goldreichLevinOracleAlg n γ δ tape).run f = ∅ := fun tape ↦ by
      rw [goldreichLevinOracleAlg_def, dite_eq_right hregime, QueryComplexity.OracleAlg.run_pure]
    rcases hcases with hγ1 | hδ1
    · have huniv : {tape |
          let L := (goldreichLevinOracleAlg n γ δ tape).run f
          (∀ S : Finset (Fin n), γ ≤ |fourierCoeff f S| → S ∈ L) ∧
          (∀ S ∈ L, γ / 2 ≤ |fourierCoeff f S|) ∧
          ((L.card : ℝ) ≤ 4 / γ ^ 2)} = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun tape ↦ ?_
        rw [Set.mem_ofPred_eq]; dsimp only; rw [hemp_run tape]
        refine ⟨fun S hS ↦ False.elim ?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
        have hsq : fourierCoeff f S ^ 2 ≤ 1 := by
          calc fourierCoeff f S ^ 2
              ≤ ∑ T : Finset (Fin n), fourierCoeff f T ^ 2 :=
                Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ S)
            _ = cubeExpect (fun x ↦ f x ^ 2) := (parseval f).symm
            _ = 1 := hf.cubeExpect_sq
        linarith [(sq_le_one_iff_abs_le_one _).mp hsq]
      rw [huniv, measure_univ]; exact ENNReal.ofReal_le_one.mpr (by linarith)
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact bot_le

end CorrectnessProof

/-! ### Uniqueness of Fourier Coefficients Above $1/2$ and Sharpness / Non-Vacuity Witnesses -/

section UniquenessAndWitnesses

/-- Every Walsh character $\chi_S$ takes values in $\{1, -1\}$. -/
theorem isBoolValued_walshChar {ι : Type*} (S : Finset ι) : IsBoolValued (walshChar S) :=
  walshChar_eq_one_or_neg_one S

private lemma isBoolValued_neg_walshChar {ι : Type*} (S : Finset ι) :
    IsBoolValued (fun x ↦ -walshChar S x) := fun x ↦ by
  rcases walshChar_eq_one_or_neg_one S x with h | h <;> [exact Or.inr (by simp [h]);
    exact Or.inl (by simp [h])]

/-- Uniqueness of Fourier coefficients exceeding $1/2$ for Boolean-valued functions: if
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is Boolean-valued and $|\widehat{f}(S_1)| > 1/2$,
$|\widehat{f}(S_2)| > 1/2$, then $S_1 = S_2$. -/
theorem eq_of_half_lt_abs_fourierCoeff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : IsBoolValued f) {S₁ S₂ : Finset ι}
    (h₁ : (1 / 2 : ℝ) < |fourierCoeff f S₁|) (h₂ : (1 / 2 : ℝ) < |fourierCoeff f S₂|) :
    S₁ = S₂ := by
  classical
  by_contra hne
  let g₁ : Ω[ι] → ℝ := fun x ↦ if 0 ≤ fourierCoeff f S₁ then walshChar S₁ x else -walshChar S₁ x
  let g₂ : Ω[ι] → ℝ := fun x ↦ if 0 ≤ fourierCoeff f S₂ then walshChar S₂ x else -walshChar S₂ x
  have hg₁_bool : IsBoolValued g₁ := by
    dsimp only [g₁]; split_ifs
    · exact isBoolValued_walshChar S₁
    · exact isBoolValued_neg_walshChar S₁
  have hg₂_bool : IsBoolValued g₂ := by
    dsimp only [g₂]; split_ifs
    · exact isBoolValued_walshChar S₂
    · exact isBoolValued_neg_walshChar S₂
  have hneg : ∀ S : Finset ι,
      (fun x : Ω[ι] ↦ -walshChar S x) = fun x ↦ (-1 : ℝ) * walshChar S x :=
    fun _ ↦ funext fun _ ↦ by ring
  have hin₁ : cubeInner f g₁ = |fourierCoeff f S₁| := by
    dsimp only [g₁]; split_ifs with hnn
    · rw [← fourierCoeff_def, abs_of_nonneg hnn]
    · rw [hneg, cubeInner_smul_right, ← fourierCoeff_def, abs_of_neg (lt_of_not_ge hnn)]; ring
  have hin₂ : cubeInner f g₂ = |fourierCoeff f S₂| := by
    dsimp only [g₂]; split_ifs with hnn
    · rw [← fourierCoeff_def, abs_of_nonneg hnn]
    · rw [hneg, cubeInner_smul_right, ← fourierCoeff_def, abs_of_neg (lt_of_not_ge hnn)]; ring
  have hd₁ : cubeDisagreeProb f g₁ < 1 / 4 := by
    rw [hf.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner hg₁_bool, hin₁]; linarith
  have hd₂ : cubeDisagreeProb f g₂ < 1 / 4 := by
    rw [hf.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner hg₂_bool, hin₂]; linarith
  have horth : cubeInner g₁ g₂ = 0 := by
    have h12 := cubeInner_walshChar S₁ S₂; rw [ite_eq_right hne] at h12
    dsimp only [g₁, g₂]; split_ifs
    · exact h12
    · rw [hneg, cubeInner_smul_right, h12, mul_zero]
    · rw [hneg, cubeInner_smul_left, h12, mul_zero]
    · rw [hneg, hneg, cubeInner_smul_left, cubeInner_smul_right, h12, mul_zero, mul_zero]
  have hd₁₂ : cubeDisagreeProb g₁ g₂ = 1 / 2 := by
    rw [hg₁_bool.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner hg₂_bool, horth]; norm_num
  have htri := cubeDisagreeProb_triangle g₁ f g₂; rw [cubeDisagreeProb_comm g₁ f] at htri; linarith

/-- Any Boolean-valued function has at most one Fourier coefficient with magnitude strictly
exceeding $1/2$. -/
theorem card_filter_half_lt_abs_fourierCoeff_le_one {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) :
    (Finset.univ.filter (fun S : Finset ι ↦ (1 / 2 : ℝ) < |fourierCoeff f S|)).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
    eq_of_half_lt_abs_fourierCoeff hf (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2

private def fin2CubeEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv p := by cases p; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Sharpness witness showing that Boolean-valuedness is essential for uniqueness above $1/2$:
$f(x) = \frac{3}{5}\chi_\emptyset(x) + \frac{4}{5}\chi_{\{0\}}(x)$ on $\mathrm{Fin}\,2 \to
\mathrm{Bool}$ satisfies $\mathbb{E}[f^2] = 1$ yet has two distinct Fourier coefficients exceeding
$1/2$. -/
theorem exists_not_isBoolValued_two_fourierCoeff_gt_half :
    ∃ f : (Fin 2 → Bool) → ℝ,
      ¬ IsBoolValued f ∧
      cubeExpect (fun x ↦ f x ^ 2) = 1 ∧
      ∃ S₁ S₂ : Finset (Fin 2), S₁ ≠ S₂ ∧
        (1 / 2 : ℝ) < |fourierCoeff f S₁| ∧ (1 / 2 : ℝ) < |fourierCoeff f S₂| := by
  let f : (Fin 2 → Bool) → ℝ := fun x ↦
    (3 / 5 : ℝ) * walshChar ∅ x + (4 / 5 : ℝ) * walshChar {0} x
  have hcoeff : ∀ S : Finset (Fin 2),
      fourierCoeff f S = (if S = ∅ then 3 / 5 else 0) + (if S = {0} then 4 / 5 else 0) := fun S ↦ by
    dsimp only [f]
    rw [fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_walshChar,
      fourierCoeff_walshChar]
    have e1 : ((∅ : Finset (Fin 2)) = S) ↔ (S = ∅) := eq_comm
    have e2 : (({0} : Finset (Fin 2)) = S) ↔ (S = {0}) := eq_comm
    simp_rw [e1, e2]; split_ifs <;> ring
  refine ⟨f, ?_, ?_, ∅, {0}, by decide, ?_, ?_⟩
  · intro hbool
    have h0 : f (fun _ ↦ false) = (7 / 5 : ℝ) := by simp [f, walshChar_def]; norm_num
    rcases isBoolValued_iff.mp hbool (fun _ ↦ false) with h1 | hm1 <;> linarith
  · rw [cubeExpect_def, Fintype.card_fin, sum_eq_sum_equiv fin2CubeEquiv, Fintype.sum_prod_type]
    simp [f, fin2CubeEquiv, walshChar_def]; norm_num
  · rw [hcoeff ∅]; norm_num
  · rw [hcoeff {0}]; norm_num

/-- Active non-vacuity witnesses for `goldreichLevin_spec` on $\mathrm{Fin}\,2 \to \mathrm{Bool}$ in
the nontrivial parameter regime $0 < \gamma \le 1$, $0 < \delta < 1$: both the 2-bit parity
character $\chi_{\{0, 1\}}$ ($\gamma = 3/4, \delta = 1/2$) and the 2-bit conjunction ($\gamma = 1/2,
\delta = 1/4$) attain positive probability measure on valid heavy-coefficient lists. -/
theorem exists_goldreichLevin_witness_fin2 :
    (ENNReal.ofReal (1 / 2) ≤
      glTapeMeasure 2 {tape |
        let f := walshChar ({0, 1} : Finset (Fin 2))
        let L := (goldreichLevinOracleAlg 2 (3 / 4) (1 / 2) tape).run f
        ({0, 1} : Finset (Fin 2)) ∈ L ∧
        (∀ S ∈ L, (3 / 8 : ℝ) ≤ |fourierCoeff f S|) ∧
        ((L.card : ℝ) ≤ 4 / (3 / 4 : ℝ) ^ 2)}) ∧
    (ENNReal.ofReal (3 / 4) ≤
      glTapeMeasure 2 {tape |
        let f : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 && x 1 then -1 else 1
        let L := (goldreichLevinOracleAlg 2 (1 / 2) (1 / 4) tape).run f
        (∀ S : Finset (Fin 2), S ∈ L) ∧
        ((L.card : ℝ) ≤ 4 / (1 / 2 : ℝ) ^ 2)}) := by
  refine ⟨?_, ?_⟩
  · have hspec := (goldreichLevin_spec 2 (isBoolValued_walshChar ({0, 1} : Finset (Fin 2)))
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 2)).2
    refine (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2)).trans
      (hspec.trans (measure_mono fun tape ⟨hcomp, hsound, hcard⟩ ↦ ?_))
    exact ⟨hcomp {0, 1} (by rw [fourierCoeff_walshChar]; norm_num),
      fun S hS ↦ (by norm_num : (3 / 8 : ℝ) ≤ 3 / 4 / 2).trans (hsound S hS), hcard⟩
  · let f : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 && x 1 then -1 else 1
    have hf : IsBoolValued f := fun x ↦ by
      dsimp only [f]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hspec := (goldreichLevin_spec 2 hf
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)).2
    have hcoeff_ge : ∀ S : Finset (Fin 2), (1 / 2 : ℝ) ≤ |fourierCoeff f S| := fun S ↦ by
      rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin,
        sum_eq_sum_equiv fin2CubeEquiv, Fintype.sum_prod_type]
      fin_cases S <;> simp [f, fin2CubeEquiv, walshChar_def] <;> norm_num
    refine (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4)).trans
      (hspec.trans (measure_mono fun tape ⟨hcomp, _, hcard⟩ ↦ ?_))
    exact ⟨fun S ↦ hcomp S (hcoeff_ge S), hcard⟩

end UniquenessAndWitnesses

end BooleanFunction
