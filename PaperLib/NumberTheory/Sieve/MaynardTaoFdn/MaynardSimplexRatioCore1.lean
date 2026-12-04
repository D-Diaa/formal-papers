module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeightsCore1

@[expose] public section

/-!
# Maynard-Tao Simplex Integrals and Explicit Variational Lower Bounds

This module formalizes the multidimensional simplex integrals `I_k(F)` and `J_k^{(m)}(F)`
associated with the Maynard-Tao sieve, connects them to the diagonalized multidimensional
Selberg sieve quadratic forms `quadFormS1` and `quadFormS2`, and proves unconditional lower
bounds on the variational supremum `M_k = sup (∑_m J_k^{(m)}(F) / I_k(F))`, including:
- the universal upper bound `simplexRatio k F ≤ k`,
- the constant-function lower bound `2k / (k + 1) ≤ M_k`,
- a general Chebyshev lower bound for product test functions `F(t) = ∏_i g(t_i)`,
- the asymptotic lower bound `log k - 2 log log k - 2 ≤ M_k` for all `k ≥ 2`,
- the explicit threshold `4 < M_k` for all `k ≥ 100000`, and `M_k → ∞` as `k → ∞`.
-/

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio

open MeasureTheory
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights

/-! ### Standard Simplex and Maynard-Tao Integrals -/

/-- The standard `k`-dimensional simplex `{t ∈ ℝ^k : ∀ i, 0 ≤ t i ∧ ∑ i, t i ≤ 1}`. -/
def standardSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

/-- The `(k - 1)`-dimensional simplex on coordinates `{i : Fin k // i ≠ m}`. -/
def sliceSimplex (k : ℕ) (m : Fin k) : Set ({i : Fin k // i ≠ m} → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Inserts coordinate value `u` at index `m` into a `(k - 1)`-tuple `x`. -/
def insertCoord {k : ℕ} (m : Fin k) (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ) : Fin k → ℝ :=
  fun i => if h : i = m then u else x ⟨i, h⟩

/-- The `L^2` simplex integral `I_k(F) = ∫_{Δ_k} F(t)^2 dt`. -/
noncomputable def simplexIntegralI (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t in standardSimplex k, (F t) ^ 2

/-- The `m`-th coordinate marginal `∫_0^{1 - ∑_{i ≠ m} x_i} F(insertCoord m x u) du`. -/
noncomputable def simplexMarginal (k : ℕ) (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (x : {i : Fin k // i ≠ m} → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1 - ∑ i, x i), F (insertCoord m x u)

/-- The `m`-th marginal `L^2` simplex integral `J_k^{(m)}(F)`. -/
noncomputable def simplexIntegralJ (k : ℕ) (m : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ x in sliceSimplex k m, (simplexMarginal k m F x) ^ 2

/-- Admissible test function on the standard `k`-simplex: measurable, bounded on `Δ_k`,
with strictly positive `I_k(F)`. -/
def IsSimplexTestFn (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ t ∈ standardSimplex k, |F t| ≤ C) ∧ 0 < simplexIntegralI k F

/-- The Maynard-Tao variational ratio `(∑_m J_k^{(m)}(F)) / I_k(F)`. -/
noncomputable def simplexRatio (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  (∑ m : Fin k, simplexIntegralJ k m F) / simplexIntegralI k F

/-- The variational supremum `M_k = sup {simplexRatio k F | IsSimplexTestFn k F}`. -/
noncomputable def maynardSup (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ, IsSimplexTestFn k F ∧ r = simplexRatio k F}

/-! ### Connection to Multidimensional Selberg Sieve Weights -/

/-- Logarithmic simplex coordinates `t_i = log(r_i) / log(R)` for a divisor tuple `r`. -/
noncomputable def logCoords (k R : ℕ) (r : Fin k → ℕ) : Fin k → ℝ :=
  fun i => Real.log (r i : ℝ) / Real.log (R : ℝ)

/-- Multidimensional Selberg sieve weights `λ_d` obtained by Möbius inversion of
`y_r = F(log r_1 / log R, ..., log r_k / log R)`. -/
noncomputable def maynardLambda (k W R : ℕ) (F : (Fin k → ℝ) → ℝ) : (Fin k → ℕ) → ℝ :=
  mobiusToLambda (validDivisorTuples k W R) (fun r => F (logCoords k R r))

/-- Every valid divisor tuple `r ∈ validDivisorTuples k W R` maps into `standardSimplex k`
under logarithmic scaling when `2 ≤ R`. -/
theorem logCoords_mem_standardSimplex {k W R : ℕ} (hR : 2 ≤ R) {r : Fin k → ℕ}
    (hr : r ∈ validDivisorTuples k W R) :
    logCoords k R r ∈ standardSimplex k := by
  rw [mem_validDivisorTuples_iff] at hr
  rcases hr with ⟨hprod_lt, hsqf, -⟩
  have hprod_ne : (∏ i, r i) ≠ 0 := hsqf.ne_zero
  have hr_pos : ∀ i, 0 < r i := by
    intro i
    by_contra h
    push Not at h
    exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) (Nat.eq_zero_of_le_zero h))
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  refine ⟨fun i => ?_, ?_⟩
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hr_pos i)) hlogR_pos.le
  · simp only [logCoords, ← Finset.sum_div]
    rw [div_le_one hlogR_pos,
      ← Real.log_prod (fun i _ => by exact_mod_cast (hr_pos i).ne'), ← Nat.cast_prod]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hprod_ne)
      (by exact_mod_cast hprod_lt.le)

/-- Exact diagonalization of `quadFormS1` for Maynard-Tao sieve weights `maynardLambda`. -/
theorem quadFormS1_maynardLambda (k W R : ℕ) (F : (Fin k → ℝ) → ℝ) :
    quadFormS1 (validDivisorTuples k W R) (maynardLambda k W R F) =
      ∑ r ∈ validDivisorTuples k W R,
        (F (logCoords k R r)) ^ 2 / (∏ i : Fin k, ((r i).totient : ℝ)) := by
  rw [quadFormS1_eq_sum_sq_mobius]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [maynardLambda, lambdaToMobius_mobiusToLambda _ r hr]

/-- Exact diagonalization of `quadFormS2` for Maynard-Tao sieve weights `maynardLambda`. -/
theorem quadFormS2_maynardLambda {k W R : ℕ} (h2W : 2 ∣ W) (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    quadFormS2 m (validDivisorTuples k W R) (maynardLambda k W R F) =
      ∑ r ∈ validDivisorTuples k W R with r m = 1,
        (lambdaToMobiusS2 m (validDivisorTuples k W R) (maynardLambda k W R F) r) ^ 2 /
          (∏ i : Fin k, totientShift (r i)) := by
  exact quadFormS2_eq_sum_sq_mobiusS2 h2W m (maynardLambda k W R F)

/-! ### Fubini on the Simplex, Universal Upper Bound, and Constant Test Function -/

lemma integral_standardSimplex_eq_slice {k : ℕ} (m : Fin k) (f : (Fin k → ℝ) → ℝ)
    (hf : IntegrableOn f (standardSimplex k) volume) :
    ∫ t in standardSimplex k, f t =
      ∫ x in sliceSimplex k m, ∫ u in (0 : ℝ)..(1 - ∑ i, x i), f (insertCoord m x u) := by
  have hS_meas : MeasurableSet (standardSimplex k) := by
    have h1 : MeasurableSet {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i : Fin k =>
        measurableSet_le measurable_const (measurable_pi_apply (a := i))
    have h2 : MeasurableSet {t : Fin k → ℝ | ∑ i, t i ≤ 1} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
    exact h1.inter h2
  have hSlice_meas : MeasurableSet (sliceSimplex k m) := by
    have h1 : MeasurableSet {x : {i : Fin k // i ≠ m} → ℝ | ∀ i, 0 ≤ x i} := by
      have h_each : ∀ i : {i : Fin k // i ≠ m},
          MeasurableSet {x : {i : Fin k // i ≠ m} → ℝ | (0 : ℝ) ≤ x i} := fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter h_each
    have h2 : MeasurableSet {x : {i : Fin k // i ≠ m} → ℝ | ∑ i, x i ≤ 1} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
    exact h1.inter h2
  have hsum : ∀ (x : {i : Fin k // i ≠ m} → ℝ) (u : ℝ),
      ∑ i : Fin k, insertCoord m x u i = u + ∑ i : {i : Fin k // i ≠ m}, x i := by
    intro x u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    congr 1
    · simp [insertCoord]
    · refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
      · intro i hi; simp [insertCoord, (Finset.mem_erase.mp hi).1]
  let : Unique {i : Fin k // ¬ i ≠ m} :=
    ⟨⟨⟨m, not_not.mpr rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext (not_not.mp hi)⟩
  let e₁ : (Fin k → ℝ) ≃ᵐ ({i : Fin k // i ≠ m} → ℝ) × ({i : Fin k // ¬ i ≠ m} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) (fun i => i ≠ m)
  let e₂ : ({i : Fin k // ¬ i ≠ m} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique {i : Fin k // ¬ i ≠ m} ℝ
  let e : (({i : Fin k // i ≠ m} → ℝ) × ℝ) ≃ᵐ (Fin k → ℝ) :=
    (e₁.trans ((MeasurableEquiv.refl _).prodCongr e₂)).symm
  have he : ∀ p : ({i : Fin k // i ≠ m} → ℝ) × ℝ, e p = insertCoord m p.1 p.2 := by
    intro ⟨x, u⟩
    apply e.symm.injective
    rw [e.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · funext i
      change x i = insertCoord m x u i.1
      simp [insertCoord, i.2]
    · change u = insertCoord m x u m
      simp [insertCoord]
  have hmp₁ : MeasurePreserving e₁ volume (volume.prod volume) := by
    have h := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => ℝ) (fun i => i ≠ m)
    rw [Measure.volume_eq_prod] at h
    exact h
  have hmp_u : MeasurePreserving e₂
      (@volume ({i : Fin k // ¬ i ≠ m}
          → ℝ) (@MeasureSpace.pi _ (Subtype.fintype _) _ _)) volume := by
    have h := volume_preserving_funUnique {i : Fin k // ¬ i ≠ m} ℝ
    have hft : (Unique.fintype : Fintype {i : Fin k // ¬ i ≠ m}) = Subtype.fintype _ :=
      Subsingleton.elim _ _
    rw [hft] at h
    exact h
  have hmp₂ : MeasurePreserving ((MeasurableEquiv.refl ({i : Fin k // i ≠ m} → ℝ)).prodCongr e₂)
      (volume.prod
        (@volume ({i : Fin k // ¬ i ≠ m} → ℝ) (@MeasureSpace.pi _ (Subtype.fintype _) _ _)))
      (volume.prod volume) :=
    (MeasurePreserving.id volume).prod hmp_u
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (hmp₂.comp hmp₁).symm
  have hf_ind : Integrable ((standardSimplex k).indicator f) volume :=
    (integrable_indicator_iff hS_meas).mpr hf
  have hf_prod : Integrable (fun p : ({i : Fin k // i ≠ m} → ℝ) × ℝ =>
      (standardSimplex k).indicator f (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf_ind
  rw [← integral_indicator hS_meas, ← hmp.integral_comp', integral_prod _ hf_prod]
  rw [← integral_indicator hSlice_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ sliceSimplex k m
  · rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [he (x, u)]
    have hiff : insertCoord m x u ∈ standardSimplex k ↔ u ∈ Set.Icc (0 : ℝ) (1 - ∑ i, x i) := by
      simp only [standardSimplex, Set.mem_ofPred_eq, Set.mem_Icc, hsum]
      constructor
      · rintro ⟨hnn, hle⟩
        exact ⟨by simpa [insertCoord] using hnn m, by linarith⟩
      · rintro ⟨hu0, hule⟩
        refine ⟨fun i => ?_, by linarith⟩
        by_cases h : i = m
        · simp [insertCoord, h, hu0]
        · simp [insertCoord, h, hx.1 ⟨i, h⟩]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) (1 - ∑ i, x i)
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt hiff.mp hu), Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hx]
    have hzero : ∀ u : ℝ, (standardSimplex k).indicator f (e (x, u)) = 0 := by
      intro u
      rw [he (x, u)]
      apply Set.indicator_of_notMem
      intro hmem
      apply hx
      refine ⟨fun i => ?_, ?_⟩
      · simpa [insertCoord, i.2] using hmem.1 i.1
      · have hu0 : 0 ≤ u := by simpa [insertCoord] using hmem.1 m
        have hle : u + ∑ i, x i ≤ 1 := by simpa [hsum] using hmem.2
        linarith
    simp [hzero]

/-- Auxiliary helper declaration. -/
lemma sq_intervalIntegral_le_mul_intervalIntegral_sq {a : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 a)
    (hg2 : IntervalIntegrable (fun u => (g u) ^ 2) volume 0 a) :
    (∫ u in (0 : ℝ)..a, g u) ^ 2 ≤ a * ∫ u in (0 : ℝ)..a, (g u) ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · set c : ℝ := (∫ u in (0 : ℝ)..a, g u) / a
    have h0 : 0 ≤ ∫ u in (0 : ℝ)..a, (g u - c) ^ 2 :=
      intervalIntegral.integral_nonneg ha (fun u _ => sq_nonneg _)
    have h1 : IntervalIntegrable (fun u => 2 * c * g u) volume 0 a :=
      hg.const_mul (2 * c)
    have h2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 a :=
      intervalIntegrable_const
    have hsub : IntervalIntegrable (fun u => g u ^ 2 - 2 * c * g u) volume 0 a :=
      hg2.sub h1
    have heq : (fun u => (g u - c) ^ 2) = fun u => g u ^ 2 - 2 * c * g u + c ^ 2 := by
      funext u
      ring
    rw [heq, intervalIntegral.integral_add hsub h2, intervalIntegral.integral_sub hg2 h1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h0
    simp only [sub_zero, smul_eq_mul] at h0
    have hca : c * a = ∫ u in (0 : ℝ)..a, g u := div_mul_cancel₀ _ ha_pos.ne'
    have hmul :
        0 ≤ a * ((∫ u in (0 : ℝ)..a, g u ^ 2) - 2 * c * (∫ u in (0 : ℝ)..a, g u) + a * c ^ 2) :=
      mul_nonneg ha h0
    have hring :
        a * ((∫ u in (0 : ℝ)..a, g u ^ 2) - 2 * c * (∫ u in (0 : ℝ)..a, g u) + a * c ^ 2) =
          a * (∫ u in (0 : ℝ)..a, g u ^ 2) - (∫ u in (0 : ℝ)..a, g u) ^ 2 := by
      rw [← hca]
      ring
    linarith

/-- For every admissible test function `F` and coordinate `m`, `J_k^{(m)}(F) ≤ I_k(F)`. -/
theorem simplexIntegralJ_le_simplexIntegralI {k : ℕ} (m : Fin k) {F : (Fin k → ℝ) → ℝ}
    (hF : IsSimplexTestFn k F) :
    simplexIntegralJ k m F ≤ simplexIntegralI k F := by
  rcases hF with ⟨hF_meas, ⟨C, hC⟩, _⟩
  have h0_mem : (0 : Fin k → ℝ) ∈ standardSimplex k := ⟨fun _ => le_rfl, by simp⟩
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 h0_mem)
  have hS_meas : MeasurableSet (standardSimplex k) := by
    have h1 : IsClosed {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
      rw [show {t : Fin k → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t | 0 ≤ t i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {t : Fin k → ℝ | ∑ i, t i ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet
  have hS_fin : volume (standardSimplex k) < ⊤ := by
    refine lt_of_le_of_lt
      (measure_mono (t := Set.pi Set.univ fun _ : Fin k => Set.Icc (0 : ℝ) 1) ?_) ?_
    · intro t ht i _
      refine ⟨ht.1 i, ?_⟩
      calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
        _ ≤ 1 := ht.2
    · exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  have hSl_meas : MeasurableSet (sliceSimplex k m) := by
    have h1 : IsClosed {x : {i : Fin k // i ≠ m} → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : {i : Fin k // i ≠ m} → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : {i : Fin k // i ≠ m} → ℝ | ∑ i, x i ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet
  have hSl_fin : volume (sliceSimplex k m) < ⊤ := by
    refine lt_of_le_of_lt
      (measure_mono (t := Set.pi Set.univ fun _ : {i : Fin k // i ≠ m} => Set.Icc (0 : ℝ) 1) ?_) ?_
    · intro x hx i _
      refine ⟨hx.1 i, ?_⟩
      calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        _ ≤ 1 := hx.2
    · exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  have hF2_int : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex k) volume := by
    refine IntegrableOn.of_bound hS_fin (hF_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [ae_restrict_mem hS_meas] with t ht
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht) 2
  have h_ins_mem : ∀ x ∈ sliceSimplex k m, ∀ u : ℝ, 0 ≤ u → u ≤ 1 - ∑ i, x i →
      insertCoord m x u ∈ standardSimplex k := by
    intro x hx u hu0 hu1
    refine ⟨fun i => ?_, ?_⟩
    · simp only [insertCoord]
      split_ifs with h
      · exact hu0
      · exact hx.1 ⟨i, h⟩
    · have hsum : ∑ i : Fin k, insertCoord m x u i = u + ∑ i : {i : Fin k // i ≠ m}, x i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        congr 1
        · simp [insertCoord]
        · refine (Finset.sum_bij (fun (i : {i : Fin k // i ≠ m}) _ => i.1)
            (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by simp [insertCoord, i.2])).symm
      linarith
  have h_ins_cont : Continuous (fun p : ({i : Fin k // i ≠ m}
      → ℝ) × ℝ => insertCoord m p.1 p.2) := by
    refine continuous_pi fun i => ?_
    simp only [insertCoord]
    split_ifs with h
    · exact continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  have h_slice_aesm : ∀ {g : (Fin k → ℝ) → ℝ}, Measurable g →
      AEStronglyMeasurable (fun x => ∫ u in (0 : ℝ)..(1 - ∑ i, x i), g (insertCoord m x u))
        (volume.restrict (sliceSimplex k m)) := by
    intro g hg
    let Φ : ({i : Fin k // i ≠ m} → ℝ) × ℝ → ℝ := fun p =>
      if 0 < p.2 ∧ p.2 ≤ 1 - ∑ i, p.1 i then g (insertCoord m p.1 p.2) else 0
    have hΦ_meas : Measurable Φ := by
      have hset : MeasurableSet {p : ({i : Fin k // i ≠ m} → ℝ) × ℝ |
          0 < p.2 ∧ p.2 ≤ 1 - ∑ i, p.1 i} :=
        (isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isClosed_le continuous_snd (by fun_prop)).measurableSet
      exact Measurable.ite hset (hg.comp h_ins_cont.measurable) measurable_const
    refine (hΦ_meas.stronglyMeasurable.integral_prod_right' (ν
        := volume)).aestronglyMeasurable.congr
      ?_
    filter_upwards [ae_restrict_mem hSl_meas] with x hx
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    simp [Φ, Set.indicator, Set.mem_Ioc]
  have h_lhs_int : IntegrableOn (fun x => (simplexMarginal k m F x) ^ 2)
      (sliceSimplex k m) volume := by
    refine IntegrableOn.of_bound hSl_fin ((h_slice_aesm hF_meas).pow 2) (C ^ 2) ?_
    filter_upwards [ae_restrict_mem hSl_meas] with x hx
    have ha0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
    have ha1 : 1 - ∑ i, x i ≤ 1 := by
      have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
      linarith
    have hbound : ‖simplexMarginal k m F x‖ ≤ C := by
      calc ‖∫ u in (0 : ℝ)..(1 - ∑ i, x i), F (insertCoord m x u)‖
          ≤ C * |(1 - ∑ i, x i) - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            rw [Set.uIoc_of_le ha0] at hu
            rw [Real.norm_eq_abs]
            exact hC _ (h_ins_mem x hx u (le_of_lt hu.1) hu.2)
        _ = C * (1 - ∑ i, x i) := by rw [sub_zero, abs_of_nonneg ha0]
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left ha1 hC_nonneg
        _ = C := mul_one C
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    rw [Real.norm_eq_abs] at hbound
    exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  have h_rhs_int : IntegrableOn
      (fun x => ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2)
      (sliceSimplex k m) volume := by
    refine IntegrableOn.of_bound hSl_fin (h_slice_aesm (hF_meas.pow_const 2)) (C ^ 2) ?_
    filter_upwards [ae_restrict_mem hSl_meas] with x hx
    have ha0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
    have ha1 : 1 - ∑ i, x i ≤ 1 := by
      have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
      linarith
    calc ‖∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2‖
        ≤ C ^ 2 * |(1 - ∑ i, x i) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          rw [Set.uIoc_of_le ha0] at hu
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC _ (h_ins_mem x hx u (le_of_lt hu.1) hu.2)) 2
      _ = C ^ 2 * (1 - ∑ i, x i) := by rw [sub_zero, abs_of_nonneg ha0]
      _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left ha1 (sq_nonneg C)
      _ = C ^ 2 := mul_one (C ^ 2)
  rw [simplexIntegralJ, simplexIntegralI,
    integral_standardSimplex_eq_slice m (fun t => (F t) ^ 2) hF2_int]
  refine setIntegral_mono_on h_lhs_int h_rhs_int hSl_meas fun x hx => ?_
  have ha0 : 0 ≤ 1 - ∑ i, x i := sub_nonneg.mpr hx.2
  have ha1 : 1 - ∑ i, x i ≤ 1 := by
    have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
    linarith
  have hg_meas : Measurable (fun u => F (insertCoord m x u)) :=
    hF_meas.comp (h_ins_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hg_int : IntervalIntegrable (fun u => F (insertCoord m x u)) volume 0 (1 - ∑ i, x i) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0]
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hg_meas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    exact hC _ (h_ins_mem x hx u (le_of_lt hu.1) hu.2)
  have hg2_int : IntervalIntegrable (fun u => (F (insertCoord m x u)) ^ 2) volume 0
      (1 - ∑ i, x i) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0]
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) (hg_meas.pow_const 2).aestronglyMeasurable
      (C ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC _ (h_ins_mem x hx u (le_of_lt hu.1) hu.2)) 2
  have hcs := sq_intervalIntegral_le_mul_intervalIntegral_sq ha0 hg_int hg2_int
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2 :=
    intervalIntegral.integral_nonneg ha0 fun u _ => sq_nonneg _
  calc (simplexMarginal k m F x) ^ 2
      ≤ (1 - ∑ i, x i) * ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2 := hcs
    _ ≤ 1 * ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2 :=
        mul_le_mul_of_nonneg_right ha1 hnn
    _ = ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (F (insertCoord m x u)) ^ 2 := one_mul _

/-- Universal upper bound on the variational ratio: `simplexRatio k F ≤ k`. -/
theorem simplexRatio_le_card {k : ℕ} {F : (Fin k → ℝ) → ℝ} (hF : IsSimplexTestFn k F) :
    simplexRatio k F ≤ (k : ℝ) := by
  unfold simplexRatio
  rw [div_le_iff₀ hF.2.2]
  calc
    ∑ m : Fin k, simplexIntegralJ k m F
      ≤ ∑ _m : Fin k, simplexIntegralI k F :=
        Finset.sum_le_sum fun m _ => simplexIntegralJ_le_simplexIntegralI m hF
    _ = (k : ℝ) * simplexIntegralI k F := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma bddAbove_maynardRatioSet (k : ℕ) :
    BddAbove {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ, IsSimplexTestFn k F ∧ r = simplexRatio k F} := by
  refine ⟨(k : ℝ), ?_⟩
  rintro r ⟨F, hF, rfl⟩
  exact simplexRatio_le_card hF

/-- Every admissible test function gives a lower bound on `maynardSup k`. -/
theorem simplexRatio_le_maynardSup {k : ℕ} {F : (Fin k → ℝ) → ℝ} (hF : IsSimplexTestFn k F) :
    simplexRatio k F ≤ maynardSup k :=
  le_csSup (bddAbove_maynardRatioSet k) ⟨F, hF, rfl⟩

private lemma integral_standardSimplex_one_sub_sum_pow (k d : ℕ) :
    ∫ t in standardSimplex k, (1 - ∑ i : Fin k, t i) ^ d =
      ((d.factorial : ℕ) : ℝ) / (((k + d).factorial : ℕ) : ℝ) := by
  induction k generalizing d with
  | zero =>
    have hS0 : standardSimplex 0 = Set.univ := by
      ext t
      simp [standardSimplex]
    rw [hS0, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_pow, integral_const,
        smul_eq_mul, mul_one, zero_add, ne_eq, Nat.cast_eq_zero, Nat.factorial_ne_zero,
        not_false_eq_true, div_self]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))).real Set.univ = 1
    simp [Measure.real]
  | succ k ih =>
    have hsub : standardSimplex (k + 1) ⊆ Set.Icc (0 : Fin (k + 1) → ℝ) 1 := by
      intro t ht
      exact ⟨fun i => ht.1 i, fun i =>
        (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)).trans ht.2⟩
    have hf : IntegrableOn (fun t : Fin (k + 1) → ℝ => (1 - ∑ i, t i) ^ d)
        (standardSimplex (k + 1)) volume :=
      ((by fun_prop : Continuous (fun t : Fin (k + 1) → ℝ =>
        (1 - ∑ i, t i) ^ d)).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
    rw [integral_standardSimplex_eq_slice (0 : Fin (k + 1)) _ hf]
    have hinner : ∀ x : {i : Fin (k + 1) // i ≠ 0} → ℝ,
        ∫ u in (0 : ℝ)..(1 - ∑ i, x i), (1 - ∑ i : Fin (k + 1), insertCoord 0 x u i) ^ d =
          (1 - ∑ i, x i) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
      intro x
      have hsum : ∀ u : ℝ,
          1 - ∑ i : Fin (k + 1), insertCoord 0 x u i = (1 - ∑ i, x i) - u := by
        intro u
        rw [Fintype.sum_eq_add_sum_subtype_ne (insertCoord 0 x u) 0]
        have h0 : insertCoord 0 x u 0 = u := by simp [insertCoord]
        have hne : ∑ i : {i : Fin (k + 1) // i ≠ 0}, insertCoord 0 x u i = ∑ i, x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [insertCoord, i.2]
        rw [h0, hne]
        ring
      simp_rw [hsum]
      rw [intervalIntegral.integral_comp_sub_left (fun v => v ^ d) (1 - ∑ i, x i)]
      simp [integral_pow]
    simp_rw [hinner]
    rw [integral_div]
    let e : Fin k ≃ {i : Fin (k + 1) // i ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j => j.1.pred j.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    let φ : (Fin k → ℝ) ≃ᵐ ({i : Fin (k + 1) // i ≠ 0} → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
    have hφ_apply : ∀ (t : Fin k → ℝ) (j : Fin k), φ t (e j) = t j := fun t j => by
      change Equiv.piCongrLeft (fun _ => ℝ) e t (e j) = t j
      simp
    have hφ_sum : ∀ t : Fin k → ℝ, ∑ i, φ t i = ∑ j : Fin k, t j := by
      intro t
      symm
      refine Fintype.sum_equiv e _ _ fun j => ?_
      exact (hφ_apply t j).symm
    have hpre : φ ⁻¹' sliceSimplex (k + 1) 0 = standardSimplex k := by
      ext t
      simp only [Set.mem_preimage, sliceSimplex, standardSimplex, Set.mem_ofPred_eq, hφ_sum]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => ?_, h2⟩
        rw [← hφ_apply t j]
        exact h1 (e j)
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, h2⟩
        have hi : e (e.symm i) = i := e.apply_symm_apply i
        rw [← hi, hφ_apply]
        exact h1 (e.symm i)
    have hmp : MeasurePreserving φ volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
    have hslice :
        ∫ x in sliceSimplex (k + 1) 0, (1 - ∑ i, x i) ^ (d + 1) =
          ∫ t in standardSimplex k, (1 - ∑ j : Fin k, t j) ^ (d + 1) := by
      rw [← hmp.setIntegral_preimage_emb φ.measurableEmbedding
        (fun x => (1 - ∑ i, x i) ^ (d + 1)) (sliceSimplex (k + 1) 0), hpre]
      simp_rw [hφ_sum]
    rw [hslice, ih (d + 1)]
    have hkd : k + (d + 1) = k + 1 + d := by omega
    rw [hkd, Nat.factorial_succ, Nat.cast_mul]
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hd1]

/-- Exact evaluation of the variational ratio for the constant test function `F ≡ 1`. -/
theorem simplexRatio_const_one (k : ℕ) :
    simplexRatio k (fun _ => (1 : ℝ)) = (2 * (k : ℝ)) / ((k : ℝ) + 1) := by
  cases k with
  | zero =>
    simp [simplexRatio]
  | succ n =>
    have hI : simplexIntegralI (n + 1) (fun _ => (1 : ℝ)) =
        1 / (((n + 1).factorial : ℕ) : ℝ) := by
      simpa [simplexIntegralI] using integral_standardSimplex_one_sub_sum_pow (n + 1) 0
    have hJ : ∀ m : Fin (n + 1), simplexIntegralJ (n + 1) m (fun _ => (1 : ℝ)) =
        2 / (((n + 2).factorial : ℕ) : ℝ) := by
      intro m
      have hmarg : ∀ x : {i : Fin (n + 1) // i ≠ m} → ℝ,
          simplexMarginal (n + 1) m (fun _ => (1 : ℝ)) x = 1 - ∑ i, x i := by
        intro x
        simp [simplexMarginal]
      simp_rw [simplexIntegralJ, hmarg]
      let e := MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (n + 1) // i ≠ m} => ℝ)
        (finSuccAboveEquiv m)
      have he : ∀ (t : Fin n → ℝ) (j : Fin n), e t (finSuccAboveEquiv m j) = t j := by
        intro t j
        exact Equiv.piCongrLeft_apply_apply (fun _ : {i : Fin (n + 1) // i ≠ m} => ℝ)
          (finSuccAboveEquiv m) t j
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSuccAboveEquiv m)
      have hsum : ∀ t : Fin n → ℝ, ∑ i, e t i = ∑ j : Fin n, t j := by
        intro t
        refine (Fintype.sum_equiv (finSuccAboveEquiv m) (fun j => t j) (fun i => e t i) ?_).symm
        intro j
        exact (he t j).symm
      have hpre : e ⁻¹' sliceSimplex (n + 1) m = standardSimplex n := by
        ext t
        simp only [Set.mem_preimage, sliceSimplex, standardSimplex, Set.mem_ofPred_eq, hsum]
        refine and_congr ?_ Iff.rfl
        constructor
        · intro h j
          simpa [he] using h (finSuccAboveEquiv m j)
        · intro h i
          have hi : i = finSuccAboveEquiv m ((finSuccAboveEquiv m).symm i) := by simp
          rw [hi, he]
          exact h ((finSuccAboveEquiv m).symm i)
      have heq := hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun x : {i : Fin (n + 1) // i ≠ m} → ℝ => (1 - ∑ i, x i) ^ 2)
        (sliceSimplex (n + 1) m)
      rw [hpre] at heq
      rw [← heq]
      simp_rw [hsum]
      simpa using integral_standardSimplex_one_sub_sum_pow n 2
    rw [simplexRatio, hI]
    simp_rw [hJ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfac : (((n + 2).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * (((n + 1).factorial : ℕ) : ℝ) := by
      have : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      rw [this]
      push_cast
      ring
    rw [hfac]
    push_cast
    field_simp
    ring

/-- The constant test function yields `2k / (k + 1) ≤ M_k` for all `k`. -/
theorem maynardSup_ge_two_mul_div (k : ℕ) :
    (2 * (k : ℝ)) / ((k : ℝ) + 1) ≤ maynardSup k := by
  have h1 : IsSimplexTestFn k (fun _ => (1 : ℝ)) := by
    refine ⟨measurable_const, ⟨1, fun _ _ => by norm_num⟩, ?_⟩
    have hI := integral_standardSimplex_one_sub_sum_pow k 0
    simp only [pow_zero, Nat.factorial_zero, Nat.add_zero, Nat.cast_one] at hI
    rw [simplexIntegralI]
    simp only [one_pow]
    rw [hI]
    exact div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [← simplexRatio_const_one k]
  exact simplexRatio_le_maynardSup h1

/-! ### Product Test Functions and Chebyshev Lower Bound -/

/-- Symmetric product test function `F(t) = ∏_i g(t_i)`. -/
def prodTestFn (k : ℕ) (g : ℝ → ℝ) (t : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, g (t i)

/-- The `L^2` norm squared `γ = ∫_0^T g(t)^2 dt` of a one-dimensional factor `g`. -/
noncomputable def factorNormSq (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (g t) ^ 2

/-- The mean `μ = (∫_0^T t g(t)^2 dt) / γ` under the probability density `g^2 / γ`. -/
noncomputable def factorMean (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, t * (g t) ^ 2) / factorNormSq T g

/-- The variance `σ^2 = (∫_0^T (t - μ)^2 g(t)^2 dt) / γ` under `g^2 / γ`. -/
noncomputable def factorVar (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (t - factorMean T g) ^ 2 * (g t) ^ 2) / factorNormSq T g

/-- A measurable nonnegative one-dimensional factor supported on `[0, T]`, bounded on `[0, T]`,
with strictly positive `L^2` norm on `[0, T]`. -/
def IsProductFactor (T : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < T ∧ Measurable g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, T < t → g t = 0) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ C) ∧ 0 < factorNormSq T g

/-- Auxiliary helper declaration. -/
lemma simplexIntegralI_prodTestFn_le {k : ℕ} {T : ℝ} {g : ℝ → ℝ}
    (hg : IsProductFactor T g) :
    simplexIntegralI k (prodTestFn k g) ≤ (factorNormSq T g) ^ k := by
  rcases hg with ⟨hT, hg_meas, hg_nonneg, hg_supp, ⟨C, hC⟩, _⟩
  let B : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) T)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hS_meas : MeasurableSet (standardSimplex k) := by
    have h1 : MeasurableSet {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
      have : {t : Fin k → ℝ | ∀ i, 0 ≤ t i} = ⋂ i : Fin k, {t : Fin k → ℝ | 0 ≤ t i} := by
        ext t; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have h2 : MeasurableSet {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ 1} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
    exact h1.inter h2
  have hf_meas : Measurable (fun t : Fin k → ℝ => (prodTestFn k g t) ^ 2) :=
    (Finset.measurable_prod _ fun i _ => hg_meas.comp (measurable_pi_apply i)).pow_const 2
  have hB_fin : volume B < ⊤ := by
    change Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) B < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hB_int : Integrable (B.indicator (fun t : Fin k → ℝ => (prodTestFn k g t) ^ 2)) := by
    rw [integrable_indicator_iff hB_meas]
    have : IsFiniteMeasure (volume.restrict B)
        := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
    refine Integrable.of_bound hf_meas.aestronglyMeasurable ((C ^ k) ^ 2) ?_
    filter_upwards [ae_restrict_mem hB_meas] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hC_nonneg : 0 ≤ C := le_trans (hg_nonneg 0) (hC 0 ⟨le_rfl, hT.le⟩)
    have hprod_nonneg : 0 ≤ prodTestFn k g t :=
      Finset.prod_nonneg fun i _ => hg_nonneg (t i)
    have hprod_le : prodTestFn k g t ≤ C ^ k := by
      have hstep : ∀ s : Finset (Fin k), (∏ i ∈ s, g (t i)) ≤ C ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hC (t a) (ht a trivial)) ih
            (Finset.prod_nonneg fun i _ => hg_nonneg (t i)) hC_nonneg
      simpa [prodTestFn] using hstep Finset.univ
    exact sq_le_sq' (by linarith [hprod_nonneg, pow_nonneg hC_nonneg k]) hprod_le
  have hle : ∀ t : Fin k → ℝ,
      (standardSimplex k).indicator (fun t => (prodTestFn k g t) ^ 2) t ≤
        B.indicator (fun t => (prodTestFn k g t) ^ 2) t := by
    intro t
    by_cases htS : t ∈ standardSimplex k
    · rw [Set.indicator_of_mem htS]
      by_cases htB : t ∈ B
      · rw [Set.indicator_of_mem htB]
      · rw [Set.indicator_of_notMem htB]
        have hex : ∃ i : Fin k, T < t i := by
          by_contra h
          push Not at h
          exact htB fun i _ => ⟨htS.1 i, h i⟩
        rcases hex with ⟨i, hi⟩
        have hzero : prodTestFn k g t = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hg_supp (t i) hi)
        simp [hzero]
    · rw [Set.indicator_of_notMem htS]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) t
  have hS_int : Integrable ((standardSimplex k).indicator (fun t => (prodTestFn k g t) ^ 2)) := by
    refine hB_int.mono' (hf_meas.indicator hS_meas).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) t)]
    exact hle t
  have hprod_int : ∀ (n : ℕ) (f : ℝ → ℝ),
      ∫ t : Fin n → ℝ, ∏ i : Fin n, f (t i) = (∫ u : ℝ, f u) ^ n := by
    intro n f
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, integral_const,
        smul_eq_mul, mul_one]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext; simp
      rw [huniv, Measure.pi_pi]
      simp
    | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hcomp := he.integral_comp'
        (g := fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i))
      have heq : (fun t : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (t i)) =
          fun t => (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i)) (e t) := by
        ext t
        rw [Fin.prod_univ_succ]
        rfl
      rw [heq, hcomp]
      rw [integral_prod_mul (f := f) (g := fun x : Fin n → ℝ => ∏ i : Fin n, f (x i)), ih,
        pow_succ']
  calc simplexIntegralI k (prodTestFn k g)
      = ∫ t, (standardSimplex k).indicator (fun t => (prodTestFn k g t) ^ 2) t :=
          (integral_indicator hS_meas).symm
    _ ≤ ∫ t, B.indicator (fun t => (prodTestFn k g t) ^ 2) t :=
          integral_mono hS_int hB_int hle
    _ = ∫ t : Fin k → ℝ, ∏ i : Fin k, (Set.Icc (0 : ℝ) T).indicator (fun u => (g u) ^ 2) (t i) := by
          congr 1
          ext t
          by_cases ht : t ∈ B
          · rw [Set.indicator_of_mem ht, prodTestFn, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Set.indicator_of_mem (ht i trivial)]
          · rw [Set.indicator_of_notMem ht]
            have hex : ∃ i : Fin k, t i ∉ Set.Icc (0 : ℝ) T := by
              by_contra h
              push Not at h
              exact ht fun i _ => h i
            rcases hex with ⟨i, hi⟩
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    _ = (∫ u : ℝ, (Set.Icc (0 : ℝ) T).indicator (fun u => (g u) ^ 2) u) ^ k :=
          hprod_int k _
    _ = (∫ u in Set.Icc (0 : ℝ) T, (g u) ^ 2) ^ k := by
          rw [integral_indicator measurableSet_Icc]
    _ = (factorNormSq T g) ^ k := by
          rw [factorNormSq, intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]


/-- Auxiliary helper declaration. -/
lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Auxiliary helper declaration. -/
lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Auxiliary helper declaration. -/
lemma integral_pi_fin_prod_real :
    ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)] (f : Fin n → ℝ → ℝ),
      ∫ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi ν) = ∏ i, ∫ t, f i t ∂(ν i)
  | 0, ν, _, f => by
    have hμ : (Measure.pi ν) Set.univ = 1 := by
      have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext x; simp
      rw [h1, Measure.pi_pi]
      simp
    simp [Measure.real, hμ]
  | n + 1, ν, _, f => by
    have hmp := measurePreserving_piFinSuccAbove ν 0
    have hcomp := hmp.integral_comp'
      (fun z : ℝ × (Fin n → ℝ) => f 0 z.1 * ∏ j : Fin n, f j.succ (z.2 j))
    have hfun : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f i (x i)) =
        (fun x => f 0 (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).1 *
          ∏ j : Fin n, f j.succ ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x).2 j)) := by
      funext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [hfun, hcomp]
    rw [MeasureTheory.integral_prod_mul (f 0) (fun w : Fin n → ℝ => ∏ j : Fin n, f j.succ (w j))]
    rw [integral_pi_fin_prod_real n (fun j => ν (Fin.succAbove 0 j)) (fun j => f j.succ)]
    simp only [Fin.succAbove_zero]
    rw [Fin.prod_univ_succ]

/-- Auxiliary helper declaration. -/
lemma integral_fintype_prod_real {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)] (f : ι → ℝ → ℝ) :
    ∫ x : ι → ℝ, ∏ i, f i (x i) ∂(Measure.pi ν) = ∏ i, ∫ t, f i t ∂(ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft ν e
  have hcomp := hmp.integral_comp' (fun x : ι → ℝ => ∏ i : ι, f i (x i))
  rw [← hcomp]
  have hfun : (fun y : Fin (Fintype.card ι) → ℝ =>
      ∏ i : ι, f i (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e y i)) =
      (fun y => ∏ j : Fin (Fintype.card ι), f (e j) (y j)) := by
    funext y
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.piCongrLeft]
  rw [hfun, integral_pi_fin_prod_real]
  exact Equiv.prod_comp e (fun i => ∫ t, f i t ∂(ν i))

/-- Auxiliary helper declaration. -/
lemma integral_box_sum_sub_sq {ι : Type*} [Fintype ι] {T μ : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, |g t| ≤ C)
    (hμ : ∫ t in (0 : ℝ)..T, (t - μ) * (g t) ^ 2 = 0) :
    ∫ x in Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) T),
        (∑ i : ι, (x i - μ)) ^ 2 * ∏ i : ι, (g (x i)) ^ 2 =
      (Fintype.card ι : ℝ) * (∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2) *
        (∫ t in (0 : ℝ)..T, (g t) ^ 2) ^ (Fintype.card ι - 1) := by
  classical
  set B : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) T)
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hμB : volume.restrict B = Measure.pi (fun _ : ι => ν) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ))
      (fun _ : ι => Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure (volume.restrict B) := by
    rw [hμB]
    infer_instance
  obtain ⟨C, hC⟩ := hg_bdd
  have h_int : ∀ i j : ι,
      Integrable (fun x : ι → ℝ => (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2)
        (volume.restrict B) := by
    intro i j
    have hmeas : Measurable (fun x : ι → ℝ =>
        (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2) := by
      refine (((measurable_pi_apply i).sub measurable_const).mul
        ((measurable_pi_apply j).sub measurable_const)).mul ?_
      exact Finset.measurable_prod _ fun k _ => (hg_meas.comp (measurable_pi_apply k)).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((T + |μ|) ^ 2 * (C ^ 2) ^ Fintype.card ι) ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with x hx
    have hcoord : ∀ k : ι, |x k - μ| ≤ T + |μ| := fun k => by
      have hxk : 0 ≤ x k ∧ x k ≤ T := hx k (Set.mem_univ k)
      calc |x k - μ| ≤ |x k| + |μ| := abs_sub _ _
        _ = x k + |μ| := by rw [abs_of_nonneg hxk.1]
        _ ≤ T + |μ| := by linarith
    have hgprod : |∏ k : ι, (g (x k)) ^ 2| ≤ (C ^ 2) ^ Fintype.card ι := by
      rw [Finset.abs_prod]
      calc ∏ k : ι, |(g (x k)) ^ 2|
          ≤ ∏ _k : ι, C ^ 2 := by
            refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
            rw [abs_pow]
            have hk := hC (x k) (hx k (Set.mem_univ k))
            exact pow_le_pow_left₀ (abs_nonneg _) hk 2
        _ = (C ^ 2) ^ Fintype.card ι := by simp
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |x i - μ| * |x j - μ| ≤ (T + |μ|) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (by positivity)
    exact mul_le_mul h1 hgprod (abs_nonneg _) (by positivity)
  have hexpand : (fun x : ι → ℝ => (∑ i : ι, (x i - μ)) ^ 2 * ∏ k : ι, (g (x k)) ^ 2) =
      (fun x => ∑ i : ι, ∑ j : ι, (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2) := by
    funext x
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexpand,
    integral_finset_sum_real _ (fun i _ => integrable_finset_sum_real _ (fun j _ => h_int i j))]
  have hIcc_eq : ∀ h : ℝ → ℝ, ∫ t, h t ∂ν = ∫ t in (0 : ℝ)..T, h t := fun h => by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  have hterm : ∀ i j : ι,
      ∫ x in B, (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2 =
        if j = i then
          (∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (g t) ^ 2) *
            (∫ t in (0 : ℝ)..T, (g t) ^ 2) ^ (Fintype.card ι - 1)
        else 0 := by
    intro i j
    rw [hμB]
    by_cases hij : j = i
    · rw [ite_eq_left hij, hij]
      let f1 : ι → ℝ → ℝ := fun k t =>
        if k = i then (t - μ) ^ 2 * (g t) ^ 2 else (g t) ^ 2
      have hprod : (fun x : ι → ℝ => (x i - μ) * (x i - μ) * ∏ k : ι, (g (x k)) ^ 2) =
          (fun x => ∏ k : ι, f1 k (x k)) := by
        funext x
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [f1, ite_true]
        have hrest : ∏ k ∈ Finset.univ.erase i,
            (if k = i then (x k - μ) ^ 2 * (g (x k)) ^ 2 else (g (x k)) ^ 2) =
            ∏ k ∈ Finset.univ.erase i, (g (x k)) ^ 2 :=
          Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
        rw [hrest]
        ring
      rw [hprod, integral_fintype_prod_real (fun _ => ν) f1]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [f1, ite_true]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (∫ t, (if k = i then (t - μ) ^ 2 * (g t) ^ 2 else (g t) ^ 2) ∂ν) =
          (∫ t, (g t) ^ 2 ∂ν) ^ (Fintype.card ι - 1) := by
        calc ∏ k ∈ Finset.univ.erase i,
              (∫ t, (if k = i then (t - μ) ^ 2 * (g t) ^ 2 else (g t) ^ 2) ∂ν)
            = ∏ _k ∈ Finset.univ.erase i, ∫ t, (g t) ^ 2 ∂ν :=
              Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
          _ = (∫ t, (g t) ^ 2 ∂ν) ^ (Finset.univ.erase i).card := by simp
          _ = (∫ t, (g t) ^ 2 ∂ν) ^ (Fintype.card ι - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      rw [hrest, hIcc_eq, hIcc_eq]
    · rw [ite_eq_right hij]
      let f2 : ι → ℝ → ℝ := fun k t =>
        if k = i ∨ k = j then (t - μ) * (g t) ^ 2 else (g t) ^ 2
      have hprod : (fun x : ι → ℝ => (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2) =
          (fun x => ∏ k : ι, f2 k (x k)) := by
        funext x
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem]
        conv_rhs =>
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hj_mem]
        simp only [f2, true_or, or_true, ite_true]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i ∨ k = j then (x k - μ) * (g (x k)) ^ 2 else (g (x k)) ^ 2) =
            ∏ k ∈ (Finset.univ.erase i).erase j, (g (x k)) ^ 2 := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        rw [hrest]
        ring
      rw [hprod, integral_fintype_prod_real (fun _ => ν) f2]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f2, hIcc_eq, hμ]
  have hsum : ∑ i : ι, ∫ x in B, ∑ j : ι, (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2 =
      ∑ i : ι, ∑ j : ι, ∫ x in B, (x i - μ) * (x j - μ) * ∏ k : ι, (g (x k)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => integral_finset_sum_real _ (fun j _ => h_int i j)
  rw [hsum]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring


/-- Auxiliary helper declaration. -/
lemma integral_box_prod_fin (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin n => s), ∏ i : Fin n, f (x i) =
      (∫ t in s, f t) ^ n := by
  have hind : ∀ (m : ℕ) (h : ℝ → ℝ),
      ∫ x : Fin m → ℝ, ∏ i : Fin m, h (x i) = (∫ t : ℝ, h t) ^ m := by
    intro m h
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, integral_const, smul_eq_mul,
        mul_one]
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        simpa using (volume_pi_pi (fun _ : Fin 0 => (Set.univ : Set ℝ)))
      simp [Measure.real, hvol]
    | succ m ih =>
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      rw [← hmp.integral_comp']
      have hpt : ∀ z : ℝ × (Fin m → ℝ),
          (∏ i : Fin (m + 1), h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m
              + 1) => ℝ) 0).symm z i)) =
            h z.1 * ∏ j : Fin m, h (z.2 j) := by
        intro z
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [hpt]
      rw [Measure.volume_eq_prod,
        integral_prod_mul (f := h) (g := fun y : Fin m → ℝ => ∏ j, h (y j)), ih, pow_succ']
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => hs)]
  have hfn : (Set.pi Set.univ (fun _ : Fin n => s)).indicator
      (fun x : Fin n → ℝ => ∏ i : Fin n, f (x i)) =
      fun x : Fin n → ℝ => ∏ i : Fin n, s.indicator f (x i) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin n => s)
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hfn, hind n (s.indicator f), integral_indicator hs]

/-- Auxiliary helper declaration. -/
lemma integral_box_prod {ι : Type*} [Fintype ι] (s : Set ℝ) (hs : MeasurableSet s)
    (f : ℝ → ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : ι => s), ∏ i : ι, f (x i) =
      (∫ t in s, f t) ^ Fintype.card ι := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => hs), ← hmp.integral_comp']
  have hfn : ∀ x : Fin (Fintype.card ι) → ℝ,
      (Set.pi Set.univ (fun _ : ι => s)).indicator (fun y : ι → ℝ => ∏ i : ι, f (y i))
        (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e x) =
      (Set.pi Set.univ (fun _ : Fin (Fintype.card ι) => s)).indicator
        (fun y : Fin (Fintype.card ι) → ℝ => ∏ j : Fin (Fintype.card ι), f (y j)) x := by
    intro x
    have happ : ∀ j, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e x (e j) = x j :=
      fun j => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e x j
    have hmem : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e x ∈
        Set.pi Set.univ (fun _ : ι => s) ↔
        x ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card ι) => s) := by
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro h j
        rw [← happ j]
        exact h (e j)
      · intro h i
        rw [← e.apply_symm_apply i, happ]
        exact h (e.symm i)
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card ι) => s)
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [happ j]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  simp_rw [hfn]
  rw [integral_indicator (MeasurableSet.univ_pi fun _ => hs)]
  exact integral_box_prod_fin (Fintype.card ι) s hs f

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio
