module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Rademacher Sensing Matrices and Baraniuk–Davenport–DeVore–Wakin RIP Concentration

This module develops Achlioptas's two-sided quadratic moment-generating function and concentration
bounds for fair Rademacher random vectors, coordinate-subspace $(\delta / 4)$-net quadratic
polarization, binomial subset counting, and the Baraniuk–Davenport–DeVore–Wakin concentration
theorem for scaled Rademacher sensing matrices $Z = m^{-1/2} [z_1 \dots z_m]^\top$, together with
rank-deficiency sharpness when $m < n \le 4 s$ and a constructive product-space witness:

1. **Scaled Rademacher sensing matrices and Achlioptas rate**: `PaperLib.Matrix.scaledRowMatrix`,
   `PaperLib.ProbabilityTheory.achlioptasRate`, and
   `PaperLib.ProbabilityTheory.IsFairRademacherVec`.
2. **Achlioptas quadratic MGF and two-sided tail bounds**: upper Gaussian-comparison MGF bound,
   exact second and fourth moments, lower-tail exponential moment bound, and two-sided row-average
   concentration
   (`PaperLib.ProbabilityTheory.measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le`).
3. **Coordinate-subspace $(\delta / 4)$-net polarization, subset counting, and RIP measurability**:
   `PaperLib.ProbabilityTheory.abs_vecL2NormSq_mulVec_sub_le_of_subspace_cover`,
   `PaperLib.ProbabilityTheory.choose_le_exp_mul_one_add_log_div`, and
   `PaperLib.ProbabilityTheory.measurableSet_isRestrictedIsometry_scaledRowMatrix`.
4. **Baraniuk–Davenport–DeVore–Wakin Rademacher RIP theorem, rank-deficiency sharpness, and
   constructive Rademacher space**: general order-$k$ probability lower bound, $4s$-RIP constants
   (`PaperLib.ProbabilityTheory.baraniukC1`, `PaperLib.ProbabilityTheory.baraniukGamma`), rank
   obstruction, and constructive product space
   (`PaperLib.ProbabilityTheory.exists_fairRademacherVec_family`).

## Main declarations

- `PaperLib.Matrix.scaledRowMatrix`, `PaperLib.Matrix.scaledRowMatrix_mulVec_apply`,
  `PaperLib.Matrix.vecL2NormSq_scaledRowMatrix_mulVec`,
  `PaperLib.Matrix.not_isRestrictedIsometry_of_lt_of_le`.
- `PaperLib.ProbabilityTheory.achlioptasRate`, `PaperLib.ProbabilityTheory.achlioptasRate_pos`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.measurable`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.ae_eq_one_or_neg_one`.
- `PaperLib.ProbabilityTheory.IsFairRademacherVec.integral_exp_mul_sq_dotProduct_le`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.integral_sq_dotProduct_eq`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.integral_pow_four_dotProduct_eq`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.integral_pow_four_dotProduct_le_three`,
  `PaperLib.ProbabilityTheory.IsFairRademacherVec.integral_exp_sub_sq_dotProduct_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le` (and its
  `Matrix.vecL2Norm` unit-sphere form
  `measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le_of_vecL2Norm_eq_one` in
  `PaperLib.ProbabilityTheory`).
- `PaperLib.ProbabilityTheory.abs_vecL2NormSq_mulVec_sub_le_of_subspace_cover`,
  `PaperLib.ProbabilityTheory.choose_le_exp_mul_one_add_log_div`,
  `PaperLib.ProbabilityTheory.measurableSet_isRestrictedIsometry_scaledRowMatrix`.
- `PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_scaledRowMatrix_ge`,
  `PaperLib.ProbabilityTheory.baraniukC1`, `PaperLib.ProbabilityTheory.baraniukC1_pos`,
  `PaperLib.ProbabilityTheory.baraniukGamma`, `PaperLib.ProbabilityTheory.baraniukGamma_pos_iff`,
  `PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_four_mul_scaledRowMatrix_ge`,
  `PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_four_mul_eq_zero_of_lt`.
- `PaperLib.ProbabilityTheory.rademacherSampleSpace`,
  `PaperLib.ProbabilityTheory.rademacherMatrixMeasure`,
  `PaperLib.ProbabilityTheory.rademacherSignFamily`,
  `PaperLib.ProbabilityTheory.iIndepFun_rademacherSignFamily`,
  `PaperLib.ProbabilityTheory.isFairRademacherVec_rademacherSignFamily`,
  `PaperLib.ProbabilityTheory.rademacherSignFamily_eq_one_or_neg_one`,
  `PaperLib.ProbabilityTheory.exists_fairRademacherVec_family`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix NNReal

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Scaled row sensing matrices and rank-deficiency RIP obstruction -/

/-- Scaled row sensing matrix $Z \in \mathbb{R}^{m \times n}$ with $(i, j)$-entry
$m^{-1/2} z_{i j}$ assembled from $m$ row vectors $z_0, \dots, z_{m-1} \in \mathbb{R}^n$. -/
noncomputable def scaledRowMatrix {m n : ℕ} (z : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt m) * z i j

/-- Definitional unfolding of `PaperLib.Matrix.scaledRowMatrix`. -/
lemma scaledRowMatrix_def {m n : ℕ} (z : Fin m → Fin n → ℝ) :
    scaledRowMatrix z = Matrix.of fun i j ↦ (1 / Real.sqrt m) * z i j := by rfl

@[simp, grind =]
lemma scaledRowMatrix_apply {m n : ℕ} (z : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    scaledRowMatrix z i j = (1 / Real.sqrt m) * z i j := by rfl

/-- Coordinate evaluation of `(PaperLib.Matrix.scaledRowMatrix z) *ᵥ u`: the $i$-th entry equals
$m^{-1/2} \langle z_i, u \rangle$. -/
lemma scaledRowMatrix_mulVec_apply {m n : ℕ} (z : Fin m → Fin n → ℝ) (u : Fin n → ℝ)
    (i : Fin m) :
    (scaledRowMatrix z *ᵥ u) i = (1 / Real.sqrt m) * dotProduct (z i) u := by
  simp only [mulVec, dotProduct, scaledRowMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Squared Euclidean norm identity $\|Z u\|_2^2 = m^{-1} \sum_{i=0}^{m-1} \langle z_i, u \rangle^2$
for `PaperLib.Matrix.scaledRowMatrix`. -/
lemma vecL2NormSq_scaledRowMatrix_mulVec {m n : ℕ} (z : Fin m → Fin n → ℝ) (u : Fin n → ℝ) :
    vecL2NormSq (scaledRowMatrix z *ᵥ u) = (m : ℝ)⁻¹ * ∑ i : Fin m, (dotProduct (z i) u) ^ 2 := by
  rw [vecL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledRowMatrix_mulVec_apply, mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Rank-deficiency obstruction to RIP: when $m < n \le k$ and $\delta < 1$, no matrix
$M \in \mathbb{R}^{m \times n}$ can satisfy the Restricted Isometry Property of order $k$ with
constant $\delta$. -/
theorem not_isRestrictedIsometry_of_lt_of_le {m n k : ℕ} (hmn : m < n) (hnk : n ≤ k)
    {δ : ℝ} (hδ : δ < 1) (M : Matrix (Fin m) (Fin n) ℝ) :
    ¬ M.IsRestrictedIsometry k δ := by
  intro hRIP
  have hnot_inj : ¬ Function.Injective M.mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_eq_bot.not.mpr hnot_inj)
  have hlow := hRIP.lower_bound (v := v) ⟨Finset.univ, by simpa [Fintype.card_fin] using hnk,
    fun _ hj ↦ False.elim (hj (Finset.mem_univ _))⟩
  rw [show M *ᵥ v = 0 from LinearMap.mem_ker.mp hv_ker, vecL2NormSq_zero] at hlow
  have hv_pos : 0 < vecL2NormSq v := lt_of_le_of_ne (vecL2NormSq_nonneg v) fun h ↦
    hv_ne (vecL2NormSq_eq_zero_iff.mp h.symm)
  nlinarith

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open _root_.Matrix
open _root_.ProbabilityTheory
open PaperLib.Matrix

/-! ### 2. Achlioptas rate function and fair Rademacher random vectors -/

/-- Achlioptas quadratic concentration rate function $c_0(a) = a^2 / 4 - a^3 / 6$. -/
noncomputable def achlioptasRate (a : ℝ) : ℝ := a ^ 2 / 4 - a ^ 3 / 6

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.achlioptasRate`. -/
lemma achlioptasRate_def (a : ℝ) : achlioptasRate a = a ^ 2 / 4 - a ^ 3 / 6 := by rfl

@[simp, grind =]
lemma achlioptasRate_zero : achlioptasRate 0 = 0 := by norm_num [achlioptasRate]

/-- Strict positivity of `PaperLib.ProbabilityTheory.achlioptasRate` on $(0, 3 / 2)$. -/
theorem achlioptasRate_pos {a : ℝ} (ha0 : 0 < a) (ha : a < 3 / 2) : 0 < achlioptasRate a := by
  rw [achlioptasRate_def, show a ^ 2 / 4 - a ^ 3 / 6 = a ^ 2 * (3 - 2 * a) / 12 by ring]
  have hsub : 0 < 3 - 2 * a := by linarith
  positivity

/-- A random vector $z : \Omega \to \mathbb{R}^n$ on $(\Omega, \mu)$ is a fair Rademacher random
vector if its coordinates are measurable, mutually independent, and each takes values $+1$ and $-1$
with probability $1 / 2$. -/
def IsFairRademacherVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (z : Ω → Fin n → ℝ) : Prop :=
  (∀ j : Fin n, Measurable fun ω ↦ z ω j) ∧
    iIndepFun (fun j ω ↦ z ω j) μ ∧
    ∀ j : Fin n, μ {ω | z ω j = 1} = ENNReal.ofReal (1 / 2) ∧
      μ {ω | z ω j = -1} = ENNReal.ofReal (1 / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsFairRademacherVec`. -/
lemma isFairRademacherVec_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (z : Ω → Fin n → ℝ) :
    IsFairRademacherVec μ z =
      ((∀ j : Fin n, Measurable fun ω ↦ z ω j) ∧
        iIndepFun (fun j ω ↦ z ω j) μ ∧
        ∀ j : Fin n, μ {ω | z ω j = 1} = ENNReal.ofReal (1 / 2) ∧
          μ {ω | z ω j = -1} = ENNReal.ofReal (1 / 2)) := by rfl

@[grind =]
lemma isFairRademacherVec_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {z : Ω → Fin n → ℝ} :
    IsFairRademacherVec μ z ↔
      (∀ j : Fin n, Measurable fun ω ↦ z ω j) ∧
        iIndepFun (fun j ω ↦ z ω j) μ ∧
        ∀ j : Fin n, μ {ω | z ω j = 1} = ENNReal.ofReal (1 / 2) ∧
          μ {ω | z ω j = -1} = ENNReal.ofReal (1 / 2) := by exact Iff.rfl

/-- Joint measurability of a fair Rademacher random vector $z : \Omega \to \mathbb{R}^n$. -/
theorem IsFairRademacherVec.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {z : Ω → Fin n → ℝ} (hz : IsFairRademacherVec μ z) : Measurable z :=
  measurable_pi_iff.mpr hz.1

/-- Almost-sure $\{-1, +1\}$ coordinate support of a fair Rademacher random vector on a probability
space. -/
theorem IsFairRademacherVec.ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ} (hz : IsFairRademacherVec μ z)
    (j : Fin n) : ∀ᵐ ω ∂μ, z ω j = 1 ∨ z ω j = -1 := by
  set Apos : Set Ω := {ω | z ω j = 1}
  set Aneg : Set Ω := {ω | z ω j = -1}
  have hApos : MeasurableSet Apos := hz.1 j (measurableSet_singleton 1)
  have hAneg : MeasurableSet Aneg := hz.1 j (measurableSet_singleton (-1))
  have hdisj : Disjoint Apos Aneg := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [Apos, Aneg, Set.mem_ofPred_eq] at h1 h2; linarith
  have hunion : μ (Apos ∪ Aneg) = 1 := by
    rw [measure_union hdisj hAneg, (hz.2.2 j).1, (hz.2.2 j).2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hcompl : μ (Apos ∪ Aneg)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (hApos.union hAneg), hunion, tsub_self]
  have heq : {ω | ¬(z ω j = 1 ∨ z ω j = -1)} = (Apos ∪ Aneg)ᶜ := by ext ω; simp [Apos, Aneg]
  exact ae_iff.mpr (heq ▸ hcompl)

/-! ### 3. Achlioptas two-sided quadratic MGF and tail bounds -/

section AchlioptasMGF

private lemma isFairRademacherVec_castSucc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {z : Ω → Fin (n + 1) → ℝ} (hz : IsFairRademacherVec μ z) :
    IsFairRademacherVec μ (fun ω (j : Fin n) ↦ z ω j.castSucc) :=
  ⟨fun j ↦ hz.1 j.castSucc, hz.2.1.precomp (Fin.castSucc_injective n), fun j ↦ hz.2.2 j.castSucc⟩

private lemma ae_abs_dotProduct_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ} (hz : IsFairRademacherVec μ z)
    (u : Fin n → ℝ) : ∀ᵐ ω ∂μ, |dotProduct (z ω) u| ≤ ∑ j : Fin n, |u j| :=
  (ae_all_iff.mpr hz.ae_eq_one_or_neg_one).mono fun ω hω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, show |z ω j| = 1 by rcases hω j with h | h <;> simp [h], one_mul]

private lemma integrable_comp_dotProduct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ} (hz : IsFairRademacherVec μ z)
    (u : Fin n → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ω ↦ g (dotProduct (z ω) u)) μ := by
  set R : ℝ := ∑ j : Fin n, |u j|
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    (continuous_norm.comp hg).continuousOn
  have hmeas : Measurable (fun ω ↦ g (dotProduct (z ω) u)) :=
    hg.measurable.comp
      ((Continuous.measurable (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u)).comp
        hz.measurable)
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    ((ae_abs_dotProduct_le hz u).mono fun ω hω ↦ hC ⟨dotProduct (z ω) u, abs_le.mp hω, rfl⟩)

private lemma integral_comp_dotProduct_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin (n + 1) → ℝ}
    (hz : IsFairRademacherVec μ z) (u : Fin (n + 1) → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g (dotProduct (z ω) u) ∂μ =
      ∫ ω, ((1 / 2) * g (dotProduct (fun j : Fin n ↦ z ω j.castSucc)
          (fun j : Fin n ↦ u j.castSucc) + u (Fin.last n)) +
        (1 / 2) * g (dotProduct (fun j : Fin n ↦ z ω j.castSucc)
          (fun j : Fin n ↦ u j.castSucc) - u (Fin.last n))) ∂μ := by
  set z' : Ω → Fin n → ℝ := fun ω j ↦ z ω j.castSucc
  set u' : Fin n → ℝ := fun j ↦ u j.castSucc
  set a : ℝ := u (Fin.last n)
  set Y : Ω → ℝ := fun ω ↦ dotProduct (z' ω) u'
  set ξ : Ω → ℝ := fun ω ↦ z ω (Fin.last n)
  have hz' : IsFairRademacherVec μ z' := isFairRademacherVec_castSucc hz
  set S : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
  set T : Finset (Fin (n + 1)) := {Fin.last n}
  have hST : Disjoint S T := Finset.disjoint_singleton_right.mpr fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
  have hYξ : IndepFun Y ξ μ := by
    let φ : (S → ℝ) → ℝ := fun w ↦
      ∑ j : Fin n, w ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ * u' j
    let ψ : (T → ℝ) → ℝ := fun w ↦ w ⟨Fin.last n, Finset.mem_singleton_self _⟩
    exact (hz.2.1.indepFun_finset S T hST hz.1).comp
      (Continuous.measurable (by fun_prop : Continuous φ))
      (measurable_pi_apply _ : Measurable ψ)
  let ind : ℝ → ℝ → ℝ := fun c x ↦ if x = c then 1 else 0
  have hind_meas : ∀ c : ℝ, Measurable (ind c) := fun c ↦
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  have hae : (fun ω ↦ g (dotProduct (z ω) u)) =ᵐ[μ]
      fun ω ↦ g (Y ω + a) * ind 1 (ξ ω) + g (Y ω - a) * ind (-1) (ξ ω) := by
    refine (hz.ae_eq_one_or_neg_one (Fin.last n)).mono fun ω hω ↦ ?_
    dsimp only
    rw [show dotProduct (z ω) u = Y ω + ξ ω * a by
      simp only [dotProduct, Fin.sum_univ_castSucc, Y, z', u', ξ, a]]
    rcases hω with h1 | h2
    · have h1' : ξ ω = 1 := h1; simp [ind, h1']; norm_num
    · have h2' : ξ ω = -1 := h2; simp [ind, h2', sub_eq_add_neg]; norm_num
  have hint_pos : Integrable (fun ω ↦ g (Y ω + a)) μ :=
    integrable_comp_dotProduct hz' u' (hg.comp (continuous_id.add continuous_const))
  have hint_neg : Integrable (fun ω ↦ g (Y ω - a)) μ :=
    integrable_comp_dotProduct hz' u' (hg.comp (continuous_id.sub continuous_const))
  have hξ_meas : ∀ c : ℝ, MeasurableSet {ω | ξ ω = c} := fun c ↦
    hz.1 (Fin.last n) (measurableSet_singleton c)
  have hmul_int : ∀ (c : ℝ) {F : Ω → ℝ}, Integrable F μ →
      Integrable (fun ω ↦ F ω * ind c (ξ ω)) μ := fun c {F} hF ↦
    (hF.indicator (hξ_meas c)).congr (.of_forall fun ω ↦ by
      by_cases h : ξ ω = c <;> simp [ind, h])
  have hY_meas : Measurable Y :=
    (Continuous.measurable (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u')).comp
      hz'.measurable
  have hmean : ∀ c : ℝ, μ {ω | z ω (Fin.last n) = c} = ENNReal.ofReal (1 / 2) →
      ∫ ω, ind c (ξ ω) ∂μ = 1 / 2 := fun c hc ↦ by
    have hset : (fun ω ↦ ind c (ξ ω)) = Set.indicator {ω | ξ ω = c} 1 := by
      ext ω; by_cases h : ξ ω = c <;> simp [ind, h]
    rw [hset, integral_indicator_one (hξ_meas c), Measure.real]
    dsimp only [ξ]; rw [hc, ENNReal.toReal_ofReal (by norm_num)]
  have hI1 : IndepFun (fun ω ↦ g (Y ω + a)) (fun ω ↦ ind 1 (ξ ω)) μ :=
    hYξ.comp (hg.measurable.comp (measurable_id.add_const a)) (hind_meas 1)
  have hI2 : IndepFun (fun ω ↦ g (Y ω - a)) (fun ω ↦ ind (-1) (ξ ω)) μ :=
    hYξ.comp (hg.measurable.comp (measurable_id.sub_const a)) (hind_meas (-1))
  rw [integral_congr_ae hae, integral_add (hmul_int 1 hint_pos) (hmul_int (-1) hint_neg),
    hI1.integral_fun_mul_eq_mul_integral
      (hg.measurable.comp (hY_meas.add_const a)).aestronglyMeasurable
      ((hind_meas 1).comp (hz.1 _)).aestronglyMeasurable,
    hI2.integral_fun_mul_eq_mul_integral
      (hg.measurable.comp (hY_meas.sub_const a)).aestronglyMeasurable
      ((hind_meas (-1)).comp (hz.1 _)).aestronglyMeasurable,
    hmean 1 (hz.2.2 (Fin.last n)).1, hmean (-1) (hz.2.2 (Fin.last n)).2,
    integral_add (hint_pos.const_mul _) (hint_neg.const_mul _),
    integral_const_mul, integral_const_mul]
  dsimp only [Y, z', u', a]; ring

private lemma achlioptas_affine_step {x A : ℝ} (hx : 0 ≤ x) (hAx : x < A) (hA1 : A ≤ 1) :
    0 < A * (1 + x) - x ∧ Real.exp x * (A - x) ≤ A * (1 + x) - x := by
  set φ : ℝ → ℝ := fun B ↦ B * (1 + x) - x - Real.exp x * (B - x)
  have hφx : 0 ≤ φ x := by dsimp only [φ]; nlinarith [sq_nonneg x]
  have hφ1 : 0 ≤ φ 1 := by
    dsimp only [φ]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have hφA : 0 ≤ φ A := by
    rcases eq_or_lt_of_le (le_of_lt (hAx.trans_le hA1)) with hx1 | hx1
    · linarith
    · set θ : ℝ := (1 - A) / (1 - x)
      have hcomb : φ A = θ * φ x + (1 - θ) * φ 1 := by
        dsimp only [φ, θ]; field_simp [show (1 - x) ≠ 0 by linarith]; ring
      rw [hcomb]
      nlinarith [div_nonneg (show 0 ≤ 1 - A by linarith) (show 0 ≤ 1 - x by linarith),
        show 0 ≤ 1 - θ by
          rw [show 1 - θ = (A - x) / (1 - x) by dsimp only [θ]; field_simp; ring]
          exact div_nonneg (by linarith) (by linarith)]
  have hpos : 0 < Real.exp x * (A - x) := mul_pos (Real.exp_pos x) (by linarith)
  exact ⟨by dsimp only [φ] at hφA; linarith, by dsimp only [φ] at hφA; linarith⟩

/-- **Achlioptas upper quadratic MGF bound**: for a fair Rademacher random vector
$z : \Omega \to \mathbb{R}^n$, any $u \in \mathbb{R}^n$, and any $t \ge 0$ with
$2 t \|u\|_2^2 < 1$,
$\mathbb{E}[\exp(t \langle z, u \rangle^2)] \le (1 - 2 t \|u\|_2^2)^{-1/2}$. -/
theorem IsFairRademacherVec.integral_exp_mul_sq_dotProduct_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ}
    (hz : IsFairRademacherVec μ z) (u : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (htu : 2 * t * vecL2NormSq u < 1) :
    ∫ ω, Real.exp (t * (dotProduct (z ω) u) ^ 2) ∂μ ≤
      1 / Real.sqrt (1 - 2 * t * vecL2NormSq u) := by
  induction n generalizing t with
  | zero =>
      have h0 : vecL2NormSq u = 0 := by simp [vecL2NormSq_def]
      simp [dotProduct, h0]
  | succ n ih =>
      set z' : Ω → Fin n → ℝ := fun ω j ↦ z ω j.castSucc
      set u' : Fin n → ℝ := fun j ↦ u j.castSucc
      set a : ℝ := u (Fin.last n)
      set V : ℝ := vecL2NormSq u'
      have hz' : IsFairRademacherVec μ z' := isFairRademacherVec_castSucc hz
      have hnorm_split : vecL2NormSq u = V + a ^ 2 := by
        simp only [vecL2NormSq_def, Fin.sum_univ_castSucc, V, u', a]
      have hV_nonneg : 0 ≤ V := vecL2NormSq_nonneg u'
      set x : ℝ := 2 * t * a ^ 2
      set A : ℝ := 1 - 2 * t * V
      have hAx : x < A := by rw [hnorm_split] at htu; dsimp only [x, A]; linarith
      obtain ⟨hden_pos, haff⟩ := achlioptas_affine_step (by positivity) hAx
        (by dsimp only [A]; nlinarith)
      set t' : ℝ := t * (1 + x)
      have ht' : 0 ≤ t' := by positivity
      have htu' : 2 * t' * V < 1 := by
        linarith [show 1 - 2 * t' * V = A * (1 + x) - x by dsimp only [t', A, x]; ring]
      have hpt : ∀ y : ℝ, (1 / 2) * Real.exp (t * (y + a) ^ 2) +
            (1 / 2) * Real.exp (t * (y - a) ^ 2) ≤
          Real.exp (t * a ^ 2) * Real.exp (t' * y ^ 2) := fun y ↦ by
        have h1 : t * (y + a) ^ 2 = t * (y ^ 2 + a ^ 2) + 2 * t * a * y := by ring
        have h2 : t * (y - a) ^ 2 = t * (y ^ 2 + a ^ 2) - (2 * t * a * y) := by ring
        rw [h1, h2, Real.exp_add, sub_eq_add_neg, Real.exp_add,
          show (1 / 2) * (Real.exp (t * (y ^ 2 + a ^ 2)) * Real.exp (2 * t * a * y)) +
              (1 / 2) * (Real.exp (t * (y ^ 2 + a ^ 2)) * Real.exp (-(2 * t * a * y))) =
            Real.exp (t * (y ^ 2 + a ^ 2)) * Real.cosh (2 * t * a * y) by
            rw [Real.cosh_eq]; ring]
        calc Real.exp (t * (y ^ 2 + a ^ 2)) * Real.cosh (2 * t * a * y)
          _ ≤ Real.exp (t * (y ^ 2 + a ^ 2)) * Real.exp ((2 * t * a * y) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_nonneg _)
          _ = Real.exp (t * a ^ 2) * Real.exp (t' * y ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [t', x]; ring
      have hcomb : ∫ ω, Real.exp (t * (dotProduct (z ω) u) ^ 2) ∂μ ≤
          Real.exp (t * a ^ 2) * (1 / Real.sqrt (1 - 2 * t' * V)) := by
        rw [integral_comp_dotProduct_succ hz u (g := fun s ↦ Real.exp (t * s ^ 2)) (by fun_prop)]
        calc ∫ ω, ((1 / 2) * Real.exp (t * (dotProduct (z' ω) u' + a) ^ 2) +
                (1 / 2) * Real.exp (t * (dotProduct (z' ω) u' - a) ^ 2)) ∂μ
          _ ≤ ∫ ω, Real.exp (t * a ^ 2) * Real.exp (t' * (dotProduct (z' ω) u') ^ 2) ∂μ :=
              integral_mono
                (integrable_comp_dotProduct hz' u'
                  (g := fun s ↦ (1 / 2) * Real.exp (t * (s + a) ^ 2) +
                    (1 / 2) * Real.exp (t * (s - a) ^ 2)) (by fun_prop))
                ((integrable_comp_dotProduct hz' u'
                  (g := fun s ↦ Real.exp (t' * s ^ 2)) (by fun_prop)).const_mul _)
                fun ω ↦ hpt (dotProduct (z' ω) u')
          _ = Real.exp (t * a ^ 2) * ∫ ω, Real.exp (t' * (dotProduct (z' ω) u') ^ 2) ∂μ :=
              integral_const_mul _ _
          _ ≤ Real.exp (t * a ^ 2) * (1 / Real.sqrt (1 - 2 * t' * V)) :=
              mul_le_mul_of_nonneg_left (ih hz' u' ht' htu') (Real.exp_nonneg _)
      refine hcomb.trans ?_
      have hsq_exp : Real.exp (t * a ^ 2) = Real.sqrt (Real.exp x) := by
        rw [← Real.sqrt_sq (Real.exp_nonneg _), ← Real.exp_nat_mul]; congr 2
        dsimp only [x]; ring
      rw [hsq_exp, show 1 - 2 * t' * V = A * (1 + x) - x by dsimp only [t', A, x]; ring,
        show 1 - 2 * t * vecL2NormSq u = A - x by rw [hnorm_split]; dsimp only [A, x]; ring,
        mul_one_div, ← Real.sqrt_div (Real.exp_nonneg _), one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hden_pos).mpr
        ((le_inv_mul_iff₀ (by linarith : 0 < A - x)).mpr (by rwa [mul_comm])))

/-- Second moment identity $\mathbb{E}[\langle z, u \rangle^2] = \|u\|_2^2$ for a fair Rademacher
random vector. -/
theorem IsFairRademacherVec.integral_sq_dotProduct_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ}
    (hz : IsFairRademacherVec μ z) (u : Fin n → ℝ) :
    ∫ ω, (dotProduct (z ω) u) ^ 2 ∂μ = vecL2NormSq u := by
  induction n with
  | zero => simp [dotProduct, vecL2NormSq_def]
  | succ n ih =>
      set z' : Ω → Fin n → ℝ := fun ω j ↦ z ω j.castSucc
      set u' : Fin n → ℝ := fun j ↦ u j.castSucc
      set a : ℝ := u (Fin.last n)
      have hz' : IsFairRademacherVec μ z' := isFairRademacherVec_castSucc hz
      rw [integral_comp_dotProduct_succ hz u (g := fun s ↦ s ^ 2) (by fun_prop),
        show (fun ω ↦ (1 / 2) * (dotProduct (z' ω) u' + a) ^ 2 +
            (1 / 2) * (dotProduct (z' ω) u' - a) ^ 2) =
          fun ω ↦ (dotProduct (z' ω) u') ^ 2 + a ^ 2 by ext ω; ring,
        integral_add (integrable_comp_dotProduct hz' u' (g := fun s ↦ s ^ 2) (by fun_prop))
          (integrable_const _),
        ih hz' u', integral_const, probReal_univ, one_smul]
      simp only [vecL2NormSq_def, Fin.sum_univ_castSucc, u', a]

/-- Exact fourth moment identity
$\mathbb{E}[\langle z, u \rangle^4] = 3 \|u\|_2^4 - 2 \sum_{j=0}^{n-1} u_j^4$ for a fair Rademacher
random vector. -/
theorem IsFairRademacherVec.integral_pow_four_dotProduct_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ}
    (hz : IsFairRademacherVec μ z) (u : Fin n → ℝ) :
    ∫ ω, (dotProduct (z ω) u) ^ 4 ∂μ =
      3 * (vecL2NormSq u) ^ 2 - 2 * ∑ j : Fin n, u j ^ 4 := by
  induction n with
  | zero => simp [dotProduct, vecL2NormSq_def]
  | succ n ih =>
      set z' : Ω → Fin n → ℝ := fun ω j ↦ z ω j.castSucc
      set u' : Fin n → ℝ := fun j ↦ u j.castSucc
      set a : ℝ := u (Fin.last n)
      have hz' : IsFairRademacherVec μ z' := isFairRademacherVec_castSucc hz
      have hint4 : Integrable (fun ω ↦ (dotProduct (z' ω) u') ^ 4) μ :=
        integrable_comp_dotProduct hz' u' (g := fun s ↦ s ^ 4) (by fun_prop)
      have hint2 : Integrable (fun ω ↦ 6 * a ^ 2 * (dotProduct (z' ω) u') ^ 2) μ :=
        (integrable_comp_dotProduct hz' u' (g := fun s ↦ s ^ 2) (by fun_prop)).const_mul _
      have hint42 : Integrable
          (fun ω ↦ (dotProduct (z' ω) u') ^ 4 + 6 * a ^ 2 * (dotProduct (z' ω) u') ^ 2) μ :=
        hint4.add hint2
      rw [integral_comp_dotProduct_succ hz u (g := fun s ↦ s ^ 4) (by fun_prop),
        show (fun ω ↦ (1 / 2) * (dotProduct (z' ω) u' + a) ^ 4 +
            (1 / 2) * (dotProduct (z' ω) u' - a) ^ 4) =
          fun ω ↦ ((dotProduct (z' ω) u') ^ 4 + 6 * a ^ 2 * (dotProduct (z' ω) u') ^ 2) +
            a ^ 4 by ext ω; ring,
        integral_add hint42 (integrable_const _), integral_add hint4 hint2,
        integral_const_mul, ih hz' u', hz'.integral_sq_dotProduct_eq u', integral_const,
        probReal_univ, one_smul]
      simp only [vecL2NormSq_def, Fin.sum_univ_castSucc, u', a]
      ring

/-- Fourth moment upper bound $\mathbb{E}[\langle z, u \rangle^4] \le 3$ for a unit vector
$\|u\|_2^2 = 1$. -/
theorem IsFairRademacherVec.integral_pow_four_dotProduct_le_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ}
    (hz : IsFairRademacherVec μ z) {u : Fin n → ℝ} (hu : vecL2NormSq u = 1) :
    ∫ ω, (dotProduct (z ω) u) ^ 4 ∂μ ≤ 3 := by
  rw [hz.integral_pow_four_dotProduct_eq u, hu]
  have hsum : 0 ≤ ∑ j : Fin n, u j ^ 4 := Finset.sum_nonneg fun j _ ↦ by positivity
  linarith

private lemma one_add_cubic_le_exp (w : ℝ) :
    1 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ Real.exp w := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  let g' : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hd : ∀ t, HasDerivAt g (g' t) t := fun t ↦ (Real.hasDerivAt_exp t).sub <|
    ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
  have hg0 : g 0 = 0 := by norm_num [g]
  suffices h0 : 0 ≤ g w by dsimp only [g] at h0; linarith
  rcases le_total w 0 with hw | hw
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ))
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hd t).deriv]; dsimp only [g']
        linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos
          (interior_Iic (a := (0 : ℝ)) ▸ ht).le])
      (Set.mem_Iic.mpr hw) (Set.mem_Iic.mpr le_rfl) hw
    linarith
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hd t).deriv]; dsimp only [g']
        linarith [Real.quadratic_le_exp_of_nonneg (interior_Ici (a := (0 : ℝ)) ▸ ht).le])
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    linarith

/-- **Achlioptas lower-tail exponential moment bound**: for a fair Rademacher random vector
$z : \Omega \to \mathbb{R}^n$, any unit vector $u \in \mathbb{R}^n$ ($\|u\|_2^2 = 1$), and any
$\varepsilon \in (0, 1)$,
$\mathbb{E}[\exp((\varepsilon / 2)(1 - \varepsilon - \langle z, u \rangle^2))] \le
\exp(-c_0(\varepsilon))$. -/
theorem IsFairRademacherVec.integral_exp_sub_sq_dotProduct_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {z : Ω → Fin n → ℝ}
    (hz : IsFairRademacherVec μ z) {u : Fin n → ℝ} (hu : vecL2NormSq u = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ ω, Real.exp ((ε / 2) * (1 - ε - (dotProduct (z ω) u) ^ 2)) ∂μ ≤
      Real.exp (-achlioptasRate ε) := by
  have hint_exp : Integrable (fun ω ↦ Real.exp (-((ε / 2) * (dotProduct (z ω) u) ^ 2))) μ :=
    integrable_comp_dotProduct hz u (g := fun s ↦ Real.exp (-((ε / 2) * s ^ 2))) (by fun_prop)
  have hint_sq : Integrable (fun ω ↦ (dotProduct (z ω) u) ^ 2) μ :=
    integrable_comp_dotProduct hz u (g := fun s ↦ s ^ 2) (by fun_prop)
  have hint_four : Integrable (fun ω ↦ (dotProduct (z ω) u) ^ 4) μ :=
    integrable_comp_dotProduct hz u (g := fun s ↦ s ^ 4) (by fun_prop)
  have hint_sub : Integrable (fun ω ↦ 1 - (ε / 2) * (dotProduct (z ω) u) ^ 2) μ :=
    (integrable_const 1).sub (hint_sq.const_mul _)
  have hquad : ∫ ω, Real.exp (-((ε / 2) * (dotProduct (z ω) u) ^ 2)) ∂μ ≤
      1 - ε / 2 + 3 * ε ^ 2 / 8 := by
    calc ∫ ω, Real.exp (-((ε / 2) * (dotProduct (z ω) u) ^ 2)) ∂μ
      _ ≤ ∫ ω, ((1 - (ε / 2) * (dotProduct (z ω) u) ^ 2) +
            (ε ^ 2 / 8) * (dotProduct (z ω) u) ^ 4) ∂μ :=
          integral_mono hint_exp (hint_sub.add (hint_four.const_mul _)) fun ω ↦
            (Real.exp_le_one_add_add_sq_div_two_of_nonpos
              (neg_nonpos.mpr (by positivity))).trans_eq (by ring)
      _ = 1 - (ε / 2) * (∫ ω, (dotProduct (z ω) u) ^ 2 ∂μ) +
            (ε ^ 2 / 8) * (∫ ω, (dotProduct (z ω) u) ^ 4 ∂μ) := by
          rw [integral_add hint_sub (hint_four.const_mul _),
            integral_sub (integrable_const 1) (hint_sq.const_mul _), integral_const_mul,
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ 1 - ε / 2 + 3 * ε ^ 2 / 8 := by
          rw [hz.integral_sq_dotProduct_eq u, hu]
          nlinarith [hz.integral_pow_four_dotProduct_le_three hu, sq_pos_of_pos hε0]
  set w : ℝ := -ε / 2 + ε ^ 2 / 4 + ε ^ 3 / 6
  have hpoly : 1 - ε / 2 + 3 * ε ^ 2 / 8 ≤ Real.exp w := by
    refine le_trans ?_ (one_add_cubic_le_exp w)
    have hid : (1 + w + w ^ 2 / 2 + w ^ 3 / 6) - (1 - ε / 2 + 3 * ε ^ 2 / 8) =
        ε ^ 3 * (1 - ε) / 48 + ε ^ 5 * (3 / 64 - 5 / 1152 * ε - 1 / 576 * ε ^ 2) +
          ε ^ 8 / 288 + ε ^ 9 / 1296 := by dsimp only [w]; ring
    have hmid : 0 < 3 / 64 - 5 / 1152 * ε - 1 / 576 * ε ^ 2 := by nlinarith
    have hpos : 0 < (1 + w + w ^ 2 / 2 + w ^ 3 / 6) - (1 - ε / 2 + 3 * ε ^ 2 / 8) := by
      have : 0 < 1 - ε := by linarith
      rw [hid]; positivity
    linarith
  rw [show (fun ω ↦ Real.exp ((ε / 2) * (1 - ε - (dotProduct (z ω) u) ^ 2))) =
      fun ω ↦ Real.exp ((ε / 2) * (1 - ε)) *
        Real.exp (-((ε / 2) * (dotProduct (z ω) u) ^ 2)) by
      ext ω; rw [← Real.exp_add]; congr 1; ring,
    integral_const_mul]
  calc Real.exp ((ε / 2) * (1 - ε)) *
        ∫ ω, Real.exp (-((ε / 2) * (dotProduct (z ω) u) ^ 2)) ∂μ
    _ ≤ Real.exp ((ε / 2) * (1 - ε)) * Real.exp w :=
        mul_le_mul_of_nonneg_left (hquad.trans hpoly) (Real.exp_nonneg _)
    _ = Real.exp (-achlioptasRate ε) := by
        rw [← Real.exp_add, achlioptasRate_def]; congr 1; dsimp only [w]; ring

private lemma log_one_add_le_cubic {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (1 + ε) ≤ ε - ε ^ 2 / 2 + ε ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  let f' : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 - (1 + t)⁻¹
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t := fun t ht ↦
    ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)).sub
      (by simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (by dsimp; linarith))
  have hf0 : f 0 = 0 := by simp [f]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hd t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hd t (interior_Ici (a := (0 : ℝ)) ▸ ht).le).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
      rw [(hd t ht0).deriv, show f' t = t ^ 3 / (1 + t) by
        dsimp only [f']; field_simp [show (1 + t) ≠ 0 by linarith]; ring]
      positivity)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hε) hε
  dsimp only [f] at hmono hf0; linarith

private lemma markov_measureReal_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F μ)
    (hF0 : ∀ ω, 0 ≤ F ω) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ F ω} ≤ c⁻¹ * ∫ ω, F ω ∂μ := by
  set E : Set Ω := {ω | c ≤ F ω}
  refine (le_inv_mul_iff₀ hc).mpr ?_
  calc c * μ.real E
    _ = ∫ _ω in E, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E, F ω ∂μ := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ E))
          hF_int.integrableOn (measurableSet_Ici.preimage hF_meas) fun _ hω ↦ hω
    _ ≤ ∫ ω, F ω ∂μ := setIntegral_le_integral hF_int (.of_forall hF0)

private lemma integrable_prod_comp_dotProduct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {z : Fin m → Ω → Fin n → ℝ}
    (hz : ∀ i, IsFairRademacherVec μ (z i)) (u : Fin n → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ω ↦ ∏ i : Fin m, g (dotProduct (z i ω) u)) μ := by
  set R : ℝ := ∑ j : Fin n, |u j|
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    (continuous_norm.comp hg).continuousOn
  have hmeas : Measurable (fun ω ↦ ∏ i : Fin m, g (dotProduct (z i ω) u)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hg.measurable.comp
      ((Continuous.measurable (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u)).comp
        (hz i).measurable)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ m)
    ((ae_all_iff.mpr fun i ↦ ae_abs_dotProduct_le (hz i) u).mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ i : Fin m, |g (dotProduct (z i ω) u)|
    _ ≤ ∏ _i : Fin m, C := by gcongr with i; exact hC ⟨dotProduct (z i ω) u, abs_le.mp (hω i), rfl⟩
    _ = C ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_prod_exp_comp_dotProduct_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ}
    {z : Fin m → Ω → Fin n → ℝ} (hz_indep : iIndepFun z μ)
    (hz : ∀ i, IsFairRademacherVec μ (z i)) (u : Fin n → ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) {B : ℝ} (hB : ∀ i, ∫ ω, g (dotProduct (z i ω) u) ∂μ ≤ B) :
    ∫ ω, ∏ i : Fin m, g (dotProduct (z i ω) u) ∂μ ≤ B ^ m := by
  have hX_meas : ∀ i, Measurable (fun ω ↦ dotProduct (z i ω) u) := fun i ↦
    (Continuous.measurable (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u)).comp
      (hz i).measurable
  have hind : iIndepFun (fun i ω ↦ g (dotProduct (z i ω) u)) μ :=
    (hz_indep.comp (fun _ v ↦ dotProduct v u)
      (fun _ ↦ Continuous.measurable
        (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u))).comp
      (fun _ ↦ g) (fun _ ↦ hg.measurable)
  rw [hind.integral_fun_prod_eq_prod_integral
    (fun i ↦ (hg.measurable.comp (hX_meas i)).aestronglyMeasurable)]
  have hint0 : ∀ i : Fin m, 0 ≤ ∫ ω, g (dotProduct (z i ω) u) ∂μ := fun i ↦
    integral_nonneg (Pi.le_def.mpr fun _ ↦ hg0 _)
  calc ∏ i : Fin m, ∫ ω, g (dotProduct (z i ω) u) ∂μ
    _ ≤ ∏ _i : Fin m, B :=
        Finset.prod_le_prod₀ (fun i _ ↦ hint0 i) (fun i _ ↦ hB i)
    _ = B ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Achlioptas two-sided quadratic concentration for scaled Rademacher matrices**: for $m \ge 1$
independent fair Rademacher rows $z_0, \dots, z_{m-1} : \Omega \to \mathbb{R}^n$, any vector
$u \in \mathbb{R}^n$ with $\|u\|_2^2 = 1$, and any $\varepsilon \in (0, 1)$,
$\mathbb{P}\bigl(|\|Z u\|_2^2 - 1| > \varepsilon\bigr) \le 2 \exp(-m c_0(\varepsilon))$. -/
theorem measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m)
    {z : Fin m → Ω → Fin n → ℝ} (hz_indep : iIndepFun z μ)
    (hz : ∀ i, IsFairRademacherVec μ (z i)) {u : Fin n → ℝ} (hu : vecL2NormSq u = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | ε < |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ u) - 1|} ≤
      2 * Real.exp (-(m : ℝ) * achlioptasRate ε) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let S : Ω → ℝ := fun ω ↦ vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ u)
  let X : Fin m → Ω → ℝ := fun i ω ↦ dotProduct (z i ω) u
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (Continuous.measurable (by fun_prop : Continuous fun v : Fin n → ℝ ↦ dotProduct v u)).comp
      (hz i).measurable
  have hS_sum : ∀ ω, (m : ℝ) * S ω = ∑ i : Fin m, (X i ω) ^ 2 := fun ω ↦ by
    dsimp only [S, X]
    rw [vecL2NormSq_scaledRowMatrix_mulVec, mul_inv_cancel_left₀ hm_pos.ne']
  set t : ℝ := ε / (2 * (1 + ε))
  have ht0 : 0 < t := by positivity
  have htu : 2 * t * vecL2NormSq u < 1 := by
    rw [hu, mul_one,
      show 2 * t = ε / (1 + ε) by dsimp only [t]; field_simp [show (1 + ε) ≠ 0 by linarith]]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let F_up : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Real.exp (t * (X i ω) ^ 2)
  have hup_sub : {ω | 1 + ε < S ω} ⊆ {ω | Real.exp ((m : ℝ) * (ε / 2)) ≤ F_up ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_sum Finset.univ _)
    rw [← Finset.mul_sum, ← hS_sum ω,
      ← show t * ((m : ℝ) * (1 + ε)) = (m : ℝ) * (ε / 2) by
        dsimp only [t]; field_simp [show (1 + ε) ≠ 0 by linarith]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω.le hm_pos.le) ht0.le
  have hup_prod : ∫ ω, F_up ω ∂μ ≤ (Real.sqrt (1 + ε)) ^ m := by
    have hfac : 1 / Real.sqrt (1 - 2 * t * vecL2NormSq u) = Real.sqrt (1 + ε) := by
      rw [hu, show 1 - 2 * t * 1 = (1 + ε)⁻¹ by
        dsimp only [t]; field_simp [show (1 + ε) ≠ 0 by linarith]; ring,
        Real.sqrt_inv, one_div, inv_inv]
    exact integral_prod_exp_comp_dotProduct_le hz_indep hz u
      (g := fun s ↦ Real.exp (t * s ^ 2)) (by fun_prop) (fun _ ↦ Real.exp_nonneg _)
      fun i ↦ ((hz i).integral_exp_mul_sq_dotProduct_le u ht0.le htu).trans_eq hfac
  have hup : μ.real {ω | 1 + ε < S ω} ≤ Real.exp (-(m : ℝ) * achlioptasRate ε) := by
    calc μ.real {ω | 1 + ε < S ω}
      _ ≤ (Real.exp ((m : ℝ) * (ε / 2)))⁻¹ * ∫ ω, F_up ω ∂μ :=
          (measureReal_mono hup_sub).trans <| markov_measureReal_le_integral
            (Finset.measurable_prod Finset.univ fun i _ ↦
              (by fun_prop : Measurable fun x ↦ Real.exp (t * x ^ 2)).comp (hX_meas i))
            (integrable_prod_comp_dotProduct hz u
              (g := fun s ↦ Real.exp (t * s ^ 2)) (by fun_prop))
            (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) (Real.exp_pos _)
      _ ≤ (Real.exp (-ε / 2) * Real.sqrt (1 + ε)) ^ m := by
          rw [← Real.exp_neg, show -((m : ℝ) * (ε / 2)) = (m : ℕ) * (-ε / 2) by ring,
            Real.exp_nat_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left hup_prod (by positivity)
      _ ≤ (Real.exp (-achlioptasRate ε)) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          rw [show Real.sqrt (1 + ε) = Real.exp (Real.log (1 + ε) / 2) by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf,
            ← Real.exp_add]
          exact Real.exp_le_exp.mpr
            (by rw [achlioptasRate_def]; linarith [log_one_add_le_cubic hε0.le])
      _ = Real.exp (-(m : ℝ) * achlioptasRate ε) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let F_low : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Real.exp ((ε / 2) * (1 - ε - (X i ω) ^ 2))
  have hlow_sub : {ω | S ω < 1 - ε} ⊆ {ω | 1 ≤ F_low ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine (Real.one_le_exp ?_).trans_eq (Real.exp_sum Finset.univ _)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hS_sum ω]
    exact mul_nonneg (by positivity) (by nlinarith)
  have hlow : μ.real {ω | S ω < 1 - ε} ≤ Real.exp (-(m : ℝ) * achlioptasRate ε) := by
    calc μ.real {ω | S ω < 1 - ε}
      _ ≤ 1⁻¹ * ∫ ω, F_low ω ∂μ :=
          (measureReal_mono hlow_sub).trans <| markov_measureReal_le_integral
            (Finset.measurable_prod Finset.univ fun i _ ↦
              (by fun_prop : Measurable fun x ↦
                Real.exp ((ε / 2) * (1 - ε - x ^ 2))).comp (hX_meas i))
            (integrable_prod_comp_dotProduct hz u
              (g := fun s ↦ Real.exp ((ε / 2) * (1 - ε - s ^ 2))) (by fun_prop))
            (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) zero_lt_one
      _ ≤ (Real.exp (-achlioptasRate ε)) ^ m := by
          rw [inv_one, one_mul]
          exact integral_prod_exp_comp_dotProduct_le hz_indep hz u
            (g := fun s ↦ Real.exp ((ε / 2) * (1 - ε - s ^ 2))) (by fun_prop)
            (fun _ ↦ Real.exp_nonneg _)
            fun i ↦ (hz i).integral_exp_sub_sq_dotProduct_le hu hε0 hε1
      _ = Real.exp (-(m : ℝ) * achlioptasRate ε) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hunion : {ω | ε < |S ω - 1|} ⊆ {ω | 1 + ε < S ω} ∪ {ω | S ω < 1 - ε} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  exact (measureReal_mono hunion).trans <|
    (measureReal_union_le _ _).trans <| (add_le_add hup hlow).trans_eq (two_mul _).symm

/-- Unit-$\ell_2$-norm form of
`PaperLib.ProbabilityTheory.measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le` under
`Matrix.vecL2Norm u = 1`. -/
theorem measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le_of_vecL2Norm_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ}
    (hm : 1 ≤ m) {z : Fin m → Ω → Fin n → ℝ} (hz_indep : iIndepFun z μ)
    (hz : ∀ i, IsFairRademacherVec μ (z i)) {u : Fin n → ℝ} (hu : Matrix.vecL2Norm u = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | ε < |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ u) - 1|} ≤
      2 * Real.exp (-(m : ℝ) * achlioptasRate ε) :=
  measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le hm hz_indep hz
    (by rw [← Matrix.sq_vecL2Norm, hu, one_pow]) hε0 hε1

end AchlioptasMGF

/-! ### 4. Coordinate-subspace $(\delta / 4)$-net polarization, subset counting, and measurability
-/

section PolarizationHelpers

private lemma subspace_quad_norm_bound {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ M ≥ 0, (∀ u : Fin n → ℝ, (∀ j ∉ T, u j = 0) →
        |vecL2NormSq (Z *ᵥ u) - vecL2NormSq u| ≤ M * vecL2NormSq u) ∧
      (∀ K : ℝ, (∀ x : Fin n → ℝ, (∀ j ∉ T, x j = 0) → vecL2NormSq x = 1 →
        |vecL2NormSq (Z *ᵥ x) - 1| ≤ K) → M ≤ K) := by
  classical
  rcases hT with ⟨j₀, hj₀⟩
  let Q : (Fin n → ℝ) → ℝ := fun u ↦ |vecL2NormSq (Z *ᵥ u) - vecL2NormSq u|
  let S_T : Set (Fin n → ℝ) := {x | (∀ j ∉ T, x j = 0) ∧ vecL2NormSq x = 1}
  let e₀ : Fin n → ℝ := Pi.single j₀ 1
  have he₀_mem : e₀ ∈ S_T := ⟨fun j hj ↦ Pi.single_eq_of_ne (fun h : j = j₀ ↦ hj (h ▸ hj₀)) 1, by
    rw [vecL2NormSq_def, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [e₀, Pi.single_eq_of_ne hj])
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]; simp [e₀]⟩
  have hBdd : BddAbove (Q '' S_T) := by
    refine ⟨(∑ i : Fin m, vecL2NormSq fun j ↦ Z i j) + 1, ?_⟩
    rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩
    have hx_norm : Matrix.vecL2Norm x = 1 := by rw [Matrix.vecL2Norm_def, hx1, Real.sqrt_one]
    have hZx : vecL2NormSq (Z *ᵥ x) ≤ ∑ i : Fin m, vecL2NormSq fun j ↦ Z i j := by
      rw [vecL2NormSq_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcs := Matrix.abs_dotProduct_le_vecL2Norm_mul (fun j ↦ Z i j) x
      rw [hx_norm, mul_one] at hcs
      have hsq := sq_le_sq.mpr (show |(Z *ᵥ x) i| ≤ |Matrix.vecL2Norm fun j ↦ Z i j| by
        rw [abs_of_nonneg (Matrix.vecL2Norm_nonneg _)]; exact hcs)
      rwa [Matrix.sq_vecL2Norm] at hsq
    dsimp only [Q]; rw [hx1]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (vecL2NormSq_nonneg _), abs_one]; linarith)
  set M : ℝ := sSup (Q '' S_T)
  refine ⟨M, (abs_nonneg _).trans (le_csSup hBdd ⟨e₀, he₀_mem, rfl⟩), fun u hu ↦ ?_,
    fun K hK ↦ csSup_le ⟨Q e₀, e₀, he₀_mem, rfl⟩ ?_⟩
  · by_cases hu0 : u = 0; · simp [hu0]
    have hn_pos : 0 < Matrix.vecL2Norm u := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg u) fun h ↦
      hu0 (Matrix.vecL2Norm_eq_zero_iff.mp h.symm)
    set u' : Fin n → ℝ := (Matrix.vecL2Norm u)⁻¹ • u
    have hu'_mem : u' ∈ S_T := ⟨fun j hj ↦ by simp [u', hu j hj], by
      rw [vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
        inv_mul_cancel₀ (sq_pos_of_pos hn_pos).ne']⟩
    have hscale : vecL2NormSq (Z *ᵥ u) - vecL2NormSq u =
        vecL2NormSq u * (vecL2NormSq (Z *ᵥ u') - vecL2NormSq u') := by
      rw [show u' = (Matrix.vecL2Norm u)⁻¹ • u from rfl, Matrix.mulVec_smul,
        vecL2NormSq_smul, vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm]
      field_simp [hn_pos.ne']
      rw [Matrix.sq_vecL2Norm u]; ring
    rw [hscale, abs_mul, abs_of_nonneg (vecL2NormSq_nonneg u), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_csSup hBdd ⟨u', hu'_mem, rfl⟩)
      (vecL2NormSq_nonneg u)
  · rintro _ ⟨x, ⟨hxT, hx1⟩, rfl⟩
    dsimp only [Q]; rw [hx1]; exact hK x hxT hx1

private lemma bilinear_polarization_bound {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) {M : ℝ}
    (hquad : ∀ u : Fin n → ℝ, (∀ j ∉ T, u j = 0) →
      |vecL2NormSq (Z *ᵥ u) - vecL2NormSq u| ≤ M * vecL2NormSq u)
    {u w : Fin n → ℝ} (hu : ∀ j ∉ T, u j = 0) (hw : ∀ j ∉ T, w j = 0) :
    |dotProduct (Z *ᵥ u) (Z *ᵥ w) - dotProduct u w| ≤
      M * Matrix.vecL2Norm u * Matrix.vecL2Norm w := by
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hw0 : w = 0; · simp [hw0]
  have ha : 0 < Matrix.vecL2Norm u := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg u) fun h ↦
    hu0 (Matrix.vecL2Norm_eq_zero_iff.mp h.symm)
  have hb : 0 < Matrix.vecL2Norm w := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg w) fun h ↦
    hw0 (Matrix.vecL2Norm_eq_zero_iff.mp h.symm)
  set u' : Fin n → ℝ := (Matrix.vecL2Norm u)⁻¹ • u
  set w' : Fin n → ℝ := (Matrix.vecL2Norm w)⁻¹ • w
  have hu'_sq : vecL2NormSq u' = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
      inv_mul_cancel₀ (sq_pos_of_pos ha).ne']
  have hw'_sq : vecL2NormSq w' = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
      inv_mul_cancel₀ (sq_pos_of_pos hb).ne']
  have hadd := hquad (u' + w') (fun j hj ↦ by simp [u', w', hu j hj, hw j hj])
  have hsub := hquad (u' - w') (fun j hj ↦ by simp [u', w', hu j hj, hw j hj])
  have hpol : 4 * (dotProduct (Z *ᵥ u') (Z *ᵥ w') - dotProduct u' w') =
      (vecL2NormSq (Z *ᵥ (u' + w')) - vecL2NormSq (u' + w')) -
        (vecL2NormSq (Z *ᵥ (u' - w')) - vecL2NormSq (u' - w')) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, vecL2NormSq_add, Matrix.vecL2NormSq_sub,
      vecL2NormSq_add, Matrix.vecL2NormSq_sub]; ring
  have hpar : vecL2NormSq (u' + w') + vecL2NormSq (u' - w') = 4 := by
    rw [vecL2NormSq_add, Matrix.vecL2NormSq_sub, hu'_sq, hw'_sq]; ring
  have h4 : |4 * (dotProduct (Z *ᵥ u') (Z *ᵥ w') - dotProduct u' w')| ≤ 4 * M := by
    rw [hpol]
    exact (abs_sub _ _).trans ((add_le_add hadd hsub).trans_eq (by rw [← mul_add, hpar, mul_comm]))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  have hscale : dotProduct (Z *ᵥ u) (Z *ᵥ w) - dotProduct u w =
      Matrix.vecL2Norm u * Matrix.vecL2Norm w *
        (dotProduct (Z *ᵥ u') (Z *ᵥ w') - dotProduct u' w') := by
    simp only [u', w', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ha.ne', hb.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos ha hb)]; nlinarith [mul_pos ha hb]

end PolarizationHelpers

/-- **Coordinate-subspace $(\delta / 4)$-net quadratic polarization**: if $\delta \in (0, 1)$ and
$N$ is a finite $(\delta / 4)$-cover of the unit sphere of $V_T = \{v \in \mathbb{R}^n :
\mathrm{supp}(v) \subseteq T\}$ inside $S_T$ on which $\bigl|\|Z q\|_2^2 - 1\bigr| \le \delta / 2$,
then $\bigl|\|Z v\|_2^2 - \|v\|_2^2\bigr| \le \delta \|v\|_2^2$ for every $v \in V_T$. -/
theorem abs_vecL2NormSq_mulVec_sub_le_of_subspace_cover {m n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N : Finset (Fin n → ℝ))
    (hN_sub : ∀ q ∈ N, (∀ j ∉ T, q j = 0) ∧ vecL2NormSq q = 1)
    (hN_cover : ∀ x : Fin n → ℝ, (∀ j ∉ T, x j = 0) → vecL2NormSq x = 1 →
      ∃ q ∈ N, Matrix.vecL2Norm (x - q) ≤ δ / 4)
    (hN_bound : ∀ q ∈ N, |vecL2NormSq (Z *ᵥ q) - 1| ≤ δ / 2)
    {v : Fin n → ℝ} (hv : ∀ j ∉ T, v j = 0) :
    |vecL2NormSq (Z *ᵥ v) - vecL2NormSq v| ≤ δ * vecL2NormSq v := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [show v = 0 from funext fun j ↦ hv j (Finset.notMem_empty j)]
  · obtain ⟨M, hM0, hquad, hM_sup⟩ := subspace_quad_norm_bound Z T hT
    have hM_step : M ≤ δ / 2 + (δ / 2) * M := hM_sup _ fun x hxT hx1 ↦ by
      obtain ⟨q, hqN, hxq⟩ := hN_cover x hxT hx1
      obtain ⟨hqT, hq1⟩ := hN_sub q hqN
      have hdiff : (vecL2NormSq (Z *ᵥ x) - 1) - (vecL2NormSq (Z *ᵥ q) - 1) =
          dotProduct (Z *ᵥ (x - q)) (Z *ᵥ (x + q)) - dotProduct (x - q) (x + q) := by
        rw [vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct, Matrix.mulVec_sub,
          Matrix.mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add, sub_dotProduct,
          dotProduct_add, dotProduct_add, dotProduct_comm (Z *ᵥ q) (Z *ᵥ x), dotProduct_comm q x,
          ← vecL2NormSq_eq_dotProduct x, ← vecL2NormSq_eq_dotProduct q, hx1, hq1]
        ring
      have hsum_norm : Matrix.vecL2Norm (x + q) ≤ 2 :=
        (Matrix.vecL2Norm_add_le x q).trans_eq (by
          rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, hx1, hq1]; norm_num)
      have hb_diff : |dotProduct (Z *ᵥ (x - q)) (Z *ᵥ (x + q)) - dotProduct (x - q) (x + q)| ≤
          (δ / 2) * M := by
        calc |dotProduct (Z *ᵥ (x - q)) (Z *ᵥ (x + q)) - dotProduct (x - q) (x + q)|
          _ ≤ M * Matrix.vecL2Norm (x - q) * Matrix.vecL2Norm (x + q) :=
              bilinear_polarization_bound Z T hquad (fun j hj ↦ by simp [hxT j hj, hqT j hj])
                (fun j hj ↦ by simp [hxT j hj, hqT j hj])
          _ ≤ M * (δ / 4) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hxq hM0) hsum_norm
                (Matrix.vecL2Norm_nonneg _) (by positivity)
          _ = (δ / 2) * M := by ring
      calc |vecL2NormSq (Z *ᵥ x) - 1|
        _ = |(vecL2NormSq (Z *ᵥ q) - 1) +
              ((vecL2NormSq (Z *ᵥ x) - 1) - (vecL2NormSq (Z *ᵥ q) - 1))| := by ring_nf
        _ ≤ |vecL2NormSq (Z *ᵥ q) - 1| +
              |(vecL2NormSq (Z *ᵥ x) - 1) - (vecL2NormSq (Z *ᵥ q) - 1)| :=
            abs_add_le _ _
        _ ≤ δ / 2 + (δ / 2) * M := add_le_add (hN_bound q hqN) (hdiff ▸ hb_diff)
    exact (hquad v hv).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (vecL2NormSq_nonneg v))

/-- Upper bound on binomial coefficients: $\binom{n}{k} \le \exp(k (1 + \log(n / k)))$ whenever
$1 \le k \le n$. -/
theorem choose_le_exp_mul_one_add_log_div {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  calc (Nat.choose n k : ℝ)
    _ ≤ (n ^ k : ℝ) / k.factorial := Nat.choose_le_pow_div k n
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        rw [div_pow]; field_simp [hk_pos.ne', hfac_pos.ne']
    _ ≤ ((n : ℝ) / k) ^ k * Real.exp k :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k)
          (by positivity)
    _ = Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k))) := by
        rw [show ((n : ℝ) / k) ^ k = Real.exp ((k : ℝ) * Real.log ((n : ℝ) / k)) by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos hn_pos hk_pos)], ← Real.exp_add]
        congr 1; ring

/-- Measurability of the Restricted Isometry Property event
$\{\omega : Z(\omega) \text{ satisfies order-}k\text{ RIP with constant }\delta\}$ whenever every
entry $\omega \mapsto z_i(\omega)_j$ is measurable. -/
theorem measurableSet_isRestrictedIsometry_scaledRowMatrix {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} (k : ℕ) (δ : ℝ) {z : Fin m → Ω → Fin n → ℝ}
    (hz : ∀ i j, Measurable fun ω ↦ z i ω j) :
    MeasurableSet {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry k δ} := by
  by_cases hδ : 0 ≤ δ
  · let φ : Ω → Fin m → Fin n → ℝ := fun ω i j ↦ z i ω j
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hz i j
    let S : Set (Fin m → Fin n → ℝ) :=
      ⋂ v : {v : Fin n → ℝ // Matrix.IsSparseVec k v},
        {w | (1 - δ) * vecL2NormSq v.1 ≤
            vecL2NormSq (scaledRowMatrix w *ᵥ v.1) ∧
          vecL2NormSq (scaledRowMatrix w *ᵥ v.1) ≤
            (1 + δ) * vecL2NormSq v.1}
    have hS_closed : IsClosed S := isClosed_iInter fun v ↦ by
      have hcont : Continuous (fun w : Fin m → Fin n → ℝ ↦
          vecL2NormSq (scaledRowMatrix w *ᵥ v.1)) := by
        simp only [vecL2NormSq_scaledRowMatrix_mulVec, dotProduct]; fun_prop
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have heq : {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry k δ} = φ ⁻¹' S := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_iInter, Subtype.forall,
        Matrix.isRestrictedIsometry_iff, hδ, true_and, φ]
    exact heq ▸ hS_closed.measurableSet.preimage hφ
  · have hempty : {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry k δ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hω ↦ hδ (Matrix.isRestrictedIsometry_iff.mp hω).1
    rw [hempty]; exact MeasurableSet.empty

/-! ### 5. Baraniuk–Davenport–DeVore–Wakin Rademacher RIP theorem -/

section BaraniukRIP

private lemma exists_subspace_sphere_cover {n : ℕ} (T : Finset (Fin n)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : Finset (Fin n → ℝ),
      (∀ q ∈ N, (∀ j ∉ T, q j = 0) ∧ vecL2NormSq q = 1) ∧
      (∀ x : Fin n → ℝ, (∀ j ∉ T, x j = 0) → vecL2NormSq x = 1 →
        ∃ q ∈ N, Matrix.vecL2Norm (x - q) ≤ δ / 4) ∧
      (N.card : ℝ) ≤ (12 / δ) ^ T.card := by
  classical
  let embed : EuclideanSpace ℝ T → Fin n → ℝ := fun y j ↦ if hj : j ∈ T then y ⟨j, hj⟩ else 0
  let proj : (Fin n → ℝ) → EuclideanSpace ℝ T := fun x ↦ WithLp.toLp 2 fun j : T ↦ x j.1
  have hembed_normSq : ∀ y : EuclideanSpace ℝ T, vecL2NormSq (embed y) = ‖y‖ ^ 2 :=
    fun y ↦ by
      rw [vecL2NormSq_def, EuclideanSpace.real_norm_sq_eq]
      have hsum : (∑ j : Fin n, embed y j ^ 2) = ∑ j ∈ T.attach, (y j) ^ 2 := by
        rw [← Finset.sum_subset T.subset_univ (fun j _ hj ↦ by simp [embed, hj]),
          ← Finset.sum_attach T]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [embed, j.2]
      rw [hsum, ← Finset.univ_eq_attach]
  have hembed_sub : ∀ y₁ y₂ : EuclideanSpace ℝ T, embed y₁ - embed y₂ = embed (y₁ - y₂) :=
    fun y₁ y₂ ↦ funext fun j ↦ by by_cases hj : j ∈ T <;> simp [embed, hj]
  have hembed_proj : ∀ {x : Fin n → ℝ}, (∀ j ∉ T, x j = 0) → embed (proj x) = x :=
    fun {x} hx ↦ funext fun j ↦ by by_cases hj : j ∈ T <;> simp [embed, proj, hj, hx]
  set η : ℝ≥0 := Real.toNNReal (δ / 4)
  have hη_coe : (η : ℝ) = δ / 4 := Real.coe_toNNReal _ (by positivity)
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    have := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0; rw [hη_coe, NNReal.coe_zero] at this; linarith
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ T) hη_ne
  refine ⟨N₀.image embed, fun q hq ↦ ?_, fun x hxT hx1 ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    exact ⟨fun j hj ↦ by simp [embed, hj],
      by rw [hembed_normSq, mem_sphere_zero_iff_norm.mp (hN₀_sub hy), one_pow]⟩
  · have hpx1 : ‖proj x‖ = 1 := by
      have hsq : ‖proj x‖ ^ 2 = 1 := by rw [← hembed_normSq, hembed_proj hxT, hx1]
      nlinarith [norm_nonneg (proj x)]
    obtain ⟨u, huN₀, hdist⟩ := hN₀_cov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hpx1)
    refine ⟨embed u, Finset.mem_image_of_mem embed huN₀, ?_⟩
    rw [show x - embed u = embed (proj x - u) by rw [← hembed_sub, hembed_proj hxT],
      Matrix.vecL2Norm_def, hembed_normSq, Real.sqrt_sq (norm_nonneg _)]
    exact hdist.trans_eq hη_coe
  · have hbase : 1 + 2 / (η : ℝ) ≤ 12 / δ := by
      rw [hη_coe, show 1 + 2 / (δ / 4) = (δ + 8) / δ by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    calc ((N₀.image embed).card : ℝ)
      _ ≤ (N₀.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (1 + 2 / (η : ℝ)) ^ Module.finrank ℝ (EuclideanSpace ℝ T) := hN₀_card
      _ ≤ (12 / δ) ^ T.card := by
          rw [finrank_euclideanSpace, Fintype.card_coe]
          exact pow_le_pow_left₀ (by positivity) hbase _

/-- **Baraniuk–Davenport–DeVore–Wakin Rademacher RIP theorem (general order-$k$ bound)**: for
$m \ge 1$, $1 \le k \le n$, $\delta \in (0, 1)$, and independent fair Rademacher rows
$z_0, \dots, z_{m-1} : \Omega \to \mathbb{R}^n$, the scaled sensing matrix $Z(\omega)$ satisfies
the Restricted Isometry Property of order $k$ with constant $\delta$ with probability at least
$1 - 2 \exp\bigl(-m c_0(\delta / 2) + k (\log(n / k) + 1 + \log(12 / \delta))\bigr)$. -/
theorem measureReal_isRestrictedIsometry_scaledRowMatrix_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : Fin m → Ω → Fin n → ℝ}
    (hz_indep : iIndepFun z μ) (hz : ∀ i, IsFairRademacherVec μ (z i)) :
    1 - 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
        (k : ℝ) * (Real.log ((n : ℝ) / k) + 1 + Real.log (12 / δ))) ≤
      μ.real {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry k δ} := by
  classical
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let net : Finset (Fin n) → Finset (Fin n → ℝ) :=
    fun T ↦ Classical.choose (exists_subspace_sphere_cover T hδ0 hδ1)
  have hnet := fun T : Finset (Fin n) ↦
    Classical.choose_spec (exists_subspace_sphere_cover T hδ0 hδ1)
  let G : Set Ω := ⋂ T ∈ K, ⋂ q ∈ net T,
    {ω | |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ q) - 1| ≤ δ / 2}
  have hG_meas : MeasurableSet G :=
    Finset.measurableSet_biInter K fun T _ ↦ Finset.measurableSet_biInter (net T) fun q _ ↦ by
      have hcont : Continuous (fun w : Fin m → Fin n → ℝ ↦
          |vecL2NormSq (scaledRowMatrix w *ᵥ q) - 1|) := by
        simp only [vecL2NormSq_scaledRowMatrix_mulVec, dotProduct]; fun_prop
      exact measurableSet_Iic.preimage (hcont.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (hz i).measurable))
  have hG_sub : G ⊆ {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry k δ} := by
    intro ω hω
    simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    refine Matrix.isRestrictedIsometry_iff.mpr ⟨hδ0.le, fun v hv ↦ ?_⟩
    rcases Matrix.isSparseVec_iff.mp hv with ⟨S, hSk, hvS⟩
    obtain ⟨T, hST, hT_univ, hTk⟩ := Finset.exists_subsuperset_card_eq S.subset_univ hSk
      (by simpa [Fintype.card_fin] using hkn)
    obtain ⟨hL, hU⟩ := abs_le.mp <| abs_vecL2NormSq_mulVec_sub_le_of_subspace_cover
      (scaledRowMatrix fun i ↦ z i ω) T hδ0 hδ1 (net T) (hnet T).1 (hnet T).2.1
      (fun q hq ↦ hω T (Finset.mem_powersetCard.mpr ⟨hT_univ, hTk⟩) q hq)
      (fun j hj ↦ hvS j fun hjS ↦ hj (hST hjS))
    exact ⟨by linarith, by linarith⟩
  have hGc_le : μ.real Gᶜ ≤ 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
        (k : ℝ) * (Real.log ((n : ℝ) / k) + 1 + Real.log (12 / δ))) := by
    rw [show Gᶜ = ⋃ T ∈ K, ⋃ q ∈ net T,
      {ω | δ / 2 < |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ q) - 1|} by
      ext ω; simp [G]]
    calc μ.real (⋃ T ∈ K, ⋃ q ∈ net T,
          {ω | δ / 2 < |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ q) - 1|})
      _ ≤ ∑ T ∈ K, ∑ q ∈ net T, μ.real
            {ω | δ / 2 <
              |vecL2NormSq (scaledRowMatrix (fun i ↦ z i ω) *ᵥ q) - 1|} :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ T ∈ K, ∑ _q ∈ net T, 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2)) :=
          Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun q hq ↦
            measureReal_abs_vecL2NormSq_scaledRowMatrix_sub_one_gt_le hm hz_indep hz
              ((hnet T).1 q hq).2 (by linarith) (by linarith)
      _ ≤ ∑ _T ∈ K, (12 / δ) ^ k * (2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2))) :=
          Finset.sum_le_sum fun T hTK ↦ by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              ((Finset.mem_powersetCard.mp hTK).2 ▸ (hnet T).2.2) (by positivity)
      _ = (Nat.choose n k : ℝ) *
            ((12 / δ) ^ k * (2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2)))) := by
          simp [K, Finset.card_powersetCard, Fintype.card_fin]
      _ ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k))) *
            (Real.exp ((k : ℝ) * Real.log (12 / δ)) *
              (2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2)))) := by
          rw [show (12 / δ) ^ k = Real.exp ((k : ℝ) * Real.log (12 / δ)) by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]]
          exact mul_le_mul_of_nonneg_right (choose_le_exp_mul_one_add_log_div hk1 hkn)
            (by positivity)
      _ = 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
            (k : ℝ) * (Real.log ((n : ℝ) / k) + 1 + Real.log (12 / δ))) := by
          rw [show ∀ a b c : ℝ, a * (b * (2 * c)) = 2 * (a * b * c) from fun _ _ _ ↦ by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  have hG_prob : μ.real G = 1 - μ.real Gᶜ := by rw [probReal_compl_eq_one_sub hG_meas]; ring
  exact (by linarith : 1 - 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
      (k : ℝ) * (Real.log ((n : ℝ) / k) + 1 + Real.log (12 / δ))) ≤ μ.real G).trans
    (measureReal_mono hG_sub)

/-- Baraniuk–Davenport–DeVore–Wakin sample-complexity threshold constant
$c_1(\delta) = 4 \bigl(1 + (1 + \log(12 / \delta)) / \log(n / (4 s))\bigr) / c_0(\delta / 2)$. -/
noncomputable def baraniukC1 (n s : ℕ) (δ : ℝ) : ℝ :=
  4 * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s))) / achlioptasRate (δ / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.baraniukC1`. -/
lemma baraniukC1_def (n s : ℕ) (δ : ℝ) :
    baraniukC1 n s δ =
      4 * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s))) /
        achlioptasRate (δ / 2) := by rfl

/-- Strict positivity of `PaperLib.ProbabilityTheory.baraniukC1` when $1 \le s$, $4 s < n$, and
$\delta \in (0, 1)$. -/
theorem baraniukC1_pos {n s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hn : 4 * s < n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < baraniukC1 n s δ := by
  rw [baraniukC1_def]
  have hc0 : 0 < achlioptasRate (δ / 2) := achlioptasRate_pos (by linarith) (by linarith)
  have h4s : (0 : ℝ) < 4 * (s : ℝ) := by positivity
  have hlog_n : 0 < Real.log ((n : ℝ) / (4 * s)) :=
    Real.log_pos ((one_lt_div h4s).mpr (by exact_mod_cast hn))
  have hlog_d : 0 < Real.log (12 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  positivity

/-- Baraniuk–Davenport–DeVore–Wakin exponential decay exponent
$\gamma(\delta) = c_0(\delta / 2) - (4 / b) \bigl(1 + (1 + \log(12 / \delta)) /
\log(n / (4 s))\bigr)$. -/
noncomputable def baraniukGamma (n s : ℕ) (b δ : ℝ) : ℝ :=
  achlioptasRate (δ / 2) - (4 / b) * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.baraniukGamma`. -/
lemma baraniukGamma_def (n s : ℕ) (b δ : ℝ) :
    baraniukGamma n s b δ =
      achlioptasRate (δ / 2) -
        (4 / b) * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s))) := by rfl

/-- Equivalence between strict positivity of `PaperLib.ProbabilityTheory.baraniukGamma` and
exceeding the sample-complexity threshold `PaperLib.ProbabilityTheory.baraniukC1`: for $b > 0$
and $\delta \in (0, 1)$, $0 < \gamma(\delta) \iff c_1(\delta) < b$. -/
theorem baraniukGamma_pos_iff {n s : ℕ} {b δ : ℝ} (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < baraniukGamma n s b δ ↔ baraniukC1 n s δ < b := by
  have hc0 : 0 < achlioptasRate (δ / 2) := achlioptasRate_pos (by linarith) (by linarith)
  set A : ℝ := 4 * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s)))
  rw [baraniukGamma_def, baraniukC1_def,
    show (4 / b) * (1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s))) = A / b by
      dsimp only [A]; ring,
    sub_pos, div_lt_iff₀ hb, div_lt_iff₀ hc0, mul_comm]

/-- **Baraniuk–Davenport–DeVore–Wakin $4s$-RIP theorem under $m = \lceil b s \log n \rceil$**: for
$s \ge 1$, $4 s < n$, $b > 0$, $m = \lceil b s \log n \rceil$, and $\delta \in (0, 1)$, a scaled
Rademacher sensing matrix with $m$ independent fair Rademacher rows satisfies order-$(4s)$ RIP with
constant $\delta$ with probability at least $1 - 2 \exp(-\gamma(\delta) m)$. -/
theorem measureReal_isRestrictedIsometry_four_mul_scaledRowMatrix_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n s m : ℕ} (hs : 1 ≤ s) (hn : 4 * s < n) {b δ : ℝ} (hb : 0 < b)
    (hm : m = Nat.ceil (b * (s : ℝ) * Real.log n)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : Fin m → Ω → Fin n → ℝ} (hz_indep : iIndepFun z μ)
    (hz : ∀ i, IsFairRademacherVec μ (z i)) :
    1 - 2 * Real.exp (-baraniukGamma n s b δ * (m : ℝ)) ≤
      μ.real {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry (4 * s) δ} := by
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm1 : 1 ≤ m := hm ▸ Nat.ceil_pos.mpr (by positivity)
  have hbs_le_m : b * (s : ℝ) * Real.log n ≤ m := hm ▸ Nat.le_ceil _
  have h4s_pos : (0 : ℝ) < 4 * (s : ℝ) := by positivity
  have hlog_div_pos : 0 < Real.log ((n : ℝ) / (4 * s)) :=
    Real.log_pos ((one_lt_div h4s_pos).mpr (by exact_mod_cast hn))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_div_le : Real.log ((n : ℝ) / (4 * s)) ≤ Real.log n :=
    Real.log_le_log (by positivity)
      (div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ 4 * s)))
  have hlog_12_pos : 0 < Real.log (12 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  set F : ℝ := 1 + (1 + Real.log (12 / δ)) / Real.log ((n : ℝ) / (4 * s))
  have hF_pos : 0 < F := by positivity
  have hexp_bound : ((4 * s : ℕ) : ℝ) *
      (Real.log ((n : ℝ) / (4 * s : ℕ)) + 1 + Real.log (12 / δ)) ≤ (4 * (m : ℝ) / b) * F := by
    push_cast
    rw [show 4 * (s : ℝ) * (Real.log ((n : ℝ) / (4 * s)) + 1 + Real.log (12 / δ)) =
        4 * (s : ℝ) * Real.log ((n : ℝ) / (4 * s)) * F by
      dsimp only [F]; field_simp [hlog_div_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_div_le (by positivity)) hF_pos.le).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr (by linarith)) hF_pos.le)
  have hgen := measureReal_isRestrictedIsometry_scaledRowMatrix_ge hm1 (by omega : 1 ≤ 4 * s)
    hn.le hδ0 hδ1 hz_indep hz
  have hexp_le : Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
      ((4 * s : ℕ) : ℝ) * (Real.log ((n : ℝ) / (4 * s : ℕ)) + 1 + Real.log (12 / δ))) ≤
      Real.exp (-baraniukGamma n s b δ * (m : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have hgamma : -baraniukGamma n s b δ * (m : ℝ) =
          -(m : ℝ) * achlioptasRate (δ / 2) + (4 * (m : ℝ) / b) * F := by
        rw [baraniukGamma_def]; dsimp only [F]; ring
      linarith)
  exact (by linarith : 1 - 2 * Real.exp (-baraniukGamma n s b δ * (m : ℝ)) ≤
    1 - 2 * Real.exp (-(m : ℝ) * achlioptasRate (δ / 2) +
      ((4 * s : ℕ) : ℝ) * (Real.log ((n : ℝ) / (4 * s : ℕ)) + 1 + Real.log (12 / δ)))).trans hgen

/-- **Rank-deficiency sharpness in probability**: when $m < n \le 4 s$ and $\delta < 1$, the event
that a scaled row matrix $Z(\omega)$ satisfies order-$(4s)$ RIP with constant $\delta$ has
probability zero. -/
theorem measureReal_isRestrictedIsometry_four_mul_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m n s : ℕ} (hmn : m < n) (hns : n ≤ 4 * s) {δ : ℝ} (hδ : δ < 1)
    (z : Fin m → Ω → Fin n → ℝ) :
    μ.real {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry (4 * s) δ} = 0 := by
  have hempty :
      {ω | (scaledRowMatrix fun i ↦ z i ω).IsRestrictedIsometry (4 * s) δ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hω ↦
      not_isRestrictedIsometry_of_lt_of_le hmn hns hδ _ hω
  rw [hempty, measureReal_empty]

end BaraniukRIP

/-! ### 6. Constructive Rademacher product probability space -/

section ConstructiveRademacherSpace

/-- Canonical finite product sample space `Fin m → Fin n → Bool` for an $m \times n$ family of
independent Rademacher signs. -/
abbrev rademacherSampleSpace (m n : ℕ) : Type := Fin m → Fin n → Bool

/-- Uniform product probability measure on `PaperLib.ProbabilityTheory.rademacherSampleSpace m n`
assigning mass $1 / 2$ independently to `true` and `false` at each $(i, j) \in \mathrm{Fin}\, m
\times \mathrm{Fin}\, n$. -/
noncomputable def rademacherMatrixMeasure (m n : ℕ) : Measure (rademacherSampleSpace m n) :=
  Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rademacherMatrixMeasure`. -/
lemma rademacherMatrixMeasure_def (m n : ℕ) :
    rademacherMatrixMeasure m n =
      Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by rfl

private lemma isProbabilityMeasure_fairBool :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩

/-- `PaperLib.ProbabilityTheory.rademacherMatrixMeasure m n` is a probability measure. -/
@[expose]
instance instIsProbabilityMeasureRademacherMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (rademacherMatrixMeasure m n) := by
  have := isProbabilityMeasure_fairBool; rw [rademacherMatrixMeasure_def]; infer_instance

/-- Canonical $\pm 1$-valued Rademacher sign family on
`PaperLib.ProbabilityTheory.rademacherSampleSpace m n`, mapping `true` to $1$ and `false` to
$-1$. -/
def rademacherSignFamily (m n : ℕ) (i : Fin m) (ω : rademacherSampleSpace m n) (j : Fin n) : ℝ :=
  if ω i j then 1 else -1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rademacherSignFamily`. -/
lemma rademacherSignFamily_def (m n : ℕ) (i : Fin m) (ω : rademacherSampleSpace m n)
    (j : Fin n) : rademacherSignFamily m n i ω j = if ω i j then 1 else -1 := by rfl

@[simp, grind =]
lemma rademacherSignFamily_apply (m n : ℕ) (i : Fin m) (ω : rademacherSampleSpace m n)
    (j : Fin n) : rademacherSignFamily m n i ω j = if ω i j then 1 else -1 := by rfl

/-- Pointwise $\{-1, +1\}$ values of `PaperLib.ProbabilityTheory.rademacherSignFamily`. -/
theorem rademacherSignFamily_eq_one_or_neg_one (m n : ℕ) (ω : rademacherSampleSpace m n)
    (i : Fin m) (j : Fin n) :
    rademacherSignFamily m n i ω j = 1 ∨ rademacherSignFamily m n i ω j = -1 := by
  cases h : ω i j <;> simp [rademacherSignFamily, h]

/-- Mutual independence of the $m$ row vectors in
`PaperLib.ProbabilityTheory.rademacherSignFamily` under
`PaperLib.ProbabilityTheory.rademacherMatrixMeasure`. -/
theorem iIndepFun_rademacherSignFamily (m n : ℕ) :
    iIndepFun (rademacherSignFamily m n) (rademacherMatrixMeasure m n) := by
  have := isProbabilityMeasure_fairBool; rw [rademacherMatrixMeasure_def]
  exact iIndepFun_pi (X := fun _ (row : Fin n → Bool) (j : Fin n) ↦ if row j then (1 : ℝ) else -1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

/-- Each row `PaperLib.ProbabilityTheory.rademacherSignFamily m n i` is a fair Rademacher random
vector under `PaperLib.ProbabilityTheory.rademacherMatrixMeasure m n`. -/
theorem isFairRademacherVec_rademacherSignFamily (m n : ℕ) (i : Fin m) :
    IsFairRademacherVec (rademacherMatrixMeasure m n) (rademacherSignFamily m n i) := by
  have := isProbabilityMeasure_fairBool
  let ν₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let ν : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ ν₀
  have hmp_i : MeasurePreserving (fun ω : rademacherSampleSpace m n ↦ ω i)
      (rademacherMatrixMeasure m n) ν := by
    rw [rademacherMatrixMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i
  let f : Fin n → (Fin n → Bool) → ℝ := fun j row ↦ if row j then 1 else -1
  have hf_meas : ∀ j : Fin n, Measurable (f j) := fun _ ↦ Measurable.of_discrete
  have hf_indep_ν : iIndepFun f ν := iIndepFun_pi
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hcoord_meas : ∀ j : Fin n, Measurable fun ω ↦ rademacherSignFamily m n i ω j :=
    fun j ↦ (hf_meas j).comp (measurable_pi_apply i)
  refine ⟨hcoord_meas, ?_, fun j ↦ ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hcoord_meas j).aemeasurable)]
    have hmap_row :
        (rademacherMatrixMeasure m n).map (fun ω j ↦ rademacherSignFamily m n i ω j) =
          ν.map (fun row j ↦ f j row) := by
      rw [← hmp_i.map_eq, Measure.map_map (measurable_pi_iff.mpr hf_meas) (measurable_pi_apply i)]
      rfl
    have hmap_j : ∀ j : Fin n,
        (rademacherMatrixMeasure m n).map (fun ω ↦ rademacherSignFamily m n i ω j) =
          ν.map (f j) := fun j ↦ by
      rw [← hmp_i.map_eq, Measure.map_map (hf_meas j) (measurable_pi_apply i)]; rfl
    rw [hmap_row, hf_indep_ν.map_fun_eq_pi_map (fun j ↦ (hf_meas j).aemeasurable)]
    congr 1; ext j : 1; exact (hmap_j j).symm
  · have hmp_j : MeasurePreserving (fun ω : rademacherSampleSpace m n ↦ ω i j)
        (rademacherMatrixMeasure m n) ν₀ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν₀) j).comp hmp_i
    have h1 : {ω : rademacherSampleSpace m n | rademacherSignFamily m n i ω j = 1} =
        (fun ω ↦ ω i j) ⁻¹' {true} := by
      ext ω; cases h : ω i j <;> simp [rademacherSignFamily, h]; norm_num
    have h2 : {ω : rademacherSampleSpace m n | rademacherSignFamily m n i ω j = -1} =
        (fun ω ↦ ω i j) ⁻¹' {false} := by
      ext ω; cases h : ω i j <;> simp [rademacherSignFamily, h]; norm_num
    exact ⟨by rw [h1, hmp_j.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet];
              simp [ν₀],
      by rw [h2, hmp_j.measure_preimage (MeasurableSet.singleton false).nullMeasurableSet];
         simp [ν₀]⟩

/-- **Constructive inhabitation of independent fair Rademacher sensing families**: for any
dimensions $m, n \in \mathbb{N}$, there exist a probability space $(\Omega, \mu)$ and $m$ mutually
independent fair Rademacher random vectors $z_0, \dots, z_{m-1} : \Omega \to \mathbb{R}^n$ taking
values strictly in $\{-1, +1\}$. -/
theorem exists_fairRademacherVec_family (m n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (z : Fin m → Ω → Fin n → ℝ),
      iIndepFun z μ ∧ (∀ i, IsFairRademacherVec μ (z i)) ∧
        ∀ ω i j, z i ω j = 1 ∨ z i ω j = -1 :=
  ⟨rademacherSampleSpace m n, inferInstance, rademacherMatrixMeasure m n, inferInstance,
    rademacherSignFamily m n, iIndepFun_rademacherSignFamily m n,
    isFairRademacherVec_rademacherSignFamily m n, rademacherSignFamily_eq_one_or_neg_one m n⟩

end ConstructiveRademacherSpace

end PaperLib.ProbabilityTheory
