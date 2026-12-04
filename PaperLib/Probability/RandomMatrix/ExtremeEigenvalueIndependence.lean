/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.GaussianBetaEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.AiryIntegral
public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import all PaperLib.Probability.RandomMatrixUniversality.DeterminantalGapEngine
import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
import all PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
import all PaperLib.Probability.RandomMatrixUniversality.HermiteKernelBulk
import PaperLib.Probability.RandomMatrixUniversality.AiryAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Asymptotic Independence of Extreme Eigenvalues in Gaussian β-Ensembles

Formalizes the soft-edge extreme eigenvalue statistics of the `N`-particle Gaussian β-ensemble
(`ProbabilityTheory.gbeMeasure N β`), states the canonical open conjecture
(`ProbabilityTheory.GbeExtremeEigenvalueIndependence β`) for arbitrary `β > 0`
(Bianchi--Debbah--Najim 2010; Bornemann 2010; Jiang--Li 2015), proves it unconditionally at the
Hermitian GUE point `β = 2` (`ProbabilityTheory.gue_extreme_eigenvalue_independence`) under
standard Lean axioms, and deduces the `F(x)²` Tracy--Widom limit law for the spectral radius
`max_i |x_i|` (`ProbabilityTheory.tendsto_gbeMeasure_max_abs_of_indep`,
`ProbabilityTheory.tendsto_gbeMeasure_two_max_abs`).

## Main declarations

* `gbeSoftEdgeMin`, `gbeSoftEdgeMax`, `measurable_gbeSoftEdgeMin`, `measurable_gbeSoftEdgeMax`,
  `gbeSoftEdgeMin_neg`: soft-edge extreme statistics and reflection symmetry.
* `GbeExtremeEigenvalueIndependence`, `gbeExtremeEigenvalueIndependence_def`,
  `gbeExtremeEigenvalueIndependence_iff`: canonical open-conjecture predicate.
* `sub_mul_hermiteKernel`, `rescaledHermiteKernelTwoEdge`,
  `exists_exp_bound_rescaledHermiteKernelTwoEdge`: Christoffel--Darboux and cross-edge decay.
* `gue_extreme_eigenvalue_independence`: unconditional proof at `β = 2`.
* `tendsto_gbeMeasure_max_abs_of_indep`, `tendsto_gbeMeasure_two_max_abs`: `F(x)²` and `F₂(x)²`
  spectral-radius Tracy--Widom limit laws.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### 1. Soft-Edge Extreme Eigenvalue Statistics and Conjecture Statement -/

section Definitions

/-- Soft-edge rescaled minimum eigenvalue `N^{2/3} (min_i x_i + 2)` on `Fin N → ℝ`
(set to `0` when `N = 0`). -/
def gbeSoftEdgeMin (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  if hN : 0 < N then
    (N : ℝ) ^ ((2 : ℝ) / 3) * (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x + 2)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.gbeSoftEdgeMin`. -/
theorem gbeSoftEdgeMin_def (N : ℕ) (x : Fin N → ℝ) :
    gbeSoftEdgeMin N x =
      if hN : 0 < N then
        (N : ℝ) ^ ((2 : ℝ) / 3) * (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x + 2)
      else 0 := rfl

/-- Soft-edge rescaled maximum eigenvalue `N^{2/3} (max_i x_i - 2)` on `Fin N → ℝ`
(set to `0` when `N = 0`). -/
def gbeSoftEdgeMax (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  if hN : 0 < N then
    (N : ℝ) ^ ((2 : ℝ) / 3) * (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x - 2)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.gbeSoftEdgeMax`. -/
theorem gbeSoftEdgeMax_def (N : ℕ) (x : Fin N → ℝ) :
    gbeSoftEdgeMax N x =
      if hN : 0 < N then
        (N : ℝ) ^ ((2 : ℝ) / 3) * (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x - 2)
      else 0 := rfl

/-- At `N = 0`, `gbeSoftEdgeMin 0 x = 0`. -/
@[simp]
theorem gbeSoftEdgeMin_zero (x : Fin 0 → ℝ) : gbeSoftEdgeMin 0 x = 0 := by simp [gbeSoftEdgeMin_def]

/-- At `N = 0`, `gbeSoftEdgeMax 0 x = 0`. -/
@[simp]
theorem gbeSoftEdgeMax_zero (x : Fin 0 → ℝ) : gbeSoftEdgeMax 0 x = 0 := by simp [gbeSoftEdgeMax_def]

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x : α ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- `gbeSoftEdgeMin N` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_gbeSoftEdgeMin (N : ℕ) : Measurable (gbeSoftEdgeMin N) := by
  by_cases hN : 0 < N
  · have heq : gbeSoftEdgeMin N = fun x : Fin N → ℝ ↦
        (N : ℝ) ^ ((2 : ℝ) / 3) * (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x + 2) :=
      funext fun x ↦ by rw [gbeSoftEdgeMin_def]; split_ifs; rfl
    rw [heq]
    exact measurable_const.mul ((measurable_finset_inf' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun i (x : Fin N → ℝ) ↦ x i) fun i _ ↦ measurable_pi_apply i).add measurable_const)
  · have heq : gbeSoftEdgeMin N = fun _ ↦ 0 := funext fun x ↦ by
      rw [gbeSoftEdgeMin_def]; split_ifs; rfl
    rw [heq]; exact measurable_const

private lemma finset_inf'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.inf' hs (-f) = -s.sup' hs f :=
  le_antisymm
    (le_neg.mpr (Finset.sup'_le hs _ fun _ hi ↦ le_neg_of_le_neg (Finset.inf'_le (-f) hi)))
    (Finset.le_inf' hs _ fun _ hi ↦ neg_le_neg (Finset.le_sup' f hi))

/-- Reflection identity relating the soft-edge minimum of `-x` to the soft-edge maximum of `x`. -/
theorem gbeSoftEdgeMin_neg (N : ℕ) (x : Fin N → ℝ) :
    gbeSoftEdgeMin N (-x) = -gbeSoftEdgeMax N x := by
  by_cases hN : 0 < N
  · simp only [gbeSoftEdgeMin_def, gbeSoftEdgeMax_def, hN, ↓reduceDIte]
    have hinf : Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (-x) =
        -Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x := finset_inf'_neg _ _ _
    rw [hinf]; ring
  · simp only [gbeSoftEdgeMin_def, gbeSoftEdgeMax_def, hN, ↓reduceDIte, neg_zero]

/-- `gbeSoftEdgeMax N` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_gbeSoftEdgeMax (N : ℕ) : Measurable (gbeSoftEdgeMax N) := by
  have heq : gbeSoftEdgeMax N = fun x ↦ -gbeSoftEdgeMin N (-x) := funext fun x ↦ by
    rw [gbeSoftEdgeMin_neg, neg_neg]
  rw [heq]; exact ((measurable_gbeSoftEdgeMin N).comp measurable_neg).neg

/-- Dual reflection identity relating `gbeSoftEdgeMax N (-x)` to `-gbeSoftEdgeMin N x`. -/
theorem gbeSoftEdgeMax_neg (N : ℕ) (x : Fin N → ℝ) :
    gbeSoftEdgeMax N (-x) = -gbeSoftEdgeMin N x := by
  have h := gbeSoftEdgeMin_neg N (-x); rw [neg_neg] at h; linarith

/-- Coordinatewise characterization of `gbeSoftEdgeMax N x ≤ v` for `0 < N`. -/
theorem gbeSoftEdgeMax_le_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (v : ℝ) :
    gbeSoftEdgeMax N x ≤ v ↔ ∀ i : Fin N, (N : ℝ) ^ ((2 : ℝ) / 3) * (x i - 2) ≤ v := by
  have hpow : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rw [gbeSoftEdgeMax_def]; split_ifs
  refine ⟨fun h i ↦ (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Finset.le_sup' x (Finset.mem_univ i)) 2) hpow.le).trans h, fun hall ↦ ?_⟩
  rw [← le_div_iff₀' hpow, sub_le_iff_le_add]
  exact Finset.sup'_le _ _ fun i _ ↦
    sub_le_iff_le_add.mp ((le_div_iff₀' hpow).mpr (hall i))

/-- Coordinatewise characterization of `-u ≤ gbeSoftEdgeMin N x` for `0 < N`. -/
theorem le_gbeSoftEdgeMin_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (u : ℝ) :
    -u ≤ gbeSoftEdgeMin N x ↔ ∀ i : Fin N, -u ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (x i + 2) := by
  rw [show (-u ≤ gbeSoftEdgeMin N x ↔ gbeSoftEdgeMax N (-x) ≤ u) by
    rw [gbeSoftEdgeMax_neg]; constructor <;> intro h <;> linarith, gbeSoftEdgeMax_le_iff hN]
  refine forall_congr' fun i ↦ ?_; simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith

/-- **Canonical open conjecture**: asymptotic independence of the soft-edge rescaled minimum and
maximum eigenvalues in the `N`-particle Gaussian β-ensemble (`β > 0`) as `N → ∞`
(Bianchi--Debbah--Najim 2010; Bornemann 2010; Jiang--Li 2015). -/
def GbeExtremeEigenvalueIndependence (β : ℝ) : Prop :=
  ∀ u v : ℝ, Tendsto (fun N : ℕ ↦
      (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u ∧ gbeSoftEdgeMax N x ≤ v} -
        (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u} *
          (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v})
    atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.GbeExtremeEigenvalueIndependence`. -/
theorem gbeExtremeEigenvalueIndependence_def (β : ℝ) :
    GbeExtremeEigenvalueIndependence β =
      ∀ u v : ℝ, Tendsto (fun N : ℕ ↦
          (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u ∧ gbeSoftEdgeMax N x ≤ v} -
            (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u} *
              (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v})
        atTop (𝓝 0) := rfl

/-- Characterization of `ProbabilityTheory.GbeExtremeEigenvalueIndependence`. -/
@[simp]
theorem gbeExtremeEigenvalueIndependence_iff (β : ℝ) :
    GbeExtremeEigenvalueIndependence β ↔
      ∀ u v : ℝ, Tendsto (fun N : ℕ ↦
          (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u ∧ gbeSoftEdgeMax N x ≤ v} -
            (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u} *
              (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v})
        atTop (𝓝 0) := Iff.rfl

end Definitions

/-! ### 2. Reflection Symmetry of `gbeMeasure`, Diagonal Change of Variables, and Squeezing -/

section ReflectionAndSqueezing

/-- The unnormalized GβE weight is invariant under reflection `x ↦ -x`. -/
theorem gbeWeight_neg (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    gbeWeight N β (-x) = gbeWeight N β x := by
  simp only [gbeWeight_def, Pi.neg_apply, neg_sq, neg_sub_neg, abs_sub_comm]

/-- The normalized GβE density is invariant under reflection `x ↦ -x`. -/
theorem gbeDensity_neg (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    gbeDensity N β (-x) = gbeDensity N β x := by
  simp only [gbeDensity_def, gbeWeight_neg]

/-- The canonical GβE measure `gbeMeasure N β` is invariant under negation `x ↦ -x`. -/
theorem gbeMeasure_map_neg (N : ℕ) (β : ℝ) :
    (gbeMeasure N β).map Neg.neg = gbeMeasure N β := by
  have hmeas_d : Measurable (gbeDensity N β) := by
    rw [show gbeDensity N β = fun x : Fin N → ℝ ↦
      (gbePartition N β)⁻¹ * (Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) from
      funext fun x ↦ by simp [gbeDensity_def, gbeWeight_def]]
    fun_prop
  ext s hs
  rw [Measure.map_apply measurable_neg hs, gbeMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs,
    show (fun x : Fin N → ℝ ↦
        (Neg.neg ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (gbeDensity N β z)) x) =
      fun x : Fin N → ℝ ↦
        s.indicator (fun y ↦ ENNReal.ofReal (gbeDensity N β y)) (-x) from funext fun x ↦ by
      by_cases hx : -x ∈ s
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Set.indicator_of_mem hx, gbeDensity_neg]
      · rw [Set.indicator_of_notMem (show x ∉ Neg.neg ⁻¹' s from hx), Set.indicator_of_notMem hx]]
  exact (Measure.measurePreserving_neg (volume : Measure (Fin N → ℝ))).lintegral_comp
    ((ENNReal.measurable_ofReal.comp hmeas_d).indicator hs)

private lemma gbeMeasure_real_softEdgeMin_le_eq (N : ℕ) (β : ℝ) (u : ℝ) :
    (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u} =
      (gbeMeasure N β).real {x : Fin N → ℝ | -u ≤ gbeSoftEdgeMax N x} := by
  have hpre : {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u} =
      Neg.neg ⁻¹' {x : Fin N → ℝ | -u ≤ gbeSoftEdgeMax N x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, gbeSoftEdgeMax_neg]
    constructor <;> intro h <;> linarith
  rw [hpre, Measure.real,
    ← Measure.map_apply measurable_neg
      (measurableSet_le measurable_const (measurable_gbeSoftEdgeMax N)),
    gbeMeasure_map_neg, Measure.real]

private lemma integral_comp_diag_affine {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ a, σ a ≠ 0)
    (b : Fin r → ℝ) (f : (Fin r → ℝ) → ℝ) :
    ∫ y : Fin r → ℝ, f y =
      (∏ a : Fin r, |σ a|) * ∫ z : Fin r → ℝ, f (fun a ↦ σ a * z a + b a) := by
  let L₀ : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun z a ↦ σ a * z a
      map_add' := fun z₁ z₂ ↦ by ext a; simp [mul_add]
      map_smul' := fun c z ↦ by ext a; simp [mul_left_comm] }
  let L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := L₀.toContinuousLinearMap
  have hΦ_det : |L.det| = ∏ a : Fin r, |σ a| := by
    have hL_mat : L₀ = Matrix.toLin' (Matrix.diagonal σ) := by
      ext z a; simp [L₀, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    change |LinearMap.det L₀| = _
    rw [hL_mat, LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun z _ ↦ (L.hasFDerivAt.add_const b).hasFDerivWithinAt)
    (fun z₁ _ z₂ _ h ↦ by
      ext a
      exact mul_left_cancel₀ (hσ a) (add_right_cancel (congrFun h a : σ a * z₁ a + b a = _))) f
  rw [show (fun z ↦ L z + b) '' Set.univ = Set.univ by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨fun a ↦ (σ a)⁻¹ * (y a - b a), by ext a; simp [L, L₀, mul_inv_cancel_left₀ (hσ a)]⟩,
    setIntegral_univ, setIntegral_univ] at hchg
  rw [hchg]; simp_rw [hΦ_det, smul_eq_mul]; rw [integral_const_mul]; rfl

private lemma tendsto_probReal_lt_of_le_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (X : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n)) {G : ℝ → ℝ} (hG : Continuous G)
    (hlim : ∀ z : ℝ, Tendsto (fun n ↦ (P n).real {ω | X n ω ≤ z ∧ ω ∈ E n}) atTop (𝓝 (G z)))
    (a : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | X n ω < a ∧ ω ∈ E n}) atTop (𝓝 (G a)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hcont⟩ :=
    Metric.continuousAt_iff.mp (hG.continuousAt (x := a)) (ε / 2) (half_pos hε)
  set δ : ℝ := δ₀ / 2
  have hδ_eq : δ = δ₀ / 2 := rfl
  have hdist_G : |G (a - δ) - G a| < ε / 2 := by
    simpa only [Real.dist_eq] using hcont (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ₀_pos)]
      exact half_lt_self hδ₀_pos)
  filter_upwards [hP, Metric.tendsto_nhds.mp (hlim (a - δ)) (ε / 4) (by linarith),
    Metric.tendsto_nhds.mp (hlim a) (ε / 4) (by linarith)] with n _ hn1 hn2
  rw [Real.dist_eq, abs_lt] at hn1 hn2 ⊢; rw [abs_lt] at hdist_G
  have hle1 : (P n).real {ω | X n ω ≤ a - δ ∧ ω ∈ E n} ≤
      (P n).real {ω | X n ω < a ∧ ω ∈ E n} :=
    measureReal_mono fun _ ⟨h1', h2'⟩ ↦ ⟨by linarith [half_pos hδ₀_pos], h2'⟩
  have hle2 : (P n).real {ω | X n ω < a ∧ ω ∈ E n} ≤
      (P n).real {ω | X n ω ≤ a ∧ ω ∈ E n} :=
    measureReal_mono fun _ ⟨h1', h2'⟩ ↦ ⟨le_of_lt h1', h2'⟩
  constructor <;> linarith

private lemma tendsto_probReal_gt_of_ge_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (X : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n)) {G : ℝ → ℝ} (hG : Continuous G)
    (hlim : ∀ z : ℝ, Tendsto (fun n ↦ (P n).real {ω | z ≤ X n ω ∧ ω ∈ E n}) atTop (𝓝 (G z)))
    (a : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | a < X n ω ∧ ω ∈ E n}) atTop (𝓝 (G a)) := by
  have hset : ∀ (n : ℕ) (z : ℝ), {ω | -X n ω ≤ z ∧ ω ∈ E n} = {ω | -z ≤ X n ω ∧ ω ∈ E n} :=
    fun _ _ ↦ by ext ω; exact ⟨fun h ↦ ⟨by linarith [h.1], h.2⟩, fun h ↦ ⟨by linarith [h.1], h.2⟩⟩
  have hres := tendsto_probReal_lt_of_le_tendsto hP (fun n ω ↦ -X n ω) E
    (hG.comp continuous_neg)
    (fun z ↦ by dsimp only [Function.comp_def]; simpa only [hset] using hlim (-z)) (-a)
  dsimp only [Function.comp_def] at hres; rw [neg_neg] at hres
  simpa only [show ∀ n, {ω | -X n ω < -a ∧ ω ∈ E n} = {ω | a < X n ω ∧ ω ∈ E n} from fun _ ↦ by
    ext ω; exact ⟨fun h ↦ ⟨by linarith [h.1], h.2⟩, fun h ↦ ⟨by linarith [h.1], h.2⟩⟩] using hres

private lemma tendsto_gbeMeasure_softEdgeMax_lt {β : ℝ} (hβ : 0 < β) {F : ℝ → ℝ}
    (hF_cont : Continuous F)
    (hmax : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMax N y ≤ x}) atTop (𝓝 (F x)))
    (z : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMax N y < z})
      atTop (𝓝 (F z)) := by
  have hprob : ∀ᶠ N : ℕ in atTop, IsProbabilityMeasure (gbeMeasure N β) := by
    filter_upwards [eventually_ge_atTop 1] with N hN; exact isProbabilityMeasure_gbeMeasure hN hβ
  simpa only [Set.mem_univ, and_true] using tendsto_probReal_lt_of_le_tendsto
    (Ω := fun N ↦ Fin N → ℝ) hprob (fun N y ↦ gbeSoftEdgeMax N y) (fun _ ↦ Set.univ) hF_cont
    (fun w ↦ by simpa only [Set.mem_univ, and_true] using hmax w) z

private lemma tendsto_gbeMeasure_softEdgeMin_le {β : ℝ} (hβ : 0 < β) {F : ℝ → ℝ}
    (hF_cont : Continuous F)
    (hmax : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMax N y ≤ x}) atTop (𝓝 (F x)))
    (z : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMin N y ≤ z})
      atTop (𝓝 (1 - F (-z))) := by
  have hprob : ∀ᶠ N : ℕ in atTop, IsProbabilityMeasure (gbeMeasure N β) := by
    filter_upwards [eventually_ge_atTop 1] with N hN; exact isProbabilityMeasure_gbeMeasure hN hβ
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_gbeMeasure_softEdgeMax_lt hβ hF_cont hmax (-z))).congr' ?_
  filter_upwards [hprob] with N _
  have hcompl : {y : Fin N → ℝ | -z ≤ gbeSoftEdgeMax N y} =
      {y : Fin N → ℝ | gbeSoftEdgeMax N y < -z}ᶜ := by ext y; simp
  rw [gbeMeasure_real_softEdgeMin_le_eq N β z, hcompl,
    probReal_compl_eq_one_sub (measurableSet_lt (measurable_gbeSoftEdgeMax N) measurable_const)]

end ReflectionAndSqueezing

/-! ### 3. Exact Identification of `gbeMeasure N 2` with the Hermite Ensemble -/

section GueMeasureIdentification

private lemma hermiteFunction_fin_orthonormal (N : ℕ) :
    (∀ j : Fin N, MemLp (TauCeti.hermiteFunction j.val) 2 volume) ∧
    (∀ j k : Fin N, ∫ t, TauCeti.hermiteFunction j.val t * TauCeti.hermiteFunction k.val t =
      if j = k then 1 else 0) :=
  ⟨fun j ↦ TauCeti.memLp_two_hermiteFunction j.val, fun j k ↦ by
    rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, show j.val ≠ k.val from fun h ↦ hjk (Fin.ext h)]⟩

private lemma detDensity_hermiteFunction_rescaled_eq_mul_gbeWeight (N : ℕ) (hN : 1 ≤ N) :
    ∃ c > 0, ∀ x : Fin N → ℝ, detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)
      (fun i ↦ Real.sqrt ((N : ℝ) / 2) * x i) = c * gbeWeight N 2 x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  refine ⟨(N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N * gueUnscaledNormConst N * (N : ℝ) ^ S.card,
    by have : 0 < gueUnscaledNormConst N := by rw [gueUnscaledNormConst_def]; positivity
       positivity, fun x ↦ ?_⟩
  have hscale_sq : ∀ t : ℝ, (Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * t)) ^ 2 = (N : ℝ) * t ^ 2 :=
    fun t ↦ by
      rw [← mul_assoc, ← Real.sqrt_mul two_pos.le, mul_div_cancel₀ _ two_ne_zero,
        mul_pow, Real.sq_sqrt hNpos.le]
  rw [detDensity_hermiteFunction_eq, gueUnscaledOrderedDensity_eq_prod_lt, gbeWeight_def,
    show Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * x i)) ^ 2) / 2) =
      Real.exp (-(((N : ℝ) * 2 / 4) * ∑ k : Fin N, x k ^ 2)) by
      congr 1; simp_rw [hscale_sq, ← Finset.mul_sum]; ring,
    show ∏ p ∈ S, (Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * x p.1) -
        Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * x p.2)) ^ 2 =
      (N : ℝ) ^ S.card * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 : ℝ) by
      simp_rw [show ∀ p : Fin N × Fin N, (Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * x p.1) -
          Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * x p.2)) ^ 2 =
          (N : ℝ) * |x p.1 - x p.2| ^ (2 : ℝ) from fun p ↦ by
        rw [← mul_sub, ← mul_sub, hscale_sq, Real.rpow_two, sq_abs]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_sigma Finset.univ
        (fun i : Fin N ↦ Finset.Ioi i) fun p ↦ |x p.1 - x p.2| ^ (2 : ℝ)]
      congr 1
      exact Finset.prod_bij (fun (p : Fin N × Fin N) _ ↦ (⟨p.1, p.2⟩ : (i : Fin N) × Fin N))
        (fun _ hp ↦ by simpa [S] using hp)
        (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2))
        (fun q hq ↦ ⟨(q.1, q.2), by simpa [S] using hq, rfl⟩) (fun _ _ ↦ rfl)]
  dsimp only [S]; rw [gueUnscaledNormConst_def]; ring

/-- For `1 ≤ N`, the normalized GUE (`β = 2`) density `gbeDensity N 2` equals the rescaled
Hermite determinantal density `(√(N/2))^N detDensity ψ (√(N/2) • x)`. -/
theorem gbeDensity_two_eq (N : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) :
    gbeDensity N 2 x = (Real.sqrt ((N : ℝ) / 2)) ^ N *
      detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)
        (fun i ↦ Real.sqrt ((N : ℝ) / 2) * x i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set α : ℝ := Real.sqrt ((N : ℝ) / 2)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  let ψ : Fin N → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  obtain ⟨c, _, hrel⟩ := detDensity_hermiteFunction_rescaled_eq_mul_gbeWeight N hN
  obtain ⟨hL2, hortho⟩ := hermiteFunction_fin_orthonormal N
  have hchg : ∫ y : Fin N → ℝ, detDensity ψ y =
      α ^ N * ∫ x : Fin N → ℝ, detDensity ψ (fun i ↦ α * x i) := by
    simpa [abs_of_pos hα] using
      integral_comp_diag_affine (fun _ : Fin N ↦ α) (fun _ ↦ hα.ne') 0 (detDensity ψ)
  have hpart_rel : 1 = α ^ N * (c * gbePartition N 2) := by
    rw [← integral_detDensity_eq_one hL2 hortho, hchg, gbePartition_def]
    congr 1; rw [show (fun x : Fin N → ℝ ↦ detDensity ψ (fun i ↦ α * x i)) =
      fun x ↦ c * gbeWeight N 2 x from funext hrel, integral_const_mul]
  have hinv : (gbePartition N 2)⁻¹ = α ^ N * c :=
    inv_eq_of_mul_eq_one_left (by linear_combination -hpart_rel)
  rw [gbeDensity_def, hinv, hrel x]; ring

/-- For `1 ≤ N` and any measurable `E : Set (Fin N → ℝ)`, `(gbeMeasure N 2).real E` equals the
integral of `detDensity ψ` over the rescaled image `{y | (fun i ↦ (√(N/2))⁻¹ * y i) ∈ E}`. -/
theorem gbeMeasure_two_real_eq_integral_detDensity (N : ℕ) (hN : 1 ≤ N)
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E) :
    (gbeMeasure N 2).real E =
      ∫ y : Fin N → ℝ,
        ((fun y : Fin N → ℝ ↦ fun i : Fin N ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i) ⁻¹' E).indicator
          (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)) y ∂volume := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set α : ℝ := Real.sqrt ((N : ℝ) / 2)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  let ψ : Fin N → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  let E' : Set (Fin N → ℝ) := (fun y : Fin N → ℝ ↦ fun i : Fin N ↦ α⁻¹ * y i) ⁻¹' E
  have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (.of_forall fun x ↦ Set.indicator_nonneg (fun z _ ↦ gbeDensity_nonneg hN two_pos z) x)
    ((continuous_gbeDensity N two_pos).measurable.indicator hE).aestronglyMeasurable
  rw [Measure.real, gbeMeasure_def, withDensity_apply _ hE, ← lintegral_indicator hE,
    show (fun x : Fin N → ℝ ↦ E.indicator (fun z ↦ ENNReal.ofReal (gbeDensity N 2 z)) x) =
      fun x ↦ ENNReal.ofReal (E.indicator (gbeDensity N 2) x) from
      funext fun x ↦ by by_cases hx : x ∈ E <;> simp [hx],
    ← hint_eq]
  have h2 : (fun x : Fin N → ℝ ↦ E.indicator (gbeDensity N 2) x) =
      fun x : Fin N → ℝ ↦ α ^ N * E'.indicator (detDensity ψ) (fun i ↦ α * x i) := by
    funext x
    have hmem : (fun i : Fin N ↦ α * x i) ∈ E' ↔ x ∈ E := by
      simp only [E', Set.mem_preimage]
      rw [show (fun i : Fin N ↦ α⁻¹ * (α * x i)) = x from by ext i; simp [hα.ne']]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx), gbeDensity_two_eq N hN x]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hmem.mp h)), mul_zero]
  rw [h2, integral_const_mul,
    show ∫ y : Fin N → ℝ, E'.indicator (detDensity ψ) y =
      α ^ N * ∫ x : Fin N → ℝ, E'.indicator (detDensity ψ) (fun i ↦ α * x i) by
    simpa [abs_of_pos hα] using integral_comp_diag_affine (fun _ : Fin N ↦ α)
      (fun _ ↦ hα.ne') 0 (E'.indicator (detDensity ψ))]

/-- Exact equality between `(gbeMeasure N 2).real {x | gbeSoftEdgeMax N x ≤ v}` and the
top-eigenvalue CDF of `gaussianEnsemble 2 N` under `gaussianMatrixMeasure N`. -/
theorem gbeMeasure_two_real_softEdgeMax_le (N : ℕ) (hN : 1 ≤ N) (v : ℝ) :
    (gbeMeasure N 2).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v} =
      (gaussianMatrixMeasure N).real {g | ((N : ℝ) ^ ((2 : ℝ) / 3)) *
        ((isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ v} := by
  let E : Set (Fin N → ℝ) := {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v}
  have hE : MeasurableSet E := measurableSet_le (measurable_gbeSoftEdgeMax N) measurable_const
  have hEsymm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), x ∘ σ ∈ E ↔ x ∈ E := fun σ x ↦ by
    simp only [E, Set.mem_ofPred_eq, gbeSoftEdgeMax_le_iff hN, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hgue_eq := measureReal_gue_rescaled_eigenvalues_eq_integral_detDensity N hN
    (hE.preimage (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)))
    (fun σ y ↦ hEsymm σ (fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i))
  rw [gbeMeasure_two_real_eq_integral_detDensity N hN hE]
  refine hgue_eq.symm.trans ?_
  have hset_eq : {g | ((N : ℝ) ^ ((2 : ℝ) / 3)) * ((isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ v} =
      {g | (fun i ↦ Real.sqrt ((N : ℝ) / 2) * (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∈
        ((fun y : Fin N → ℝ ↦ fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i) ⁻¹' E)} := by
    ext g; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hα : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, gbeSoftEdgeMax_le_iff hN, ← mul_assoc,
      inv_mul_cancel₀ hα.ne', one_mul]
    refine ⟨fun h0 i ↦ ?_, fun hall ↦ by simpa using hall ⟨0, hN⟩⟩
    have hanti := (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀_antitone
      (show (⟨0, by rw [Fintype.card_fin]; exact hN⟩ : Fin (Fintype.card (Fin N))) ≤
        finCongr (Fintype.card_fin N).symm i from Nat.zero_le _)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hanti 2)
      (Real.rpow_nonneg hNpos.le _)).trans h0
  rw [hset_eq]; rfl

end GueMeasureIdentification

/-! ### 4. Christoffel--Darboux Identity and Off-Diagonal Edge Decay -/

section HermiteKernelTwoEdge

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    gueEdgeScale N u =
      Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := rfl

private lemma rescaledHermiteKernel_eq (N : ℕ) (u v : ℝ) :
    rescaledHermiteKernel N u v =
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
        hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v) := rfl

private lemma rescaledHermiteFunc_eq (N n : ℕ) (u : ℝ) :
    rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        TauCeti.hermiteFunction n (gueEdgeScale N u) := rfl

/-- **Christoffel--Darboux identity** for the finite-`N` Hermite correlation kernel:
`(x - y) K_N(x, y) = √(N / 2) (ψ_N(x) ψ_{N-1}(y) - ψ_{N-1}(x) ψ_N(y))`. -/
theorem sub_mul_hermiteKernel (N : ℕ) (x y : ℝ) :
    (x - y) * hermiteKernel N x y =
      Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N - 1) y -
          TauCeti.hermiteFunction (N - 1) x * TauCeti.hermiteFunction N y) := by
  let T : ℕ → ℝ := fun k ↦
    Real.sqrt ((k : ℝ) / 2) *
      (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (k - 1) y -
        TauCeti.hermiteFunction (k - 1) x * TauCeti.hermiteFunction k y)
  have hterm : ∀ n : ℕ,
      (x - y) * (TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n y) = T (n + 1) - T n := by
    intro n
    have hcalc : (x - y) * (TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n y) =
        (x * TauCeti.hermiteFunction n x) * TauCeti.hermiteFunction n y -
          TauCeti.hermiteFunction n x * (y * TauCeti.hermiteFunction n y) := by ring
    rw [hcalc, TauCeti.mul_hermiteFunction n x, TauCeti.mul_hermiteFunction n y]
    dsimp only [T]; simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring
  rw [hermiteKernel_def, Finset.mul_sum]; simp_rw [hterm]; rw [Finset.sum_range_sub T N]
  have hT0 : T 0 = 0 := by simp [T]
  rw [hT0, sub_zero]

/-- Edge-rescaled cross-edge Hermite correlation kernel
`(√2 N^{1/6})⁻¹ K_N(-x_N(u), x_N(v))` coupling the lower and upper soft edges. -/
def rescaledHermiteKernelTwoEdge (N : ℕ) (u v : ℝ) : ℝ :=
  (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
    hermiteKernel N (-gueEdgeScale N u) (gueEdgeScale N v)

/-- Definitional unfolding of `ProbabilityTheory.rescaledHermiteKernelTwoEdge`. -/
theorem rescaledHermiteKernelTwoEdge_def (N : ℕ) (u v : ℝ) :
    rescaledHermiteKernelTwoEdge N u v =
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
        hermiteKernel N (-gueEdgeScale N u) (gueEdgeScale N v) := by
  rw [rescaledHermiteKernelTwoEdge]

private lemma exists_nat_two_edge_gap (a b : ℝ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N ≥ N₁, ∀ u ≥ a, ∀ v ≥ b,
      Real.sqrt (2 * (N : ℝ)) ≤ gueEdgeScale N u + gueEdgeScale N v := by
  have hlim : Tendsto (fun N : ℕ ↦
      Real.sqrt (2 * (N : ℝ)) + (a + b) / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) atTop atTop := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * (N : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hden : Tendsto (fun N : ℕ ↦ Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (Real.sqrt_pos.mpr two_pos)
    simpa only [add_zero] using hsqrt.atTop_add (tendsto_const_nhds.div_atTop hden)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop 0))
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun N hN u hu v hv ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hN)
  have hden_pos : 0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hge0 := hN₀ N ((le_max_left N₀ 1).trans hN)
  have hdiv_le := div_le_div_of_nonneg_right (by linarith : a + b ≤ u + v) hden_pos.le
  rw [show gueEdgeScale N u + gueEdgeScale N v =
      Real.sqrt (2 * (N : ℝ)) +
        (Real.sqrt (2 * (N : ℝ)) + (u + v) / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) by
    simp only [gueEdgeScale_eq]; ring]
  linarith

/-- **Off-diagonal soft-edge decay**: for `u ≥ a` and `v ≥ b`, the cross-edge Hermite kernel
decays as `O(N^{-1/3} exp(-c (u + v)))`. -/
theorem exists_exp_bound_rescaledHermiteKernelTwoEdge (a b : ℝ) :
    ∃ C > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ≥ a, ∀ v ≥ b,
      |rescaledHermiteKernelTwoEdge N u v| ≤
        C * (N : ℝ) ^ (-(1 : ℝ) / 3) * Real.exp (-c * (u + v)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₁, hfunc⟩ := exists_exp_bound_rescaledHermiteFunc (min a b)
  obtain ⟨N₂, hN₂_one, hgap⟩ := exists_nat_two_edge_gap a b
  refine ⟨C₁ ^ 2, sq_pos_of_pos hC₁, c₁, hc₁, max N₁ N₂, fun N hN u hu v hv ↦ ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans hN
  have hNN₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hN₂_one.trans hNN₂)
  have hgap_pos : 0 < gueEdgeScale N u + gueEdgeScale N v :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (hgap N hNN₂ u hu v hv)
  have hcd := sub_mul_hermiteKernel N (-gueEdgeScale N u) (gueEdgeScale N v)
  rw [show -gueEdgeScale N u - gueEdgeScale N v = -(gueEdgeScale N u + gueEdgeScale N v) by ring,
    neg_mul] at hcd
  have hK_eq : hermiteKernel N (-gueEdgeScale N u) (gueEdgeScale N v) =
      -(Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.hermiteFunction N (-gueEdgeScale N u) *
          TauCeti.hermiteFunction (N - 1) (gueEdgeScale N v) -
        TauCeti.hermiteFunction (N - 1) (-gueEdgeScale N u) *
          TauCeti.hermiteFunction N (gueEdgeScale N v))) /
        (gueEdgeScale N u + gueEdgeScale N v) := by rw [eq_div_iff hgap_pos.ne']; linarith
  have hpsi_rel : ∀ n : ℕ, ∀ w : ℝ, |TauCeti.hermiteFunction n (gueEdgeScale N w)| =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 12) *
        |rescaledHermiteFunc N n w| := fun n w ↦ by
    rw [rescaledHermiteFunc_eq, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)),
      ← mul_assoc, ← mul_assoc,
      mul_right_comm ((2 : ℝ) ^ ((1 : ℝ) / 4)) ((N : ℝ) ^ (-(1 : ℝ) / 12))
        ((2 : ℝ) ^ (-(1 : ℝ) / 4)),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by norm_num, Real.rpow_zero, one_mul,
      ← Real.rpow_add hNpos, show -(1 : ℝ) / 12 + (1 : ℝ) / 12 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  have hprod_bound : ∀ n₁ n₂ : ℕ, (n₁ = N ∨ n₁ = N - 1) → (n₂ = N ∨ n₂ = N - 1) →
      |TauCeti.hermiteFunction n₁ (-gueEdgeScale N u) *
        TauCeti.hermiteFunction n₂ (gueEdgeScale N v)| ≤
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) * (C₁ ^ 2 * Real.exp (-c₁ * (u + v))) := by
    intro n₁ n₂ hn₁ hn₂
    rw [TauCeti.hermiteFunction_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, hpsi_rel n₁ u, hpsi_rel n₂ v]
    have hmul_ab := mul_le_mul (hfunc N hNN₁ n₁ hn₁ u ((min_le_left a b).trans hu))
      (hfunc N hNN₁ n₂ hn₂ v ((min_le_right a b).trans hv)) (abs_nonneg _) (by positivity)
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]; norm_num
    have hNpow : (N : ℝ) ^ (-(1 : ℝ) / 12) * (N : ℝ) ^ (-(1 : ℝ) / 12) =
        (N : ℝ) ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_add hNpos]; norm_num
    calc _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
            ((N : ℝ) ^ (-(1 : ℝ) / 12) * (N : ℝ) ^ (-(1 : ℝ) / 12)) *
            (|rescaledHermiteFunc N n₁ u| * |rescaledHermiteFunc N n₂ v|) := by ring
      _ ≤ Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) *
            ((C₁ * Real.exp (-c₁ * u)) * (C₁ * Real.exp (-c₁ * v))) := by
          rw [h2pow, hNpow]; exact mul_le_mul_of_nonneg_left hmul_ab (by positivity)
      _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) * (C₁ ^ 2 * Real.exp (-c₁ * (u + v))) := by
          rw [show (C₁ * Real.exp (-c₁ * u)) * (C₁ * Real.exp (-c₁ * v)) =
            C₁ ^ 2 * (Real.exp (-c₁ * u) * Real.exp (-c₁ * v)) by ring, ← Real.exp_add,
            show -c₁ * u + -c₁ * v = -c₁ * (u + v) by ring]
  set D := |TauCeti.hermiteFunction N (-gueEdgeScale N u) *
      TauCeti.hermiteFunction (N - 1) (gueEdgeScale N v) -
    TauCeti.hermiteFunction (N - 1) (-gueEdgeScale N u) *
      TauCeti.hermiteFunction N (gueEdgeScale N v)|
  have hnum_le : D ≤
      2 * (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) * (C₁ ^ 2 * Real.exp (-c₁ * (u + v)))) :=
    (abs_sub _ _).trans (by
      linarith [hprod_bound N (N - 1) (Or.inl rfl) (Or.inr rfl),
        hprod_bound (N - 1) N (Or.inr rfl) (Or.inl rfl)])
  have hratio_le : Real.sqrt ((N : ℝ) / 2) / (gueEdgeScale N u + gueEdgeScale N v) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hgap_pos (by norm_num : (0 : ℝ) < 2)]
    have h2sqrt : 2 * Real.sqrt ((N : ℝ) / 2) = Real.sqrt (2 * (N : ℝ)) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
    linarith [hgap N hNN₂ u hu v hv]
  have hNpow : ((N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 6) =
      (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; norm_num
  have hrearr : 1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) *
      (Real.sqrt ((N : ℝ) / 2) * D / (gueEdgeScale N u + gueEdgeScale N v)) =
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
      ((Real.sqrt ((N : ℝ) / 2) / (gueEdgeScale N u + gueEdgeScale N v)) * D) := by ring
  rw [rescaledHermiteKernelTwoEdge_def, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))), hK_eq,
    abs_div, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_pos hgap_pos, hrearr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hratio_le hnum_le (abs_nonneg _)
    (by norm_num)) (by positivity)).trans ?_
  calc _ = (Real.sqrt 2 / Real.sqrt 2) *
          (((N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 6)) *
          (C₁ ^ 2 * Real.exp (-c₁ * (u + v))) := by ring
    _ ≤ C₁ ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) * Real.exp (-c₁ * (u + v)) := by
        rw [div_self (Real.sqrt_pos.mpr two_pos).ne', hNpow]; ring_nf; exact le_rfl

/-- Pointwise convergence to `0` of the cross-edge rescaled Hermite correlation kernel. -/
theorem tendsto_rescaledHermiteKernelTwoEdge (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ rescaledHermiteKernelTwoEdge N u v) atTop (𝓝 0) := by
  obtain ⟨C, _, c, _, N₀, hbound⟩ := exists_exp_bound_rescaledHermiteKernelTwoEdge u v
  have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero, zero_mul] using (hr.const_mul C).mul_const (Real.exp (-c * (u + v))))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [Real.norm_eq_abs]; exact hbound N hN u le_rfl v le_rfl

end HermiteKernelTwoEdge

/-! ### 5. Two-Edge Airy Fredholm Series and GUE Asymptotic Independence (`β = 2`) -/

section GueAsymptoticIndependence

private def airyEdgeFredholmTerm (k : ℕ) (s : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
    (Matrix.of fun i j : Fin k ↦ airyEdgeKernel (x i) (x j)).det

private def airyEdgeTWSeries (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyEdgeFredholmTerm k s

private def twoEdgeRescaledEntry (N : ℕ) (d : Fin 2 → ℕ) (a b : Fin (∑ j : Fin 2, d j))
    (za zb : ℝ) : ℝ :=
  if gapBlockIndex d a = gapBlockIndex d b then rescaledHermiteKernel N za zb
  else if gapBlockIndex d a = 0 then rescaledHermiteKernelTwoEdge N za zb
  else rescaledHermiteKernelTwoEdge N zb za

private def twoEdgeAiryEntry (d : Fin 2 → ℕ) (a b : Fin (∑ j : Fin 2, d j))
    (za zb : ℝ) : ℝ :=
  if gapBlockIndex d a = gapBlockIndex d b then airyEdgeKernel za zb else 0

private lemma finTwo_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma integrable_exp_indicator_Ioi {C c : ℝ} (hc : 0 < c) (s : ℝ) :
    Integrable (fun w : ℝ ↦ (Set.Ioi s).indicator (fun t ↦ C * Real.exp (-c * t)) w) volume :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) s).const_mul C)

private lemma continuous_det_of_entries {r : ℕ} (K : Fin r → Fin r → ℝ → ℝ → ℝ)
    (hK : ∀ a b : Fin r, Continuous fun z : Fin r → ℝ ↦ K a b (z a) (z b)) :
    Continuous fun z : Fin r → ℝ ↦ (Matrix.of fun a b ↦ K a b (z a) (z b)).det := by
  simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun a _ ↦ hK (σ a) a)

private lemma tendsto_det_of_entries {r : ℕ} (K : ℕ → Fin r → Fin r → ℝ → ℝ → ℝ)
    (K_lim : Fin r → Fin r → ℝ → ℝ → ℝ)
    (hK : ∀ a b x y, Tendsto (fun N ↦ K N a b x y) atTop (𝓝 (K_lim a b x y))) (z : Fin r → ℝ) :
    Tendsto (fun N : ℕ ↦ (Matrix.of fun a b ↦ K N a b (z a) (z b)).det)
      atTop (𝓝 (Matrix.of fun a b ↦ K_lim a b (z a) (z b)).det) := by
  simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.const_mul _
    (tendsto_finsetProd Finset.univ fun a _ ↦ hK (σ a) a (z (σ a)) (z a))

private lemma continuous_gueEdgeScale (N : ℕ) : Continuous (gueEdgeScale N) := by
  rw [show gueEdgeScale N = fun w : ℝ ↦
    Real.sqrt (2 * (N : ℝ)) + w / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) from
    funext (gueEdgeScale_eq N)]; fun_prop

private lemma continuous_scaled_hermiteKernel (N : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) * hermiteKernel N (f p.1) (g p.2) := by
  simp_rw [hermiteKernel_def]
  exact continuous_const.mul (continuous_finsetSum (Finset.range N) fun j _ ↦
    ((TauCeti.continuous_hermiteFunction j).comp (hf.comp continuous_fst)).mul
      ((TauCeti.continuous_hermiteFunction j).comp (hg.comp continuous_snd)))

private lemma continuous_rescaledHermiteKernel (N : ℕ) :
    Continuous (Function.uncurry (rescaledHermiteKernel N)) :=
  continuous_scaled_hermiteKernel N (continuous_gueEdgeScale N) (continuous_gueEdgeScale N)

private lemma continuous_rescaledHermiteKernelTwoEdge (N : ℕ) :
    Continuous (Function.uncurry (rescaledHermiteKernelTwoEdge N)) :=
  continuous_scaled_hermiteKernel N (continuous_gueEdgeScale N).neg (continuous_gueEdgeScale N)

private lemma posSemidef_scaled_hermite_gram {N r : ℕ} (hN : 1 ≤ N) (arg : Fin r → ℝ) :
    (Matrix.of fun a b : Fin r ↦
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
        hermiteKernel N (arg a) (arg b)).PosSemidef := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set σ : ℝ := 1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))
  let B : Matrix (Fin r) (Fin N) ℝ :=
    Matrix.of fun a (j : Fin N) ↦ Real.sqrt σ * TauCeti.hermiteFunction j.val (arg a)
  rw [show (Matrix.of fun a b : Fin r ↦ σ * hermiteKernel N (arg a) (arg b)) = B * Bᴴ by
    ext a b
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    simp_rw [show ∀ j : Fin N, (Real.sqrt σ * TauCeti.hermiteFunction j.val (arg a)) *
        (Real.sqrt σ * TauCeti.hermiteFunction j.val (arg b)) =
        σ * (TauCeti.hermiteFunction j.val (arg a) * TauCeti.hermiteFunction j.val (arg b)) from
      fun j ↦ by rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity : 0 ≤ σ)],
      ← Finset.mul_sum, hermiteKernel_def, Fin.sum_univ_eq_sum_range (fun j ↦
        TauCeti.hermiteFunction j (arg a) * TauCeti.hermiteFunction j (arg b)) N]]
  exact Matrix.posSemidef_self_mul_conjTranspose B

private lemma posSemidef_rescaledHermiteKernel {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (z : Fin r → ℝ) :
    (Matrix.of fun a b ↦ rescaledHermiteKernel N (z a) (z b)).PosSemidef := by
  simpa only [rescaledHermiteKernel_eq] using
    posSemidef_scaled_hermite_gram hN (fun a ↦ gueEdgeScale N (z a))

private lemma posSemidef_twoEdgeRescaled {N : ℕ} (hN : 1 ≤ N) (d : Fin 2 → ℕ)
    (z : Fin (∑ j : Fin 2, d j) → ℝ) :
    (Matrix.of fun a b ↦ twoEdgeRescaledEntry N d a b (z a) (z b)).PosSemidef := by
  let arg : Fin (∑ j : Fin 2, d j) → ℝ := fun a ↦
    if gapBlockIndex d a = 0 then -gueEdgeScale N (z a) else gueEdgeScale N (z a)
  rw [show (Matrix.of fun a b ↦ twoEdgeRescaledEntry N d a b (z a) (z b)) =
      Matrix.of fun a b ↦
        (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) * hermiteKernel N (arg a) (arg b) by
    ext a b; simp only [Matrix.of_apply]; dsimp only [twoEdgeRescaledEntry, arg]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases finTwo_eq_zero_or_one (gapBlockIndex d a) with ha | ha <;>
      rcases finTwo_eq_zero_or_one (gapBlockIndex d b) with hb | hb
    · simp only [ha, hb, ↓reduceIte, hermiteKernel_neg, rescaledHermiteKernel_eq]
    · simp only [ha, hb, zero_ne_one, h10, ↓reduceIte, rescaledHermiteKernelTwoEdge_def]
    · simp only [ha, hb, h10, ↓reduceIte, rescaledHermiteKernelTwoEdge_def, hermiteKernel_symm]
    · simp only [ha, hb, h10, ↓reduceIte, rescaledHermiteKernel_eq]]
  exact posSemidef_scaled_hermite_gram hN arg

private lemma summable_pi_fin_pow_div_factorial (p : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    Summable fun d : Fin p → ℕ ↦ ∏ j : Fin p, M ^ (d j) / ((d j).factorial : ℝ) := by
  induction p with
  | zero => exact Summable.of_finite
  | succ p ih =>
    have hprod : Summable fun q : ℕ × (Fin p → ℕ) ↦
        (M ^ q.1 / (q.1.factorial : ℝ)) * (∏ j : Fin p, M ^ (q.2 j) / ((q.2 j).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial M).mul_of_nonneg ih
        (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    exact (Fin.consEquiv (fun _ : Fin (p + 1) ↦ ℕ)).summable_iff.mp (hprod.congr fun q ↦ by
      simp only [Function.comp_apply, Fin.prod_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ])

private lemma tendsto_tsum_rescaled_kernel_series {p : ℕ} (u : Fin p → ℝ)
    (K_N : ℕ → (d : Fin p → ℕ) → Fin (∑ j, d j) → Fin (∑ j, d j) → ℝ → ℝ → ℝ)
    (K_lim : (d : Fin p → ℕ) → Fin (∑ j, d j) → Fin (∑ j, d j) → ℝ → ℝ → ℝ)
    (hK_cont : ∀ N d a b, Continuous fun z : Fin (∑ j, d j) → ℝ ↦ K_N N d a b (z a) (z b))
    (hK_pw : ∀ d a b x y, Tendsto (fun N ↦ K_N N d a b x y) atTop (𝓝 (K_lim d a b x y)))
    (hK_psd : ∀ N, 1 ≤ N → ∀ d (z : Fin (∑ j, d j) → ℝ),
      (Matrix.of fun a b ↦ K_N N d a b (z a) (z b)).PosSemidef)
    (hK_diag : ∀ N, 1 ≤ N → ∀ d (a : Fin (∑ j, d j)) (t : ℝ),
      K_N N d a a t t = rescaledHermiteKernel N t t) :
    Tendsto (fun N : ℕ ↦ ∑' d : Fin p → ℕ, (∏ j : Fin p, (-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)) *
      ∫ z : Fin (∑ j, d j) → ℝ,
        (∏ a : Fin (∑ j, d j), (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
        (Matrix.of fun a b ↦ K_N N d a b (z a) (z b)).det) atTop
      (𝓝 (∑' d : Fin p → ℕ, (∏ j : Fin p, (-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)) *
        ∫ z : Fin (∑ j, d j) → ℝ,
          (∏ a : Fin (∑ j, d j), (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
          (Matrix.of fun a b ↦ K_lim d a b (z a) (z b)).det)) := by
  let a₀ : ℝ := if hp : 0 < p then Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ u else 0
  have ha₀_le : ∀ j : Fin p, a₀ ≤ u j := fun j ↦ by
    have hp : 0 < p := Nat.zero_lt_of_lt j.isLt
    simp only [a₀, dite_true, hp]; exact Finset.inf'_le u (Finset.mem_univ j)
  obtain ⟨C, _, c, hc, N₁, hdiag⟩ := exists_exp_bound_rescaledHermiteKernel_diag a₀
  let g : ℝ → ℝ := fun t ↦ (Set.Ioi a₀).indicator (fun w ↦ C * Real.exp (-c * w)) t
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t
  set M : ℝ := ∫ t : ℝ, g t
  let integrand (K : (d : Fin p → ℕ) → Fin (∑ j, d j) → Fin (∑ j, d j) → ℝ → ℝ → ℝ)
      (d : Fin p → ℕ) (z : Fin (∑ j, d j) → ℝ) : ℝ :=
    (∏ a : Fin (∑ j, d j), (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
      (Matrix.of fun a b ↦ K d a b (z a) (z b)).det
  have hdom_entry : ∀ N ≥ max N₁ 1, ∀ (d : Fin p → ℕ) (z : Fin (∑ j, d j) → ℝ),
      0 ≤ integrand (K_N N) d z ∧ integrand (K_N N) d z ≤ ∏ a : Fin (∑ j, d j), g (z a) := by
    intro N hN d z
    have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
    have hNN₁ : N₁ ≤ N := (le_max_left N₁ 1).trans hN
    have hpos := hK_psd N hN1 d z
    refine ⟨mul_nonneg (Finset.prod_nonneg fun a _ ↦ by
      by_cases h : z a ∈ Set.Ioi (u (gapBlockIndex d a)) <;> simp [h]) hpos.det_nonneg, ?_⟩
    by_cases hall : ∀ a : Fin (∑ j, d j), z a ∈ Set.Ioi (u (gapBlockIndex d a))
    · dsimp only [integrand]
      rw [Finset.prod_eq_one (fun a _ ↦ Set.indicator_of_mem (hall a) _), one_mul]
      refine (det_le_prod_diag_of_posSemidef hpos).trans
        (Finset.prod_le_prod₀ (fun a _ ↦ ?_) fun a _ ↦ ?_)
      · have hza : a₀ < z a := lt_of_le_of_lt (ha₀_le (gapBlockIndex d a)) (hall a)
        simpa only [Matrix.of_apply, hK_diag N hN1 d a (z a)] using (hdiag N hNN₁ (z a) hza.le).1
      · have hza : a₀ < z a := lt_of_le_of_lt (ha₀_le (gapBlockIndex d a)) (hall a)
        dsimp only [g]; rw [Set.indicator_of_mem hza]
        simpa only [Matrix.of_apply, hK_diag N hN1 d a (z a)] using (hdiag N hNN₁ (z a) hza.le).2
    · push Not at hall; obtain ⟨a', ha'⟩ := hall
      dsimp only [integrand]
      rw [Finset.prod_eq_zero (Finset.mem_univ a') (Set.indicator_of_notMem ha' _), zero_mul]
      exact Finset.prod_nonneg fun a _ ↦ hg_nn (z a)
  have hF_meas : ∀ N d, AEStronglyMeasurable (integrand (K_N N) d) volume := fun N d ↦
    ((Finset.measurable_prod Finset.univ fun a _ ↦
      (measurable_const.indicator measurableSet_Ioi).comp
        (measurable_pi_apply a)).aestronglyMeasurable).mul
      (continuous_det_of_entries (K_N N d) (hK_cont N d)).aestronglyMeasurable
  have hdom_int : ∀ r : ℕ, Integrable (fun z : Fin r → ℝ ↦ ∏ a : Fin r, g (z a)) volume :=
    fun _ ↦ Integrable.fintype_prod_dep fun _ ↦ integrable_exp_indicator_Ioi hc a₀
  refine tendsto_tsum_of_dominated_convergence
    (summable_pi_fin_pow_div_factorial p M (integral_nonneg hg_nn))
    (fun d ↦ Tendsto.const_mul _ ?_) ?_
  · refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ ∏ a, g (z a)) (Eventually.of_forall fun N ↦ hF_meas N d) ?_ (hdom_int _)
      (.of_forall fun z ↦ Tendsto.const_mul _
        (tendsto_det_of_entries (fun N ↦ K_N N d) (K_lim d) (hK_pw d) z))
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom_entry N hN d z).1]; exact (hdom_entry N hN d z).2
  · filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN d
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    simp_rw [show ∀ j : Fin p, |(-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)| =
        1 / ((d j).factorial : ℝ) from fun j ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]]
    have hint_le : |∫ z, integrand (K_N N) d z| ≤ ∏ j : Fin p, M ^ (d j) := by
      rw [abs_of_nonneg (integral_nonneg fun z ↦ (hdom_entry N hN d z).1),
        Finset.prod_pow_eq_pow_sum]
      calc _ ≤ ∫ z, ∏ a, g (z a) := integral_mono ((hdom_int _).mono' (hF_meas N d)
              (.of_forall fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hdom_entry N hN d z).1]
                exact (hdom_entry N hN d z).2)) (hdom_int _) fun z ↦ (hdom_entry N hN d z).2
        _ = M ^ (∑ j : Fin p, d j) := by simpa only [Fintype.card_fin] using
              MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin (∑ j, d j)) g
    calc (∏ j : Fin p, 1 / ((d j).factorial : ℝ)) * _
        ≤ (∏ j : Fin p, 1 / ((d j).factorial : ℝ)) * (∏ j : Fin p, M ^ (d j)) :=
          mul_le_mul_of_nonneg_left hint_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ∏ j : Fin p, M ^ (d j) / ((d j).factorial : ℝ) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ one_div_mul_eq_div _ _

private def sumFinTwoEquiv (d : Fin 2 → ℕ) :
    Fin (d 0) ⊕ Fin (d 1) ≃ Fin (∑ j : Fin 2, d j) where
  toFun
    | Sum.inl i => finSigmaFinEquiv ⟨0, i⟩
    | Sum.inr j => finSigmaFinEquiv ⟨1, j⟩
  invFun a :=
    let p := finSigmaFinEquiv.symm a
    if h0 : p.1 = 0 then Sum.inl ⟨p.2.val, h0 ▸ p.2.isLt⟩
    else Sum.inr ⟨p.2.val, ((finTwo_eq_zero_or_one p.1).resolve_left h0) ▸ p.2.isLt⟩
  left_inv
    | Sum.inl i => by dsimp only; rw [finSigmaFinEquiv.symm_apply_apply]; rfl
    | Sum.inr j => by dsimp only; rw [finSigmaFinEquiv.symm_apply_apply]; rfl
  right_inv a := by
    dsimp only
    by_cases h0 : (finSigmaFinEquiv.symm a).1 = 0
    · simp only [h0, ↓reduceDIte]
      have hsig : (⟨0, ⟨(finSigmaFinEquiv.symm a).2.val,
          h0 ▸ (finSigmaFinEquiv.symm a).2.isLt⟩⟩ : (i : Fin 2) × Fin (d i)) =
          finSigmaFinEquiv.symm a :=
        Sigma.ext h0.symm ((Fin.heq_ext_iff (congrArg d h0.symm)).mpr rfl)
      rw [hsig, finSigmaFinEquiv.apply_symm_apply]
    · simp only [h0, ↓reduceDIte]
      have h1 : (finSigmaFinEquiv.symm a).1 = 1 := (finTwo_eq_zero_or_one _).resolve_left h0
      have hsig : (⟨1, ⟨(finSigmaFinEquiv.symm a).2.val,
          h1 ▸ (finSigmaFinEquiv.symm a).2.isLt⟩⟩ : (i : Fin 2) × Fin (d i)) =
          finSigmaFinEquiv.symm a :=
        Sigma.ext h1.symm ((Fin.heq_ext_iff (congrArg d h1.symm)).mpr rfl)
      rw [hsig, finSigmaFinEquiv.apply_symm_apply]

private lemma integral_Ioi_airyEdge_eq_fredholmTerm (k : ℕ) (s : ℝ) :
    ∫ x : Fin k → ℝ, (∏ i : Fin k, (Set.Ioi s).indicator (1 : ℝ → ℝ) (x i)) *
      (Matrix.of fun i j : Fin k ↦ airyEdgeKernel (x i) (x j)).det =
    airyEdgeFredholmTerm k s := by
  rw [airyEdgeFredholmTerm,
    ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)
  · rw [Set.indicator_of_mem hx, Finset.prod_eq_one fun i _ ↦
      Set.indicator_of_mem (hx i (Set.mem_univ i)) _, one_mul]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _), zero_mul]

private lemma integral_twoEdgeAiryEntry_det_eq (d : Fin 2 → ℕ) (u v : ℝ) :
    ∫ z : Fin (∑ j : Fin 2, d j) → ℝ,
      (∏ a : Fin (∑ j : Fin 2, d j),
        (Set.Ioi (if gapBlockIndex d a = 0 then u else v)).indicator (1 : ℝ → ℝ) (z a)) *
      (Matrix.of fun a b ↦ twoEdgeAiryEntry d a b (z a) (z b)).det =
    airyEdgeFredholmTerm (d 0) u * airyEdgeFredholmTerm (d 1) v := by
  let e := sumFinTwoEquiv d
  have he_inl : ∀ i : Fin (d 0), gapBlockIndex d (e (Sum.inl i)) = 0 := fun _ ↦ by
    simp [gapBlockIndex, e, sumFinTwoEquiv]
  have he_inr : ∀ j : Fin (d 1), gapBlockIndex d (e (Sum.inr j)) = 1 := fun _ ↦ by
    simp [gapBlockIndex, e, sumFinTwoEquiv]
  rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin (∑ j : Fin 2, d j) ↦ ℝ) e).integral_comp']
  have hreidx : ∀ w : Fin (d 0) ⊕ Fin (d 1) → ℝ,
      (∏ a : Fin (∑ j : Fin 2, d j),
        (Set.Ioi (if gapBlockIndex d a = 0 then u else v)).indicator (1 : ℝ → ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w a)) *
      (Matrix.of fun a b ↦ twoEdgeAiryEntry d a b
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w a)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w b)).det =
      ((∏ i : Fin (d 0), (Set.Ioi u).indicator (1 : ℝ → ℝ) (w (Sum.inl i))) *
        (Matrix.of fun i i' : Fin (d 0) ↦
          airyEdgeKernel (w (Sum.inl i)) (w (Sum.inl i'))).det) *
      ((∏ j : Fin (d 1), (Set.Ioi v).indicator (1 : ℝ → ℝ) (w (Sum.inr j))) *
        (Matrix.of fun j j' : Fin (d 1) ↦
          airyEdgeKernel (w (Sum.inr j)) (w (Sum.inr j'))).det) := by
    intro w
    have hcoord : ∀ s, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w (e s) = w s := fun s ↦ by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
    let M_sum : Matrix (Fin (d 0) ⊕ Fin (d 1)) (Fin (d 0) ⊕ Fin (d 1)) ℝ :=
      Matrix.of fun s₁ s₂ ↦ twoEdgeAiryEntry d (e s₁) (e s₂) (w s₁) (w s₂)
    have hreidx_eq : Matrix.reindex e e M_sum =
        Matrix.of fun a b ↦ twoEdgeAiryEntry d a b
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w a)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w b) := by
      ext a b; obtain ⟨s₁, rfl⟩ := e.surjective a; obtain ⟨s₂, rfl⟩ := e.surjective b
      simp [M_sum, Matrix.reindex_apply, hcoord]
    have hblocks : M_sum = Matrix.fromBlocks
        (Matrix.of fun i i' : Fin (d 0) ↦ airyEdgeKernel (w (Sum.inl i)) (w (Sum.inl i'))) 0 0
        (Matrix.of fun j j' : Fin (d 1) ↦ airyEdgeKernel (w (Sum.inr j)) (w (Sum.inr j'))) := by
      ext s₁ s₂; cases s₁ <;> cases s₂ <;> simp [M_sum, twoEdgeAiryEntry, he_inl, he_inr]
    have hprod1 : (∏ i : Fin (d 0),
        (Set.Ioi (if gapBlockIndex d (e (Sum.inl i)) = 0 then u else v)).indicator (1 : ℝ → ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w (e (Sum.inl i)))) =
        ∏ i : Fin (d 0), (Set.Ioi u).indicator (1 : ℝ → ℝ) (w (Sum.inl i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hcoord, he_inl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hprod2 : (∏ j : Fin (d 1),
        (Set.Ioi (if gapBlockIndex d (e (Sum.inr j)) = 0 then u else v)).indicator (1 : ℝ → ℝ)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w (e (Sum.inr j)))) =
        ∏ j : Fin (d 1), (Set.Ioi v).indicator (1 : ℝ → ℝ) (w (Sum.inr j)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [hcoord, he_inr, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type, hprod1, hprod2,
      ← hreidx_eq, Matrix.det_reindex_self, hblocks, Matrix.det_fromBlocks_zero₂₁]; ring
  simp_rw [hreidx]
  rw [← integral_Ioi_airyEdge_eq_fredholmTerm (d 0) u,
    ← integral_Ioi_airyEdge_eq_fredholmTerm (d 1) v, ← MeasureTheory.integral_prod_mul]
  exact (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (d 0) ⊕ Fin (d 1) ↦ ℝ)).integral_comp'
      (g := fun z : (Fin (d 0) → ℝ) × (Fin (d 1) → ℝ) ↦
        ((∏ i : Fin (d 0), (Set.Ioi u).indicator (1 : ℝ → ℝ) (z.1 i)) *
          (Matrix.of fun i i' : Fin (d 0) ↦ airyEdgeKernel (z.1 i) (z.1 i')).det) *
        ((∏ j : Fin (d 1), (Set.Ioi v).indicator (1 : ℝ → ℝ) (z.2 j)) *
          (Matrix.of fun j j' : Fin (d 1) ↦ airyEdgeKernel (z.2 j) (z.2 j')).det))

private lemma inv_scale_add_sqrt_eq_gueEdgeScale (N : ℕ) (w : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * w + Real.sqrt (2 * (N : ℝ)) =
      gueEdgeScale N w := by
  simp only [gueEdgeScale_eq, div_eq_mul_inv]; ring

private lemma gueEdgeScale_mem_Ioi_iff {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    gueEdgeScale N a ∈ Set.Ioi (gueEdgeScale N b) ↔ a ∈ Set.Ioi b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  simp only [Set.mem_Ioi, gueEdgeScale_eq]
  exact ⟨fun h ↦ (div_lt_div_iff_of_pos_right hσ_pos).mp (by linarith),
    fun h ↦ by have := div_lt_div_of_pos_right h hσ_pos; linarith⟩

private lemma scale_gueEdge_iff {N : ℕ} (hN : 1 ≤ N) (w t : ℝ) :
    (N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt ((N : ℝ) / 2))⁻¹ * t - 2) ≤ w ↔
      t ≤ gueEdgeScale N w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
  have h3 : Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt ((N : ℝ) / 2))⁻¹ := by
    have hs2 : Real.sqrt 2 * Real.sqrt ((N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_mul two_pos.le, mul_div_cancel₀ _ two_ne_zero]
    rw [← hrpow, ← hs2, mul_assoc, mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one, mul_comm (Real.sqrt 2)]
  have h4 : Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (2 * (N : ℝ)) =
      2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    have hs2 : Real.sqrt 2 * Real.sqrt (2 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hNpos.le]; ring)
    rw [mul_comm (Real.sqrt 2), mul_assoc, hs2, ← mul_assoc, ← hrpow]; ring
  simp only [gueEdgeScale_eq]
  rw [← sub_le_iff_le_add', le_div_iff₀' hσ_pos,
    show (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) * (t - Real.sqrt (2 * (N : ℝ))) =
      (N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt ((N : ℝ) / 2))⁻¹ * t - 2) by rw [mul_sub, h4, h3]; ring]

private lemma smul_det_gramKernel_hermite {N r : ℕ} (Φz : Fin r → ℝ) :
    ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ r *
      (gramKernelMatrix (gramKernel fun j : Fin N ↦ TauCeti.hermiteFunction j.val) Φz).det =
    (Matrix.of fun a b : Fin r ↦
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) * hermiteKernel N (Φz a) (Φz b)).det := by
  conv_lhs => arg 1; arg 2; rw [← Fintype.card_fin r]
  rw [← Matrix.det_smul]; congr 1; ext a b
  simp only [Matrix.smul_apply, gramKernelMatrix_apply, gramKernel_apply, Matrix.of_apply,
    smul_eq_mul, one_div]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ TauCeti.hermiteFunction j (Φz a) * TauCeti.hermiteFunction j (Φz b)) N,
    ← hermiteKernel_def]

private lemma gbeMeasure_two_zeroOcc_eq_tsum {N p : ℕ} (hN : 1 ≤ N)
    (I : Fin p → Set ℝ) [∀ j, DecidablePred (· ∈ I j)]
    (hIm : ∀ j : Fin p, MeasurableSet (I j))
    (hdisj : Pairwise fun j₁ j₂ : Fin p ↦ Disjoint (I j₁) (I j₂))
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E)
    (hpre : ((fun y : Fin N → ℝ ↦ fun i : Fin N ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i) ⁻¹' E) =
      {y : Fin N → ℝ | ∀ j : Fin p, (Finset.univ.filter fun i : Fin N ↦ y i ∈ I j).card = 0})
    (sgn : Fin p → ℝ) (hsgn : ∀ j : Fin p, sgn j = 1 ∨ sgn j = -1)
    (u : Fin p → ℝ) (K_N : (d : Fin p → ℕ) → Fin (∑ j, d j) → Fin (∑ j, d j) → ℝ → ℝ → ℝ)
    (hind_block : ∀ (d : Fin p → ℕ) (a : Fin (∑ j, d j)) (t : ℝ),
      (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (sgn (gapBlockIndex d a) *
        ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * t + Real.sqrt (2 * (N : ℝ)))) =
      (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) t)
    (hK_block : ∀ (d : Fin p → ℕ) (a b : Fin (∑ j, d j)) (za zb : ℝ),
      (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) * hermiteKernel N
        (sgn (gapBlockIndex d a) *
          ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * za + Real.sqrt (2 * (N : ℝ))))
        (sgn (gapBlockIndex d b) *
          ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * zb + Real.sqrt (2 * (N : ℝ)))) =
      K_N d a b za zb) :
    (gbeMeasure N 2).real E =
      ∑' d : Fin p → ℕ, (∏ j : Fin p, (-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)) *
        ∫ z : Fin (∑ j : Fin p, d j) → ℝ,
          (∏ a : Fin (∑ j : Fin p, d j),
            (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
          (Matrix.of fun a b ↦ K_N d a b (z a) (z b)).det := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gbeMeasure_two_real_eq_integral_detDensity N hN hE]
  obtain ⟨hL2, hortho⟩ := hermiteFunction_fin_orthonormal N
  change ∫ y : Fin N → ℝ, (((fun y : Fin N → ℝ ↦
      fun i : Fin N ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i) ⁻¹' E)).indicator
    (detDensity fun j : Fin N ↦ TauCeti.hermiteFunction j.val) y ∂volume = _
  rw [hpre, integral_indicator_occ_eq_tsum hL2 hortho (I := I) hIm hdisj (fun _ : Fin p ↦ 0)]
  refine tsum_congr fun d ↦ ?_
  rw [ite_eq_left (fun _ : Fin p ↦ Nat.zero_le _)]
  simp only [Nat.sub_zero, Nat.factorial_zero, one_mul]; congr 1
  let r := ∑ j : Fin p, d j; set σ : ℝ := (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹
  have hσ : 0 < σ := by positivity
  let diagEntry : Fin r → ℝ := fun a ↦ sgn (gapBlockIndex d a) * σ
  let shiftVec : Fin r → ℝ := fun a ↦ sgn (gapBlockIndex d a) * Real.sqrt (2 * (N : ℝ))
  have habs_prod : (∏ a : Fin r, |diagEntry a|) = σ ^ r := by
    simp_rw [show ∀ a : Fin r, |diagEntry a| = σ from fun a ↦ by
      rcases hsgn (gapBlockIndex d a) with h | h <;> simp [diagEntry, h, abs_of_pos hσ],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_comp_diag_affine diagEntry (fun a ↦
    mul_ne_zero (by rcases hsgn (gapBlockIndex d a) with h | h <;> simp [h]) hσ.ne')
    shiftVec, habs_prod, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  let Φz : Fin r → ℝ := fun a ↦ diagEntry a * z a + shiftVec a
  have hΦ_coord : ∀ a : Fin r,
      Φz a = sgn (gapBlockIndex d a) * (σ * z a + Real.sqrt (2 * (N : ℝ))) := fun a ↦ by
    dsimp only [Φz, diagEntry, shiftVec]; ring
  have hind_eq : (∏ a : Fin r, (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (Φz a)) =
      ∏ a : Fin r, (Set.Ioi (u (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a) :=
    Finset.prod_congr rfl fun a _ ↦ by rw [hΦ_coord a]; exact hind_block d a (z a)
  have hdet_eq : σ ^ r *
      (gramKernelMatrix (gramKernel fun j : Fin N ↦ TauCeti.hermiteFunction j.val) Φz).det =
      (Matrix.of fun a b ↦ K_N d a b (z a) (z b)).det := by
    rw [smul_det_gramKernel_hermite Φz]; congr 1; ext a b
    simp only [Matrix.of_apply]; rw [hΦ_coord a, hΦ_coord b]; exact hK_block d a b (z a) (z b)
  rw [← mul_assoc, mul_comm (σ ^ r), mul_assoc, hind_eq, hdet_eq]

private lemma gbeMeasure_two_twoEdge_eq_tsum {N : ℕ} (hN : 1 ≤ N) {u v : ℝ}
    (hsep : 0 < gueEdgeScale N u + gueEdgeScale N v) :
    (gbeMeasure N 2).real {x : Fin N → ℝ | -u ≤ gbeSoftEdgeMin N x ∧ gbeSoftEdgeMax N x ≤ v} =
      ∑' d : Fin 2 → ℕ,
        ((-1 : ℝ) ^ (d 0 + d 1) / (((d 0).factorial * (d 1).factorial : ℕ) : ℝ)) *
          ∫ z : Fin (∑ j : Fin 2, d j) → ℝ,
            (∏ a : Fin (∑ j : Fin 2, d j),
              (Set.Ioi (if gapBlockIndex d a = 0 then u else v)).indicator (1 : ℝ → ℝ) (z a)) *
            (Matrix.of fun a b ↦ twoEdgeRescaledEntry N d a b (z a) (z b)).det := by
  classical
  let I : Fin 2 → Set ℝ := ![Set.Iio (-gueEdgeScale N u), Set.Ioi (gueEdgeScale N v)]
  have hdisj : Pairwise fun j₁ j₂ : Fin 2 ↦ Disjoint (I j₁) (I j₂) := by
    intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · rw [Set.disjoint_left]; intro y hy1 hy2
      change y < -gueEdgeScale N u at hy1; change gueEdgeScale N v < y at hy2; linarith
    · rw [Set.disjoint_left]; intro y hy1 hy2
      change gueEdgeScale N v < y at hy1; change y < -gueEdgeScale N u at hy2; linarith
    · exact absurd rfl hne
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change (gbeMeasure N 2).real
    ({x : Fin N → ℝ | -u ≤ gbeSoftEdgeMin N x} ∩ {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v}) = _
  rw [gbeMeasure_two_zeroOcc_eq_tsum hN I
    (fun j ↦ by fin_cases j <;> simp [I, measurableSet_Iio, measurableSet_Ioi]) hdisj
    ((measurableSet_le measurable_const (measurable_gbeSoftEdgeMin N)).inter
      (measurableSet_le (measurable_gbeSoftEdgeMax N) measurable_const))
    (by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, le_gbeSoftEdgeMin_iff hN,
        gbeSoftEdgeMax_le_iff hN, Fin.forall_fin_two, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, I, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_Iio, Set.mem_Ioi, not_lt]
      refine and_congr (forall_congr' fun i ↦ ?_)
        (forall_congr' fun i ↦ scale_gueEdge_iff hN v (y i))
      have hup := scale_gueEdge_iff hN u (-y i)
      rw [show (N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt ((N : ℝ) / 2))⁻¹ * (-y i) - 2) =
        -((N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt ((N : ℝ) / 2))⁻¹ * y i + 2)) by ring] at hup
      exact ⟨fun h ↦ by have := hup.mp (by linarith); linarith,
        fun h ↦ by have := hup.mpr (by linarith); linarith⟩)
    (![-1, 1] : Fin 2 → ℝ) (fun j ↦ by fin_cases j <;> simp) (![u, v] : Fin 2 → ℝ)
    (fun d a b za zb ↦ twoEdgeRescaledEntry N d a b za zb) ?_ ?_]
  · refine tsum_congr fun d ↦ ?_
    simp_rw [show ∀ a : Fin (∑ j : Fin 2, d j),
        (![u, v] : Fin 2 → ℝ) (gapBlockIndex d a) = if gapBlockIndex d a = 0 then u else v from
      fun a ↦ by rcases finTwo_eq_zero_or_one (gapBlockIndex d a) with h | h <;> simp [h],
      Fin.prod_univ_two, pow_add, Nat.cast_mul]; ring
  · intro d a t
    rcases finTwo_eq_zero_or_one (gapBlockIndex d a) with ha | ha
    · simp only [ha, I, Matrix.cons_val_zero, neg_one_mul, inv_scale_add_sqrt_eq_gueEdgeScale]
      have hmem : -gueEdgeScale N t ∈ Set.Iio (-gueEdgeScale N u) ↔ t ∈ Set.Ioi u := by
        simpa only [Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff] using gueEdgeScale_mem_Ioi_iff hN t u
      by_cases hm : t ∈ Set.Ioi u
      · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm]; rfl
      · rw [Set.indicator_of_notMem (fun h ↦ hm (hmem.mp h)), Set.indicator_of_notMem hm]
    · simp only [ha, I, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul,
        inv_scale_add_sqrt_eq_gueEdgeScale]
      by_cases hm : t ∈ Set.Ioi v
      · rw [Set.indicator_of_mem ((gueEdgeScale_mem_Ioi_iff hN t v).mpr hm),
          Set.indicator_of_mem hm]; rfl
      · rw [Set.indicator_of_notMem (fun h ↦ hm ((gueEdgeScale_mem_Ioi_iff hN t v).mp h)),
          Set.indicator_of_notMem hm]
  · intro d a b za zb
    have hcoord : ∀ c : Fin (∑ j : Fin 2, d j), ∀ w : ℝ,
        (![-1, 1] : Fin 2 → ℝ) (gapBlockIndex d c) *
          ((Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * w + Real.sqrt (2 * (N : ℝ))) =
        if gapBlockIndex d c = 0 then -gueEdgeScale N w else gueEdgeScale N w := fun c w ↦ by
      rcases finTwo_eq_zero_or_one (gapBlockIndex d c) with hc | hc
      · simp only [hc, Matrix.cons_val_zero, neg_one_mul, ↓reduceIte,
          inv_scale_add_sqrt_eq_gueEdgeScale]
      · simp only [hc, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, one_ne_zero, ↓reduceIte,
          inv_scale_add_sqrt_eq_gueEdgeScale]
    rw [hcoord a za, hcoord b zb]; dsimp only [twoEdgeRescaledEntry]
    rcases finTwo_eq_zero_or_one (gapBlockIndex d a) with ha | ha <;>
      rcases finTwo_eq_zero_or_one (gapBlockIndex d b) with hb | hb
    · simp only [ha, hb, ↓reduceIte, hermiteKernel_neg, rescaledHermiteKernel_eq]
    · simp only [ha, hb, zero_ne_one, h10, ↓reduceIte, rescaledHermiteKernelTwoEdge_def]
    · simp only [ha, hb, h10, ↓reduceIte, rescaledHermiteKernelTwoEdge_def, hermiteKernel_symm]
    · simp only [ha, hb, h10, ↓reduceIte, rescaledHermiteKernel_eq]

private def piFinTwoNatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun d := (d 0, d 1)
  invFun p := ![p.1, p.2]
  left_inv d := by ext j; fin_cases j <;> simp
  right_inv p := by ext <;> simp

private lemma airyEdge_det_bounds (k : ℕ) (x : Fin k → ℝ) :
    0 ≤ (Matrix.of fun i j : Fin k ↦ airyEdgeKernel (x i) (x j)).det ∧
    (Matrix.of fun i j : Fin k ↦ airyEdgeKernel (x i) (x j)).det ≤
      ∏ i : Fin k, airyEdgeKernel (x i) (x i) := by
  have hlim_det := tendsto_det_of_entries
    (fun N _ _ u v ↦ rescaledHermiteKernel N u v) (fun _ _ u v ↦ airyEdgeKernel u v)
    (fun _ _ u v ↦ tendsto_rescaledHermiteKernel u v) x
  exact ⟨ge_of_tendsto hlim_det (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (posSemidef_rescaledHermiteKernel hN x).det_nonneg),
    le_of_tendsto_of_tendsto hlim_det
      (tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_rescaledHermiteKernel (x i) (x i)) (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact det_le_prod_diag_of_posSemidef (posSemidef_rescaledHermiteKernel hN x))⟩

private lemma summable_airyEdgeTWSeries (s : ℝ) :
    Summable fun k : ℕ ↦ ‖(-1 : ℝ) ^ k / (k.factorial : ℝ) * airyEdgeFredholmTerm k s‖ := by
  obtain ⟨Cs, _, cs, hcs, hKs⟩ := exists_exp_bound_airyEdgeKernel_diag s
  let gs : ℝ → ℝ := fun w ↦ (Set.Ioi s).indicator (fun t ↦ Cs * Real.exp (-cs * t)) w
  set Ms : ℝ := ∫ w : ℝ, gs w
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial Ms)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), airyEdgeFredholmTerm]
  have hbox : MeasurableSet (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [abs_of_nonneg (setIntegral_nonneg hbox fun x _ ↦ (airyEdge_det_bounds k x).1),
    ← integral_indicator hbox, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpw : ∀ x : Fin k → ℝ,
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)).indicator
        (fun y ↦ (Matrix.of fun i j : Fin k ↦ airyEdgeKernel (y i) (y j)).det) x ≤
      ∏ i : Fin k, gs (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)
    · rw [Set.indicator_of_mem hx]
      refine (airyEdge_det_bounds k x).2.trans
        (Finset.prod_le_prod₀ (fun i _ ↦ (hKs (x i) (hx i (Set.mem_univ i)).le).1) fun i _ ↦ ?_)
      dsimp only [gs]; rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      exact (hKs (x i) (hx i (Set.mem_univ i)).le).2
    · rw [Set.indicator_of_notMem hx]
      exact Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) (x i)
  have hdom_k : Integrable (fun x : Fin k → ℝ ↦ ∏ i : Fin k, gs (x i)) volume :=
    Integrable.fintype_prod_dep fun _ ↦ integrable_exp_indicator_Ioi hcs s
  calc _ ≤ ∫ x : Fin k → ℝ, ∏ i : Fin k, gs (x i) :=
        integral_mono (hdom_k.mono' ((continuous_det_of_entries (fun _ _ u v ↦ airyEdgeKernel u v)
          (fun i j ↦ continuous_airyEdgeKernel.comp ((continuous_apply i).prodMk
            (continuous_apply j) :
              Continuous fun x : Fin k → ℝ ↦ (x i, x j)))).aestronglyMeasurable.indicator hbox)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
              (fun y _ ↦ (airyEdge_det_bounds k y).1) x)]; exact hpw x)) hdom_k hpw
    _ = Ms ^ k := by simpa only [Fintype.card_fin] using
          MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin k) gs

private lemma tendsto_gbeMeasure_two_softEdgeMin_ge_and_max_le_series (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N 2).real
        {x : Fin N → ℝ | -u ≤ gbeSoftEdgeMin N x ∧ gbeSoftEdgeMax N x ≤ v})
      atTop (𝓝 (airyEdgeTWSeries u * airyEdgeTWSeries v)) := by
  obtain ⟨N₂, hN₂_one, hgap⟩ := exists_nat_two_edge_gap u v
  have hind : ∀ (d : Fin 2 → ℕ) (a : Fin (∑ j : Fin 2, d j)), (![u, v] : Fin 2 → ℝ)
      (gapBlockIndex d a) = if gapBlockIndex d a = 0 then u else v :=
    fun d a ↦ by rcases finTwo_eq_zero_or_one (gapBlockIndex d a) with h | h <;> simp [h]
  have htsum_lim := tendsto_tsum_rescaled_kernel_series (![u, v] : Fin 2 → ℝ)
    (fun N d ↦ twoEdgeRescaledEntry N d) (fun d ↦ twoEdgeAiryEntry d)
    (fun N d a b ↦ by
      dsimp only [twoEdgeRescaledEntry]; split_ifs
      · exact (continuous_rescaledHermiteKernel N).comp ((continuous_apply a).prodMk
          (continuous_apply b) : Continuous fun z : Fin (∑ j, d j) → ℝ ↦ (z a, z b))
      · exact (continuous_rescaledHermiteKernelTwoEdge N).comp ((continuous_apply a).prodMk
          (continuous_apply b) : Continuous fun z : Fin (∑ j, d j) → ℝ ↦ (z a, z b))
      · exact (continuous_rescaledHermiteKernelTwoEdge N).comp ((continuous_apply b).prodMk
          (continuous_apply a) : Continuous fun z : Fin (∑ j, d j) → ℝ ↦ (z b, z a)))
    (fun d a b x y ↦ by
      dsimp only [twoEdgeRescaledEntry, twoEdgeAiryEntry]; split_ifs
      · exact tendsto_rescaledHermiteKernel x y
      · exact tendsto_rescaledHermiteKernelTwoEdge x y
      · exact tendsto_rescaledHermiteKernelTwoEdge y x)
    (fun _ hN d z ↦ posSemidef_twoEdgeRescaled hN d z)
    (fun N _ d a t ↦ by simp [twoEdgeRescaledEntry])
  rw [show (∑' d : Fin 2 → ℕ, (∏ j : Fin 2, (-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)) *
      ∫ z : Fin (∑ j : Fin 2, d j) → ℝ, (∏ a : Fin (∑ j : Fin 2, d j),
        (Set.Ioi ((![u, v] : Fin 2 → ℝ) (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
        (Matrix.of fun a b ↦ twoEdgeAiryEntry d a b (z a) (z b)).det) =
      airyEdgeTWSeries u * airyEdgeTWSeries v by
    simp_rw [hind, Fin.prod_univ_two, integral_twoEdgeAiryEntry_det_eq _ u v]
    refine (tsum_congr fun d ↦ ?_).trans ((piFinTwoNatEquiv.tsum_eq (fun p : ℕ × ℕ ↦
      ((-1 : ℝ) ^ p.1 / (p.1.factorial : ℝ) * airyEdgeFredholmTerm p.1 u) *
      ((-1 : ℝ) ^ p.2 / (p.2.factorial : ℝ) * airyEdgeFredholmTerm p.2 v))).trans
      (tsum_mul_tsum_of_summable_norm (summable_airyEdgeTWSeries u)
        (summable_airyEdgeTWSeries v)).symm)
    dsimp only [piFinTwoNatEquiv, Equiv.coe_fn_mk]; ring] at htsum_lim
  refine htsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop N₂] with N hN
  have hN1 : 1 ≤ N := hN₂_one.trans hN
  rw [gbeMeasure_two_twoEdge_eq_tsum hN1 (lt_of_lt_of_le (Real.sqrt_pos.mpr
    (by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; positivity)) (hgap N hN u le_rfl v le_rfl))]
  refine tsum_congr fun d ↦ ?_; simp_rw [hind, Fin.prod_univ_two, pow_add, Nat.cast_mul]; ring

private lemma airyEdgeFunc_eq_airyAi (u : ℝ) : airyEdgeFunc u = Real.airyAi u := by
  have h1 : airyEdgeFunc u = (2 * Real.pi)⁻¹ * (∫ w : ℝ, Complex.exp
      (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)))).re :=
    rfl
  rw [h1, tw_ai_eq_contourInt₁ one_pos u]; simp_rw [tw_aiContourInt_def₁]
  congr 4; ext w; congr 2; push_cast; ring

private lemma airyEdgeKernel_eq_re_airyKernel (u v : ℝ) :
    airyEdgeKernel u v = (airyKernel (u : ℂ) (v : ℂ)).re := by
  have h1 : airyEdgeKernel u v =
      ∫ w in Set.Ioi (0 : ℝ), airyEdgeFunc (u + w) * airyEdgeFunc (v + w) := rfl
  rw [h1, tw_re_aiKer_eq_int_Ioi₁ u v]; simp_rw [airyEdgeFunc_eq_airyAi]

private lemma airyEdgeTWSeries_eq_airyFredholmSeries (s : ℝ) :
    airyEdgeTWSeries s = airyFredholmSeries s := by
  rw [airyEdgeTWSeries, airyFredholmSeries_def]; refine tsum_congr fun k ↦ ?_
  simp only [airyEdgeFredholmTerm, airyEdgeKernel_eq_re_airyKernel]

/-- **Unconditional single-edge Tracy--Widom `F₂` convergence for GUE (`β = 2`)** under standard
Lean axioms: `(gbeMeasure N 2).real {x | gbeSoftEdgeMax N x ≤ v} → airyFredholmSeries v`. -/
theorem tendsto_gbeMeasure_two_softEdgeMax (v : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N 2).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v})
      atTop (𝓝 (airyFredholmSeries v)) := by
  classical
  have htsum_lim := tendsto_tsum_rescaled_kernel_series (![v] : Fin 1 → ℝ)
    (fun N _ _ _ x y ↦ rescaledHermiteKernel N x y) (fun _ _ _ x y ↦ airyEdgeKernel x y)
    (fun N d a b ↦ (continuous_rescaledHermiteKernel N).comp ((continuous_apply a).prodMk
      (continuous_apply b) : Continuous fun z : Fin (∑ j, d j) → ℝ ↦ (z a, z b)))
    (fun _ _ _ x y ↦ tendsto_rescaledHermiteKernel x y)
    (fun _ hN _ z ↦ posSemidef_rescaledHermiteKernel hN z) (fun _ _ _ _ _ ↦ rfl)
  rw [show (∑' d : Fin 1 → ℕ, (∏ j : Fin 1, (-1 : ℝ) ^ (d j) / ((d j).factorial : ℝ)) *
      ∫ z : Fin (∑ j : Fin 1, d j) → ℝ,
        (∏ a : Fin (∑ j : Fin 1, d j),
          (Set.Ioi ((![v] : Fin 1 → ℝ) (gapBlockIndex d a))).indicator (1 : ℝ → ℝ) (z a)) *
        (Matrix.of fun a b ↦ airyEdgeKernel (z a) (z b)).det) = airyFredholmSeries v by
    rw [← airyEdgeTWSeries_eq_airyFredholmSeries v, airyEdgeTWSeries, ← (Equiv.piUnique
      (fun _ : Fin 1 ↦ ℕ)).tsum_eq
      (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyEdgeFredholmTerm k v)]
    refine tsum_congr fun d ↦ ?_
    simp only [Equiv.piUnique_apply, Fin.prod_univ_one,
      Subsingleton.elim (gapBlockIndex d _) 0, Matrix.cons_val_zero]; congr 1
    let e0 : Fin (d 0) ≃ Fin (∑ j : Fin 1, d j) := (finCongr (Fin.sum_univ_one d)).symm
    rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (∑ j : Fin 1, d j) ↦ ℝ) e0).integral_comp',
      ← integral_Ioi_airyEdge_eq_fredholmTerm (d default) v]
    refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only
    have hcoord_w : ∀ i : Fin (d 0), MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e0 w (e0 i) = w i :=
      fun i ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [← Equiv.prod_comp e0, Finset.prod_congr rfl (fun i _ ↦ by rw [hcoord_w])]; congr 1]
    at htsum_lim
  refine htsum_lim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  let I₁ : Fin 1 → Set ℝ := ![Set.Ioi (gueEdgeScale N v)]
  refine (gbeMeasure_two_zeroOcc_eq_tsum hN I₁ (fun j ↦ by fin_cases j; exact measurableSet_Ioi)
    (fun j₁ j₂ hne ↦ by fin_cases j₁; fin_cases j₂; exact absurd rfl hne)
    (measurableSet_le (measurable_gbeSoftEdgeMax N) measurable_const)
    (by ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, gbeSoftEdgeMax_le_iff hN,
          Fin.forall_fin_one, Matrix.cons_val_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, I₁, Set.mem_Ioi, not_lt]
        exact forall_congr' fun i ↦ scale_gueEdge_iff hN v (y i))
    (![1] : Fin 1 → ℝ) (fun j ↦ by fin_cases j; simp) (![v] : Fin 1 → ℝ)
    (fun _ _ _ za zb ↦ rescaledHermiteKernel N za zb) ?_ ?_).symm
  · intro d a t; simp only [Subsingleton.elim (gapBlockIndex d a) 0, I₁, Matrix.cons_val_zero,
      one_mul, inv_scale_add_sqrt_eq_gueEdgeScale]
    by_cases hm : t ∈ Set.Ioi v
    · rw [Set.indicator_of_mem ((gueEdgeScale_mem_Ioi_iff hN t v).mpr hm),
        Set.indicator_of_mem hm]; rfl
    · rw [Set.indicator_of_notMem (fun h ↦ hm ((gueEdgeScale_mem_Ioi_iff hN t v).mp h)),
        Set.indicator_of_notMem hm]
  · intro d a b za zb; simp only [Subsingleton.elim (gapBlockIndex d a) 0,
      Subsingleton.elim (gapBlockIndex d b) 0, Matrix.cons_val_zero, one_mul,
      rescaledHermiteKernel_eq, inv_scale_add_sqrt_eq_gueEdgeScale]

/-- Joint soft-edge limit law for the Hermitian GUE (`β = 2`):
`P(-u ≤ min_edge ≤ max_edge ≤ v) → F₂(u) F₂(v)` as `N → ∞`. -/
theorem tendsto_gbeMeasure_two_softEdgeMin_ge_and_max_le (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N 2).real
        {x : Fin N → ℝ | -u ≤ gbeSoftEdgeMin N x ∧ gbeSoftEdgeMax N x ≤ v})
      atTop (𝓝 (airyFredholmSeries u * airyFredholmSeries v)) := by
  have h := tendsto_gbeMeasure_two_softEdgeMin_ge_and_max_le_series u v
  rwa [airyEdgeTWSeries_eq_airyFredholmSeries u, airyEdgeTWSeries_eq_airyFredholmSeries v] at h

private lemma measureReal_softEdgeMax_le_partition (N : ℕ) (β v : ℝ)
    [IsFiniteMeasure (gbeMeasure N β)] (P Q : ℝ → Prop)
    (hPQ : ∀ t : ℝ, P t ↔ ¬ Q t) (hQm : MeasurableSet {t : ℝ | Q t}) :
    (gbeMeasure N β).real {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v} =
      (gbeMeasure N β).real {x : Fin N → ℝ | P (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v} +
        (gbeMeasure N β).real
          {x : Fin N → ℝ | Q (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v} := by
  have hunion : {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v} =
      {x : Fin N → ℝ | P (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v} ∪
        {x : Fin N → ℝ | Q (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, hPQ]
    exact ⟨fun hv ↦ (em (Q (gbeSoftEdgeMin N x))).symm.imp (fun h ↦ ⟨h, hv⟩) (fun h ↦ ⟨h, hv⟩),
      by rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv⟩
  have hdisj : Disjoint {x : Fin N → ℝ | P (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v}
      {x : Fin N → ℝ | Q (gbeSoftEdgeMin N x) ∧ gbeSoftEdgeMax N x ≤ v} :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ (hPQ _).mp h1.1 h2.1
  rw [hunion, measureReal_union hdisj ((hQm.preimage (measurable_gbeSoftEdgeMin N)).inter
    (measurableSet_le (measurable_gbeSoftEdgeMax N) measurable_const))]

/-- **Unconditional asymptotic independence of extreme eigenvalues for GUE (`β = 2`)**:
for all `u, v ∈ ℝ`, the joint CDF of the soft-edge rescaled minimum and maximum eigenvalues of
`gbeMeasure N 2` converges to the product of their marginal CDFs. -/
theorem gue_extreme_eigenvalue_independence : GbeExtremeEigenvalueIndependence 2 := by
  intro u v
  have hprob : ∀ᶠ N : ℕ in atTop, IsProbabilityMeasure (gbeMeasure N 2) :=
    (eventually_ge_atTop 1).mono fun _ hN ↦ isProbabilityMeasure_gbeMeasure hN two_pos
  have hmin_le := tendsto_gbeMeasure_softEdgeMin_le two_pos continuous_airyFredholmSeries
    tendsto_gbeMeasure_two_softEdgeMax u
  have hjoint_gt := tendsto_probReal_gt_of_ge_tendsto (Ω := fun N ↦ Fin N → ℝ)
    (G := fun z ↦ airyFredholmSeries (-z) * airyFredholmSeries v) hprob
    (fun N x ↦ gbeSoftEdgeMin N x) (fun N ↦ {x : Fin N → ℝ | gbeSoftEdgeMax N x ≤ v})
    ((continuous_airyFredholmSeries.comp continuous_neg).mul continuous_const)
    (fun z ↦ by simpa only [Set.mem_ofPred_eq, neg_neg] using
      tendsto_gbeMeasure_two_softEdgeMin_ge_and_max_le (-z) v) u
  simp only [Set.mem_ofPred_eq] at hjoint_gt
  have hjoint_le : Tendsto (fun N : ℕ ↦
        (gbeMeasure N 2).real {x : Fin N → ℝ | gbeSoftEdgeMin N x ≤ u ∧ gbeSoftEdgeMax N x ≤ v})
      atTop (𝓝 ((1 - airyFredholmSeries (-u)) * airyFredholmSeries v)) := by
    have hdiff := (tendsto_gbeMeasure_two_softEdgeMax v).sub hjoint_gt
    rw [show airyFredholmSeries v - airyFredholmSeries (-u) * airyFredholmSeries v =
        (1 - airyFredholmSeries (-u)) * airyFredholmSeries v by ring] at hdiff
    refine hdiff.congr' (hprob.mono fun N _ ↦ ?_)
    rw [measureReal_softEdgeMax_le_partition N 2 v (· ≤ u) (u < ·)
      (fun _ ↦ not_lt.symm) measurableSet_Ioi]; ring
  simpa only [sub_self] using hjoint_le.sub (hmin_le.mul (tendsto_gbeMeasure_two_softEdgeMax v))

end GueAsymptoticIndependence

/-! ### 6. Spectral-Radius Tracy--Widom Convergence (`F(x)²` Law) -/

section SpectralRadius

private lemma max_abs_event_eq_twoEdge {N : ℕ} (hN : 0 < N) (x : ℝ) :
    {y : Fin N → ℝ |
      (if h : 0 < N then (N : ℝ) ^ ((2 : ℝ) / 3) *
        (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) - 2) else 0) ≤ x} =
    {y : Fin N → ℝ | -x ≤ gbeSoftEdgeMin N y ∧ gbeSoftEdgeMax N y ≤ x} := by
  have hpow : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  ext y; simp only [Set.mem_ofPred_eq, le_gbeSoftEdgeMin_iff hN, gbeSoftEdgeMax_le_iff hN]
  split_ifs
  have hcoord : ∀ i : Fin N, (N : ℝ) ^ ((2 : ℝ) / 3) * (|y i| - 2) ≤ x ↔
      -x ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (y i + 2) ∧ (N : ℝ) ^ ((2 : ℝ) / 3) * (y i - 2) ≤ x := by
    intro i; rw [← le_div_iff₀' hpow, ← div_le_iff₀' hpow, ← le_div_iff₀' hpow, sub_le_iff_le_add,
      abs_le, neg_div]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← forall_and]; simp_rw [← hcoord]
  refine ⟨fun h i ↦ (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)) 2)
      hpow.le).trans h, fun hall ↦ ?_⟩
  rw [← le_div_iff₀' hpow, sub_le_iff_le_add]
  exact Finset.sup'_le _ _ fun i _ ↦ sub_le_iff_le_add.mp ((le_div_iff₀' hpow).mpr (hall i))

/-- **Spectral-radius Tracy--Widom convergence under extreme-eigenvalue independence**:
for `0 < β` and any continuous CDF `F`, if `GbeExtremeEigenvalueIndependence β` holds and
the soft-edge maximum converges in distribution to `F`, then the soft-edge rescaled spectral
radius `N^{2/3} (max_i |y_i| - 2)` converges in distribution to `F(x)²`. -/
theorem tendsto_gbeMeasure_max_abs_of_indep {β : ℝ} (hβ : 0 < β) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hindep : GbeExtremeEigenvalueIndependence β)
    (hmax : ∀ x : ℝ, Tendsto (fun N : ℕ ↦
      (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMax N y ≤ x}) atTop (𝓝 (F x)))
    (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N β).real {y : Fin N → ℝ |
        (if hN : 0 < N then (N : ℝ) ^ ((2 : ℝ) / 3) *
          (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) - 2) else 0) ≤ x})
      atTop (𝓝 (F x ^ 2)) := by
  have hprob : ∀ᶠ N : ℕ in atTop, IsProbabilityMeasure (gbeMeasure N β) :=
    (eventually_ge_atTop 1).mono fun _ hN ↦ isProbabilityMeasure_gbeMeasure hN hβ
  have hmin_le := tendsto_gbeMeasure_softEdgeMin_le hβ hF_cont hmax
  have hjoint_le : ∀ z : ℝ,
      Tendsto (fun N : ℕ ↦
          (gbeMeasure N β).real {y : Fin N → ℝ | gbeSoftEdgeMin N y ≤ z ∧ gbeSoftEdgeMax N y ≤ x})
        atTop (𝓝 ((1 - F (-z)) * F x)) := fun z ↦ by
    simpa only [zero_add, sub_add_cancel] using (hindep z x).add ((hmin_le z).mul (hmax x))
  have hjoint_lt := tendsto_probReal_lt_of_le_tendsto (Ω := fun N ↦ Fin N → ℝ)
    (G := fun z ↦ (1 - F (-z)) * F x) hprob
    (fun N y ↦ gbeSoftEdgeMin N y) (fun N ↦ {y : Fin N → ℝ | gbeSoftEdgeMax N y ≤ x})
    ((continuous_const.sub (hF_cont.comp continuous_neg)).mul continuous_const)
    (fun z ↦ by simpa only [Set.mem_ofPred_eq] using hjoint_le z) (-x)
  simp only [Set.mem_ofPred_eq, neg_neg] at hjoint_lt
  have htwo_edge : Tendsto (fun N : ℕ ↦
        (gbeMeasure N β).real {y : Fin N → ℝ | -x ≤ gbeSoftEdgeMin N y ∧ gbeSoftEdgeMax N y ≤ x})
      atTop (𝓝 (F x ^ 2)) := by
    have hdiff := (hmax x).sub hjoint_lt
    rw [show F x - (1 - F x) * F x = F x ^ 2 by ring] at hdiff
    refine hdiff.congr' (hprob.mono fun N _ ↦ ?_)
    rw [measureReal_softEdgeMax_le_partition N β x (· < -x) (-x ≤ ·)
      (fun _ ↦ lt_iff_not_ge) measurableSet_Ici]; ring
  exact htwo_edge.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
    congrArg _ (max_abs_event_eq_twoEdge hN x).symm)

/-- **Unconditional `F₂(x)²` spectral-radius limit law for GUE (`β = 2`)**:
the soft-edge rescaled spectral radius `N^{2/3} (max_i |y_i| - 2)` converges in distribution
to `(airyFredholmSeries x) ^ 2` (the squared Tracy--Widom GUE CDF). -/
theorem tendsto_gbeMeasure_two_max_abs (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (gbeMeasure N 2).real {y : Fin N → ℝ | (if hN : 0 < N then (N : ℝ) ^
        ((2 : ℝ) / 3) * (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) - 2) else 0)
        ≤ x}) atTop (𝓝 (airyFredholmSeries x ^ 2)) :=
  tendsto_gbeMeasure_max_abs_of_indep two_pos continuous_airyFredholmSeries
    gue_extreme_eigenvalue_independence tendsto_gbeMeasure_two_softEdgeMax x

end SpectralRadius

end ProbabilityTheory
