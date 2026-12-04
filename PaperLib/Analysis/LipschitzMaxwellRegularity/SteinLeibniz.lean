module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinFractional
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sobolev Jet Algebra, Weak Multi-Index Leibniz Rule, and Fractional Product Rule

This module provides algebraic closure and derivative peeling for real $H^m(\Omega)$ Sobolev jets
and Gagliardo seminorms, together with the weak multi-index Leibniz rule and fractional Gagliardo
product rule for $C_c^\infty(\mathbb{R}^3)$ multipliers.

## Main declarations

* `MeasureTheory.epigraph3_eq_verticalCoord`, `MeasureTheory.HasRealSobolevJetOn.zero`,
  `MeasureTheory.HasRealSobolevJetOn.finsetSum`, `MeasureTheory.HasRealSobolevJetOn.deriv_jet`,
  `MeasureTheory.memLp_finset_sum_fun`, `MeasureTheory.lpNorm_finset_sum_le`,
  `MeasureTheory.lintegral_finset_sum_ae`, `MeasureTheory.multiIndexPartialDeriv_zero_fun`,
  `MeasureTheory.lintegral_enorm_sq_eq_lpNorm_sq`,
  `MeasureTheory.lintegral_enorm_sq_le_of_lpNorm_sum`,
  `MeasureTheory.gagliardoSqIntegral_zero`, `MeasureTheory.gagliardoSqIntegral_smul`,
  `MeasureTheory.aemeasurable_gagliardoDiffQuotient_sq`,
  `MeasureTheory.gagliardoSqIntegral_finsetSum_le`: algebraic closure, derivative peeling, and
  $L^2$/Gagliardo sum bounds for real Sobolev jets.
* `MeasureTheory.exists_steinPeel_mIdx`, `MeasureTheory.exists_leibniz_jet_mul_smooth`,
  `MeasureTheory.gagliardoSqIntegral_mul_smooth_le`: weak multi-index Leibniz rule and fractional
  Gagliardo product rule for $C_c^\infty(\mathbb{R}^3)$ multipliers.
-/

public section

noncomputable section

namespace MeasureTheory

section SteinLeibnizRules

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Part 1: Epigraph, Sobolev Jet, and Gagliardo Algebra -/

/-- Exact identification of `epigraph3 φ` with the vertical-coordinate graph inequality used in
`BoundaryGraphChart.MatchesCylinder`. -/
theorem epigraph3_eq_verticalCoord (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    epigraph3 φ = {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y} := by
  ext y
  simp [epigraph3_def]

/-- Zero function carries the zero real $H^m(\Omega)$ Sobolev jet on any set `Ω`. -/
theorem HasRealSobolevJetOn.zero (Ω : Set Euclid3) (m : ℕ) :
    HasRealSobolevJetOn Ω m 0 (fun _ ↦ 0) :=
  hasRealSobolevJetOn_iff.mpr
    ⟨fun α ↦ ⟨hasMultiIndexWeakDeriv_zero_fun Ω α.1, MemLp.zero⟩, EventuallyEq.rfl⟩

/-- Finite sums of real $H^m(\Omega)$ Sobolev jets form a real $H^m(\Omega)$ Sobolev jet. -/
theorem HasRealSobolevJetOn.finsetSum {ι : Type*} (s : Finset ι) {Ω : Set Euclid3} {m : ℕ}
    {u : ι → Euclid3 → ℝ} {U : ι → multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : ∀ i ∈ s, HasRealSobolevJetOn Ω m (u i) (U i)) :
    HasRealSobolevJetOn Ω m (fun x ↦ ∑ i ∈ s, u i x) (fun α x ↦ ∑ i ∈ s, U i α x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasRealSobolevJetOn.zero Ω m
  | insert a s ha ih =>
    have hsum_u : (fun x ↦ ∑ i ∈ insert a s, u i x) = u a + fun x ↦ ∑ i ∈ s, u i x := by
      ext x; simp [Finset.sum_insert ha]
    have hsum_U : (fun α x ↦ ∑ i ∈ insert a s, U i α x) =
        fun α ↦ U a α + fun x ↦ ∑ i ∈ s, U i α x := by
      ext α x; simp [Finset.sum_insert ha]
    rw [hsum_u, hsum_U]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any weak derivative `U β` of order `|β|` inside an $H^m(\Omega)$ jet carries a real
$H^k(\Omega)$ jet whenever `|β| + k ≤ m`. -/
theorem HasRealSobolevJetOn.deriv_jet {Ω : Set Euclid3} {m k : ℕ}
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω m u U) (β : multiIndicesLe 3 m)
    (hβk : multiIndexAbs β.1 + k ≤ m) :
    HasRealSobolevJetOn Ω k (U β)
      (fun γ ↦ U ⟨β.1 + γ.1, mem_multiIndicesLe.mpr
        (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp γ.2; omega)⟩) := by
  obtain ⟨hall, _⟩ := hasRealSobolevJetOn_iff.mp h
  refine hasRealSobolevJetOn_iff.mpr ⟨fun γ ↦ ⟨?_, (hall _).2⟩, ?_⟩
  · let βγ : multiIndicesLe 3 m := ⟨β.1 + γ.1, mem_multiIndicesLe.mpr
      (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp γ.2; omega)⟩
    refine ⟨(hall β).1.2.1, (hall βγ).1.2.1, fun φ hφ ↦ ?_⟩
    have hψ : IsSmoothCompactSupportedOn Ω (multiIndexPartialDeriv γ.1 φ) :=
      hφ.multiIndexPartialDeriv γ.1
    have h1 := (hall β).1.2.2 (multiIndexPartialDeriv γ.1 φ) hψ
    have h2 := (hall βγ).1.2.2 φ hφ
    have hcomp : multiIndexPartialDeriv β.1 (multiIndexPartialDeriv γ.1 φ) =
        multiIndexPartialDeriv (β.1 + γ.1) φ :=
      (multiIndexPartialDeriv_add β.1 γ.1 hφ.2.1).symm
    rw [hcomp] at h1
    have h3 : (-1 : ℝ) ^ multiIndexAbs β.1 *
          ∫ x in Ω, U β x * multiIndexPartialDeriv γ.1 φ x =
        (-1 : ℝ) ^ multiIndexAbs β.1 *
          ((-1 : ℝ) ^ multiIndexAbs γ.1 * ∫ x in Ω, U βγ x * φ x) := by
      rw [← h1, h2]
      dsimp only [βγ]
      have hpow : (-1 : ℝ) ^ multiIndexAbs (β.1 + γ.1) =
          (-1 : ℝ) ^ multiIndexAbs β.1 * (-1 : ℝ) ^ multiIndexAbs γ.1 := by
        rw [multiIndexAbs_add, pow_add]
      rw [hpow, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h3
  · refine EventuallyEq.of_eq (funext fun x ↦ ?_)
    have hidx : (⟨β.1 + (0 : Fin 3 → ℕ), mem_multiIndicesLe.mpr (by
        rw [multiIndexAbs_add, multiIndexAbs_zero, add_zero]
        exact mem_multiIndicesLe.mp β.2)⟩ : multiIndicesLe 3 m) = β := by
      ext i; simp
    rw [hidx]

/-- Every multi-index partial derivative of the constant zero function vanishes. -/
theorem multiIndexPartialDeriv_zero_fun (α : Fin 3 → ℕ) (x : Euclid3) :
    multiIndexPartialDeriv α (fun _ ↦ (0 : ℝ)) x = 0 := by
  rcases Nat.eq_zero_or_pos (multiIndexAbs α) with h0 | hpos
  · have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ multiIndexAbs α :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h0i : (0 : Fin 3 → ℕ) i = 0 := rfl
      omega
    rw [hα0, multiIndexPartialDeriv_zero]
  · exact multiIndexPartialDeriv_const_eq_zero hpos 0 x

/-- Finite sums of $L^2(\mu)$ functions are in $L^2(\mu)$. -/
theorem memLp_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure Euclid3}
    {f : ι → Euclid3 → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MemLp.zero : MemLp (0 : Euclid3 → ℝ) 2 μ)
  | cons a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons, Pi.add_apply]
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Triangle inequality for `lpNorm` of a finite sum of $L^2(\mu)$ functions. -/
theorem lpNorm_finset_sum_le {ι : Type*} (s : Finset ι) {μ : Measure Euclid3}
    {f : ι → Euclid3 → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, lpNorm (f i) 2 μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons, Pi.add_apply]
    rw [heq, Finset.sum_cons]
    exact (lpNorm_add_le (hf a (Finset.mem_cons_self a s)) one_le_two).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Finite sums of integrable real-valued functions are integrable. -/
private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Finite-sum linearity of Bochner integrals for integrable real-valued functions. -/
theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Finite-sum linearity of Lebesgue integrals for a.e. measurable `ℝ≥0∞`-valued functions. -/
theorem lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons]
    rw [heq, Finset.sum_cons, lintegral_add_left' (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Conversion between `∫⁻ ‖f‖ₑ ^ 2` and `ENNReal.ofReal (lpNorm f 2 μ ^ 2)`. -/
theorem lintegral_enorm_sq_eq_lpNorm_sq {μ : Measure Euclid3} {f : Euclid3 → ℝ}
    (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (lpNorm f 2 μ ^ 2) := by
  have heq : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2, ← ENNReal.rpow_mul]; norm_num
  rw [← heq, ENNReal.rpow_two, ← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

/-- Pointwise $L^2$-norm squaring from an `lpNorm` finite-sum bound. -/
theorem lintegral_enorm_sq_le_of_lpNorm_sum {ι : Type*} [Fintype ι]
    {μ ν : Measure Euclid3} {f : Euclid3 → ℝ} {g : ι → Euclid3 → ℝ} {C : ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 ν)
    (hle : lpNorm f 2 μ ≤ C * ∑ i : ι, lpNorm (g i) 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
        ∑ i : ι, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ∂ν := by
  have hsq : lpNorm f 2 μ ^ 2 ≤
      C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by
    have hcs : (∑ i : ι, lpNorm (g i) 2 ν) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun i ↦ lpNorm (g i) 2 ν)
    calc lpNorm f 2 μ ^ 2 ≤ (C * ∑ i : ι, lpNorm (g i) 2 ν) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg hle 2
      _ = C ^ 2 * (∑ i : ι, lpNorm (g i) 2 ν) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2 := by ring
  rw [lintegral_enorm_sq_eq_lpNorm_sq hf]
  calc ENNReal.ofReal (lpNorm f 2 μ ^ 2)
      ≤ ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, lpNorm (g i) 2 ν ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
          ∑ i : ι, ENNReal.ofReal (lpNorm (g i) 2 ν ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    _ = ENNReal.ofReal (C ^ 2 * (Fintype.card ι : ℝ)) *
          ∑ i : ι, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ∂ν := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ (lintegral_enorm_sq_eq_lpNorm_sq (hg i)).symm

/-- Continuous compactly supported functions on $\mathbb{R}^3$ are globally bounded. -/
private lemma exists_sup_bound_cs {f : Euclid3 → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) : ∃ K ≥ 0, ∀ x : Euclid3, |f x| ≤ K := by
  obtain ⟨C, hC⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hcs.norm
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : ‖f x‖ ≤ C := hC ⟨x, rfl⟩
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

/-- Zero Gagliardo square integral. -/
theorem gagliardoSqIntegral_zero (σ : ℝ) (Ω : Set Euclid3) :
    gagliardoSqIntegral σ Ω 0 = 0 := by
  rw [← gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral, gagliardoSeminorm_zero 3 σ zero_lt_two]
  norm_num

/-- Scaling law for `gagliardoSqIntegral`. -/
theorem gagliardoSqIntegral_smul (σ : ℝ) (Ω : Set Euclid3) (c : ℝ) (u : Euclid3 → ℝ) :
    gagliardoSqIntegral σ Ω (fun x ↦ c * u x) =
      ENNReal.ofReal (c ^ 2) * gagliardoSqIntegral σ Ω u := by
  rw [gagliardoSqIntegral_apply, gagliardoSqIntegral_apply,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q ↦ ?_
  rw [enorm_gagliardoDiffQuotient_rpow_two, enorm_gagliardoDiffQuotient_rpow_two]
  have hsub : c * u q.1 - c * u q.2 = c * (u q.1 - u q.2) := by ring
  have hc2 : ‖c‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [hsub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hc2,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- Almost-everywhere measurability of the squared Gagliardo difference quotient on the product
measure. -/
theorem aemeasurable_gagliardoDiffQuotient_sq (σ : ℝ) (Ω : Set Euclid3)
    {u : Euclid3 → ℝ} (hu : AEMeasurable u (volume.restrict Ω)) :
    AEMeasurable (fun q : Euclid3 × Euclid3 ↦ ‖gagliardoDiffQuotient 3 σ 2 u q‖ₑ ^ (2 : ℝ))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have heq : gagliardoDiffQuotient 3 σ 2 u =
      fun q ↦ (u q.1 - u q.2) / ‖q.1 - q.2‖ ^ (((3 : ℝ) + σ * 2) / 2) :=
    funext fun q ↦ by simp [gagliardoDiffQuotient_apply]
  rw [heq]
  have hsub : AEMeasurable (fun q : Euclid3 × Euclid3 ↦ u q.1 - u q.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hdq : AEMeasurable (fun q : Euclid3 × Euclid3 ↦
        (u q.1 - u q.2) / ‖q.1 - q.2‖ ^ (((3 : ℝ) + σ * 2) / 2))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    refine hsub.div ?_
    have h1 : Measurable (fun q : Euclid3 × Euclid3 ↦ ‖q.1 - q.2‖) :=
      (continuous_fst.sub continuous_snd).norm.measurable
    exact (h1.pow_const _).aemeasurable
  exact (hdq.eNorm).pow_const (2 : ℝ)

/-- Finite-sum Cauchy--Schwarz bound for `gagliardoSqIntegral`. -/
theorem gagliardoSqIntegral_finsetSum_le {ι : Type*} (s : Finset ι) (σ : ℝ) (Ω : Set Euclid3)
    {u : ι → Euclid3 → ℝ} (hu : ∀ i ∈ s, AEMeasurable (u i) (volume.restrict Ω)) :
    gagliardoSqIntegral σ Ω (fun x ↦ ∑ i ∈ s, u i x) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, gagliardoSqIntegral σ Ω (u i) := by
  simp_rw [gagliardoSqIntegral_apply]
  rw [← lintegral_finset_sum_ae s
    (fun i hi ↦ aemeasurable_gagliardoDiffQuotient_sq σ Ω (hu i hi)),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top s.card)]
  refine lintegral_mono fun q ↦ ?_
  have hsum_dq : gagliardoDiffQuotient 3 σ 2 (fun x ↦ ∑ i ∈ s, u i x) q =
      ∑ i ∈ s, gagliardoDiffQuotient 3 σ 2 (u i) q := by
    simp only [gagliardoDiffQuotient_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [hsum_dq]
  have hpt : (∑ i ∈ s, gagliardoDiffQuotient 3 σ 2 (u i) q) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (gagliardoDiffQuotient 3 σ 2 (u i) q) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hconv : ∀ r : ℝ, ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg r) (by norm_num),
      Real.rpow_two, sq_abs]
  simp only [hconv]
  calc ENNReal.ofReal ((∑ i ∈ s, gagliardoDiffQuotient 3 σ 2 (u i) q) ^ 2)
      ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, (gagliardoDiffQuotient 3 σ 2 (u i) q) ^ 2) :=
        ENNReal.ofReal_le_ofReal hpt
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ENNReal.ofReal ((gagliardoDiffQuotient 3 σ 2 (u i) q) ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]

/-! ### Part 2: Weak Multi-Index Leibniz Rule and Fractional Product Rule -/

/-- Peeling one unit multi-index from any multi-index of positive order. -/
theorem exists_steinPeel_mIdx {k : ℕ} {α : Fin 3 → ℕ} (hα : multiIndexAbs α = k + 1) :
    ∃ (j : Fin 3) (α' : Fin 3 → ℕ), α = α' + unitMultiIndex j ∧ multiIndexAbs α' = k := by
  have hex : ∃ j : Fin 3, 0 < α j := by
    by_contra h
    push Not at h
    have hz : multiIndexAbs α = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
    omega
  obtain ⟨j, hj⟩ := hex
  let α' : Fin 3 → ℕ := Function.update α j (α j - 1)
  have hα_eq : α = α' + unitMultiIndex j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp only [α', Pi.add_apply, Function.update_self, unitMultiIndex_self]; omega
    · simp only [α', Pi.add_apply, Function.update_of_ne hi, unitMultiIndex_of_ne hi, add_zero]
  have hα'_abs : multiIndexAbs α' = k := by
    have h1 := multiIndexAbs_add α' (unitMultiIndex j)
    rw [← hα_eq, multiIndexAbs_unitMultiIndex] at h1
    omega
  exact ⟨j, α', hα_eq, hα'_abs⟩

/-- Dual smooth multi-index Leibniz expansion for testing weak derivatives against `ρ * ∂^α φ`. -/
private lemma exists_leibniz_dual_coeffs (ρ : Euclid3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ∀ (k : ℕ) (α : Fin 3 → ℕ) (hα : multiIndexAbs α = k),
      ∃ c : multiIndicesLe 3 k → Euclid3 → ℝ,
        (∀ β, ContDiff ℝ ∞ (c β)) ∧
        (∀ β, tsupport (c β) ⊆ tsupport ρ) ∧
        c ⟨α, mem_multiIndicesLe.mpr hα.le⟩ = ρ ∧
        (∀ β : multiIndicesLe 3 k, multiIndexAbs β.1 = k → β.1 ≠ α → c β = 0) ∧
        ∀ (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → ∀ x : Euclid3,
          ρ x * multiIndexPartialDeriv α φ x =
            ∑ β : multiIndicesLe 3 k,
              (-1 : ℝ) ^ (k - multiIndexAbs β.1) *
                multiIndexPartialDeriv β.1 (fun y ↦ c β y * φ y) x := by
  intro k
  induction k with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ ∑ j : Fin 3, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have : multiIndexAbs α = ∑ j : Fin 3, α j := rfl
      have h0i : (0 : Fin 3 → ℕ) i = 0 := rfl
      omega
    refine ⟨fun _ ↦ ρ, fun _ ↦ hρ, fun _ ↦ Subset.rfl, rfl, fun β _ hne ↦ ?_, fun φ _ x ↦ ?_⟩
    · exfalso; apply hne
      ext i
      have hle : β.1 i ≤ multiIndexAbs β.1 :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hβ0 := mem_multiIndicesLe.mp β.2
      have h0i : (0 : Fin 3 → ℕ) i = 0 := rfl
      rw [hα0]; omega
    · have huniv : (Finset.univ : Finset (multiIndicesLe 3 0)) = {⟨0, by simp⟩} := by
        ext β; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i
        have hle : β.1 i ≤ multiIndexAbs β.1 :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hβ0 := mem_multiIndicesLe.mp β.2
        simp only [Pi.zero_apply]
        omega
      rw [huniv, Finset.sum_singleton, hα0]
      simp [multiIndexPartialDeriv_zero]
  | succ k ih =>
    intro α hα
    obtain ⟨i, α', hα_eq, hα'_abs⟩ := exists_steinPeel_mIdx hα
    obtain ⟨c', hc'_cd, hc'_ts, hc'_top, hc'_zero, hc'_id⟩ := ih α' hα'_abs
    have hdec_le : ∀ (γ : multiIndicesLe 3 (k + 1)), 0 < γ.1 i →
        multiIndexAbs (Function.update γ.1 i (γ.1 i - 1)) ≤ k := fun γ hgi ↦ by
      have hadd : Function.update γ.1 i (γ.1 i - 1) + unitMultiIndex i = γ.1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, Function.update_self, unitMultiIndex_self]; omega
        · simp only [Pi.add_apply, Function.update_of_ne hj, unitMultiIndex_of_ne hj, add_zero]
      have h1 := multiIndexAbs_add (Function.update γ.1 i (γ.1 i - 1)) (unitMultiIndex i)
      rw [hadd, multiIndexAbs_unitMultiIndex] at h1
      have hγ := mem_multiIndicesLe.mp γ.2
      omega
    let c1 : multiIndicesLe 3 (k + 1) → Euclid3 → ℝ := fun γ ↦
      if h : 0 < γ.1 i then
        c' ⟨Function.update γ.1 i (γ.1 i - 1), mem_multiIndicesLe.mpr (hdec_le γ h)⟩
      else 0
    let c2 : multiIndicesLe 3 (k + 1) → Euclid3 → ℝ := fun γ ↦
      if h : multiIndexAbs γ.1 ≤ k then
        partialDerivReal i (c' ⟨γ.1, mem_multiIndicesLe.mpr h⟩)
      else 0
    let c : multiIndicesLe 3 (k + 1) → Euclid3 → ℝ := fun γ x ↦ c1 γ x + c2 γ x
    have hc1_cd : ∀ γ, ContDiff ℝ ∞ (c1 γ) := fun γ ↦ by
      dsimp only [c1]; split_ifs with h
      · exact hc'_cd _
      · exact contDiff_const
    have hc2_cd : ∀ γ, ContDiff ℝ ∞ (c2 γ) := fun γ ↦ by
      dsimp only [c2]; split_ifs with h
      · exact contDiff_partialDerivReal i (hc'_cd _)
      · exact contDiff_const
    have hc_cd : ∀ γ, ContDiff ℝ ∞ (c γ) := fun γ ↦ (hc1_cd γ).add (hc2_cd γ)
    have hc_ts : ∀ γ, tsupport (c γ) ⊆ tsupport ρ := fun γ ↦ by
      refine (tsupport_add (f := c1 γ) (g := c2 γ)).trans (union_subset ?_ ?_)
      · dsimp only [c1]; split_ifs with h
        · exact hc'_ts _
        · simp
      · dsimp only [c2]; split_ifs with h
        · exact (tsupport_partialDerivReal_subset i _).trans (hc'_ts _)
        · simp
    have hc_top : c ⟨α, mem_multiIndicesLe.mpr hα.le⟩ = ρ := by
      have hαi : 0 < α i := by rw [hα_eq, Pi.add_apply, unitMultiIndex_self]; omega
      have hnotk : ¬ multiIndexAbs α ≤ k := by omega
      have hupd : Function.update α i (α i - 1) = α' := by
        ext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, hα_eq, Pi.add_apply, unitMultiIndex_self]
          omega
        · simp only [Function.update_of_ne hj, hα_eq, Pi.add_apply, unitMultiIndex_of_ne hj,
            add_zero]
      ext x
      simp only [c, c1, c2, hαi, ↓reduceDIte, hnotk, Pi.zero_apply, add_zero]
      have hsub : (⟨Function.update α i (α i - 1),
          mem_multiIndicesLe.mpr (hdec_le ⟨α, mem_multiIndicesLe.mpr hα.le⟩ hαi)⟩ :
          multiIndicesLe 3 k) = ⟨α', mem_multiIndicesLe.mpr hα'_abs.le⟩ := Subtype.ext hupd
      rw [hsub, hc'_top]
    have hc_zero : ∀ γ : multiIndicesLe 3 (k + 1), multiIndexAbs γ.1 = k + 1 → γ.1 ≠ α →
        c γ = 0 := by
      intro γ hγk hne
      have hnotk : ¬ multiIndexAbs γ.1 ≤ k := by omega
      ext x
      simp only [c, c1, c2, hnotk, ↓reduceDIte, Pi.zero_apply, add_zero]
      split_ifs with hγi
      · let β' : multiIndicesLe 3 k :=
          ⟨Function.update γ.1 i (γ.1 i - 1), mem_multiIndicesLe.mpr (hdec_le γ hγi)⟩
        have hadd : β'.1 + unitMultiIndex i = γ.1 := by
          ext j
          by_cases hj : j = i
          · subst hj; simp only [β', Pi.add_apply, Function.update_self, unitMultiIndex_self]; omega
          · simp only [β', Pi.add_apply, Function.update_of_ne hj, unitMultiIndex_of_ne hj,
              add_zero]
        have hβ'k : multiIndexAbs β'.1 = k := by
          have h1 := multiIndexAbs_add β'.1 (unitMultiIndex i)
          rw [hadd, multiIndexAbs_unitMultiIndex, hγk] at h1; omega
        have hβ'ne : β'.1 ≠ α' := fun heq ↦ hne (by rw [← hadd, heq, hα_eq])
        rw [hc'_zero β' hβ'k hβ'ne, Pi.zero_apply]
      · rfl
    refine ⟨c, hc_cd, hc_ts, hc_top, hc_zero, fun φ hφ x ↦ ?_⟩
    have hstep_lhs : ρ x * multiIndexPartialDeriv α φ x =
        ∑ β' : multiIndicesLe 3 k, (-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
          (multiIndexPartialDeriv (β'.1 + unitMultiIndex i) (fun y ↦ c' β' y * φ y) x -
           multiIndexPartialDeriv β'.1 (fun y ↦ partialDerivReal i (c' β') y * φ y) x) := by
      have hα_pd : multiIndexPartialDeriv α φ x =
          multiIndexPartialDeriv α' (partialDerivReal i φ) x := by
        rw [hα_eq, congrFun (multiIndexPartialDeriv_add α' (unitMultiIndex i) hφ) x,
          multiIndexPartialDeriv_unitMultiIndex]
      rw [hα_pd, hc'_id (partialDerivReal i φ) (contDiff_partialDerivReal i hφ) x]
      refine Finset.sum_congr rfl fun β' _ ↦ ?_
      congr 1
      have hprod : (fun y ↦ c' β' y * partialDerivReal i φ y) =
          fun y ↦ partialDerivReal i (fun z ↦ c' β' z * φ z) y +
            (-1 : ℝ) * (partialDerivReal i (c' β') y * φ y) := by
        ext y
        have h1 := partialDerivReal_mul_on isOpen_univ (hc'_cd β').contDiffOn hφ.contDiffOn i
          (mem_univ y)
        linarith
      rw [hprod, multiIndexPartialDeriv_add_fun_on isOpen_univ β'.1
          (contDiff_partialDerivReal i ((hc'_cd β').mul hφ)).contDiffOn
          (contDiff_const.mul ((contDiff_partialDerivReal i (hc'_cd β')).mul hφ)).contDiffOn
          (mem_univ x),
        multiIndexPartialDeriv_const_mul_on isOpen_univ β'.1 (-1 : ℝ)
          ((contDiff_partialDerivReal i (hc'_cd β')).mul hφ).contDiffOn (mem_univ x),
        ← multiIndexPartialDeriv_unitMultiIndex i (fun z ↦ c' β' z * φ z),
        multiIndexPartialDeriv_add β'.1 (unitMultiIndex i) ((hc'_cd β').mul hφ)]
      ring
    have hsplit_rhs : ∑ γ : multiIndicesLe 3 (k + 1),
          (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
            multiIndexPartialDeriv γ.1 (fun y ↦ c γ y * φ y) x =
        (∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
            multiIndexPartialDeriv γ.1 (fun y ↦ c1 γ y * φ y) x) +
        (∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
            multiIndexPartialDeriv γ.1 (fun y ↦ c2 γ y * φ y) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hf : (fun y ↦ c γ y * φ y) = fun y ↦ c1 γ y * φ y + c2 γ y * φ y := by
        ext y; dsimp only [c]; ring
      rw [hf, multiIndexPartialDeriv_add_fun_on isOpen_univ γ.1
        ((hc1_cd γ).mul hφ).contDiffOn ((hc2_cd γ).mul hφ).contDiffOn (mem_univ x), mul_add]
    have hsum1 : ∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
          multiIndexPartialDeriv γ.1 (fun y ↦ c1 γ y * φ y) x =
        ∑ β' : multiIndicesLe 3 k, (-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
          multiIndexPartialDeriv (β'.1 + unitMultiIndex i) (fun y ↦ c' β' y * φ y) x := by
      have hfilt1 : ∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
            multiIndexPartialDeriv γ.1 (fun y ↦ c1 γ y * φ y) x =
          ∑ γ ∈ Finset.univ.filter (fun γ : multiIndicesLe 3 (k + 1) ↦ 0 < γ.1 i),
            (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
              multiIndexPartialDeriv γ.1 (fun y ↦ c1 γ y * φ y) x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun γ _ hnot ↦ ?_
        have h0 : ¬ 0 < γ.1 i := by simpa using hnot
        have hzero_fn : (fun y ↦ c1 γ y * φ y) = fun _ ↦ 0 := by ext y; simp [c1, h0]
        rw [hzero_fn, multiIndexPartialDeriv_zero_fun, mul_zero]
      rw [hfilt1]
      symm
      refine Finset.sum_nbij'
        (fun β' : multiIndicesLe 3 k ↦ (⟨β'.1 + unitMultiIndex i, mem_multiIndicesLe.mpr
          (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
              have := mem_multiIndicesLe.mp β'.2; omega)⟩ : multiIndicesLe 3 (k + 1)))
        (fun γ : multiIndicesLe 3 (k + 1) ↦
          if h : 0 < γ.1 i then
            ⟨Function.update γ.1 i (γ.1 i - 1), mem_multiIndicesLe.mpr (hdec_le γ h)⟩
          else ⟨0, by simp⟩)
        (fun β' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [Pi.add_apply, unitMultiIndex_self]; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun β' _ ↦ ?_) (fun γ hγ ↦ ?_) (fun β' _ ↦ ?_)
      · have hpos : 0 < (β'.1 + unitMultiIndex i) i := by
          simp only [Pi.add_apply, unitMultiIndex_self]; omega
        simp only [hpos, ↓reduceDIte]
        ext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Pi.add_apply, unitMultiIndex_self]; omega
        · simp only [Function.update_of_ne hj, Pi.add_apply, unitMultiIndex_of_ne hj, add_zero]
      · have hγi : 0 < γ.1 i := (Finset.mem_filter.mp hγ).2
        simp only [hγi, ↓reduceDIte]
        ext j
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, Function.update_self, unitMultiIndex_self]; omega
        · simp only [Pi.add_apply, Function.update_of_ne hj, unitMultiIndex_of_ne hj, add_zero]
      · have hpos : 0 < (β'.1 + unitMultiIndex i) i := by
          simp only [Pi.add_apply, unitMultiIndex_self]; omega
        have hupd : Function.update (β'.1 + unitMultiIndex i) i
            ((β'.1 + unitMultiIndex i) i - 1) = β'.1 := by
          ext j
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self, Pi.add_apply, unitMultiIndex_self]; omega
          · simp only [Function.update_of_ne hj, Pi.add_apply, unitMultiIndex_of_ne hj, add_zero]
        have habs : k + 1 - multiIndexAbs (β'.1 + unitMultiIndex i) = k - multiIndexAbs β'.1 := by
          rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
        simp only [habs, c1, hpos, ↓reduceDIte]
        have hsub : (⟨Function.update (β'.1 + unitMultiIndex i) i
            ((β'.1 + unitMultiIndex i) i - 1),
            mem_multiIndicesLe.mpr (by rw [hupd]; exact mem_multiIndicesLe.mp β'.2)⟩ :
            multiIndicesLe 3 k) = β' :=
          Subtype.ext hupd
        rw [hsub]
    have hsum2 : ∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
          multiIndexPartialDeriv γ.1 (fun y ↦ c2 γ y * φ y) x =
        -∑ β' : multiIndicesLe 3 k, (-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
          multiIndexPartialDeriv β'.1 (fun y ↦ partialDerivReal i (c' β') y * φ y) x := by
      have hfilt : ∑ γ : multiIndicesLe 3 (k + 1), (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
            multiIndexPartialDeriv γ.1 (fun y ↦ c2 γ y * φ y) x =
          ∑ γ ∈ Finset.univ.filter (fun γ : multiIndicesLe 3 (k + 1) ↦ multiIndexAbs γ.1 ≤ k),
            (-1 : ℝ) ^ (k + 1 - multiIndexAbs γ.1) *
              multiIndexPartialDeriv γ.1 (fun y ↦ c2 γ y * φ y) x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun γ _ hnot ↦ ?_
        have hgt : ¬ multiIndexAbs γ.1 ≤ k := by simpa using hnot
        have hzero_fn : (fun y ↦ c2 γ y * φ y) = fun _ ↦ 0 := by ext y; simp [c2, hgt]
        rw [hzero_fn, multiIndexPartialDeriv_zero_fun, mul_zero]
      rw [hfilt, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun γ ↦ if h : multiIndexAbs γ.1 ≤ k then
          ⟨γ.1, mem_multiIndicesLe.mpr h⟩ else ⟨0, by simp⟩)
        (fun β' ↦ ⟨β'.1, mem_multiIndicesLe.mpr
          ((mem_multiIndicesLe.mp β'.2).trans (Nat.le_succ k))⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun β' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_multiIndicesLe.mp β'.2⟩)
        (fun γ hγ ↦ by
          have hle : multiIndexAbs γ.1 ≤ k := (Finset.mem_filter.mp hγ).2
          simp [hle])
        (fun β' _ ↦ by simp [mem_multiIndicesLe.mp β'.2])
        (fun γ hγ ↦ ?_)
      have hle : multiIndexAbs γ.1 ≤ k := (Finset.mem_filter.mp hγ).2
      simp only [c2, hle, ↓reduceDIte]
      have hpow : k + 1 - multiIndexAbs γ.1 = (k - multiIndexAbs γ.1) + 1 := by omega
      rw [hpow, pow_succ]; ring
    have hmul : ∑ β' : multiIndicesLe 3 k, (-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
          (multiIndexPartialDeriv (β'.1 + unitMultiIndex i) (fun y ↦ c' β' y * φ y) x -
           multiIndexPartialDeriv β'.1 (fun y ↦ partialDerivReal i (c' β') y * φ y) x) =
        ∑ β' : multiIndicesLe 3 k,
          ((-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
            multiIndexPartialDeriv (β'.1 + unitMultiIndex i) (fun y ↦ c' β' y * φ y) x -
           (-1 : ℝ) ^ (k - multiIndexAbs β'.1) *
            multiIndexPartialDeriv β'.1 (fun y ↦ partialDerivReal i (c' β') y * φ y) x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    rw [hstep_lhs, hsplit_rhs, hsum1, hsum2, hmul, Finset.sum_sub_distrib, sub_eq_add_neg]

/-- Weak multi-index Leibniz rule for multiplying any real $H^m(\Omega)$ Sobolev jet by a
$C_c^\infty(\mathbb{R}^3)$ multiplier `ρ`, with smooth compactly supported coefficients
independent of `Ω, u, U`. -/
theorem exists_leibniz_jet_mul_smooth (ρ : Euclid3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρ_cs : HasCompactSupport ρ) (m : ℕ) :
    ∃ (c : multiIndicesLe 3 m → multiIndicesLe 3 m → Euclid3 → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ α β, ContDiff ℝ ∞ (c α β) ∧ HasCompactSupport (c α β) ∧ tsupport (c α β) ⊆ tsupport ρ) ∧
      (∀ α, c α α = ρ) ∧
      (∀ α β, multiIndexAbs α.1 ≤ multiIndexAbs β.1 → β ≠ α → c α β = 0) ∧
      ∀ (Ω : Set Euclid3) (u : Euclid3 → ℝ) (U : multiIndicesLe 3 m → Euclid3 → ℝ),
        HasRealSobolevJetOn Ω m u U →
        HasRealSobolevJetOn Ω m (fun x ↦ ρ x * u x)
          (fun α x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) ∧
        ∀ α : multiIndicesLe 3 m,
          lpNorm (fun x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) 2 (volume.restrict Ω) ≤
            C * ∑ β : multiIndicesLe 3 m, lpNorm (U β) 2 (volume.restrict Ω) := by
  have hex : ∀ α : multiIndicesLe 3 m,
      ∃ cα : multiIndicesLe 3 (multiIndexAbs α.1) → Euclid3 → ℝ,
        (∀ β, ContDiff ℝ ∞ (cα β)) ∧
        (∀ β, tsupport (cα β) ⊆ tsupport ρ) ∧
        cα ⟨α.1, mem_multiIndicesLe.mpr le_rfl⟩ = ρ ∧
        (∀ β : multiIndicesLe 3 (multiIndexAbs α.1),
          multiIndexAbs β.1 = multiIndexAbs α.1 → β.1 ≠ α.1 → cα β = 0) ∧
        ∀ (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → ∀ x : Euclid3,
          ρ x * multiIndexPartialDeriv α.1 φ x =
            ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
              (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
                multiIndexPartialDeriv β.1 (fun y ↦ cα β y * φ y) x :=
    fun α ↦ exists_leibniz_dual_coeffs ρ hρ (multiIndexAbs α.1) α.1 rfl
  let c0 : (α : multiIndicesLe 3 m) → multiIndicesLe 3 (multiIndexAbs α.1) → Euclid3 → ℝ :=
    fun α ↦ Classical.choose (hex α)
  have hc0_spec : ∀ α, (∀ β, ContDiff ℝ ∞ (c0 α β)) ∧
      (∀ β, tsupport (c0 α β) ⊆ tsupport ρ) ∧
      c0 α ⟨α.1, mem_multiIndicesLe.mpr le_rfl⟩ = ρ ∧
      (∀ β : multiIndicesLe 3 (multiIndexAbs α.1),
        multiIndexAbs β.1 = multiIndexAbs α.1 → β.1 ≠ α.1 → c0 α β = 0) ∧
      ∀ (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → ∀ x : Euclid3,
        ρ x * multiIndexPartialDeriv α.1 φ x =
          ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
            (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
              multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x :=
    fun α ↦ Classical.choose_spec (hex α)
  let c : multiIndicesLe 3 m → multiIndicesLe 3 m → Euclid3 → ℝ := fun α β ↦
    if h : multiIndexAbs β.1 ≤ multiIndexAbs α.1 then
      c0 α ⟨β.1, mem_multiIndicesLe.mpr h⟩
    else 0
  have hc_props : ∀ α β, ContDiff ℝ ∞ (c α β) ∧ HasCompactSupport (c α β) ∧
      tsupport (c α β) ⊆ tsupport ρ := by
    intro α β
    dsimp only [c]
    split_ifs with h
    · have hts := (hc0_spec α).2.1 ⟨β.1, mem_multiIndicesLe.mpr h⟩
      exact ⟨(hc0_spec α).1 _,
        HasCompactSupport.of_support_subset_isCompact hρ_cs ((subset_tsupport _).trans hts), hts⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  have hc_diag : ∀ α, c α α = ρ := fun α ↦ by
    dsimp only [c]; simp only [le_rfl, ↓reduceDIte]; exact (hc0_spec α).2.2.1
  have hc_above : ∀ α β, multiIndexAbs α.1 ≤ multiIndexAbs β.1 → β ≠ α → c α β = 0 := by
    intro α β hle hne
    dsimp only [c]
    split_ifs with h
    · exact (hc0_spec α).2.2.2.1 ⟨β.1, mem_multiIndicesLe.mpr h⟩ (le_antisymm h hle)
        (fun heq ↦ hne (Subtype.ext heq))
    · rfl
  have hbd_ex : ∀ α β, ∃ K ≥ 0, ∀ x : Euclid3, |c α β x| ≤ K := fun α β ↦
    exists_sup_bound_cs (hc_props α β).1.continuous (hc_props α β).2.1
  let C : ℝ := ∑ α : multiIndicesLe 3 m, ∑ β : multiIndicesLe 3 m, Classical.choose (hbd_ex α β)
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ (Classical.choose_spec (hbd_ex α β)).1
  have hc_le : ∀ α β x, |c α β x| ≤ C := fun α β x ↦ by
    have h1 : |c α β x| ≤ Classical.choose (hbd_ex α β) := (Classical.choose_spec (hbd_ex α β)).2 x
    have h2 : Classical.choose (hbd_ex α β) ≤
        ∑ β' : multiIndicesLe 3 m, Classical.choose (hbd_ex α β') :=
      Finset.single_le_sum (fun β' _ ↦ (Classical.choose_spec (hbd_ex α β')).1) (Finset.mem_univ β)
    have h3 : ∑ β' : multiIndicesLe 3 m, Classical.choose (hbd_ex α β') ≤ C :=
      Finset.single_le_sum (fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦
        (Classical.choose_spec (hbd_ex α' β')).1) (Finset.mem_univ α)
    linarith
  refine ⟨c, C, hC_nn, hc_props, hc_diag, hc_above, fun Ω u U hjet ↦ ?_⟩
  obtain ⟨hjet_all, hjet_ae⟩ := hasRealSobolevJetOn_iff.mp hjet
  have hmul_lp : ∀ {f g : Euclid3 → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      MemLp g 2 (volume.restrict Ω) →
      (∀ x, |f x| ≤ C) →
      MemLp (fun x ↦ f x * g x) 2 (volume.restrict Ω) ∧
      lpNorm (fun x ↦ f x * g x) 2 (volume.restrict Ω) ≤
        C * lpNorm g 2 (volume.restrict Ω) := by
    intro f g hf _ hg hfC
    have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x) (volume.restrict Ω) :=
      hf.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
    have hdom : ∀ᵐ x ∂volume.restrict Ω, ‖f x * g x‖ ≤ ‖C • g x‖ :=
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hC_nn]
        exact mul_le_mul_of_nonneg_right (hfC x) (abs_nonneg _)
    have hmem : MemLp (fun x ↦ f x * g x) 2 (volume.restrict Ω) :=
      (hg.const_smul C).mono hmeas hdom
    have hle : lpNorm (fun x ↦ f x * g x) 2 (volume.restrict Ω) ≤
        C * lpNorm g 2 (volume.restrict Ω) := by
      have he : eLpNorm (fun x ↦ f x * g x) 2 (volume.restrict Ω) ≤
          eLpNorm (C • g) 2 (volume.restrict Ω) := eLpNorm_mono_ae hmeas hdom
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      calc (eLpNorm (fun x ↦ f x * g x) 2 (volume.restrict Ω)).toReal
          ≤ (eLpNorm (C • g) 2 (volume.restrict Ω)).toReal :=
            ENNReal.toReal_mono (hg.const_smul C).eLpNorm_ne_top he
        _ = C * (eLpNorm g 2 (volume.restrict Ω)).toReal := by
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hC_nn,
              ENNReal.toReal_ofReal hC_nn]
    exact ⟨hmem, hle⟩
  have hW_lp : ∀ α : multiIndicesLe 3 m,
      MemLp (fun x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) 2 (volume.restrict Ω) ∧
      lpNorm (fun x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) 2 (volume.restrict Ω) ≤
        C * ∑ β : multiIndicesLe 3 m, lpNorm (U β) 2 (volume.restrict Ω) := by
    intro α
    have hterm : ∀ β : multiIndicesLe 3 m,
        MemLp (fun x ↦ c α β x * U β x) 2 (volume.restrict Ω) ∧
        lpNorm (fun x ↦ c α β x * U β x) 2 (volume.restrict Ω) ≤
          C * lpNorm (U β) 2 (volume.restrict Ω) := fun β ↦
      hmul_lp (hc_props α β).1 (hc_props α β).2.1 (hjet_all β).2 (hc_le α β)
    have hmem : MemLp (fun x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) 2
        (volume.restrict Ω) :=
      memLp_finset_sum_fun Finset.univ fun β _ ↦ (hterm β).1
    have hle : lpNorm (fun x ↦ ∑ β : multiIndicesLe 3 m, c α β x * U β x) 2 (volume.restrict Ω) ≤
        C * ∑ β : multiIndicesLe 3 m, lpNorm (U β) 2 (volume.restrict Ω) := by
      have htri := lpNorm_finset_sum_le (Finset.univ : Finset (multiIndicesLe 3 m))
        (f := fun β x ↦ c α β x * U β x) fun β _ ↦ (hterm β).1
      calc _ ≤ ∑ β : multiIndicesLe 3 m, C * lpNorm (U β) 2 (volume.restrict Ω) :=
            htri.trans (Finset.sum_le_sum fun β _ ↦ (hterm β).2)
        _ = C * ∑ β : multiIndicesLe 3 m, lpNorm (U β) 2 (volume.restrict Ω) :=
            (Finset.mul_sum _ _ _).symm
    exact ⟨hmem, hle⟩
  have hρu_lp : MemLp (fun x ↦ ρ x * u x) 2 (volume.restrict Ω) :=
    (hmul_lp hρ hρ_cs hjet.memLp (fun x ↦ by rw [← hc_diag ⟨0, by simp⟩]; exact hc_le _ _ x)).1
  refine ⟨hasRealSobolevJetOn_iff.mpr ⟨fun α ↦ ⟨?_, (hW_lp α).1⟩, ?_⟩, fun α ↦ (hW_lp α).2⟩
  · refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hρu_lp.locallyIntegrable one_le_two),
        locallyIntegrableOn_of_locallyIntegrable_restrict
          ((hW_lp α).1.locallyIntegrable one_le_two),
        fun φ hφ ↦ ?_⟩
    have hid : ∀ x : Euclid3, (ρ x * u x) * multiIndexPartialDeriv α.1 φ x =
        ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
          (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
            (u x * multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x) := by
      intro x
      have h1 := (hc0_spec α).2.2.2.2 φ hφ.2.1 x
      calc (ρ x * u x) * multiIndexPartialDeriv α.1 φ x
          = u x * (ρ x * multiIndexPartialDeriv α.1 φ x) := by ring
        _ = u x * ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
              (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
                multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x := by rw [h1]
        _ = ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
              (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
                (u x * multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hψ_test : ∀ β : multiIndicesLe 3 (multiIndexAbs α.1),
        IsSmoothCompactSupportedOn Ω (fun y ↦ c0 α β y * φ y) := fun β ↦
      ⟨hφ.1.mul_left, ((hc0_spec α).1 β).mul hφ.2.1,
        tsupport_mul_subset_right.trans hφ.2.2⟩
    have hint_term : ∀ β : multiIndicesLe 3 (multiIndexAbs α.1),
        IntegrableOn (fun x ↦ (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
          (u x * multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x)) Ω volume := by
      intro β
      have hlp_d : MemLp (multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y)) 2
          (volume.restrict Ω) :=
        ((contDiff_multiIndexPartialDeriv β.1 (hψ_test β).2.1).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_multiIndexPartialDeriv β.1 (hψ_test β).1)).restrict Ω
      exact (hjet.memLp.integrable_mul hlp_d).const_mul _
    have hφ_lp : MemLp φ 2 (volume.restrict Ω) :=
      (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1).restrict Ω
    calc ∫ x in Ω, (ρ x * u x) * multiIndexPartialDeriv α.1 φ x
        = ∫ x in Ω, ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
            (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
              (u x * multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ hid x)
      _ = ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
            (-1 : ℝ) ^ (multiIndexAbs α.1 - multiIndexAbs β.1) *
              ∫ x in Ω, u x * multiIndexPartialDeriv β.1 (fun y ↦ c0 α β y * φ y) x := by
          rw [integral_finset_sum_fun Finset.univ fun β _ ↦ hint_term β]
          refine Finset.sum_congr rfl fun β _ ↦ integral_const_mul _ _
      _ = ∑ β : multiIndicesLe 3 (multiIndexAbs α.1),
            (-1 : ℝ) ^ multiIndexAbs α.1 *
              ∫ x in Ω, (c0 α β x * U ⟨β.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesLe.mp β.2).trans (mem_multiIndicesLe.mp α.2))⟩ x) * φ x := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          let βm : multiIndicesLe 3 m := ⟨β.1, mem_multiIndicesLe.mpr
            ((mem_multiIndicesLe.mp β.2).trans (mem_multiIndicesLe.mp α.2))⟩
          rw [(hjet_all βm).1.2.2 _ (hψ_test β), ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel (mem_multiIndicesLe.mp β.2)]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = (-1 : ℝ) ^ multiIndexAbs α.1 *
            ∫ x in Ω, (∑ β : multiIndicesLe 3 m, c α β x * U β x) * φ x := by
          rw [← Finset.mul_sum]
          congr 1
          have hint_m : ∀ β : multiIndicesLe 3 m,
              IntegrableOn (fun x ↦ (c α β x * U β x) * φ x) Ω volume := fun β ↦
            ((hmul_lp (hc_props α β).1 (hc_props α β).2.1 (hjet_all β).2
              (hc_le α β)).1).integrable_mul hφ_lp
          have hrew : (fun x ↦ (∑ β : multiIndicesLe 3 m, c α β x * U β x) * φ x) =
              fun x ↦ ∑ β : multiIndicesLe 3 m, (c α β x * U β x) * φ x := by
            ext x; rw [Finset.sum_mul]
          rw [hrew, integral_finset_sum_fun Finset.univ fun β _ ↦ hint_m β]
          have hfilt : ∑ β : multiIndicesLe 3 m, ∫ x in Ω, (c α β x * U β x) * φ x =
              ∑ β ∈ Finset.univ.filter
                (fun β : multiIndicesLe 3 m ↦ multiIndexAbs β.1 ≤ multiIndexAbs α.1),
                ∫ x in Ω, (c α β x * U β x) * φ x := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hnot ↦ ?_
            have hgt : ¬ multiIndexAbs β.1 ≤ multiIndexAbs α.1 := by simpa using hnot
            simp [c, hgt]
          rw [hfilt]
          refine Finset.sum_nbij'
            (fun β : multiIndicesLe 3 (multiIndexAbs α.1) ↦
              ⟨β.1, mem_multiIndicesLe.mpr
                ((mem_multiIndicesLe.mp β.2).trans (mem_multiIndicesLe.mp α.2))⟩)
            (fun β : multiIndicesLe 3 m ↦
              if h : multiIndexAbs β.1 ≤ multiIndexAbs α.1 then
                ⟨β.1, mem_multiIndicesLe.mpr h⟩
              else ⟨0, by simp⟩)
            (fun β _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_multiIndicesLe.mp β.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun β _ ↦ by simp [mem_multiIndicesLe.mp β.2])
            (fun β hβ ↦ by
              have hle := (Finset.mem_filter.mp hβ).2
              simp [hle])
            (fun β _ ↦ by
              have hle := mem_multiIndicesLe.mp β.2
              simp [c, hle])
  · filter_upwards [hjet_ae] with x hx
    let z0 : multiIndicesLe 3 m := ⟨0, by simp⟩
    have hsum0 : (∑ β : multiIndicesLe 3 m, c z0 β x * U β x) = c z0 z0 x * U z0 x := by
      refine Finset.sum_eq_single z0 (fun β _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have h0le : multiIndexAbs z0.1 ≤ multiIndexAbs β.1 := by simp [z0]
      rw [hc_above z0 β h0le hne, Pi.zero_apply, zero_mul]
    rw [hsum0, hc_diag z0, hx]

/-- Fractional Gagliardo product rule on any measurable set `S ⊆ ℝ³` for a
$C_c^\infty(\mathbb{R}^3)$ multiplier `ρ` and $0 < \sigma < 1$. -/
theorem gagliardoSqIntegral_mul_smooth_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ρ : Euclid3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ) :
    ∃ C ≥ 0, ∀ (S : Set Euclid3) {u : Euclid3 → ℝ},
      AEMeasurable u (volume.restrict S) →
      gagliardoSqIntegral σ S (fun x ↦ ρ x * u x) ≤
        ENNReal.ofReal C * ((∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ)) + gagliardoSqIntegral σ S u) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_sup_bound_cs hρ.continuous hρ_cs
  obtain ⟨M₁_raw, hM₁_raw⟩ :=
    (hρ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport (hρ_cs.fderiv ℝ).norm
  let M₁ : ℝ := max M₁_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hρ_lip : ∀ x y : Euclid3, |ρ x - ρ y| ≤ M₁ * ‖x - y‖ := by
    intro x y
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (C := M₁)
      (fun z _ ↦ (hρ.differentiable (by simp) z))
      (fun z _ ↦ (hM₁_raw ⟨z, rfl⟩).trans (le_max_left M₁_raw 0)) (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs] at h
  let V₁ : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  have hV₁_eq : volume (ball (0 : Euclid3) 1) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let c_in : ℝ := (1 : ℝ) ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ) *
    (1 - (2 : ℝ) ^ (-(2 - 2 * σ)))⁻¹ * V₁
  let c_out : ℝ := (1 : ℝ) ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) *
    (1 - (2 : ℝ) ^ (-2 * σ))⁻¹ * V₁
  have hc_in_nn : 0 ≤ c_in := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(2 - 2 * σ)) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    positivity
  have hc_out_nn : 0 ≤ c_out := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    positivity
  let C : ℝ := max (2 * M₀ ^ 2) (2 * M₁ ^ 2 * c_in + 8 * M₀ ^ 2 * c_out)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC_nn, fun S u hu ↦ ?_⟩
  let A_in : Set Euclid3 := {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ 1}
  let A_out : Set Euclid3 := {h : Euclid3 | 1 < ‖h‖}
  have hAin_meas : MeasurableSet A_in :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hAout_meas : MeasurableSet A_out :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  let K_in : Euclid3 → ℝ≥0∞ := A_in.indicator (fun h ↦ ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ))
  let K_out : Euclid3 → ℝ≥0∞ := A_out.indicator (fun h ↦ (‖h‖ₑ ^ (3 + 2 * σ))⁻¹)
  have hKin_meas : Measurable K_in :=
    ((continuous_eNorm.measurable.pow_const (2 : ℝ)).div
      (continuous_eNorm.measurable.pow_const (3 + 2 * σ))).indicator hAin_meas
  have hKout_meas : Measurable K_out :=
    ((continuous_eNorm.measurable.pow_const (3 + 2 * σ)).inv).indicator hAout_meas
  have hpt : ∀ q : Euclid3 × Euclid3,
      ‖gagliardoDiffQuotient 3 σ 2 (fun x ↦ ρ x * u x) q‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * M₀ ^ 2) * ‖gagliardoDiffQuotient 3 σ 2 u q‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (2 * M₁ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_in (q.1 - q.2)) +
        ENNReal.ofReal (8 * M₀ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_out (q.1 - q.2)) := by
    intro q
    rw [enorm_gagliardoDiffQuotient_rpow_two, enorm_gagliardoDiffQuotient_rpow_two]
    by_cases h0 : q.1 = q.2
    · rw [h0, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.zero_div]
      exact bot_le
    have hnorm_pos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hsplit : ‖ρ q.1 * u q.1 - ρ q.2 * u q.2‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * M₀ ^ 2) * ‖u q.1 - u q.2‖ₑ ^ (2 : ℝ) +
        2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) := by
      have heq : ρ q.1 * u q.1 - ρ q.2 * u q.2 =
          ρ q.1 * (u q.1 - u q.2) + (ρ q.1 - ρ q.2) * u q.2 := by ring
      rw [heq]
      calc ‖ρ q.1 * (u q.1 - u q.2) + (ρ q.1 - ρ q.2) * u q.2‖ₑ ^ (2 : ℝ)
          ≤ (‖ρ q.1 * (u q.1 - u q.2)‖ₑ + ‖(ρ q.1 - ρ q.2) * u q.2‖ₑ) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (eNorm_add_le _ _) (by norm_num)
        _ ≤ 2 * (‖ρ q.1 * (u q.1 - u q.2)‖ₑ ^ (2 : ℝ) +
              ‖(ρ q.1 - ρ q.2) * u q.2‖ₑ ^ (2 : ℝ)) := ennreal_add_rpow_two_le _ _
        _ = 2 * (‖ρ q.1‖ₑ ^ (2 : ℝ) * ‖u q.1 - u q.2‖ₑ ^ (2 : ℝ)) +
              2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) := by
            rw [eNorm_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_add]
        _ ≤ ENNReal.ofReal (2 * M₀ ^ 2) * ‖u q.1 - u q.2‖ₑ ^ (2 : ℝ) +
              2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) := by
            refine add_le_add ?_ le_rfl
            rw [← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two,
              ← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2) (by norm_num))
    have hdiv : ‖ρ q.1 * u q.1 - ρ q.2 * u q.2‖ₑ ^ (2 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) ≤
        ENNReal.ofReal (2 * M₀ ^ 2) *
          (‖u q.1 - u q.2‖ₑ ^ (2 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ)) +
        2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) /
          ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) := by
      calc _ ≤ (ENNReal.ofReal (2 * M₀ ^ 2) * ‖u q.1 - u q.2‖ₑ ^ (2 : ℝ) +
              2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ))) /
            ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) := ENNReal.div_le_div_right hsplit _
        _ = ENNReal.ofReal (2 * M₀ ^ 2) *
              (‖u q.1 - u q.2‖ₑ ^ (2 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ)) +
            2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) /
              ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) := by
            rw [ENNReal.add_div]; simp only [ENNReal.div_eq_inv_mul]; ring
    refine hdiv.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    by_cases h1 : ‖q.1 - q.2‖ ≤ 1
    · have hmem : q.1 - q.2 ∈ A_in := ⟨hnorm_pos, h1⟩
      refine le_trans ?_ le_self_add
      simp only [K_in, indicator_of_mem hmem]
      have hlip : ‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (M₁ ^ 2) * ‖q.1 - q.2‖ₑ ^ (2 : ℝ) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two, Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg M₁)]
        exact ENNReal.ofReal_le_ofReal (by
          calc |ρ q.1 - ρ q.2| ^ 2 ≤ (M₁ * ‖q.1 - q.2‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hρ_lip q.1 q.2) 2
            _ = M₁ ^ 2 * ‖q.1 - q.2‖ ^ 2 := mul_pow _ _ _)
      have h2M₁ : (2 : ℝ≥0∞) * ENNReal.ofReal (M₁ ^ 2) = ENNReal.ofReal (2 * M₁ ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      calc 2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ)
          ≤ 2 * (ENNReal.ofReal (M₁ ^ 2) * ‖q.1 - q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) /
              ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) :=
            ENNReal.div_le_div_right (mul_le_mul_right (mul_le_mul_left hlip _) 2) _
        _ = ENNReal.ofReal (2 * M₁ ^ 2) *
              (‖u q.2‖ₑ ^ (2 : ℝ) * (‖q.1 - q.2‖ₑ ^ (2 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ))) := by
            simp only [ENNReal.div_eq_inv_mul]
            rw [← h2M₁]; ring
    · have hmem : q.1 - q.2 ∈ A_out := not_le.mp h1
      refine le_trans ?_ le_add_self
      simp only [K_out, indicator_of_mem hmem]
      have hbd : ‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * M₀ ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have habs : |ρ q.1 - ρ q.2| ≤ 2 * M₀ := by
          calc |ρ q.1 - ρ q.2| ≤ |ρ q.1| + |ρ q.2| := abs_sub _ _
            _ ≤ M₀ + M₀ := add_le_add (hM₀ _) (hM₀ _)
            _ = 2 * M₀ := by ring
        calc |ρ q.1 - ρ q.2| ^ 2 ≤ (2 * M₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 4 * M₀ ^ 2 := by ring
      have h8M₀ : (2 : ℝ≥0∞) * ENNReal.ofReal (4 * M₀ ^ 2) = ENNReal.ofReal (8 * M₀ ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      calc 2 * (‖ρ q.1 - ρ q.2‖ₑ ^ (2 : ℝ) * ‖u q.2‖ₑ ^ (2 : ℝ)) / ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ)
          ≤ 2 * (ENNReal.ofReal (4 * M₀ ^ 2) * ‖u q.2‖ₑ ^ (2 : ℝ)) /
              ‖q.1 - q.2‖ₑ ^ (3 + 2 * σ) :=
            ENNReal.div_le_div_right (mul_le_mul_right (mul_le_mul_left hbd _) 2) _
        _ = ENNReal.ofReal (8 * M₀ ^ 2) *
              (‖u q.2‖ₑ ^ (2 : ℝ) * (‖q.1 - q.2‖ₑ ^ (3 + 2 * σ))⁻¹) := by
            simp only [ENNReal.div_eq_inv_mul]
            rw [← h8M₀]; ring
  have hKin_int : ∫⁻ h : Euclid3, K_in h ≤ ENNReal.ofReal c_in := by
    rw [lintegral_indicator hAin_meas]
    refine (lintegral_inner_shift_le hσ0.le hσ1 zero_lt_one).trans_eq ?_
    rw [hV₁_eq, ← ENNReal.ofReal_mul (by
      have h1 : 0 < 1 - (2 : ℝ) ^ (-(2 - 2 * σ)) := sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      positivity)]
  have hKout_int : ∫⁻ h : Euclid3, K_out h ≤ ENNReal.ofReal c_out := by
    rw [lintegral_indicator hAout_meas]
    refine (lintegral_outer_shift_le hσ0 zero_lt_one).trans_eq ?_
    rw [hV₁_eq, ← ENNReal.ofReal_mul (by
      have h1 : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      positivity)]
  have hprod_K : ∀ {K : Euclid3 → ℝ≥0∞} {cK : ℝ}, Measurable K →
      (∫⁻ h : Euclid3, K h ≤ ENNReal.ofReal cK) →
      ∫⁻ q : Euclid3 × Euclid3, ‖u q.2‖ₑ ^ (2 : ℝ) * K (q.1 - q.2)
          ∂((volume.restrict S).prod (volume.restrict S)) ≤
        ENNReal.ofReal cK * ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ) := by
    intro K cK hKm hKb
    have hmeas_prod : AEMeasurable (fun q : Euclid3 × Euclid3 ↦ ‖u q.2‖ₑ ^ (2 : ℝ) * K (q.1 - q.2))
        ((volume.restrict S).prod (volume.restrict S)) :=
      ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).eNorm.pow_const _).mul
        (hKm.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable
    rw [lintegral_prod_symm _ hmeas_prod]
    calc ∫⁻ y in S, ∫⁻ x in S, ‖u y‖ₑ ^ (2 : ℝ) * K (x - y)
        = ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ) * ∫⁻ x in S, K (x - y) := by
          refine lintegral_congr fun y ↦
            lintegral_const_mul _ (hKm.comp (measurable_id.sub_const y))
      _ ≤ ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal cK := by
          refine lintegral_mono fun y ↦ mul_le_mul_right ?_ _
          calc ∫⁻ x in S, K (x - y)
              ≤ ∫⁻ x : Euclid3, K (x - y) := setLIntegral_le_lintegral S _
            _ = ∫⁻ h : Euclid3, K h :=
                (measurePreserving_sub_right volume y).lintegral_comp hKm
            _ ≤ ENNReal.ofReal cK := hKb
      _ = ENNReal.ofReal cK * ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y ↦ mul_comm _ _
  have hm1 : AEMeasurable (fun q : Euclid3 × Euclid3 ↦
      ENNReal.ofReal (2 * M₀ ^ 2) * ‖gagliardoDiffQuotient 3 σ 2 u q‖ₑ ^ (2 : ℝ))
      ((volume.restrict S).prod (volume.restrict S)) :=
    (aemeasurable_gagliardoDiffQuotient_sq σ S hu).const_mul _
  have hm2 : AEMeasurable (fun q : Euclid3 × Euclid3 ↦
      ENNReal.ofReal (2 * M₁ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_in (q.1 - q.2)))
      ((volume.restrict S).prod (volume.restrict S)) :=
    (((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).eNorm.pow_const _).mul
      (hKin_meas.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable).const_mul _
  have hm12 : AEMeasurable (fun q : Euclid3 × Euclid3 ↦
      ENNReal.ofReal (2 * M₀ ^ 2) * ‖gagliardoDiffQuotient 3 σ 2 u q‖ₑ ^ (2 : ℝ) +
      ENNReal.ofReal (2 * M₁ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_in (q.1 - q.2)))
      ((volume.restrict S).prod (volume.restrict S)) := hm1.add hm2
  rw [gagliardoSqIntegral_apply]
  calc ∫⁻ q : Euclid3 × Euclid3, ‖gagliardoDiffQuotient 3 σ 2 (fun x ↦ ρ x * u x) q‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict S).prod (volume.restrict S))
      ≤ ∫⁻ q : Euclid3 × Euclid3,
          (ENNReal.ofReal (2 * M₀ ^ 2) * ‖gagliardoDiffQuotient 3 σ 2 u q‖ₑ ^ (2 : ℝ) +
           ENNReal.ofReal (2 * M₁ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_in (q.1 - q.2)) +
           ENNReal.ofReal (8 * M₀ ^ 2) * (‖u q.2‖ₑ ^ (2 : ℝ) * K_out (q.1 - q.2)))
          ∂((volume.restrict S).prod (volume.restrict S)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * M₀ ^ 2) * gagliardoSqIntegral σ S u +
        ENNReal.ofReal (2 * M₁ ^ 2) *
          (∫⁻ q : Euclid3 × Euclid3, ‖u q.2‖ₑ ^ (2 : ℝ) * K_in (q.1 - q.2)
            ∂((volume.restrict S).prod (volume.restrict S))) +
        ENNReal.ofReal (8 * M₀ ^ 2) *
          (∫⁻ q : Euclid3 × Euclid3, ‖u q.2‖ₑ ^ (2 : ℝ) * K_out (q.1 - q.2)
            ∂((volume.restrict S).prod (volume.restrict S))) := by
        rw [lintegral_add_left' hm12, lintegral_add_left' hm1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gagliardoSqIntegral_apply]
    _ ≤ ENNReal.ofReal (2 * M₀ ^ 2) * gagliardoSqIntegral σ S u +
        ENNReal.ofReal (2 * M₁ ^ 2) * (ENNReal.ofReal c_in * ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal (8 * M₀ ^ 2) * (ENNReal.ofReal c_out * ∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_right (hprod_K hKin_meas hKin_int) _))
          (mul_le_mul_right (hprod_K hKout_meas hKout_int) _)
    _ = ENNReal.ofReal (2 * M₁ ^ 2 * c_in + 8 * M₀ ^ 2 * c_out) *
          (∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal (2 * M₀ ^ 2) * gagliardoSqIntegral σ S u := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
        ring
    _ ≤ ENNReal.ofReal C * (∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal C * gagliardoSqIntegral σ S u :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    _ = ENNReal.ofReal C * ((∫⁻ y in S, ‖u y‖ₑ ^ (2 : ℝ)) + gagliardoSqIntegral σ S u) :=
        (mul_add _ _ _).symm

/-- Gagliardo $H^\sigma(\Omega)$ control of a lower-order derivative `W β` (`|β| < m`) multiplied
by a $C_c^\infty(\mathbb{R}^3)$ coefficient, given an $H^1(\Omega) \hookrightarrow H^\sigma(\Omega)$
embedding on `Ω`. -/
private lemma leibniz_low_term_gagliardo_le {σ : ℝ} {Ω : Set Euclid3} {C_h1 : ℝ}
    (hC_h1_nn : 0 ≤ C_h1)
    (hh1 : ∀ (f : Euclid3 → ℝ) (F : multiIndicesLe 3 1 → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω 1 f F →
      gagliardoSqIntegral σ Ω f ≤
        ENNReal.ofReal C_h1 * ((∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x in Ω,
            ‖F ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)))
    (f_coeff : Euclid3 → ℝ) (hf_cd : ContDiff ℝ ∞ f_coeff) (hf_cs : HasCompactSupport f_coeff)
    (m : ℕ) :
    ∃ C_low ≥ 0, ∀ (w : Euclid3 → ℝ) (W : multiIndicesLe 3 m → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω m w W →
      ∀ β : multiIndicesLe 3 m, multiIndexAbs β.1 < m →
        gagliardoSqIntegral σ Ω (fun x ↦ f_coeff x * W β x) ≤
          ENNReal.ofReal C_low *
            ∑ γ : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨c1, K, hK_nn, _, _, _, h1_leib⟩ := exists_leibniz_jet_mul_smooth f_coeff hf_cd hf_cs 1
  let card1 : ℝ := (Fintype.card (multiIndicesLe 3 1) : ℝ)
  let C_low : ℝ := C_h1 * (4 * (K ^ 2 * card1))
  refine ⟨C_low, by positivity, fun w W hW β hβlt ↦ ?_⟩
  obtain ⟨hW_all, _⟩ := hasRealSobolevJetOn_iff.mp hW
  have hWβ_jet : HasRealSobolevJetOn Ω 1 (W β)
      (fun δ ↦ W ⟨β.1 + δ.1, mem_multiIndicesLe.mpr
        (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp δ.2; omega)⟩) :=
    hW.deriv_jet β (by omega)
  obtain ⟨hG_jet, hG_lp⟩ := h1_leib Ω (W β) _ hWβ_jet
  let G : multiIndicesLe 3 1 → Euclid3 → ℝ :=
    fun γ x ↦ ∑ δ : multiIndicesLe 3 1, c1 γ δ x *
      W ⟨β.1 + δ.1, mem_multiIndicesLe.mpr
        (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp δ.2; omega)⟩ x
  have hG_jet' : HasRealSobolevJetOn Ω 1 (fun x ↦ f_coeff x * W β x) G := hG_jet
  have hG_sq : ∀ γ : multiIndicesLe 3 1, ∫⁻ x in Ω, ‖G γ x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K ^ 2 * card1) *
        ∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ) := by
    intro γ
    have hsq := lintegral_enorm_sq_le_of_lpNorm_sum ((hasRealSobolevJetOn_iff.mp hG_jet').1 γ).2
      (fun δ : multiIndicesLe 3 1 ↦ (hW_all ⟨β.1 + δ.1, mem_multiIndicesLe.mpr
        (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp δ.2; omega)⟩).2)
      (hG_lp γ)
    refine hsq.trans (mul_le_mul_right ?_ _)
    let emb : multiIndicesLe 3 1 → multiIndicesLe 3 m := fun δ ↦
      ⟨β.1 + δ.1, mem_multiIndicesLe.mpr
        (by rw [multiIndexAbs_add]; have := mem_multiIndicesLe.mp δ.2; omega)⟩
    have hinj : Function.Injective emb := by
      intro δ₁ δ₂ heq
      ext i
      have h1 : β.1 i + δ₁.1 i = β.1 i + δ₂.1 i :=
        congrFun (congrArg (fun x : multiIndicesLe 3 m ↦ x.1) heq) i
      omega
    rw [← Finset.sum_image (f := fun γ' : multiIndicesLe 3 m ↦
      ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ)) (g := emb) (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  have h4sum : (∫⁻ x in Ω, ‖f_coeff x * W β x‖ₑ ^ (2 : ℝ)) +
        ∑ j : Fin 3, ∫⁻ x in Ω,
          ‖G ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (4 * (K ^ 2 * card1)) *
        ∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ) := by
    have h0_eq : ∫⁻ x in Ω, ‖f_coeff x * W β x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in Ω, ‖G ⟨0, by simp⟩ x‖ₑ ^ (2 : ℝ) := by
      have hae := (hasRealSobolevJetOn_iff.mp hG_jet').2
      exact lintegral_congr_ae (hae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [h0_eq]
    calc (∫⁻ x in Ω, ‖G ⟨0, by simp⟩ x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x in Ω,
            ‖G ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (K ^ 2 * card1) *
            (∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ)) +
          ∑ _j : Fin 3, ENNReal.ofReal (K ^ 2 * card1) *
            (∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ)) :=
          add_le_add (hG_sq ⟨0, by simp⟩)
            (Finset.sum_le_sum fun j _ ↦
              hG_sq ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩)
      _ = ENNReal.ofReal (4 * (K ^ 2 * card1)) *
            ∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  calc gagliardoSqIntegral σ Ω (fun x ↦ f_coeff x * W β x)
      ≤ ENNReal.ofReal C_h1 * ((∫⁻ x in Ω, ‖f_coeff x * W β x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x in Ω,
            ‖G ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)) :=
        hh1 _ G hG_jet'
    _ ≤ ENNReal.ofReal C_h1 * (ENNReal.ofReal (4 * (K ^ 2 * card1)) *
          ∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ)) :=
        mul_le_mul_right h4sum _
    _ = ENNReal.ofReal C_low *
          ∑ γ' : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ' x‖ₑ ^ (2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_h1_nn]

/-- Fractional $H^{m+\sigma}(\Omega)$ Leibniz rule for a $C_c^\infty(\mathbb{R}^3)$ multiplier `η`
on any domain `Ω` supporting the $H^1(\Omega) \hookrightarrow H^\sigma(\Omega)$ embedding. -/
theorem exists_leibniz_jet_mul_smooth_fractional_of_h1 {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {Ω : Set Euclid3}
    (hh1 : ∃ C_h1 : ℝ≥0∞, C_h1 ≠ ⊤ ∧
      ∀ (f : Euclid3 → ℝ) (F : multiIndicesLe 3 1 → Euclid3 → ℝ),
        HasRealSobolevJetOn Ω 1 f F →
        gagliardoSqIntegral σ Ω f ≤
          C_h1 * ((∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∑ j : Fin 3, ∫⁻ x in Ω,
              ‖F ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)))
    (η : Euclid3 → ℝ) (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (m : ℕ) :
    ∃ (c : multiIndicesLe 3 m → multiIndicesLe 3 m → Euclid3 → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ α β, tsupport (c α β) ⊆ tsupport η) ∧
      ∀ (w : Euclid3 → ℝ) (W : multiIndicesLe 3 m → Euclid3 → ℝ),
        HasRealSobolevJetOn Ω m w W →
        let U_ext : multiIndicesLe 3 m → Euclid3 → ℝ :=
          fun α x ↦ ∑ β : multiIndicesLe 3 m, c α β x * W β x
        HasRealSobolevJetOn Ω m (fun x ↦ η x * w x) U_ext ∧
        (∀ α : multiIndicesLe 3 m,
          lpNorm (U_ext α) 2 (volume.restrict Ω) ≤
            C * ∑ β : multiIndicesLe 3 m, lpNorm (W β) 2 (volume.restrict Ω)) ∧
        ∀ α : multiIndicesEq 3 m,
          gagliardoSqIntegral σ Ω
              (U_ext ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩) ≤
            ENNReal.ofReal C *
              ((∑ β : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W β x‖ₑ ^ (2 : ℝ)) +
               gagliardoSqIntegral σ Ω
                 (W ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩)) := by
  obtain ⟨c, C_leib, hC_leib_nn, hc_props, hc_diag, hc_above, hleib⟩ :=
    exists_leibniz_jet_mul_smooth η hη_cd hη_cs m
  obtain ⟨C_mul, hC_mul_nn, hmul_gag⟩ := gagliardoSqIntegral_mul_smooth_le hσ0 hσ1 η hη_cd hη_cs
  obtain ⟨C_h1_e, hC_h1_ne, hh1_raw⟩ := hh1
  let C_h1 : ℝ := C_h1_e.toReal
  have hC_h1_nn : 0 ≤ C_h1 := ENNReal.toReal_nonneg
  have hh1_real : ∀ (f : Euclid3 → ℝ) (F : multiIndicesLe 3 1 → Euclid3 → ℝ),
      HasRealSobolevJetOn Ω 1 f F →
      gagliardoSqIntegral σ Ω f ≤
        ENNReal.ofReal C_h1 * ((∫⁻ x in Ω, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x in Ω,
            ‖F ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)) := by
    intro f F hf
    dsimp only [C_h1]
    rw [ENNReal.ofReal_toReal hC_h1_ne]
    exact hh1_raw f F hf
  have hlow_ex : ∀ α β : multiIndicesLe 3 m,
      ∃ C_low ≥ 0, ∀ (w : Euclid3 → ℝ) (W : multiIndicesLe 3 m → Euclid3 → ℝ),
        HasRealSobolevJetOn Ω m w W →
        ∀ β' : multiIndicesLe 3 m, multiIndexAbs β'.1 < m →
          gagliardoSqIntegral σ Ω (fun x ↦ c α β x * W β' x) ≤
            ENNReal.ofReal C_low *
              ∑ γ : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W γ x‖ₑ ^ (2 : ℝ) := fun α β ↦
    leibniz_low_term_gagliardo_le hC_h1_nn hh1_real (c α β) (hc_props α β).1 (hc_props α β).2.1 m
  let K_low : ℝ := ∑ α : multiIndicesLe 3 m, ∑ β : multiIndicesLe 3 m,
    Classical.choose (hlow_ex α β)
  have hK_low_nn : 0 ≤ K_low := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦
    (Classical.choose_spec (hlow_ex α β)).1
  have hK_low_le : ∀ α β, Classical.choose (hlow_ex α β) ≤ K_low := fun α β ↦ by
    have h1 : Classical.choose (hlow_ex α β) ≤
        ∑ β' : multiIndicesLe 3 m, Classical.choose (hlow_ex α β') :=
      Finset.single_le_sum (f := fun β' ↦ Classical.choose (hlow_ex α β'))
        (fun β' _ ↦ (Classical.choose_spec (hlow_ex α β')).1) (Finset.mem_univ β)
    have h2 : ∑ β' : multiIndicesLe 3 m, Classical.choose (hlow_ex α β') ≤ K_low :=
      Finset.single_le_sum
        (f := fun α' ↦ ∑ β' : multiIndicesLe 3 m, Classical.choose (hlow_ex α' β'))
        (fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦ (Classical.choose_spec (hlow_ex α' β')).1)
        (Finset.mem_univ α)
    exact h1.trans h2
  let cardM : ℝ := (Fintype.card (multiIndicesLe 3 m) : ℝ)
  let C_tot : ℝ := max C_leib (2 * C_mul + 2 * cardM ^ 2 * K_low)
  have hC_tot_nn : 0 ≤ C_tot := hC_leib_nn.trans (le_max_left _ _)
  refine ⟨c, C_tot, hC_tot_nn, fun α β ↦ (hc_props α β).2.2, fun w W hW ↦ ?_⟩
  obtain ⟨hW_all, _⟩ := hasRealSobolevJetOn_iff.mp hW
  obtain ⟨hU_jet, hU_lp⟩ := hleib Ω w W hW
  refine ⟨hU_jet, fun α ↦ (hU_lp α).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)), fun α ↦ ?_⟩
  let α' : multiIndicesLe 3 m := ⟨α.1, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.2).le⟩
  let S_low : Finset (multiIndicesLe 3 m) :=
    Finset.univ.filter (fun β : multiIndicesLe 3 m ↦ multiIndexAbs β.1 < m)
  have hsplit : (fun x ↦ ∑ β : multiIndicesLe 3 m, c α' β x * W β x) =
      (fun x ↦ η x * W α' x) + fun x ↦ ∑ β ∈ S_low, c α' β x * W β x := by
    ext x
    simp only [Pi.add_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α'), hc_diag α']
    congr 1
    symm
    refine Finset.sum_subset (fun β hβ ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ β⟩)
      fun β hβ hnot ↦ ?_
    · intro heq
      have hlt : multiIndexAbs β.1 < m := (Finset.mem_filter.mp hβ).2
      rw [heq] at hlt
      have hmeq : multiIndexAbs α'.1 = m := mem_multiIndicesEq.mp α.2
      omega
    · have hne : β ≠ α' := (Finset.mem_erase.mp hβ).1
      have hge : m ≤ multiIndexAbs β.1 := by
        have := Finset.mem_filter.not.mp hnot
        simp only [Finset.mem_univ, true_and, not_lt] at this
        exact this
      have hαm : multiIndexAbs α'.1 = m := mem_multiIndicesEq.mp α.2
      rw [hc_above α' β (by omega) hne, Pi.zero_apply, zero_mul]
  have hmeas_top : AEMeasurable (fun x ↦ η x * W α' x) (volume.restrict Ω) :=
    hη_cd.continuous.aemeasurable.mul (hW_all α').2.aestronglyMeasurable.aemeasurable
  have hmeas_low_term : ∀ β ∈ S_low,
      AEMeasurable (fun x ↦ c α' β x * W β x) (volume.restrict Ω) := fun β _ ↦
    (hc_props α' β).1.continuous.aemeasurable.mul (hW_all β).2.aestronglyMeasurable.aemeasurable
  have hmeas_low : AEMeasurable (fun x ↦ ∑ β ∈ S_low, c α' β x * W β x) (volume.restrict Ω) := by
    have heq : (fun x ↦ ∑ β ∈ S_low, c α' β x * W β x) =
        ∑ β ∈ S_low, fun x ↦ c α' β x * W β x := by ext x; simp
    rw [heq]
    exact Finset.aemeasurable_sum S_low hmeas_low_term
  let S_W : ℝ≥0∞ := ∑ β : multiIndicesLe 3 m, ∫⁻ x in Ω, ‖W β x‖ₑ ^ (2 : ℝ)
  let G_W : ℝ≥0∞ := gagliardoSqIntegral σ Ω (W α')
  have htop_bd : gagliardoSqIntegral σ Ω (fun x ↦ η x * W α' x) ≤
      ENNReal.ofReal C_mul * (S_W + G_W) := by
    refine (hmul_gag Ω (hW_all α').2.aestronglyMeasurable.aemeasurable).trans
      (mul_le_mul_right (add_le_add ?_ le_rfl) _)
    exact Finset.single_le_sum (f := fun β : multiIndicesLe 3 m ↦
      ∫⁻ x in Ω, ‖W β x‖ₑ ^ (2 : ℝ)) (fun _ _ ↦ bot_le) (Finset.mem_univ α')
  have hlow_bd : gagliardoSqIntegral σ Ω (fun x ↦ ∑ β ∈ S_low, c α' β x * W β x) ≤
      ENNReal.ofReal (cardM ^ 2 * K_low) * S_W := by
    have hcard_le : (S_low.card : ℝ) ≤ cardM := by
      dsimp only [cardM]
      exact_mod_cast Finset.card_le_univ S_low
    have hterm : ∀ β ∈ S_low, gagliardoSqIntegral σ Ω (fun x ↦ c α' β x * W β x) ≤
        ENNReal.ofReal K_low * S_W := fun β hβ ↦
      ((Classical.choose_spec (hlow_ex α' β)).2 w W hW β (Finset.mem_filter.mp hβ).2).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hK_low_le α' β)) _)
    calc gagliardoSqIntegral σ Ω (fun x ↦ ∑ β ∈ S_low, c α' β x * W β x)
        ≤ (S_low.card : ℝ≥0∞) * ∑ β ∈ S_low,
            gagliardoSqIntegral σ Ω (fun x ↦ c α' β x * W β x) :=
          gagliardoSqIntegral_finsetSum_le S_low σ Ω hmeas_low_term
      _ ≤ (S_low.card : ℝ≥0∞) * ∑ _β ∈ S_low, (ENNReal.ofReal K_low * S_W) :=
          mul_le_mul_right (Finset.sum_le_sum hterm) _
      _ = ENNReal.ofReal ((S_low.card : ℝ) ^ 2 * K_low) * S_W := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_natCast S_low.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), sq]
      _ ≤ ENNReal.ofReal (cardM ^ 2 * K_low) * S_W :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2) hK_low_nn)) _
  change gagliardoSqIntegral σ Ω (fun x ↦ ∑ β : multiIndicesLe 3 m, c α' β x * W β x) ≤
    ENNReal.ofReal C_tot * (S_W + G_W)
  rw [hsplit]
  calc gagliardoSqIntegral σ Ω
          ((fun x ↦ η x * W α' x) + fun x ↦ ∑ β ∈ S_low, c α' β x * W β x)
      ≤ 2 * gagliardoSqIntegral σ Ω (fun x ↦ η x * W α' x) +
          2 * gagliardoSqIntegral σ Ω (fun x ↦ ∑ β ∈ S_low, c α' β x * W β x) :=
        gagliardoSqIntegral_add_le σ Ω hmeas_top hmeas_low
    _ ≤ 2 * (ENNReal.ofReal C_mul * (S_W + G_W)) +
          2 * (ENNReal.ofReal (cardM ^ 2 * K_low) * S_W) :=
        add_le_add (mul_le_mul_right htop_bd 2) (mul_le_mul_right hlow_bd 2)
    _ ≤ ENNReal.ofReal (2 * C_mul) * (S_W + G_W) +
          ENNReal.ofReal (2 * cardM ^ 2 * K_low) * (S_W + G_W) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        have hring : 2 * (cardM ^ 2 * K_low) = 2 * cardM ^ 2 * K_low := by ring
        rw [hring]
        exact add_le_add le_rfl (mul_le_mul_right le_self_add _)
    _ = ENNReal.ofReal (2 * C_mul + 2 * cardM ^ 2 * K_low) * (S_W + G_W) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal C_tot * (S_W + G_W) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end SteinLeibnizRules

end MeasureTheory
