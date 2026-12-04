module

public import PaperLib.Analysis.Sobolev.Anisotropic.Exponents
public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Sobolev.Anisotropic.Embedding
import PaperLib.Analysis.Sobolev.Anisotropic.Truncation
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Troisi's Anisotropic Sobolev Embedding and Weighted Gagliardo–Nirenberg Inequalities

This module formalizes the anisotropic Sobolev embedding theorem and weighted
Gagliardo–Nirenberg interpolation inequalities of Mario Troisi (*Teoremi di inclusione per spazi
di Sobolev non isotropi*, Ricerche Mat. **18** (1969), 3–24) for the zero-boundary anisotropic
Sobolev spaces `AnisotropicSobolev.W1p0Aniso` on bounded open subsets
`Omega ⊆ EuclideanSpace ℝ (Fin N)` in dimension `N ≥ 2`. All results are proved under standard
Lean axioms.

## Main declarations

* `AnisotropicSobolev.lintegral_prod_rpow_le_prod_lintegral_partialDeriv`,
  `AnisotropicSobolev.eLpNorm_testFunction_rpow_div_le_prod_eLpNorm_one`:
  `N`-function Gagliardo–Nirenberg–Troisi `L^{N / (N - 1)}` slice inequalities for compactly
  supported `C¹` functions and smooth test functions `𝓓(Omega, ℝ)`.
* `AnisotropicSobolev.W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp`,
  `AnisotropicSobolev.W1p0Aniso.memLp_value_anisoSobolevConj`:
  Troisi's anisotropic Sobolev embedding inequality (Eq. (7)) in `L^δ(Omega)` for every
  `1 ≤ δ ≤ anisoSobolevConj p` in the subcritical regime `anisoHarmonicMean p < N`.
* `AnisotropicSobolev.W1p0Aniso.exists_norm_valueLpStar_rpow_le_sum_of_norm_le_one`,
  `AnisotropicSobolev.W1p0Aniso.exists_norm_valueLpStar_rpow_le_sum_max`:
  sharp power-sum corollaries (corrected Eq. (8)) under monotone directional exponents.
* `AnisotropicSobolev.W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform`,
  `AnisotropicSobolev.W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted_uniform`,
  `AnisotropicSobolev.W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted`,
  `AnisotropicSobolev.W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted`:
  Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (Eq. (9)) with domain-independent
  constant for bounded functions in `W_0^{1, p}(Omega)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti
open PaperLib.AnisotropicSobolev

/-! ### Common algebraic, calculus, and measure-theoretic helpers -/

private lemma isFiniteMeasure_restrict_of_isBounded {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩

private lemma ennreal_rpow_sum_eq_prod {ι : Type*} (s : Finset ι) (x : ℝ≥0∞) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      ENNReal.rpow_add_of_nonneg _ _ (hf i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [realSign_of_neg h]
  · simp [realSign_zero]
  · simp [realSign_of_pos h]

private lemma contDiff_one_test {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (phi : 𝓓(Omega, ℝ)) : ContDiff ℝ 1 (phi : EuclideanSpace ℝ (Fin N) → ℝ) :=
  phi.contDiff.of_le (by simp)

private lemma continuous_gradient_coord {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin N) :
    Continuous (fun x ↦ (∇ f x) j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero))

private lemma support_gradient_coord_subset_tsupport {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (phi : 𝓓(Omega, ℝ)) (j : Fin N) :
    Function.support (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) ⊆
      tsupport (phi : EuclideanSpace ℝ (Fin N) → ℝ) := fun x hx ↦ by
  by_contra hx0
  have hgrad : ∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      (by rw [toDual_gradient, (notMem_tsupport_iff_eventuallyEq.mp hx0).fderiv_eq]; simp)
  apply hx; dsimp only [Function.mem_support, ne_eq, not_not]; rw [hgrad]; rfl

private lemma gradient_coord_support_subset {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (phi : 𝓓(Omega, ℝ)) (j : Fin N) :
    Function.support (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin N))) :=
  (support_gradient_coord_subset_tsupport phi j).trans phi.tsupport_subset

private lemma memLp_gradient_coord_test {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (phi : 𝓓(Omega, ℝ)) (j : Fin N) (q : ℝ) :
    MemLp (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) (ENNReal.ofReal q)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((continuous_gradient_coord (contDiff_one_test phi) j).memLp_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact phi.hasCompactSupport.isCompact
      (support_gradient_coord_subset_tsupport phi j))).restrict _

private lemma exists_seq_testFunction_tendsto {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (u : W1p0Aniso Omega p) :
    ∃ φ : ℕ → 𝓓(Omega, ℝ),
      Tendsto (fun k ↦ W1p0Aniso.ofTestFunction (p := p) (φ k)) atTop (𝓝 u) := by
  have hex : ∀ k : ℕ, ∃ phi : 𝓓(Omega, ℝ),
      dist u (W1p0Aniso.ofTestFunction (p := p) phi) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨phi, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
      (W1p0Aniso.denseRange_ofTestFunction (Omega := Omega) (p := p) u)
      (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨phi, hw⟩
  choose φ hφ using hex
  refine ⟨φ, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  rw [dist_comm]; exact (hφ k).le

private lemma tendsto_value_of_tendsto_W1p0Aniso {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {φ : ℕ → 𝓓(Omega, ℝ)} {u : W1p0Aniso Omega p}
    (hφ : Tendsto (fun k ↦ W1p0Aniso.ofTestFunction (p := p) (φ k)) atTop (𝓝 u)) :
    Tendsto (fun k ↦ W1p0Aniso.value (W1p0Aniso.ofTestFunction (p := p) (φ k)))
      atTop (𝓝 (W1p0Aniso.value u)) := by
  simpa only [Function.comp_def, W1p0Aniso.valueL_apply] using
    ((W1p0Aniso.valueL (Omega := Omega) (p := p)).continuous.tendsto u).comp hφ

private lemma tendsto_partialDerivLp_of_tendsto {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p} (ha : Tendsto a atTop (𝓝 u))
    (j : Fin N) :
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    Tendsto (fun k ↦ W1p0Aniso.partialDerivLp (a k) j) atTop
      (𝓝 (W1p0Aniso.partialDerivLp u j)) := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ha
  rw [← W1p0Aniso.partialDerivLp_sub, W1p0Aniso.partialDerivLp_def]
  exact W1pAniso.norm_partialDerivLp_le (a k - u).toW1pAniso j

private lemma tendsto_lintegral_enorm_partialDeriv_testFunction {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {φ : ℕ → 𝓓(Omega, ℝ)} {u : W1p0Aniso Omega p}
    (hφ : Tendsto (fun k ↦ W1p0Aniso.ofTestFunction (p := p) (φ k)) atTop (𝓝 u)) (j : Fin N) :
    Tendsto (fun k ↦ ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖(∇ (φ k : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) atTop
      (𝓝 (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖W1p0Aniso.partialDerivLp u j x‖ₑ)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have _ := isFiniteMeasure_restrict_of_isBounded hOmega
  have hp : ∀ i, 1 ≤ p i := Fact.out
  have _ := aniso_fact_one_le (hp j)
  let g : ℕ → Lp ℝ (ENNReal.ofReal (p j)) μ :=
    fun k ↦ W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) (φ k)) j
  let g₀ : Lp ℝ (ENNReal.ofReal (p j)) μ := W1p0Aniso.partialDerivLp u j
  have hg_lim : Tendsto g atTop (𝓝 g₀) := tendsto_partialDerivLp_of_tendsto hφ j
  have hmem1 : ∀ f : Lp ℝ (ENNReal.ofReal (p j)) μ, MemLp (f : _ → ℝ) 1 μ := fun f ↦
    (Lp.memLp f).mono_exponent (ENNReal.one_le_ofReal.mpr (hp j))
  have hdiff_lim : Tendsto (fun k ↦ (eLpNorm ((g k : _ → ℝ) - (g₀ : _ → ℝ)) 1 μ).toReal)
      atTop (𝓝 0) := by
    let Mμ : ℝ := ((μ Set.univ) ^ (1 - 1 / p j)).toReal
    have hlim0 : Tendsto (fun k ↦ ‖g k - g₀‖ * Mμ) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim).mul_const Mμ
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) hlim0
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ) (ENNReal.one_le_ofReal.mpr (hp j))
      ((Lp.aestronglyMeasurable (g k)).sub (Lp.aestronglyMeasurable g₀))
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith [hp j]), one_div_one] at hle
    have hsub_nn : 0 ≤ 1 - 1 / p j :=
      sub_nonneg.mpr ((div_le_one (by linarith [hp j])).mpr (hp j))
    have hnorm_eq : eLpNorm ((g k : _ → ℝ) - (g₀ : _ → ℝ)) (ENNReal.ofReal (p j)) μ =
        eLpNorm ((g k - g₀ : Lp ℝ (ENNReal.ofReal (p j)) μ) : _ → ℝ)
          (ENNReal.ofReal (p j)) μ := eLpNorm_congr_ae (Lp.coeFn_sub (g k) g₀).symm
    have hfin_p : eLpNorm ((g k : _ → ℝ) - (g₀ : _ → ℝ)) (ENNReal.ofReal (p j)) μ ≠ ∞ := by
      rw [hnorm_eq]; exact Lp.eLpNorm_ne_top (g k - g₀)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hfin_p (ENNReal.rpow_ne_top_of_nonneg hsub_nn (measure_ne_top μ _))) hle
    rwa [hnorm_eq, ENNReal.toReal_mul, ← Lp.norm_def] at hr
  have hreal_lim : Tendsto (fun k ↦ (eLpNorm (g k : _ → ℝ) 1 μ).toReal)
      atTop (𝓝 (eLpNorm (g₀ : _ → ℝ) 1 μ).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdiff_lim
    have hfin_diff : eLpNorm ((g k : _ → ℝ) - (g₀ : _ → ℝ)) 1 μ ≠ ∞ :=
      ((hmem1 (g k - g₀)).ae_eq (Lp.coeFn_sub (g k) g₀)).eLpNorm_ne_top
    rw [Real.norm_eq_abs, abs_sub_le_iff]; refine ⟨?_, ?_⟩
    · have h1 := eLpNorm_add_le (f := (g₀ : _ → ℝ))
        (g := (g k : _ → ℝ) - (g₀ : _ → ℝ)) (p := (1 : ℝ≥0∞)) (μ := μ) le_rfl
      have h1' := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hmem1 g₀).eLpNorm_ne_top, hfin_diff⟩)
        (by simpa only [add_sub_cancel] using h1)
      rw [ENNReal.toReal_add (hmem1 g₀).eLpNorm_ne_top hfin_diff] at h1'; linarith
    · have h2 := eLpNorm_sub_le (f := (g k : _ → ℝ))
        (g := (g k : _ → ℝ) - (g₀ : _ → ℝ)) (p := (1 : ℝ≥0∞)) (μ := μ) le_rfl
      have h2' := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hmem1 (g k)).eLpNorm_ne_top, hfin_diff⟩)
        (by simpa only [sub_sub_cancel] using h2)
      rw [ENNReal.toReal_add (hmem1 (g k)).eLpNorm_ne_top hfin_diff] at h2'; linarith
  have heq_k : ∀ k : ℕ, ENNReal.ofReal (eLpNorm (g k : _ → ℝ) 1 μ).toReal =
      ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖(∇ (φ k : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ := fun k ↦ by
    rw [ENNReal.ofReal_toReal (hmem1 (g k)).eLpNorm_ne_top,
      eLpNorm_congr_ae (W1p0Aniso.partialDerivLp_ofTestFunction_ae (φ k) j),
      eLpNorm_one_eq_lintegral_eNorm
        (continuous_gradient_coord (contDiff_one_test (φ k)) j).aestronglyMeasurable.restrict]
  have heq_0 : ENNReal.ofReal (eLpNorm (g₀ : _ → ℝ) 1 μ).toReal =
      ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ‖W1p0Aniso.partialDerivLp u j x‖ₑ := by
    rw [ENNReal.ofReal_toReal (hmem1 g₀).eLpNorm_ne_top,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g₀)]
  simpa only [heq_k, heq_0] using ENNReal.tendsto_ofReal hreal_lim

private lemma lp_norm_nonneg {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {q : ENNReal} {μ : Measure α} (f : Lp E q μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]; exact ENNReal.toReal_nonneg

/-! ### Gagliardo–Nirenberg–Troisi `L^{N / (N - 1)}` slice inequalities -/

private lemma lintegral_prod_lintegral_slice_pow_le {N : ℕ} (hN : 2 ≤ N)
    {g : Fin N → (Fin N → ℝ) → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    ∫⁻ y : Fin N → ℝ, ∏ j : Fin N,
        (∫⁻ t : ℝ, g j (Function.update y j t)) ^ (1 / ((N : ℝ) - 1))
        ∂Measure.pi (fun _ : Fin N ↦ volume) ≤
      ∏ j : Fin N, (∫⁻ y : Fin N → ℝ, g j y ∂Measure.pi (fun _ : Fin N ↦ volume)) ^
        (1 / ((N : ℝ) - 1)) := by
  let μ : Fin N → Measure ℝ := fun _ ↦ volume
  let q : ℝ := 1 / ((N : ℝ) - 1)
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hq0 : 0 ≤ q := by positivity
  have h_ind : ∀ s : Finset (Fin N),
      ∫⋯∫⁻_s, (fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_{j}, g j ∂μ) y ^ q) ∂μ ≤
        fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_(insert j s), g j ∂μ) y ^ q := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [lmarginal_empty]; intro y; simp
    | @insert k s hk ih =>
      calc ∫⋯∫⁻_(insert k s), (fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_{j}, g j ∂μ) y ^ q) ∂μ
          = ∫⋯∫⁻_{k}, (∫⋯∫⁻_s, (fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_{j}, g j ∂μ) y ^ q) ∂μ) ∂μ := by
              rw [Finset.insert_eq k s]
              exact lmarginal_union μ _
                (Finset.measurable_fun_prod _ fun j _ ↦ ((hg j).lmarginal μ).pow_const q)
                (Finset.disjoint_singleton_left.mpr hk)
        _ ≤ ∫⋯∫⁻_{k}, (fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_(insert j s), g j ∂μ) y ^ q) ∂μ :=
              lmarginal_mono ih
        _ ≤ fun y ↦ ∏ j : Fin N, (∫⋯∫⁻_(insert j (insert k s)), g j ∂μ) y ^ q := fun y ↦ by
              rw [lmarginal_singleton]
              have hsplit : ∀ z : Fin N → ℝ, ∏ j : Fin N, (∫⋯∫⁻_(insert j s), g j ∂μ) z ^ q =
                  (∫⋯∫⁻_(insert k s), g k ∂μ) z ^ q *
                    ∏ j ∈ Finset.univ.erase k, (∫⋯∫⁻_(insert j s), g j ∂μ) z ^ q := fun z ↦
                (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
              simp_rw [hsplit, lmarginal_update_of_mem μ (Finset.mem_insert_self k s) (g k) y]
              rw [lintegral_const_mul ((∫⋯∫⁻_(insert k s), g k ∂μ) y ^ q)
                (f := fun t ↦ ∏ j ∈ Finset.univ.erase k,
                  (∫⋯∫⁻_(insert j s), g j ∂μ) (Function.update y k t) ^ q)
                (Finset.measurable_fun_prod _ fun j _ ↦
                  (((hg j).lmarginal μ).comp (measurable_update y)).pow_const q)]
              conv_rhs =>
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Finset.insert_idem]
              gcongr
              have hsum_q : ∑ _j ∈ Finset.univ.erase k, q = 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
                dsimp only [q]; field_simp [hN1_pos.ne']
              refine (ENNReal.lintegral_prod_norm_pow_le (Finset.univ.erase k)
                (fun j _ ↦ (((hg j).lmarginal μ).comp (measurable_update y)).aemeasurable)
                hsum_q (fun _ _ ↦ hq0)).trans_eq (Finset.prod_congr rfl fun j hj ↦ ?_)
              have hkj : k ∉ insert j s := by
                rw [Finset.mem_insert, not_or]; exact ⟨(Finset.ne_of_mem_erase hj).symm, hk⟩
              congr 1
              change ∫⁻ t : ℝ, (∫⋯∫⁻_(insert j s), g j ∂μ) (Function.update y k t) ∂μ k = _
              rw [Finset.insert_comm j k s, lmarginal_insert (g j) (hg j) hkj y]
  have hfinal := h_ind Finset.univ (fun _ ↦ 0)
  rw [lmarginal_univ] at hfinal
  simpa only [lmarginal_singleton, Finset.insert_eq_of_mem (Finset.mem_univ _),
    lmarginal_univ] using hfinal

private lemma fderiv_apply_single_eq_gradient {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) = (∇ u x) j := by
  have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ↦
    L (EuclideanSpace.single j (1 : ℝ))) (toDual_gradient (f := u) (x := x))
  rw [← h, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private lemma enorm_le_lintegral_partialDeriv_slice {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (y : Fin N → ℝ) (j : Fin N) :
    ‖u (WithLp.toLp 2 y)‖ₑ ≤
      ∫⁻ t : ℝ, ‖(∇ u (WithLp.toLp 2 (Function.update y j t))) j‖ₑ := by
  let emb : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ WithLp.toLp 2 (Function.update y j t)
  have hemb_eq :
      emb = fun t ↦ WithLp.toLp 2 y + (t - y j) • EuclideanSpace.single j (1 : ℝ) := by
    funext t; ext i; by_cases hij : i = j <;> simp [emb, hij]
  have hemb_cd : ContDiff ℝ 1 emb := by rw [hemb_eq]; fun_prop
  have hemb_isom : Isometry emb := Isometry.of_dist_eq fun s t ↦ by
    rw [hemb_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, Real.dist_eq,
      sub_sub_sub_cancel_right]
  have hftc :=
    (hsupp.comp_isClosedEmbedding hemb_isom.isClosedEmbedding).eNorm_le_lintegral_Ici_deriv
      (hu.comp hemb_cd) (y j)
  rw [show (u ∘ emb) (y j) = u (WithLp.toLp 2 y) by simp [emb]] at hftc
  refine hftc.trans ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t ↦ ?_))
  have hd_emb : HasDerivAt emb (EuclideanSpace.single j (1 : ℝ)) t := by
    rw [hemb_eq]
    simpa using _root_.HasDerivAt.const_add (WithLp.toLp 2 y)
      (_root_.HasDerivAt.smul_const ((hasDerivAt_id t).sub_const (y j))
        (EuclideanSpace.single j (1 : ℝ)))
  have hd_comp : HasDerivAt (u ∘ emb) ((∇ u (emb t)) j) t := by
    rw [← fderiv_apply_single_eq_gradient]
    exact (hu.differentiable one_ne_zero (emb t)).hasFDerivAt.comp_hasDerivAt t hd_emb
  rw [hd_comp.deriv]

/-- **`N`-function Gagliardo–Nirenberg–Troisi slice inequality.** For `N ≥ 2` and `N` compactly
supported `C¹` functions `f_1, …, f_N` on `ℝ^N`,
`∫ ∏_j |f_j(x)|^{1/(N-1)} dx ≤ ∏_j (∫ |D_j f_j(x)| dx)^{1/(N-1)}`. -/
theorem lintegral_prod_rpow_le_prod_lintegral_partialDeriv
    {N : ℕ} (hN : 2 ≤ N) {f : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hsupp : ∀ j, HasCompactSupport (f j)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N),
        ∏ j : Fin N, ENNReal.ofReal (|f j x|) ^ (1 / ((N : ℝ) - 1)) ≤
      ∏ j : Fin N,
        (∫⁻ x : EuclideanSpace ℝ (Fin N), ‖(∇ (f j) x) j‖ₑ) ^ (1 / ((N : ℝ) - 1)) := by
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hq0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  have hmeas_lhs : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ∏ j : Fin N, ENNReal.ofReal (|f j x|) ^ (1 / ((N : ℝ) - 1))) :=
    Finset.measurable_fun_prod _ fun j _ ↦
      (ENNReal.measurable_ofReal.comp (hf j).continuous.norm.measurable).pow_const _
  have hmeas_rhs : ∀ j : Fin N,
      Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖(∇ (f j) x) j‖ₑ) :=
    fun j ↦ (continuous_gradient_coord (hf j) j).eNorm.measurable
  rw [← (PiLp.volume_preserving_toLp (Fin N)).lintegral_comp hmeas_lhs]
  simp_rw [← (PiLp.volume_preserving_toLp (Fin N)).lintegral_comp (hmeas_rhs _)]
  refine (lintegral_mono fun y ↦ Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ hq0).trans
    (lintegral_prod_lintegral_slice_pow_le hN fun j ↦
      (hmeas_rhs j).comp (PiLp.volume_preserving_toLp (Fin N)).measurable)
  rw [← Real.eNorm_eq_ofReal_abs]
  exact enorm_le_lintegral_partialDeriv_slice (hf j) (hsupp j) y j

/-- **Gagliardo–Nirenberg–Troisi `L^{N / (N - 1)}` slice inequality for test functions.**
For `N ≥ 2` and `φ ∈ 𝓓(Omega, ℝ)`,
`‖φ‖_{L^{N/(N-1)}(Omega)} ≤ ∏_{j : Fin N} ‖D_j φ‖_{L^1(Omega)}^{1/N}`. -/
theorem eLpNorm_testFunction_rpow_div_le_prod_eLpNorm_one
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))} (phi : 𝓓(Omega, ℝ)) :
    eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ∏ j : Fin N, (eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) 1
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) ^ (1 / (N : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let p : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hp_pos : 0 < p := by positivity
  have hcd := contDiff_one_test phi
  have hgc := continuous_gradient_coord hcd
  rw [eLpNorm_restrict_eq_of_support_subset phi.continuous.aestronglyMeasurable
    ((subset_tsupport _).trans phi.tsupport_subset)]
  simp_rw [show ∀ j : Fin N,
      eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) 1
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) =
      eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) 1 volume from fun j ↦
    eLpNorm_restrict_eq_of_support_subset (hgc j).aestronglyMeasurable
      (gradient_coord_support_subset phi j)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top phi.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
  have hprod_eq : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖(phi : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ^ p =
        ∏ _j : Fin N, ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^
          (1 / ((N : ℝ) - 1)) := fun x ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; dsimp only [p]; field_simp [hN1pos.ne']
  simp_rw [hprod_eq]
  have hslice := lintegral_prod_rpow_le_prod_lintegral_partialDeriv hN
    (f := fun _ ↦ (phi : EuclideanSpace ℝ (Fin N) → ℝ))
    (fun _ ↦ hcd) (fun _ ↦ phi.hasCompactSupport)
  have hinv_nn : 0 ≤ 1 / p := by positivity
  refine (ENNReal.rpow_le_rpow hslice hinv_nn).trans_eq
    ((ENNReal.prod_rpow_of_nonneg hinv_nn).symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_))
  rw [← ENNReal.rpow_mul, eLpNorm_one_eq_lintegral_eNorm (hgc j).aestronglyMeasurable]
  congr 1; dsimp only [p]; field_simp [hNpos.ne', hN1pos.ne']

/-! ### Smooth power functions and globally Lipschitz power cutoffs -/

private lemma continuousAt_mul_rpow_realSign {g : ℝ → ℝ} (hg : Continuous g)
    {γ : ℝ} (hγ : 1 < γ) (t : ℝ) (hg0 : g 0 = 0) :
    ContinuousAt (fun s : ℝ ↦ γ * g s ^ (γ - 1) * realSign s) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have h_eq : (fun s : ℝ ↦ γ * g s ^ (γ - 1) * realSign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ γ * g s ^ (γ - 1) * (-1) := by
      filter_upwards [eventually_lt_nhds hlt] with s hs; rw [realSign_of_neg hs]
    exact ContinuousAt.congr
      ((continuous_const.mul (hg.rpow_const fun _ ↦
        Or.inr (by linarith))).mul continuous_const).continuousAt h_eq.symm
  · rw [ContinuousAt, realSign_zero, mul_zero]
    have hcont : ContinuousAt (fun s : ℝ ↦ g s ^ (γ - 1)) 0 :=
      (hg.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hlim : Tendsto (fun s : ℝ ↦ |γ| * |g s ^ (γ - 1)|) (𝓝 0) (𝓝 0) := by
      simpa [hg0, Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using
        (tendsto_const_nhds.mul hcont.norm.tendsto)
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_realSign_le_one s)
  · have h_eq : (fun s : ℝ ↦ γ * g s ^ (γ - 1) * realSign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ γ * g s ^ (γ - 1) * 1 := by
      filter_upwards [eventually_gt_nhds hgt] with s hs; rw [realSign_of_pos hs]
    exact ContinuousAt.congr
      ((continuous_const.mul (hg.rpow_const fun _ ↦
        Or.inr (by linarith))).mul continuous_const).continuousAt h_eq.symm

private lemma hasDerivAt_abs_rpow {γ : ℝ} (hγ : 1 < γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ γ) (γ * |t| ^ (γ - 1) * realSign t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have h_eq : (fun s : ℝ ↦ |s| ^ γ) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ γ := by
      filter_upwards [eventually_lt_nhds hlt] with s hs; rw [abs_of_neg hs]
    rw [h_eq.hasDerivAt_iff, abs_of_neg hlt, realSign_of_neg hlt]
    simpa using ((hasDerivAt_neg t).rpow_const (Or.inl (neg_pos.mpr hlt).ne'))
  · simp only [abs_zero, Real.zero_rpow (by linarith : γ - 1 ≠ 0), mul_zero, zero_mul]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    have hcont : ContinuousAt (fun s : ℝ ↦ |s| ^ (γ - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (γ - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using hcont.tendsto
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with s hs2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)] at hs2
    rw [abs_zero, Real.zero_rpow (by linarith : γ ≠ 0), sub_zero, sub_zero, smul_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_rpow_of_nonneg (abs_nonneg s), abs_abs]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [Real.zero_rpow (by linarith : γ ≠ 0)]
    · rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add (abs_pos.mpr hs0), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hs2.le (abs_nonneg s)
  · have h_eq : (fun s : ℝ ↦ |s| ^ γ) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ γ := by
      filter_upwards [eventually_gt_nhds hgt] with s hs; rw [abs_of_pos hs]
    rw [h_eq.hasDerivAt_iff, abs_of_pos hgt, realSign_of_pos hgt, mul_one]
    simpa using (hasDerivAt_id t).rpow_const (Or.inl hgt.ne')

private lemma contDiff_abs_rpow {γ : ℝ} (hγ : 1 < γ) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ γ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_abs_rpow hγ t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ |t| ^ γ) = fun t ↦ γ * |t| ^ (γ - 1) * realSign t from
    funext fun t ↦ (hasDerivAt_abs_rpow hγ t).deriv, continuous_iff_continuousAt]
  exact fun t ↦ continuousAt_mul_rpow_realSign continuous_abs hγ t abs_zero

private def absRpowCutoff (γ R t : ℝ) : ℝ :=
  if t < -R then R ^ γ + γ * R ^ (γ - 1) * (-t - R)
  else if R < t then R ^ γ + γ * R ^ (γ - 1) * (t - R) else |t| ^ γ

private lemma absRpowCutoff_zero {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    absRpowCutoff γ R 0 = 0 := by
  rw [absRpowCutoff]; split_ifs <;> try linarith
  simp [Real.zero_rpow (by linarith : γ ≠ 0)]

private lemma absRpowCutoff_eq_of_abs_le {γ R t : ℝ} (ht : |t| ≤ R) :
    absRpowCutoff γ R t = |t| ^ γ := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [absRpowCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h2)]

private lemma hasDerivAt_of_piecewise_ball {f g₁ g₂ : ℝ → ℝ} {t₀ d δ : ℝ} (hδ : 0 < δ)
    (h1 : HasDerivAt g₁ d t₀) (h2 : HasDerivAt g₂ d t₀)
    (hf1 : ∀ s ∈ Metric.ball t₀ δ, s ≤ t₀ → f s = g₁ s)
    (hf2 : ∀ s ∈ Metric.ball t₀ δ, t₀ ≤ s → f s = g₂ s) : HasDerivAt f d t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h1 h2 ⊢; intro c hc
  filter_upwards [Metric.ball_mem_nhds t₀ hδ, h1 hc, h2 hc] with s hs h1s h2s
  rcases le_or_gt s t₀ with hle | hgt
  · rw [hf1 s hs hle, hf1 t₀ (Metric.mem_ball_self hδ) le_rfl]; exact h1s
  · rw [hf2 s hs hgt.le, hf2 t₀ (Metric.mem_ball_self hδ) le_rfl]; exact h2s

private lemma hasDerivAt_absRpowCutoff_left (γ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ R ^ γ + γ * R ^ (γ - 1) * (-s - R))
      (γ * R ^ (γ - 1) * (-1)) t := by
  simpa using (((hasDerivAt_neg t).sub_const R).const_mul (γ * R ^ (γ - 1))).const_add (R ^ γ)

private lemma hasDerivAt_absRpowCutoff_right (γ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ R ^ γ + γ * R ^ (γ - 1) * (s - R)) (γ * R ^ (γ - 1)) t := by
  simpa using (((hasDerivAt_id t).sub_const R).const_mul (γ * R ^ (γ - 1))).const_add (R ^ γ)

private lemma hasDerivAt_absRpowCutoff {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) (t : ℝ) :
    HasDerivAt (absRpowCutoff γ R) (γ * (min |t| R) ^ (γ - 1) * realSign t) t := by
  rcases lt_trichotomy t (-R) with hlt | rfl | hgt1
  · have h_eq : absRpowCutoff γ R =ᶠ[𝓝 t]
        fun s : ℝ ↦ R ^ γ + γ * R ^ (γ - 1) * (-s - R) := by
      filter_upwards [eventually_lt_nhds hlt] with s hs
      rw [absRpowCutoff, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    rw [h_eq.hasDerivAt_iff, min_eq_right (by linarith [le_abs_self (-t), abs_neg t]),
      realSign_of_neg (by linarith)]
    exact hasDerivAt_absRpowCutoff_left γ R t
  · have hd2 : HasDerivAt (fun s : ℝ ↦ |s| ^ γ) (γ * R ^ (γ - 1) * (-1)) (-R) := by
      simpa [abs_neg, abs_of_pos hR, realSign_of_neg (neg_lt_zero.mpr hR)] using
        hasDerivAt_abs_rpow hγ (-R)
    rw [abs_neg, min_eq_right (le_abs_self R), realSign_of_neg (neg_lt_zero.mpr hR)]
    refine hasDerivAt_of_piecewise_ball hR (hasDerivAt_absRpowCutoff_left γ R (-R)) hd2
      (fun s _ hs ↦ ?_) (fun s hs hge ↦ ?_)
    · rcases lt_or_eq_of_le hs with hlt | rfl
      · rw [absRpowCutoff, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      · rw [absRpowCutoff_eq_of_abs_le (by simp [abs_of_pos hR]), abs_neg, abs_of_pos hR]; ring
    · rw [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add, abs_lt] at hs
      exact absRpowCutoff_eq_of_abs_le (abs_le.mpr ⟨hge, by linarith⟩)
  · rcases lt_trichotomy t R with hlt2 | h_eq2 | hgt2
    · have h_eq : absRpowCutoff γ R =ᶠ[𝓝 t] fun s : ℝ ↦ |s| ^ γ := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact absRpowCutoff_eq_of_abs_le (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
      rw [h_eq.hasDerivAt_iff, min_eq_left (abs_le.mpr ⟨hgt1.le, hlt2.le⟩)]
      exact hasDerivAt_abs_rpow hγ t
    · rw [h_eq2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ |s| ^ γ) (γ * R ^ (γ - 1)) R := by
        simpa [abs_of_pos hR, realSign_of_pos hR] using hasDerivAt_abs_rpow hγ R
      rw [abs_of_pos hR, min_eq_right le_rfl, realSign_of_pos hR, mul_one]
      refine hasDerivAt_of_piecewise_ball hR hd1 (hasDerivAt_absRpowCutoff_right γ R R)
        (fun s hs hle ↦ ?_) (fun s _ hge ↦ ?_)
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        exact absRpowCutoff_eq_of_abs_le (abs_le.mpr ⟨by linarith, hle⟩)
      · rcases lt_or_eq_of_le hge with hgt | rfl
        · rw [absRpowCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith)),
            ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        · rw [absRpowCutoff_eq_of_abs_le (by simp [abs_of_pos hR]), abs_of_pos hR]; ring
    · have h_eq : absRpowCutoff γ R =ᶠ[𝓝 t]
          fun s : ℝ ↦ R ^ γ + γ * R ^ (γ - 1) * (s - R) := by
        filter_upwards [eventually_gt_nhds hgt2] with s hs
        rw [absRpowCutoff, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith)),
          ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      rw [h_eq.hasDerivAt_iff, min_eq_right (by linarith [le_abs_self t]),
        realSign_of_pos (by linarith), mul_one]
      exact hasDerivAt_absRpowCutoff_right γ R t

private lemma contDiff_absRpowCutoff {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    ContDiff ℝ 1 (absRpowCutoff γ R) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_absRpowCutoff hγ hR t).differentiableAt, ?_⟩
  rw [show deriv (absRpowCutoff γ R) = fun t ↦ γ * (min |t| R) ^ (γ - 1) * realSign t from
    funext fun t ↦ (hasDerivAt_absRpowCutoff hγ hR t).deriv, continuous_iff_continuousAt]
  exact fun t ↦ continuousAt_mul_rpow_realSign (continuous_abs.min continuous_const) hγ t
    (by simp [min_eq_left hR.le])

private lemma nnnorm_deriv_absRpowCutoff_le {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) (t : ℝ) :
    ‖deriv (absRpowCutoff γ R) t‖₊ ≤ (γ * R ^ (γ - 1)).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_absRpowCutoff hγ hR t).deriv, abs_mul, abs_mul, abs_of_pos (by linarith),
    abs_of_nonneg (Real.rpow_nonneg (le_min (abs_nonneg t) hR.le) _),
    Real.coe_toNNReal _ (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) (abs_realSign_le_one t)).trans ?_
  gcongr; exact min_le_right |t| R

/-! ### Troisi's anisotropic Sobolev embedding inequality (Eq. (7)) -/

private lemma ennreal_rpow_le_of_le_mul_rpow_one_sub {I A : ℝ≥0∞} {θ : ℝ}
    (hI0 : I ≠ 0) (hItop : I ≠ ∞) (hθ1 : 0 ≤ 1 - θ) (hle : I ≤ A * I ^ (1 - θ)) : I ^ θ ≤ A := by
  have hsplit : I = I ^ θ * I ^ (1 - θ) := by
    rw [← ENNReal.rpow_add _ _ hI0 hItop, add_sub_cancel, ENNReal.rpow_one]
  have hpow_ne_zero : I ^ (1 - θ) ≠ 0 := fun h0 ↦ by
    rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hI0 h1
    · exact hItop h2
  exact (ENNReal.mul_le_mul_iff_left hpow_ne_zero
    (ENNReal.rpow_ne_top_of_nonneg hθ1 hItop)).mp (hsplit.symm.trans_le hle)

private def troisiExp {N : ℕ} (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  1 + anisoSobolevConj p * (p j - 1) / p j

private lemma troisiExp_pos {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) (j : Fin N) : 0 < troisiExp p j := by
  have hpstar := anisoSobolevConj_pos (p := p) (by omega) (fun i ↦ by linarith [hp i]) hpN
  have hpj : 0 < p j := by linarith [hp j]
  have hpj1 : 0 ≤ p j - 1 := sub_nonneg.mpr (hp j)
  dsimp only [troisiExp]; linarith [show 0 ≤ anisoSobolevConj p * (p j - 1) / p j by positivity]

private lemma troisiExp_gt_one_of_one_lt {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) {j : Fin N} (hpj : 1 < p j) :
    1 < troisiExp p j := by
  have hpstar := anisoSobolevConj_pos (p := p) (by omega) (fun i ↦ by linarith [hp i]) hpN
  have hpj0 : 0 < p j := by linarith
  have hpj1 : 0 < p j - 1 := sub_pos.mpr hpj
  dsimp only [troisiExp]; linarith [show 0 < anisoSobolevConj p * (p j - 1) / p j by positivity]

private lemma troisiExp_sum_div_sub_one {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) :
    (∑ j : Fin N, troisiExp p j) / ((N : ℝ) - 1) = anisoSobolevConj p := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hpbar_pos := anisoHarmonicMean_pos (p := p) (by omega) (fun j ↦ by linarith [hp j])
  have hpstar_pos := anisoSobolevConj_pos (p := p) (by omega) (fun j ↦ by linarith [hp j]) hpN
  have hsum_inv : ∑ j : Fin N, (p j)⁻¹ = (N : ℝ) * (anisoHarmonicMean p)⁻¹ := by
    rw [inv_anisoHarmonicMean p, mul_div_cancel₀ _ hNpos.ne']
  have hsum_ratio :
      ∑ j : Fin N, (p j - 1) / p j = (N : ℝ) - 1 - (N : ℝ) / anisoSobolevConj p := by
    simp_rw [show ∀ j : Fin N, (p j - 1) / p j = 1 - (p j)⁻¹ from fun j ↦ by
      field_simp [show p j ≠ 0 by linarith [hp j]],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_inv, div_eq_mul_inv, inv_anisoSobolevConj hpbar_pos.ne']
    ring_nf; rw [mul_inv_cancel₀ hNpos.ne']; ring
  have hsum_exp : ∑ j : Fin N, troisiExp p j = ((N : ℝ) - 1) * anisoSobolevConj p := by
    simp_rw [troisiExp]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one,
      show ∑ j : Fin N, anisoSobolevConj p * (p j - 1) / p j =
        anisoSobolevConj p * ∑ j : Fin N, (p j - 1) / p j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hsum_ratio]
    field_simp [hpstar_pos.ne']; ring
  rw [div_eq_iff hN1_ne, hsum_exp, mul_comm]

private lemma troisi_sum_ratio_eq {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) :
    ∑ j : Fin N, ((p j - 1) / p j) * (1 / ((N : ℝ) - 1)) =
      1 - (N : ℝ) / (((N : ℝ) - 1) * anisoSobolevConj p) := by
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hpstar_pos := anisoSobolevConj_pos (p := p) (by omega) (fun j ↦ by linarith [hp j]) hpN
  have hsum_exp : ∑ j : Fin N, troisiExp p j = ((N : ℝ) - 1) * anisoSobolevConj p :=
    ((div_eq_iff hN1_ne).mp (troisiExp_sum_div_sub_one hN hp hpN)).trans (mul_comm _ _)
  have hsum : anisoSobolevConj p * ∑ j : Fin N, (p j - 1) / p j =
      ((N : ℝ) - 1) * anisoSobolevConj p - (N : ℝ) := by
    rw [Finset.mul_sum]; simp_rw [show ∀ j : Fin N,
      anisoSobolevConj p * ((p j - 1) / p j) = troisiExp p j - 1 from fun _ ↦ by
        dsimp only [troisiExp]; ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_exp]
  rw [← Finset.sum_mul, (eq_div_iff hpstar_pos.ne').mpr (by linarith :
    (∑ j : Fin N, (p j - 1) / p j) * anisoSobolevConj p =
      ((N : ℝ) - 1) * anisoSobolevConj p - (N : ℝ))]
  field_simp [hN1_ne, hpstar_pos.ne']

private lemma troisi_lintegral_branch_le {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) (phi : 𝓓(Omega, ℝ)) (j : Fin N) :
    ∃ (f : EuclideanSpace ℝ (Fin N) → ℝ),
      ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, ENNReal.ofReal (|f x|) =
        ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ troisiExp p j) ∧
      ∫⁻ x : EuclideanSpace ℝ (Fin N), ‖(∇ f x) j‖ₑ ≤
        ENNReal.ofReal (troisiExp p j) *
          (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ anisoSobolevConj p) ^
              ((p j - 1) / p j) *
          eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) (ENNReal.ofReal (p j))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hcd := contDiff_one_test phi
  have hgc := continuous_gradient_coord hcd j
  have hsupp_d := gradient_coord_support_subset phi j
  rcases eq_or_lt_of_le (hp j) with hpj1 | hpj_gt1
  · refine ⟨(phi : EuclideanSpace ℝ (Fin N) → ℝ), hcd, phi.hasCompactSupport,
      fun _ ↦ by simp [troisiExp, ← hpj1], ?_⟩
    rw [show troisiExp p j = 1 by simp [troisiExp, ← hpj1],
      show (p j - 1) / p j = 0 by simp [← hpj1], ENNReal.ofReal_one, ENNReal.rpow_zero,
      mul_one, one_mul, ← hpj1, ENNReal.ofReal_one,
      eLpNorm_one_eq_lintegral_eNorm hgc.aestronglyMeasurable.restrict,
      setLIntegral_eq_of_support_subset (fun x hx ↦ hsupp_d (by simpa using hx))]
  · have hγ : 1 < troisiExp p j := troisiExp_gt_one_of_one_lt hN hp hpN hpj_gt1
    refine ⟨fun x ↦ |(phi : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ troisiExp p j,
      (contDiff_abs_rpow hγ).comp hcd,
      HasCompactSupport.comp_left (g := fun s : ℝ ↦ |s| ^ troisiExp p j) phi.hasCompactSupport
        (by rw [abs_zero, Real.zero_rpow (by linarith : troisiExp p j ≠ 0)]),
      fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)], ?_⟩
    have hderiv_eq : ∀ x : EuclideanSpace ℝ (Fin N),
        (∇ (fun y ↦ |(phi : EuclideanSpace ℝ (Fin N) → ℝ) y| ^ troisiExp p j) x) j =
          (troisiExp p j * |(phi : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ (troisiExp p j - 1) *
            realSign ((phi : EuclideanSpace ℝ (Fin N) → ℝ) x)) *
            (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j := fun x ↦ by
      rw [← fderiv_apply_single_eq_gradient]
      change (fderiv ℝ ((fun s : ℝ ↦ |s| ^ troisiExp p j) ∘
          (phi : EuclideanSpace ℝ (Fin N) → ℝ)) x) (EuclideanSpace.single j (1 : ℝ)) = _
      rw [fderiv_comp x (hasDerivAt_abs_rpow hγ _).differentiableAt
          (hcd.differentiable one_ne_zero x), ContinuousLinearMap.comp_apply,
        fderiv_apply_single_eq_gradient, (hasDerivAt_abs_rpow hγ _).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm ((∇ _ x) j)]
    let qj : ℝ := p j / (p j - 1)
    have hpj0 : 0 < p j := by linarith
    have hpj1 : 0 < p j - 1 := sub_pos.mpr hpj_gt1
    have hconj : Real.HolderConjugate qj (p j) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp only [qj]; rw [one_lt_div hpj1]; linarith,
        by dsimp only [qj]; field_simp [hpj0.ne', hpj1.ne']; ring⟩
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin N),
        ‖(∇ (fun y ↦ |(phi : EuclideanSpace ℝ (Fin N) → ℝ) y| ^ troisiExp p j) x) j‖ₑ ≤
          ENNReal.ofReal (troisiExp p j) *
            ((Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
              (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
                (troisiExp p j - 1)) x *
              ‖(∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) := fun x ↦ by
      rw [hderiv_eq x, Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by linarith : 0 < troisiExp p j),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hreal : troisiExp p j * |(phi : EuclideanSpace ℝ (Fin N) → ℝ) x| ^
          (troisiExp p j - 1) * |realSign ((phi : EuclideanSpace ℝ (Fin N) → ℝ) x)| *
          |(∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j| ≤
          troisiExp p j * (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ (troisiExp p j - 1) *
            |(∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (abs_realSign_le_one _)) (abs_nonneg _)
      by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N)))
      · refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
        rw [indicator_of_mem hxO, ENNReal.ofReal_mul (by linarith),
          ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
          ← Real.eNorm_eq_ofReal_abs]
      · simp [Function.notMem_support.mp fun hmem ↦ hxO (hsupp_d hmem)]
    have hmeas_ind : Measurable ((Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
        (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
          (troisiExp p j - 1))) :=
      ((ENNReal.measurable_ofReal.comp phi.continuous.norm.measurable).pow_const _).indicator
        Omega.isOpen.measurableSet
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      hmeas_ind.aemeasurable hgc.eNorm.aemeasurable
    have hexp_mul : (troisiExp p j - 1) * qj = anisoSobolevConj p := by
      dsimp only [troisiExp, qj]; field_simp [hpj0.ne', hpj1.ne']; ring
    have hterm1 : (∫⁻ x, ((Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
        (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
          (troisiExp p j - 1)) x) ^ qj) ^ (1 / qj) =
        (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ anisoSobolevConj p) ^
            ((p j - 1) / p j) := by
      have hpow_ind : ∀ x : EuclideanSpace ℝ (Fin N),
          ((Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
            (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
              (troisiExp p j - 1)) x) ^ qj =
            (Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
              (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
                anisoSobolevConj p) x := fun x ↦ by
        by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N)))
        · simp [indicator_of_mem hxO, ← ENNReal.rpow_mul, hexp_mul]
        · simp [indicator_of_notMem hxO, ENNReal.zero_rpow_of_pos hconj.pos]
      simp_rw [hpow_ind]; rw [lintegral_indicator Omega.isOpen.measurableSet]
      congr 1; dsimp only [qj]; field_simp [hpj0.ne', hpj1.ne']
    have hterm2 : (∫⁻ x, ‖(∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ ^ p j) ^ (1 / p j) =
        eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
          (ENNReal.ofReal (p j)) μ := by
      rw [eLpNorm_restrict_eq_of_support_subset hgc.aestronglyMeasurable hsupp_d,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpj0).ne'
          ENNReal.ofReal_ne_top hgc.aestronglyMeasurable, ENNReal.toReal_ofReal hpj0.le]
    calc ∫⁻ x, ‖(∇ (fun y ↦ |(phi : EuclideanSpace ℝ (Fin N) → ℝ) y| ^ troisiExp p j) x) j‖ₑ
        ≤ ENNReal.ofReal (troisiExp p j) *
            ∫⁻ x, ((Omega : Set (EuclideanSpace ℝ (Fin N))).indicator
              (fun y ↦ ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) y|) ^
                (troisiExp p j - 1)) x *
              ‖(∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) :=
          (lintegral_mono hpoint).trans_eq
            (lintegral_const_mul _ (hmeas_ind.mul hgc.eNorm.measurable))
      _ ≤ ENNReal.ofReal (troisiExp p j) *
            ((∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
              ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ anisoSobolevConj p) ^
                ((p j - 1) / p j) *
             eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
              (ENNReal.ofReal (p j)) μ) := by rw [← hterm1, ← hterm2]; gcongr; exact hholder
      _ = _ := by rw [mul_assoc]

private lemma eLpNorm_testFunction_anisoSobolevConj_le
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j) (hpN : anisoHarmonicMean p < N) (phi : 𝓓(Omega, ℝ)) :
    eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal (anisoSobolevConj p))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal ((∏ j : Fin N, troisiExp p j) ^ (1 / (N : ℝ))) *
        ∏ j : Fin N, eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
          (ENNReal.ofReal (p j))
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / (N : ℝ)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hpstar_pos := anisoSobolevConj_pos (p := p) (by omega) (fun i ↦ by linarith [hp i]) hpN
  have hq0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  have hexp_pos : ∀ j : Fin N, 0 < troisiExp p j := troisiExp_pos hN hp hpN
  choose f hf_cd hf_supp hf_val hf_deriv using fun j ↦ troisi_lintegral_branch_le hN hp hpN phi j
  let I : ℝ≥0∞ := ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
    ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ anisoSobolevConj p
  have hI_eq : eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (anisoSobolevConj p)) μ = I ^ (1 / anisoSobolevConj p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
      ENNReal.ofReal_ne_top phi.continuous.aestronglyMeasurable.restrict,
      ENNReal.toReal_ofReal hpstar_pos.le]
    congr 2; ext x; rw [Real.eNorm_eq_ofReal_abs]
  rw [hI_eq]
  rcases eq_or_ne I 0 with hI0 | hI_ne0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  have hI_lt_top : I < ∞ := by
    have hlt := ((phi.continuous.memLp_of_hasCompactSupport (μ := volume)
      phi.hasCompactSupport).restrict (Omega : Set (EuclideanSpace ℝ (Fin N))) :
        MemLp _ (ENNReal.ofReal (anisoSobolevConj p)) μ).eLpNorm_lt_top
    rw [hI_eq] at hlt
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt; exact lt_irrefl ∞ hlt
  have hprod_val : ∀ x : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (|(phi : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ anisoSobolevConj p =
        ∏ j : Fin N, ENNReal.ofReal (|f j x|) ^ (1 / ((N : ℝ) - 1)) := fun x ↦ by
    simp_rw [hf_val, ← ENNReal.rpow_mul]
    rw [← ennreal_rpow_sum_eq_prod Finset.univ _
        (fun j _ ↦ mul_nonneg (hexp_pos j).le hq0),
      ← Finset.sum_mul, one_div, ← div_eq_mul_inv, troisiExp_sum_div_sub_one hN hp hpN]
  have hsum_ratio := troisi_sum_ratio_eq hN hp hpN
  have hI_le : I ≤
      (∏ j : Fin N, ENNReal.ofReal (troisiExp p j) ^ (1 / ((N : ℝ) - 1))) *
      (∏ j : Fin N, eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
        (ENNReal.ofReal (p j)) μ ^ (1 / ((N : ℝ) - 1))) *
      I ^ (1 - (N : ℝ) / (((N : ℝ) - 1) * anisoSobolevConj p)) := by
    calc I ≤ ∫⁻ x : EuclideanSpace ℝ (Fin N),
            ∏ j : Fin N, ENNReal.ofReal (|f j x|) ^ (1 / ((N : ℝ) - 1)) := by
          refine (setLIntegral_le_lintegral _ _).trans_eq ?_; simp_rw [hprod_val]
      _ ≤ ∏ j : Fin N, (ENNReal.ofReal (troisiExp p j) * I ^ ((p j - 1) / p j) *
            eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
              (ENNReal.ofReal (p j)) μ) ^ (1 / ((N : ℝ) - 1)) :=
          (lintegral_prod_rpow_le_prod_lintegral_partialDeriv hN hf_cd hf_supp).trans
            (Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hf_deriv j) hq0)
      _ = (∏ j : Fin N, ENNReal.ofReal (troisiExp p j) ^ (1 / ((N : ℝ) - 1))) *
          (∏ j : Fin N, eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
            (ENNReal.ofReal (p j)) μ ^ (1 / ((N : ℝ) - 1))) *
          I ^ (1 - (N : ℝ) / (((N : ℝ) - 1) * anisoSobolevConj p)) := by
          have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin N)),
              0 ≤ (p j - 1) / p j * (1 / ((N : ℝ) - 1)) := fun j _ ↦
            mul_nonneg (div_nonneg (sub_nonneg.mpr (hp j)) (by linarith [hp j])) hq0
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, Finset.prod_mul_distrib,
            ← ENNReal.rpow_mul]
          rw [← ennreal_rpow_sum_eq_prod Finset.univ I hterm_nn, hsum_ratio]; ring
  have hsub_nn : 0 ≤ 1 - (N : ℝ) / (((N : ℝ) - 1) * anisoSobolevConj p) := by
    rw [← hsum_ratio]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (sub_nonneg.mpr (hp j)) (by linarith [hp j])) hq0
  have houter_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := by positivity
  have hraised := ENNReal.rpow_le_rpow
    (ennreal_rpow_le_of_le_mul_rpow_one_sub hI_ne0 hI_lt_top.ne hsub_nn hI_le) houter_nn
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ houter_nn,
    ← ENNReal.prod_rpow_of_nonneg houter_nn, ← ENNReal.prod_rpow_of_nonneg houter_nn,
    show (N : ℝ) / (((N : ℝ) - 1) * anisoSobolevConj p) * (((N : ℝ) - 1) / (N : ℝ)) =
      1 / anisoSobolevConj p by field_simp [hNpos.ne', hN1pos.ne', hpstar_pos.ne']] at hraised
  simp_rw [← ENNReal.rpow_mul,
    show 1 / ((N : ℝ) - 1) * (((N : ℝ) - 1) / (N : ℝ)) = 1 / (N : ℝ) by
      field_simp [hNpos.ne', hN1pos.ne']] at hraised
  refine hraised.trans_eq ?_; congr 1
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hexp_pos j).le)
      (by positivity),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hexp_pos j).le,
    ENNReal.prod_rpow_of_nonneg (by positivity)]

/-- **Troisi's anisotropic Sobolev embedding inequality (Eq. (7)).**
For `N ≥ 2`, `Omega ⊆ EuclideanSpace ℝ (Fin N)` bounded open, `p : Fin N → ℝ` with
`1 ≤ p j` and `anisoHarmonicMean p < N`, and every exponent `1 ≤ δ ≤ anisoSobolevConj p`,
there exists `C_1 > 0` such that every `v ∈ W_0^{1, p}(Omega)` satisfies `v ∈ L^δ(Omega)` and
`‖v‖_{L^δ(Omega)} ≤ C_1 * ∏ j : Fin N, ‖D_j v‖_{L^{p_j}(Omega)}^{1/N}`. -/
theorem W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hpN : anisoHarmonicMean p < N)
    {δ : ℝ} (hδ1 : 1 ≤ δ) (hδstar : δ ≤ anisoSobolevConj p) :
    ∃ C_1 > 0, ∀ v : W1p0Aniso Omega p,
      MemLp (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal δ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (eLpNorm (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal δ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
        C_1 * ∏ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (1 / (N : ℝ)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have _ := isFiniteMeasure_restrict_of_isBounded hOmega
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ1
  have hp : ∀ j, 1 ≤ p j := Fact.out
  have hpstar_pos := anisoSobolevConj_pos (p := p) (by omega) (fun i ↦ by linarith [hp i]) hpN
  let C₀ : ℝ := (∏ j : Fin N, troisiExp p j) ^ (1 / (N : ℝ))
  have hC₀_pos : 0 < C₀ :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ troisiExp_pos hN hp hpN j) _
  let M : ℝ := ((μ Set.univ) ^ (1 / δ - 1 / anisoSobolevConj p)).toReal
  let C₁ : ℝ := M * C₀ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun v ↦ ?_⟩
  have htest_bound : ∀ phi : 𝓓(Omega, ℝ),
      eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal δ) μ ≤
        ENNReal.ofReal (C₁ * ∏ j : Fin N,
          ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^
            (1 / (N : ℝ))) := fun phi ↦ by
    have hsub_nn : 0 ≤ 1 / δ - 1 / anisoSobolevConj p := by
      rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hδ0 hδstar
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ) (ENNReal.ofReal_le_ofReal hδstar) phi.continuous.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hδ0.le, ENNReal.toReal_ofReal hpstar_pos.le] at hholder
    have hcrit := eLpNorm_testFunction_anisoSobolevConj_le hN hp hpN phi
    have hnorm_prod : (∏ j : Fin N,
        eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
          (ENNReal.ofReal (p j)) μ ^ (1 / (N : ℝ))) =
        ENNReal.ofReal (∏ j : Fin N,
          ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^
            (1 / (N : ℝ))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (lp_norm_nonneg _) _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.partialDerivLp_ofTestFunction_ae phi j),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal (memLp_gradient_coord_test phi j (p j)).eLpNorm_ne_top]
    have hprod_nn : 0 ≤ ∏ j : Fin N,
        ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^ (1 / (N : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (lp_norm_nonneg _) _
    calc eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal δ) μ
        ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal (∏ j : Fin N,
            ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^
              (1 / (N : ℝ)))) * (μ Set.univ) ^ (1 / δ - 1 / anisoSobolevConj p) :=
          hholder.trans (by gcongr; rwa [← hnorm_prod])
      _ = ENNReal.ofReal (M * C₀ * ∏ j : Fin N,
            ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^
              (1 / (N : ℝ))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hC₀_pos.le),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hsub_nn (measure_ne_top μ _))]
          ring
      _ ≤ ENNReal.ofReal (C₁ * ∏ j : Fin N,
            ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ ^
              (1 / (N : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith)
            hprod_nn)
  obtain ⟨φ, hφ⟩ := exists_seq_testFunction_tendsto v
  obtain ⟨ns, hns, hae_val⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_value_of_tendsto_W1p0Aniso hφ)).exists_seq_tendsto_ae
  have hae_phi : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (φ (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop
      (𝓝 ((W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ) x)) := by
    filter_upwards [hae_val, ae_all_iff.mpr fun k ↦
      W1p0Aniso.value_ofTestFunction_ae (p := p) (φ (ns k))] with x hx hphi_k
    exact hx.congr fun k ↦ hphi_k k
  have hrhs_lim : Tendsto
      (fun k ↦ ENNReal.ofReal (C₁ * ∏ j : Fin N,
        ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) (φ (ns k))) j‖ ^
          (1 / (N : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (C₁ * ∏ j : Fin N,
        ‖W1p0Aniso.partialDerivLp v j‖ ^ (1 / (N : ℝ))))) := by
    refine ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun j _ ↦ ?_))
    have _ := aniso_fact_one_le (hp j)
    exact ((tendsto_partialDerivLp_of_tendsto hφ j).comp
      hns.tendsto_atTop).norm.rpow_const (Or.inr (by positivity))
  have hfatou : eLpNorm (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal δ) μ ≤
      ENNReal.ofReal (C₁ * ∏ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (1 / (N : ℝ))) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (φ (ns k)).continuous.aestronglyMeasurable.restrict)
      _ (Lp.aestronglyMeasurable _) hae_phi).trans
      ((liminf_le_liminf (Eventually.of_forall fun k ↦ htest_bound (φ (ns k)))).trans_eq
        hrhs_lim.liminf_eq)
  refine ⟨hfatou.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  have hrhs_nn : 0 ≤ C₁ * ∏ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ (1 / (N : ℝ)) :=
    mul_nonneg hC₁_pos.le (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (lp_norm_nonneg _) _)
  rwa [ENNReal.toReal_ofReal hrhs_nn] at hreal

/-- Every element `v ∈ W_0^{1, p}(Omega)` on a bounded open set `Omega` in dimension `N ≥ 2` with
`anisoHarmonicMean p < N` belongs to `L^{\bar{p}^*}(Omega)`. -/
theorem W1p0Aniso.memLp_value_anisoSobolevConj
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hpN : anisoHarmonicMean p < N) (v : W1p0Aniso Omega p) :
    MemLp (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (anisoSobolevConj p))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hpbar1 := anisoHarmonicMean_ge_of_forall_ge (p := p) (by omega) zero_lt_one Fact.out
  obtain ⟨_, _, hv⟩ := W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp
    hN hOmega hpN (hpbar1.trans (le_anisoSobolevConj hpN)) le_rfl
  exact (hv v).1

/-! ### Sharp power-sum corollaries (corrected Eq. (8)) -/

private lemma prod_rpow_div_N_le_sum_of_rpow_max {N : ℕ} (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {lhs : ℝ} (hlhs_nn : 0 ≤ lhs) {a : Fin N → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (hsob : lhs ≤ C₁ * ∏ j : Fin N, a j ^ (1 / (N : ℝ))) :
    lhs ^ p ⟨N - 1, by omega⟩ ≤
      (C₁ ^ p ⟨N - 1, by omega⟩ / (N : ℝ)) * ∑ j : Fin N, a j ^ p ⟨N - 1, by omega⟩ := by
  let pmax : ℝ := p ⟨N - 1, by omega⟩
  have hpmax_pos : 0 < pmax := by linarith [hp ⟨N - 1, by omega⟩]
  have hNpos : (0 : ℝ) < N := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hpow : lhs ^ pmax ≤ (C₁ * ∏ j : Fin N, a j ^ (1 / (N : ℝ))) ^ pmax :=
    Real.rpow_le_rpow hlhs_nn hsob hpmax_pos.le
  rw [Real.mul_rpow hC₁ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (ha_nn j) _),
    ← Real.finsetProd_rpow Finset.univ (fun j ↦ a j ^ (1 / (N : ℝ)))
      (fun j _ ↦ Real.rpow_nonneg (ha_nn j) _)] at hpow
  have hprod_eq : ∏ j : Fin N, (a j ^ (1 / (N : ℝ))) ^ pmax =
      ∏ j : Fin N, (a j ^ pmax) ^ (1 / (N : ℝ)) := Finset.prod_congr rfl fun j _ ↦ by
    rw [← Real.rpow_mul (ha_nn j), ← Real.rpow_mul (ha_nn j), mul_comm]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin N ↦ 1 / (N : ℝ))
    (fun j ↦ a j ^ pmax) (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne'])
    (fun j _ ↦ Real.rpow_nonneg (ha_nn j) _)
  calc lhs ^ pmax
      ≤ C₁ ^ pmax * ∏ j : Fin N, (a j ^ pmax) ^ (1 / (N : ℝ)) := by rwa [hprod_eq] at hpow
    _ ≤ C₁ ^ pmax * ∑ j : Fin N, (1 / (N : ℝ)) * a j ^ pmax :=
        mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hC₁ _)
    _ = (C₁ ^ pmax / (N : ℝ)) * ∑ j : Fin N, a j ^ pmax := by rw [← Finset.mul_sum]; ring

/-- **Sharp power-sum anisotropic Sobolev inequality for small gradients (corrected Eq. (8)).**
When `Monotone p` (`p_0 ≤ … ≤ p_{N-1}`) and `‖D_j v‖_{L^{p_j}(Omega)} ≤ 1` for all `j`,
`‖v‖_{L^{\bar{p}^*}(Omega)}^{p_{N-1}} ≤ C_1' * ∑ j : Fin N, ‖D_j v‖_{L^{p_j}(Omega)}^{p_j}`. -/
theorem W1p0Aniso.exists_norm_valueLpStar_rpow_le_sum_of_norm_le_one
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hpN : anisoHarmonicMean p < N) (hmono : Monotone p) :
    ∃ C_1' > 0, ∀ v : W1p0Aniso Omega p,
      (∀ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ≤ 1) →
      ((eLpNorm (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (anisoSobolevConj p))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) ^
        p ⟨N - 1, by omega⟩ ≤
        C_1' * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp v j‖ ^ p j := by
  have hp : ∀ j, 1 ≤ p j := Fact.out
  have hpbar1 := anisoHarmonicMean_ge_of_forall_ge (p := p) (by omega) zero_lt_one hp
  obtain ⟨C₁, hC₁_pos, hsob⟩ := W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp
    hN hOmega hpN (hpbar1.trans (le_anisoSobolevConj hpN)) le_rfl
  have hNpos : (0 : ℝ) < N := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  refine ⟨C₁ ^ p ⟨N - 1, by omega⟩ / (N : ℝ), by positivity, fun v hv1 ↦ ?_⟩
  have h1 := prod_rpow_div_N_le_sum_of_rpow_max hN hp hC₁_pos.le ENNReal.toReal_nonneg
    (fun j ↦ lp_norm_nonneg (W1p0Aniso.partialDerivLp v j)) (hsob v).2
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
  exact Real.rpow_le_rpow_of_exponent_ge' (lp_norm_nonneg _) (hv1 j) (by linarith [hp j])
    (hmono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt j.isLt)))

/-- **Unconditional power-sum anisotropic Sobolev inequality (corrected Eq. (8)).**
For `N ≥ 2`, `Omega` bounded open, `1 ≤ p j`, and `anisoHarmonicMean p < N`,
`‖v‖_{L^{\bar{p}^*}(Omega)}^{p_{N-1}} ≤ C_1' * ∑ j, (‖D_j v‖^{p_j} + ‖D_j v‖^{p_{N-1}})`. -/
theorem W1p0Aniso.exists_norm_valueLpStar_rpow_le_sum_max
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hpN : anisoHarmonicMean p < N) :
    ∃ C_1' > 0, ∀ v : W1p0Aniso Omega p,
      ((eLpNorm (W1p0Aniso.value v : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (anisoSobolevConj p))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) ^
        p ⟨N - 1, by omega⟩ ≤
        C_1' * ∑ j : Fin N,
          (‖W1p0Aniso.partialDerivLp v j‖ ^ p j +
            ‖W1p0Aniso.partialDerivLp v j‖ ^ p ⟨N - 1, by omega⟩) := by
  have hp : ∀ j, 1 ≤ p j := Fact.out
  have hpbar1 := anisoHarmonicMean_ge_of_forall_ge (p := p) (by omega) zero_lt_one hp
  obtain ⟨C₁, hC₁_pos, hsob⟩ := W1p0Aniso.exists_norm_valueLp_le_prod_norm_partialDerivLp
    hN hOmega hpN (hpbar1.trans (le_anisoSobolevConj hpN)) le_rfl
  have hNpos : (0 : ℝ) < N := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  refine ⟨C₁ ^ p ⟨N - 1, by omega⟩ / (N : ℝ), by positivity, fun v ↦ ?_⟩
  have h1 := prod_rpow_div_N_le_sum_of_rpow_max hN hp hC₁_pos.le ENNReal.toReal_nonneg
    (fun j ↦ lp_norm_nonneg (W1p0Aniso.partialDerivLp v j)) (hsob v).2
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
  exact le_add_of_nonneg_left (Real.rpow_nonneg (lp_norm_nonneg _) _)

/-! ### Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (Eq. (9)) -/

private lemma exists_common_subseq_tendsto_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} {g : Fin m → ℕ → α → ℝ} {g₀ : Fin m → α → ℝ}
    (hg : ∀ i : Fin m, TendstoInMeasure μ (g i) atTop (g₀ i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ i : Fin m, ∀ᵐ x ∂μ, Tendsto (fun k ↦ g i (ns k) x) atTop (𝓝 (g₀ i x)) := by
  induction m with
  | zero => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ns₁, hns₁, hae₁⟩ := ih (fun i ↦ hg i.castSucc)
    have hlast : TendstoInMeasure μ (fun k ↦ g (Fin.last m) (ns₁ k)) atTop (g₀ (Fin.last m)) :=
      fun ε hε ↦ (hg (Fin.last m) ε hε).comp hns₁.tendsto_atTop
    obtain ⟨ns₂, hns₂, hae₂⟩ := hlast.exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, Fin.lastCases hae₂ fun j ↦ ?_⟩
    filter_upwards [hae₁ j] with x hx; exact hx.comp hns₂.tendsto_atTop

private lemma lintegral_prod_value_rpow_le_prod_lintegral_partialDerivLp
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (w : Fin N → W1p0Aniso Omega p) :
    ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ∏ j : Fin N, ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1)) ≤
      ∏ j : Fin N,
        (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ) ^ (1 / ((N : ℝ) - 1)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have _ := isFiniteMeasure_restrict_of_isBounded hOmega
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  choose φ hφ using fun j : Fin N ↦ exists_seq_testFunction_tendsto (w j)
  obtain ⟨ns, hns, hae_val⟩ := exists_common_subseq_tendsto_ae fun j : Fin N ↦
    tendstoInMeasure_of_tendsto_Lp (tendsto_value_of_tendsto_W1p0Aniso (hφ j))
  have hae_phi : ∀ᵐ x ∂μ, ∀ j : Fin N,
      Tendsto (fun k ↦ (φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop
        (𝓝 ((W1p0Aniso.value (w j) : EuclideanSpace ℝ (Fin N) → ℝ) x)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [hae_val j, ae_all_iff.mpr fun k ↦
      W1p0Aniso.value_ofTestFunction_ae (p := p) (φ j (ns k))] with x hx hphi_k
    exact hx.congr fun k ↦ hphi_k k
  have hae_prod : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ ∏ j : Fin N,
        ENNReal.ofReal (|(φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ (1 / ((N : ℝ) - 1)))
        atTop (𝓝 (∏ j : Fin N,
          ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1)))) := by
    filter_upwards [hae_phi] with x hx
    exact ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
      (fun j _ ↦
        (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal (hx j).norm))
      (fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have htest_step : ∀ k : ℕ,
      ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ∏ j : Fin N,
          ENNReal.ofReal (|(φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^ (1 / ((N : ℝ) - 1)) ≤
        ∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ‖(∇ (φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) ^ (1 / ((N : ℝ) - 1)) :=
    fun k ↦ (setLIntegral_le_lintegral _ _).trans
      ((lintegral_prod_rpow_le_prod_lintegral_partialDeriv hN
        (fun j ↦ contDiff_one_test (φ j (ns k)))
        (fun j ↦ (φ j (ns k)).hasCompactSupport)).trans_eq
        (Finset.prod_congr rfl fun j _ ↦ by
          rw [setLIntegral_eq_of_support_subset
            (fun x hx ↦ gradient_coord_support_subset (φ j (ns k)) j (by simpa using hx))]))
  have hrhs_lim : Tendsto
      (fun k ↦ ∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖(∇ (φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) ^ (1 / ((N : ℝ) - 1)))
      atTop (𝓝 (∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ) ^ (1 / ((N : ℝ) - 1)))) := by
    have hp : ∀ i, 1 ≤ p i := Fact.out
    refine ENNReal.tendsto_finsetProd_of_ne_top Finset.univ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · exact (ENNReal.continuous_rpow_const.tendsto _).comp
        (tendsto_lintegral_enorm_partialDeriv_testFunction hOmega
          ((hφ j).comp hns.tendsto_atTop) j)
    · have _ := aniso_fact_one_le (hp j)
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      exact ((Lp.memLp (W1p0Aniso.partialDerivLp (w j) j)).mono_exponent
        (ENNReal.one_le_ofReal.mpr (hp j))).eLpNorm_ne_top
  have hae_liminf : (fun x ↦ ∏ j : Fin N,
      ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1))) =ᵐ[μ]
      fun x ↦ atTop.liminf fun k ↦ ∏ j : Fin N,
        ENNReal.ofReal (|(φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^
          (1 / ((N : ℝ) - 1)) := by
    filter_upwards [hae_prod] with x hx; exact hx.liminf_eq.symm
  calc ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ∏ j : Fin N, ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1))
      ≤ atTop.liminf fun k ↦ ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ∏ j : Fin N, ENNReal.ofReal (|(φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x|) ^
            (1 / ((N : ℝ) - 1)) := by
        rw [lintegral_congr_ae hae_liminf]
        exact lintegral_liminf_le' fun k ↦ (Finset.measurable_fun_prod _ fun j _ ↦
          (ENNReal.measurable_ofReal.comp
            (φ j (ns k)).continuous.norm.measurable).pow_const _).aemeasurable
    _ ≤ atTop.liminf fun k ↦ ∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ‖(∇ (φ j (ns k) : EuclideanSpace ℝ (Fin N) → ℝ) x) j‖ₑ) ^ (1 / ((N : ℝ) - 1)) :=
        liminf_le_liminf (Eventually.of_forall htest_step)
    _ = ∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ) ^ (1 / ((N : ℝ) - 1)) := hrhs_lim.liminf_eq

/-- **Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (`ENNReal` uniform form,
Eq. (9)).** For `N ≥ 2`, `1 < p j`, `anisoHarmonicMean p < N`, `z > 0`, `0 ≤ t j`, `0 ≤ γ j` with
`∑ j, γ j = 1` and `1 / z = (γ j * (N - 1) - 1 + 1 / p j) / (t j + 1)`, there exists `C_2 > 0`
depending only on `N, p, z, t, γ` (independent of `Omega`) such that for every bounded open `Omega`
and every bounded `v ∈ W_0^{1, p}(Omega)`,
`(∫⁻ |v|^z)^{(N/p̄)-1} ≤ ENNReal.ofReal C_2 * ∏ j, (∫⁻ |D_j v|^{p_j} |v|^{t_j p_j})^{1/p_j}`. -/
theorem W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform
    {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hpN : anisoHarmonicMean p < N) {z : ℝ} (hz : 0 < z)
    {t γ : Fin N → ℝ} (ht : ∀ j, 0 ≤ t j) (hγ0 : ∀ j, 0 ≤ γ j)
    (hγsum : ∑ j : Fin N, γ j = 1)
    (hrel : ∀ j : Fin N, 1 / z = (γ j * ((N : ℝ) - 1) - 1 + 1 / p j) / (t j + 1)) :
    ∃ C_2 > 0, ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ (v : W1p0Aniso Omega p) {M : ℝ},
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |W1p0Aniso.value v x| ≤ M) →
        (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ENNReal.ofReal (|W1p0Aniso.value v x| ^ z)) ^ ((N : ℝ) / anisoHarmonicMean p - 1) ≤
          ENNReal.ofReal C_2 * ∏ j : Fin N,
            (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
              ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
                |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  have hq0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  have hpbar_pos := anisoHarmonicMean_pos (p := p) (by omega) (fun j ↦ by linarith [hp j])
  have hθ_pos : 0 < (N : ℝ) / anisoHarmonicMean p - 1 := by
    rw [sub_pos, one_lt_div hpbar_pos]; exact hpN
  let β : Fin N → ℝ := fun j ↦ z * γ j * ((N : ℝ) - 1)
  have hβ_eq : ∀ j : Fin N, β j = t j + 1 + z * (1 - 1 / p j) := fun j ↦ by
    have h1 := (div_eq_div_iff hz.ne' (by linarith [ht j] : t j + 1 ≠ 0)).mp (hrel j)
    dsimp only [β]; linarith
  have hβ_gt_one : ∀ j : Fin N, 1 < β j := fun j ↦ by
    rw [hβ_eq j]
    have h1p : 0 < 1 - 1 / p j := by rw [sub_pos, div_lt_one (by linarith [hp j])]; exact hp j
    linarith [ht j, show 0 < z * (1 - 1 / p j) by positivity]
  refine ⟨∏ j : Fin N, β j, Finset.prod_pos fun j _ ↦ by linarith [hβ_gt_one j],
    fun {Omega} hOmega v {M} hM ↦ ?_⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have _ := isFiniteMeasure_restrict_of_isBounded hOmega
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hvR : ∀ᵐ x ∂μ, |W1p0Aniso.value v x| ≤ R :=
    hM.mono fun x hx ↦ hx.trans ((le_max_left M 0).trans (by linarith))
  let hcd (j : Fin N) := contDiff_absRpowCutoff (hβ_gt_one j) hR_pos
  let hbd (j : Fin N) := nnnorm_deriv_absRpowCutoff_le (hβ_gt_one j) hR_pos
  let hz0 (j : Fin N) := absRpowCutoff_zero (hβ_gt_one j) hR_pos
  let w (j : Fin N) : W1p0Aniso Omega p := W1p0Aniso.contDiffComp (hcd j) (hbd j) (hz0 j) v
  let I : ℝ≥0∞ := ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
    ENNReal.ofReal (|W1p0Aniso.value v x| ^ z)
  have hI_lt_top : I < ∞ := by
    refine (lintegral_mono_ae (hvR.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) hx hz.le))).trans_lt ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOmega.measure_lt_top
  rcases eq_or_ne I 0 with hI0 | hI_ne0
  · change I ^ ((N : ℝ) / anisoHarmonicMean p - 1) ≤ _
    rw [hI0, ENNReal.zero_rpow_of_pos hθ_pos]; exact bot_le
  have hw_val : ∀ j : Fin N, ∀ᵐ x ∂μ,
      ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1)) =
        ENNReal.ofReal (|W1p0Aniso.value v x|) ^ (z * γ j) := fun j ↦ by
    filter_upwards [W1p0Aniso.value_contDiffComp_ae (hcd j) (hbd j) (hz0 j) v, hvR] with
      x hwx hxR
    rw [hwx, absRpowCutoff_eq_of_abs_le hxR, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (p := β j) (abs_nonneg _) (by linarith [hβ_gt_one j]),
      ← ENNReal.rpow_mul]
    congr 1; dsimp only [β]; field_simp [hN1_pos.ne']
  have hlhs_eq : I = ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ∏ j : Fin N, ENNReal.ofReal (|W1p0Aniso.value (w j) x|) ^ (1 / ((N : ℝ) - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hw_val] with x hxj
    simp_rw [hxj,
      ← ennreal_rpow_sum_eq_prod Finset.univ _ (fun j _ ↦ mul_nonneg hz.le (hγ0 j)),
      ← Finset.mul_sum, hγsum, mul_one, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hz.le]
  have hrhs_j : ∀ j : Fin N,
      ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ ≤
        ENNReal.ofReal (β j) *
          (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
              |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) *
          I ^ (1 - 1 / p j) := fun j ↦ by
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    let qj : ℝ := p j / (p j - 1)
    have hpj0 : 0 < p j := by linarith [hp j]
    have hpj1 : 0 < p j - 1 := sub_pos.mpr (hp j)
    have hconj : Real.HolderConjugate (p j) qj := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp j, by dsimp only [qj]; field_simp [hpj0.ne', hpj1.ne']; ring⟩
    have hae_der : ∀ᵐ x ∂μ,
        ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ ≤ ENNReal.ofReal (β j) *
          (ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| * |W1p0Aniso.value v x| ^ t j) *
           ENNReal.ofReal (|W1p0Aniso.value v x| ^ (z * (1 - 1 / p j)))) := by
      filter_upwards [W1p0Aniso.partialDerivLp_contDiffComp_ae (hcd j) (hbd j) (hz0 j) v j,
        hvR] with x hdx hxR
      rw [hdx, (hasDerivAt_absRpowCutoff (hβ_gt_one j) hR_pos _).deriv, min_eq_left hxR,
        Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by linarith [hβ_gt_one j]),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_split : |W1p0Aniso.value v x| ^ (β j - 1) =
          |W1p0Aniso.value v x| ^ t j * |W1p0Aniso.value v x| ^ (z * (1 - 1 / p j)) := by
        rw [show β j - 1 = t j + z * (1 - 1 / p j) by linarith [hβ_eq j]]
        rcases eq_or_ne (W1p0Aniso.value v x) 0 with hv0 | hv_ne0
        · have h1p : 0 < z * (1 - 1 / p j) :=
            mul_pos hz (by rw [sub_pos, div_lt_one hpj0]; exact hp j)
          have hsum_ne : t j + z * (1 - 1 / p j) ≠ 0 := by linarith [ht j]
          rw [hv0, abs_zero, Real.zero_rpow hsum_ne, Real.zero_rpow h1p.ne', mul_zero]
        · exact Real.rpow_add (abs_pos.mpr hv_ne0) _ _
      have h1 : β j * |W1p0Aniso.value v x| ^ (β j - 1) * |realSign (W1p0Aniso.value v x)| ≤
          β j * (|W1p0Aniso.value v x| ^ t j * |W1p0Aniso.value v x| ^ (z * (1 - 1 / p j))) := by
        rw [← hpow_split]
        exact mul_le_of_le_one_right
          (mul_nonneg (by linarith [hβ_gt_one j]) (Real.rpow_nonneg (abs_nonneg _) _))
          (abs_realSign_le_one _)
      have hstep1 : β j * |W1p0Aniso.value v x| ^ (β j - 1) *
          |realSign (W1p0Aniso.value v x)| * |W1p0Aniso.partialDerivLp v j x| ≤
          β j * ((|W1p0Aniso.partialDerivLp v j x| * |W1p0Aniso.value v x| ^ t j) *
            |W1p0Aniso.value v x| ^ (z * (1 - 1 / p j))) := by
        have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (W1p0Aniso.partialDerivLp v j x))
        nlinarith
      refine (ENNReal.ofReal_le_ofReal hstep1).trans_eq ?_
      rw [ENNReal.ofReal_mul (by linarith [hβ_gt_one j]),
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    have hf_meas : AEMeasurable
        (fun x ↦ ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| *
          |W1p0Aniso.value v x| ^ t j)) μ := ENNReal.measurable_ofReal.comp_aemeasurable
      (AEMeasurable.mul (Lp.aestronglyMeasurable (W1p0Aniso.partialDerivLp v j)).norm.aemeasurable
        ((Lp.aestronglyMeasurable (W1p0Aniso.value v)).norm.aemeasurable.pow_const _))
    have hg_meas : AEMeasurable
        (fun x ↦ ENNReal.ofReal (|W1p0Aniso.value v x| ^ (z * (1 - 1 / p j)))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable (W1p0Aniso.value v)).norm.aemeasurable.pow_const _)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf_meas hg_meas
    have h1_eq : (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| *
          |W1p0Aniso.value v x| ^ t j) ^ p j) ^ (1 / p j) =
        (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
            |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) := by
      congr 1; refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpj0.le,
        Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _)]
    have h2_eq : (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ENNReal.ofReal (|W1p0Aniso.value v x| ^ (z * (1 - 1 / p j))) ^ qj) ^ (1 / qj) =
        I ^ (1 - 1 / p j) := by
      have hexp_q : z * (1 - 1 / p j) * qj = z := by
        dsimp only [qj]; field_simp [hpj0.ne', hpj1.ne']
      have h1_div_q : 1 / qj = 1 - 1 / p j := by
        dsimp only [qj]; field_simp [hpj0.ne', hpj1.ne']
      rw [h1_div_q]; congr 1
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hconj.symm.nonneg,
        ← Real.rpow_mul (abs_nonneg _), hexp_q]
    calc ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ‖W1p0Aniso.partialDerivLp (w j) j x‖ₑ
        ≤ ENNReal.ofReal (β j) * ∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| * |W1p0Aniso.value v x| ^ t j) *
            ENNReal.ofReal (|W1p0Aniso.value v x| ^ (z * (1 - 1 / p j))) :=
          (lintegral_mono_ae hae_der).trans_eq (lintegral_const_mul'' _ (hf_meas.mul hg_meas))
      _ ≤ ENNReal.ofReal (β j) *
            ((∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
              ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| *
                |W1p0Aniso.value v x| ^ t j) ^ p j) ^ (1 / p j) *
             (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
              ENNReal.ofReal (|W1p0Aniso.value v x| ^ (z * (1 - 1 / p j))) ^ qj) ^ (1 / qj)) := by
          gcongr; exact hholder
      _ = ENNReal.ofReal (β j) * (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
              |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) * I ^ (1 - 1 / p j) := by
          rw [h1_eq, h2_eq, mul_assoc]
  have hsum_1p : ∑ j : Fin N, (1 - 1 / p j) * (1 / ((N : ℝ) - 1)) =
      1 - ((N : ℝ) / anisoHarmonicMean p - 1) / ((N : ℝ) - 1) := by
    have hsum_inv : ∑ j : Fin N, (p j)⁻¹ = (N : ℝ) * (anisoHarmonicMean p)⁻¹ := by
      rw [inv_anisoHarmonicMean p, mul_div_cancel₀ _ hNpos.ne']
    rw [← Finset.sum_mul]
    simp_rw [one_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_inv]
    field_simp [hN1_pos.ne', hpbar_pos.ne']; ring
  have hI_le : I ≤ (∏ j : Fin N, ENNReal.ofReal (β j) ^ (1 / ((N : ℝ) - 1))) *
      (∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
          |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j)) ^ (1 / ((N : ℝ) - 1)) *
      I ^ (1 - ((N : ℝ) / anisoHarmonicMean p - 1) / ((N : ℝ) - 1)) := by
    calc I ≤ ∏ j : Fin N, (ENNReal.ofReal (β j) * (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
              |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) *
            I ^ (1 - 1 / p j)) ^ (1 / ((N : ℝ) - 1)) :=
          hlhs_eq.trans_le ((lintegral_prod_value_rpow_le_prod_lintegral_partialDerivLp hN
            hOmega w).trans (Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hrhs_j j) hq0))
      _ = (∏ j : Fin N, ENNReal.ofReal (β j) ^ (1 / ((N : ℝ) - 1))) *
          (∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
              |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j)) ^ (1 / ((N : ℝ) - 1)) *
          I ^ (1 - ((N : ℝ) / anisoHarmonicMean p - 1) / ((N : ℝ) - 1)) := by
          have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin N)),
              0 ≤ (1 - 1 / p j) * (1 / ((N : ℝ) - 1)) := fun j _ ↦
            mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith [hp j])).mpr (hp j).le)) hq0
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, Finset.prod_mul_distrib,
            ← ENNReal.prod_rpow_of_nonneg hq0]
          congr 1; simp_rw [← ENNReal.rpow_mul]
          rw [← ennreal_rpow_sum_eq_prod Finset.univ I hterm_nn, hsum_1p]
  have hsub_nn : 0 ≤ 1 - ((N : ℝ) / anisoHarmonicMean p - 1) / ((N : ℝ) - 1) := by
    rw [← hsum_1p]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith [hp j])).mpr (hp j).le)) hq0
  have hcancel := ennreal_rpow_le_of_le_mul_rpow_one_sub hI_ne0 hI_lt_top.ne hsub_nn hI_le
  have hraised := ENNReal.rpow_le_rpow hcancel hN1_pos.le
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hN1_pos.le,
    ← ENNReal.prod_rpow_of_nonneg hN1_pos.le, ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ hN1_pos.ne', div_mul_cancel₀ _ hN1_pos.ne'] at hraised
  simp_rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hN1_pos.ne', ENNReal.rpow_one] at hraised
  rwa [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by linarith [hβ_gt_one j]] at hraised

/-- **Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (`ENNReal` form, Eq. (9)).**
Fixed-domain specialization of
`W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform`. -/
theorem W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j) (hpN : anisoHarmonicMean p < N)
    {z : ℝ} (hz : 0 < z) {t γ : Fin N → ℝ} (ht : ∀ j, 0 ≤ t j) (hγ0 : ∀ j, 0 ≤ γ j)
    (hγsum : ∑ j : Fin N, γ j = 1)
    (hrel : ∀ j : Fin N, 1 / z = (γ j * ((N : ℝ) - 1) - 1 + 1 / p j) / (t j + 1)) :
    ∃ C_2 > 0, ∀ (v : W1p0Aniso Omega p) {M : ℝ},
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        |W1p0Aniso.value v x| ≤ M) →
      (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ENNReal.ofReal (|W1p0Aniso.value v x| ^ z)) ^ ((N : ℝ) / anisoHarmonicMean p - 1) ≤
        ENNReal.ofReal C_2 * ∏ j : Fin N,
          (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
              |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j) := by
  obtain ⟨C₂, hC₂_pos, hunif⟩ := W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform
    hN hp hpN hz ht hγ0 hγsum hrel
  exact ⟨C₂, hC₂_pos, fun v {M} hM ↦ hunif hOmega v hM⟩

/-- **Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (Bochner uniform form,
Eq. (9)).** Under the hypotheses of
`W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform`, there exists `C_2 > 0`
depending only on `N, p, z, t, γ` (independent of `Omega`) such that for every bounded open `Omega`
and bounded `v ∈ W_0^{1, p}(Omega)`,
`(∫ |v|^z)^{(N/p̄)-1} ≤ C_2 * ∏ j, (∫ |D_j v|^{p_j} |v|^{t_j p_j})^{1/p_j}`. -/
theorem W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted_uniform
    {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) (hpN : anisoHarmonicMean p < N) {z : ℝ} (hz : 0 < z)
    {t γ : Fin N → ℝ} (ht : ∀ j, 0 ≤ t j) (hγ0 : ∀ j, 0 ≤ γ j)
    (hγsum : ∑ j : Fin N, γ j = 1)
    (hrel : ∀ j : Fin N, 1 / z = (γ j * ((N : ℝ) - 1) - 1 + 1 / p j) / (t j + 1)) :
    ∃ C_2 > 0, ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ (v : W1p0Aniso Omega p) {M : ℝ},
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |W1p0Aniso.value v x| ≤ M) →
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |W1p0Aniso.value v x| ^ z) ^
            ((N : ℝ) / anisoHarmonicMean p - 1) ≤
          C_2 * ∏ j : Fin N, (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            |W1p0Aniso.partialDerivLp v j x| ^ p j * |W1p0Aniso.value v x| ^ (t j * p j)) ^
              (1 / p j) := by
  have hpbar_pos := anisoHarmonicMean_pos (p := p) (by omega) (fun j ↦ by linarith [hp j])
  have hθ_nn : 0 ≤ (N : ℝ) / anisoHarmonicMean p - 1 :=
    sub_nonneg.mpr ((one_le_div hpbar_pos).mpr hpN.le)
  obtain ⟨C₂, hC₂_pos, hlin⟩ := W1p0Aniso.exists_lintegral_rpow_le_prod_lintegral_weighted_uniform
    hN hp hpN hz ht hγ0 hγsum hrel
  refine ⟨C₂, hC₂_pos, fun {Omega} hOmega v {M} hM ↦ ?_⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have _ := isFiniteMeasure_restrict_of_isBounded hOmega
  let R : ℝ := max M 0
  have hvR : ∀ᵐ x ∂μ, |W1p0Aniso.value v x| ≤ R := hM.mono fun x hx ↦ hx.trans (le_max_left M 0)
  have hint_lhs : Integrable (fun x ↦ |W1p0Aniso.value v x| ^ z) μ := by
    refine (integrable_const (R ^ z)).mono' ((Lp.aestronglyMeasurable
      (W1p0Aniso.value v)).norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hvR] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hx hz.le
  have hint_rhs : ∀ j : Fin N, Integrable (fun x ↦ |W1p0Aniso.partialDerivLp v j x| ^ p j *
      |W1p0Aniso.value v x| ^ (t j * p j)) μ := fun j ↦ by
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    have hpj0 : 0 < p j := by linarith [hp j]
    have hint_d : Integrable (fun x ↦ ‖W1p0Aniso.partialDerivLp v j x‖ ^ p j) μ := by
      simpa only [ENNReal.toReal_ofReal hpj0.le] using
        (Lp.memLp (W1p0Aniso.partialDerivLp v j)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hpj0).ne' ENNReal.ofReal_ne_top
    refine (hint_d.const_mul (R ^ (t j * p j))).mono' (AEMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p0Aniso.partialDerivLp v j)).norm.aemeasurable.pow_const _)
      ((Lp.aestronglyMeasurable (W1p0Aniso.value v)).norm.aemeasurable.pow_const
        _)).aestronglyMeasurable ?_
    filter_upwards [hvR] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), Real.norm_eq_abs, mul_comm (_ ^ p j)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hx (mul_nonneg (ht j) hpj0.le))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hlin' := hlin hOmega v hM
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) hθ_nn,
    show (∏ j : Fin N, (∫⁻ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ENNReal.ofReal (|W1p0Aniso.partialDerivLp v j x| ^ p j *
          |W1p0Aniso.value v x| ^ (t j * p j))) ^ (1 / p j)) =
      ENNReal.ofReal (∏ j : Fin N, (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        |W1p0Aniso.partialDerivLp v j x| ^ p j * |W1p0Aniso.value v x| ^ (t j * p j)) ^
          (1 / p j)) by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpj0 : 0 < p j := by linarith [hp j]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_rhs j)
          (Eventually.of_forall fun _ ↦ by positivity),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)],
    ← ENNReal.ofReal_mul hC₂_pos.le] at hlin'
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin'
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofReal (mul_nonneg hC₂_pos.le (Finset.prod_nonneg fun j _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))] at hreal

/-- **Troisi's weighted anisotropic Gagliardo–Nirenberg inequality (Bochner form, Eq. (9)).**
Fixed-domain specialization of
`W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted_uniform`. -/
theorem W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted
    {N : ℕ} (hN : 2 ≤ N) {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j) (hpN : anisoHarmonicMean p < N)
    {z : ℝ} (hz : 0 < z) {t γ : Fin N → ℝ} (ht : ∀ j, 0 ≤ t j) (hγ0 : ∀ j, 0 ≤ γ j)
    (hγsum : ∑ j : Fin N, γ j = 1)
    (hrel : ∀ j : Fin N, 1 / z = (γ j * ((N : ℝ) - 1) - 1 + 1 / p j) / (t j + 1)) :
    ∃ C_2 > 0, ∀ (v : W1p0Aniso Omega p) {M : ℝ},
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        |W1p0Aniso.value v x| ≤ M) →
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |W1p0Aniso.value v x| ^ z) ^
          ((N : ℝ) / anisoHarmonicMean p - 1) ≤
        C_2 * ∏ j : Fin N, (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |W1p0Aniso.partialDerivLp v j x| ^ p j * |W1p0Aniso.value v x| ^ (t j * p j)) ^
            (1 / p j) := by
  obtain ⟨C₂, hC₂_pos, hunif⟩ := W1p0Aniso.exists_integral_rpow_le_prod_integral_weighted_uniform
    hN hp hpN hz ht hγ0 hγsum hrel
  exact ⟨C₂, hC₂_pos, fun v {M} hM ↦ hunif hOmega v hM⟩

end AnisotropicSobolev

end
