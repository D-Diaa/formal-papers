module

public import PaperLib.Analysis.Fourier.HyperbolicCrossLower

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PaperLib.Analysis.Fourier.HyperbolicCrossKolmogorov

/-!
# Hyperbolic-Cross Sobolev Approximation and Nikol'skii–Besov Kolmogorov Width Lower Bounds

This module proves unconditional $1 < p < \infty$ step hyperbolic cross $L_2(\mathbb{T}^d)$
approximation bounds for periodic mixed Sobolev spaces $\mathbf{W}^r_p(\mathbb{T}^d)$ and sharp
Kolmogorov and linear sampling $L_2(\mathbb{T}^d)$ width lower bounds for periodic
Nikol'skii–Besov spaces $\mathbf{H}^r_p(\mathbb{T}^d)$ under standard Lean axioms.

## Main results

* `PaperLib.Fourier.mixedSobolevBall_hyperbolicCross_l2_le_of_two_le`: $2 \le p < \infty$ step
  hyperbolic cross $L_2$ bound
  $\|f - P_{Q_\ell} f\|_{L_2} \le 2^{-r(\ell + 1)}$ on $\mathbf{W}^r_p(\mathbb{T}^d)$.
* `PaperLib.Fourier.nikolskiiBesovBall_sampling_l2_lower_of_p_eq_two`: $p = 2$ sharp $L_2$
  sampling lower bound on $\mathbf{H}^r_2(\mathbb{T}^d)$.
* `PaperLib.Fourier.dung_temlyakov_ullrich_sobolev_hyperbolic_cross_l2`: sharp $1 < p < \infty$
  step hyperbolic cross $L_2$ approximation bound on $\mathbf{W}^r_p(\mathbb{T}^d)$ (Dũng,
  Temlyakov, and Ullrich 2018, Theorem 4.2.4).
* `PaperLib.Fourier.dung_temlyakov_ullrich_nikolskii_besov_kolmogorov_l2_lower`: sharp
  $1 < p < \infty$ Kolmogorov $L_2$ width lower bound on $\mathbf{H}^r_p(\mathbb{T}^d)$ (Dũng,
  Temlyakov, and Ullrich 2018, Theorem 4.3.1), proved via shifted Fejér kernel dyadic atoms.
* `PaperLib.Fourier.nikolskiiBesovBall_sampling_l2_lower`: sharp $L_2$ linear sampling lower bound
  on $\mathbf{H}^r_p(\mathbb{T}^d)$ for all $1 < p < \infty$.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018, Theorems 4.2.4 and 4.3.1,
  `doi:10.1007/978-3-319-92240-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.Fourier

private lemma lp_coeFn_finset_sum {D ι : Type*} [MeasurableSpace D] {p : ℝ≥0∞} {μ : Measure D}
    (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : D → ℂ) =ᵐ[μ] fun t ↦ ∑ i ∈ s, (f i : D → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p μ] with t ht
    simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-! ### 1. Unconditional base cases ($p \ge 2$ Sobolev and $p = 2$ Nikol'skii–Besov) -/

/-- **Unconditional $2 \le p < \infty$ step hyperbolic cross $L_2$ bound on
$\mathbf{W}^r_p(\mathbb{T}^d)$** (under standard Lean axioms): for every `2 ≤ p`, `0 ≤ r`, `ℓ : ℕ`,
and `f ∈ mixedSobolevBall d r p`,
`eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ ≤ ENNReal.ofReal (2 ^ (-r * (ℓ + 1)))`. -/
theorem mixedSobolevBall_hyperbolicCross_l2_le_of_two_le {d ℓ : ℕ} {r p : ℝ}
    (hr : 0 ≤ r) (hp : 2 ≤ p) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : f ∈ mixedSobolevBall d r p) :
    eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) := by
  classical
  rcases hf with ⟨hf_cont, hf_sq_sum, hf_lp⟩
  set μ := torusHaarMeasure d
  set G : UnitAddTorus (Fin d) → ℝ := fun x ↦ Real.sqrt
    (∑' s : Fin d → ℕ, (2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) * ‖dyadicBlockProj s f x‖ ^ 2)
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hG_meas : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (lt_of_le_of_lt hf_lp ENNReal.one_lt_top).ne
  have hG_l2 : eLpNorm G 2 μ ≤ 1 :=
    (eLpNorm_le_eLpNorm_of_exponent_le h2_le_p).trans hf_lp
  have hG_lint : ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ ≤ 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG_meas] at hG_l2
    simp only [ENNReal.toReal_ofNat, one_div] at hG_l2
    have hpow := ENNReal.rpow_le_rpow hG_l2 zero_le_two
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  -- By Tonelli, `∑' s, 2^(2 * r * ∑ s j) * ‖dyadicBlockProj s f‖_{L_2}^2 ≤ 1`
  have htonelli : (∑' s : Fin d → ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) *
        ∫⁻ x, ‖dyadicBlockProj s f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ 1 := by
    have hpt_eq : ∀ x : UnitAddTorus (Fin d),
        ‖G x‖ₑ ^ (2 : ℝ) = ∑' s : Fin d → ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) *
            ‖dyadicBlockProj s f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      have hG_nn : 0 ≤ G x := Real.sqrt_nonneg _
      rw [← ofReal_norm, Real.norm_of_nonneg hG_nn,
        ENNReal.ofReal_rpow_of_nonneg hG_nn zero_le_two, Real.rpow_two,
        Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hf_sq_sum x)]
      refine tsum_congr fun s ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    simp_rw [hpt_eq] at hG_lint
    rw [lintegral_tsum fun s ↦ by
      have hc : Continuous (dyadicBlockProj s f) := by fun_prop
      exact (hc.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).const_mul _] at hG_lint
    refine le_trans (tsum_congr fun s ↦ ?_).le hG_lint
    have hc : Continuous (dyadicBlockProj s f) := by fun_prop
    rw [lintegral_const_mul'' _ (hc.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
  -- Bound each `s` with `ℓ + 1 ≤ ∑ s j`
  have hblock_sum : ∀ F : Finset {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 ≤
        (2 : ℝ) ^ (-2 * r * ((ℓ + 1 : ℕ) : ℝ)) := by
    intro F
    let profSet : Finset (Fin d → ℕ) := F.image (fun k ↦ freqProfile k.1)
    have hF_sub : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        profSet.biUnion dyadicFreqBlock := by
      intro k hk
      obtain ⟨k_sub, hk_mem, rfl⟩ := Finset.mem_map.mp hk
      rw [Finset.mem_biUnion]
      exact ⟨freqProfile k_sub.1, Finset.mem_image_of_mem _ hk_mem,
        (mem_dyadicFreqBlock_iff _ _).mpr rfl⟩
    have hdisj : (profSet : Set (Fin d → ℕ)).PairwiseDisjoint dyadicFreqBlock := by
      intro s₁ _ s₂ _ hne
      change Disjoint (dyadicFreqBlock s₁) (dyadicFreqBlock s₂)
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rw [mem_dyadicFreqBlock_iff] at hk₁ hk₂
      exact hne (hk₁.symm.trans hk₂)
    have hprof_ge : ∀ s ∈ profSet, ℓ + 1 ≤ ∑ j : Fin d, s j := by
      intro s hs
      obtain ⟨k_sub, _, rfl⟩ := Finset.mem_image.mp hs
      have := mt (mem_stepHyperbolicCross_iff k_sub.1).mpr k_sub.2
      omega
    have hfin_en : ∑ s ∈ profSet,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * r * ((ℓ + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) ≤ 1 := by
      refine (Finset.sum_le_sum fun s hs ↦ ?_).trans
        ((CompleteLattice.summable.sum_le_tsum profSet (fun _ _ ↦ by positivity)).trans htonelli)
      have hexp_le : (2 : ℝ) ^ (2 * r * ((ℓ + 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
        have hcast : ((ℓ + 1 : ℕ) : ℝ) ≤ (∑ j : Fin d, s j : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hprof_ge s hs
        nlinarith
      have hlint_s : ENNReal.ofReal (∑ k ∈ dyadicFreqBlock s,
          ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) =
          ∫⁻ x, ‖dyadicBlockProj s f x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← eLpNorm_dyadicBlockProj_two_sq s f]
        have hc : Continuous (dyadicBlockProj s f) := by fun_prop
        have hmem : MemLp (dyadicBlockProj s f) 2 μ := by
          obtain ⟨M_b, hM_b⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact MemLp.of_bound hc.aestronglyMeasurable M_b
            (Eventually.of_forall fun x ↦ hM_b x (Set.mem_univ x))
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hc.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      rw [hlint_s]
      gcongr
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at hfin_en
    have hreal_prod : (2 : ℝ) ^ (2 * r * ((ℓ + 1 : ℕ) : ℝ)) *
        (∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hfin_en
      rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at this
    have hsum_F_le : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 ≤
        ∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      rw [← Finset.sum_biUnion hdisj]
      have hmap_eq : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 =
          ∑ x ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩,
            ‖UnitAddTorus.mFourierCoeff f x‖ ^ 2 :=
        (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
          (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)).symm
      rw [hmap_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ sq_nonneg _)
    calc
      ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2
          ≤ ∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        hsum_F_le
      _ ≤ (2 : ℝ) ^ (-2 * r * ((ℓ + 1 : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hreal_prod
          (by positivity : 0 ≤ (2 : ℝ) ^ (-2 * r * ((ℓ + 1 : ℕ) : ℝ)))
        rw [← mul_assoc, ← Real.rpow_add two_pos] at hmul
        have h0 : -2 * r * ((ℓ + 1 : ℕ) : ℝ) + 2 * r * ((ℓ + 1 : ℕ) : ℝ) = 0 := by ring
        simpa [h0] using hmul
  have hsum_f : Summable fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    (UnitAddTorus.hasSum_sq_mFourierCoeff
      ((ContinuousMap.mk f hf_cont).toLp 2 μ ℂ)).summable.congr
      fun k ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (UnitAddTorus.mFourierCoeff_toLp (ContinuousMap.mk f hf_cont) k)
  have htail : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤
      (2 : ℝ) ^ (-2 * r * ((ℓ + 1 : ℕ) : ℝ)) :=
    (hsum_f.subtype _).tsum_le_of_sum_le hblock_sum
  rw [← eLpNorm_sub_hyperbolicCrossProj_two_sq hf_cont] at htail
  have hrem_mem : MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ := by
    have hc : Continuous (fun x ↦ f x - hyperbolicCrossProj ℓ f x) := by fun_prop
    obtain ⟨M_bd, hM_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M_bd
      (Eventually.of_forall fun x ↦ hM_bd x (Set.mem_univ x))
  have hreal_le : (eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ).toReal ≤
      (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)) := by
    have hsq_rhs : ((2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) ^ 2 =
        (2 : ℝ) ^ (-2 * r * ((ℓ + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [← hsq_rhs] at htail
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ),
      (by positivity : 0 ≤ (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)))]
  rw [← ENNReal.ofReal_toReal hrem_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### 2. Full $1 < p < \infty$ Dũng–Temlyakov–Ullrich theorems under standard Lean axioms -/

/-- Reverse Minkowski inequality in `ℝ≥0∞` for `0 < θ < 1`:
`∑ i ∈ F, (∫⁻ x, (g i x) ^ θ ∂μ) ^ (1 / θ) ≤ (∫⁻ x, (∑ i ∈ F, g i x) ^ θ ∂μ) ^ (1 / θ)`. -/
private lemma reverse_minkowski_lintegral {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : Finset ι) (g : ι → X → ℝ≥0∞) (hg_meas : ∀ i ∈ F, AEMeasurable (g i) μ)
    (hg_fin : ∀ i ∈ F, ∀ x, g i x ≠ ⊤) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ i ∈ F, (∫⁻ x, (g i x) ^ θ ∂μ) ^ (1 / θ) ≤
      (∫⁻ x, (∑ i ∈ F, g i x) ^ θ ∂μ) ^ (1 / θ) := by
  let S : X → ℝ≥0∞ := fun x ↦ ∑ i ∈ F, g i x
  have hS_fin : ∀ x, S x ≠ ⊤ := fun x ↦
    (ENNReal.sum_lt_top.mpr fun i hi ↦ lt_top_iff_ne_top.mpr (hg_fin i hi x)).ne
  have hS_meas : AEMeasurable S μ := Finset.aemeasurable_fun_sum F hg_meas
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpq : Real.HolderConjugate (1 / θ) (1 / (1 - θ)) :=
    Real.holderConjugate_one_div hθ0 h1mθ (by ring)
  have hterm_le : ∀ i ∈ F,
      (∫⁻ x, (g i x) ^ θ ∂μ) ^ (1 / θ) ≤
        (∫⁻ x, g i x * (S x) ^ (θ - 1) ∂μ) *
          (∫⁻ x, (S x) ^ θ ∂μ) ^ ((1 - θ) / θ) := by
    intro i hi
    let f₁ : X → ℝ≥0∞ := fun x ↦ (g i x * (S x) ^ (θ - 1)) ^ θ
    let f₂ : X → ℝ≥0∞ := fun x ↦ (S x) ^ (θ * (1 - θ))
    have hf₁_meas : AEMeasurable f₁ μ :=
      ((hg_meas i hi).mul (hS_meas.pow_const (θ - 1))).pow_const θ
    have hf₂_meas : AEMeasurable f₂ μ := hS_meas.pow_const (θ * (1 - θ))
    have hpt : ∀ x, (g i x) ^ θ = (f₁ * f₂) x := fun x ↦ by
      simp only [Pi.mul_apply, f₁, f₂]
      by_cases hSx0 : S x = 0
      · have hgi0 : g i x = 0 :=
          le_antisymm (hSx0 ▸ Finset.single_le_sum (f := fun j ↦ g j x)
            (fun _ _ ↦ zero_le) hi) (zero_le)
        simp [hgi0, hSx0, ENNReal.zero_rpow_of_pos hθ0,
          ENNReal.zero_rpow_of_pos (mul_pos hθ0 h1mθ)]
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.rpow_mul, mul_assoc,
          ← ENNReal.rpow_add _ _ hSx0 (hS_fin x)]
        have hexp : (θ - 1) * θ + θ * (1 - θ) = 0 := by ring
        rw [hexp, ENNReal.rpow_zero, mul_one]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf₁_meas hf₂_meas
    have hf₁_pow : ∀ x, f₁ x ^ (1 / θ) = g i x * (S x) ^ (θ - 1) := fun x ↦ by
      dsimp only [f₁]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
    have hf₂_pow : ∀ x, f₂ x ^ (1 / (1 - θ)) = (S x) ^ θ := fun x ↦ by
      dsimp only [f₂]
      rw [← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel h1mθ.ne', mul_one]
    simp_rw [← hpt, hf₁_pow, hf₂_pow] at hholder
    have hrpow := ENNReal.rpow_le_rpow hholder (by positivity : 0 ≤ 1 / θ)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_one_div, one_div_one_div, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one,
      mul_one_div] at hrpow
    exact hrpow
  calc
    ∑ i ∈ F, (∫⁻ x, (g i x) ^ θ ∂μ) ^ (1 / θ)
        ≤ ∑ i ∈ F, (∫⁻ x, g i x * (S x) ^ (θ - 1) ∂μ) *
            (∫⁻ x, (S x) ^ θ ∂μ) ^ ((1 - θ) / θ) := Finset.sum_le_sum hterm_le
    _ = (∑ i ∈ F, ∫⁻ x, g i x * (S x) ^ (θ - 1) ∂μ) *
          (∫⁻ x, (S x) ^ θ ∂μ) ^ ((1 - θ) / θ) := (Finset.sum_mul _ _ _).symm
    _ = (∫⁻ x, (∑ i ∈ F, g i x * (S x) ^ (θ - 1)) ∂μ) *
          (∫⁻ x, (S x) ^ θ ∂μ) ^ ((1 - θ) / θ) := by
        rw [← lintegral_finsetSum' F (f := fun i x ↦ g i x * (S x) ^ (θ - 1))
          fun i hi ↦ (hg_meas i hi).mul (hS_meas.pow_const (θ - 1))]
    _ = (∫⁻ x, (S x) ^ θ ∂μ) * (∫⁻ x, (S x) ^ θ ∂μ) ^ ((1 - θ) / θ) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← Finset.sum_mul]
        change S x * (S x) ^ (θ - 1) = (S x) ^ θ
        by_cases hSx0 : S x = 0
        · simp [hSx0, ENNReal.zero_rpow_of_pos hθ0]
        · conv_lhs => arg 1; rw [← ENNReal.rpow_one (S x)]
          rw [← ENNReal.rpow_add 1 (θ - 1) hSx0 (hS_fin x)]
          congr 1; ring
    _ = (∫⁻ x, (S x) ^ θ ∂μ) ^ (1 / θ) := by
        conv_lhs => arg 1; rw [← ENNReal.rpow_one (∫⁻ x, (S x) ^ θ ∂μ)]
        rw [← ENNReal.rpow_add_of_nonneg 1 ((1 - θ) / θ) zero_le_one (by positivity)]
        congr 1
        field_simp [hθ0.ne']
        ring

/-- **Dũng–Temlyakov–Ullrich Step Hyperbolic Cross $L_2$ Approximation Theorem for
$\mathbf{W}^r_p(\mathbb{T}^d)$** (proved unconditionally under standard Lean axioms;
D. Dũng, V. Temlyakov, and T. Ullrich, *"Hyperbolic Cross Approximation"*, Advanced Courses in
Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018, Theorem 4.2.4,
`doi:10.1007/978-3-319-92240-9`): for every dimension $d \ge 1$, exponent $1 < p < \infty$, and
mixed smoothness $r > \max(1 / 2, 1 / p)$, there exists a constant $C > 0$ such that for every
level $\ell \in \mathbb{N}$ and every $f \in \mathbf{W}^r_p(\mathbb{T}^d)$,
$$\|f - P_{Q_\ell} f\|_{L_2(\mathbb{T}^d)} \le C \, 2^{-\ell (r - (1/p - 1/2)_+)}.$$ -/
theorem dung_temlyakov_ullrich_sobolev_hyperbolic_cross_l2
    {d : ℕ} (_hd : 0 < d) {r p : ℝ} (hp : 1 < p) (hr : max (1 / 2) (1 / p) < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ) {f : UnitAddTorus (Fin d) → ℂ}, f ∈ mixedSobolevBall d r p →
        eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2)) * (ℓ : ℝ))) := by
  classical
  refine ⟨1, one_pos, fun ℓ f hf ↦ ?_⟩
  rw [one_mul]
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hr.le)
  rcases le_or_gt 2 p with hp2 | hp_lt2
  · -- Regime `2 ≤ p`: follows immediately from `mixedSobolevBall_hyperbolicCross_l2_le_of_two_le`
    have hmax0 : max (0 : ℝ) (1 / p - 1 / 2) = 0 := by
      refine max_eq_left ?_
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      linarith
    rw [hmax0, sub_zero]
    refine (mixedSobolevBall_hyperbolicCross_l2_le_of_two_le hr_pos.le hp2 hf).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_)
    push_cast; nlinarith
  · -- Regime `1 < p < 2`: reverse Minkowski for `θ = p / 2 ∈ (1/2, 1)` + Bernstein `L_p → L_2`
    set μ := torusHaarMeasure d
    have hp_pos : 0 < p := by linarith
    have hmax_val : max (0 : ℝ) (1 / p - 1 / 2) = 1 / p - 1 / 2 := by
      refine max_eq_right ?_
      have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp_pos hp_lt2
      linarith
    rw [hmax_val]
    set ρ : ℝ := r - (1 / p - 1 / 2)
    have hρ_pos : 0 < ρ := by
      have : 1 / p < r := lt_of_le_of_lt (le_max_right _ _) hr
      dsimp only [ρ]; linarith
    rcases hf with ⟨hf_cont, hf_sq_sum, hf_lp⟩
    set G : UnitAddTorus (Fin d) → ℝ := fun x ↦ Real.sqrt
      (∑' s : Fin d → ℕ, (2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) * ‖dyadicBlockProj s f x‖ ^ 2)
    have hG_meas : AEStronglyMeasurable G μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top (lt_of_le_of_lt hf_lp ENNReal.one_lt_top).ne
    have hG_lint : (∫⁻ x, ‖G x‖ₑ ^ p ∂μ) ^ (2 / p) ≤ 1 := by
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hG_meas,
        ENNReal.toReal_ofReal hp_pos.le] at hf_lp
      have hsq := ENNReal.rpow_le_rpow hf_lp zero_le_two
      rw [← ENNReal.rpow_mul, ENNReal.one_rpow, one_div_mul_eq_div] at hsq
      exact hsq
    have hblock_sum : ∀ F : Finset {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
        ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 ≤ (2 : ℝ) ^ (-2 * ρ * (ℓ : ℝ)) := by
      intro F
      let profSet : Finset (Fin d → ℕ) := F.image (fun k ↦ freqProfile k.1)
      have hF_sub : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          profSet.biUnion dyadicFreqBlock := by
        intro k hk
        obtain ⟨k_sub, hk_mem, rfl⟩ := Finset.mem_map.mp hk
        rw [Finset.mem_biUnion]
        exact ⟨freqProfile k_sub.1, Finset.mem_image_of_mem _ hk_mem,
          (mem_dyadicFreqBlock_iff _ _).mpr rfl⟩
      have hdisj : (profSet : Set (Fin d → ℕ)).PairwiseDisjoint dyadicFreqBlock := by
        intro s₁ _ s₂ _ hne
        change Disjoint (dyadicFreqBlock s₁) (dyadicFreqBlock s₂)
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        rw [mem_dyadicFreqBlock_iff] at hk₁ hk₂
        exact hne (hk₁.symm.trans hk₂)
      have hprof_ge : ∀ s ∈ profSet, ℓ ≤ ∑ j : Fin d, s j := by
        intro s hs
        obtain ⟨k_sub, _, rfl⟩ := Finset.mem_image.mp hs
        have := mt (mem_stepHyperbolicCross_iff k_sub.1).mpr k_sub.2
        omega
      -- Apply reverse Minkowski to `g s x = 2^(2*r*|s|_1) * ‖δ_s(f)(x)‖^2` with `θ = p / 2`
      let g : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℝ≥0∞ := fun s x ↦
        ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) *
          ‖dyadicBlockProj s f x‖ₑ ^ (2 : ℝ)
      have hrm := reverse_minkowski_lintegral (μ := μ) profSet g
        (fun s _ ↦ by
          have hc : Continuous (dyadicBlockProj s f) := by fun_prop
          exact (hc.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).const_mul _)
        (fun s _ x ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg zero_le_two eNorm_ne_top).ne)
        (θ := p / 2) (by linarith) (by linarith)
      have hrm_rhs : (∫⁻ x, (∑ s ∈ profSet, g s x) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) ≤ 1 := by
        have hsum_le_G : ∀ x, (∑ s ∈ profSet, g s x) ^ (p / 2) ≤ ‖G x‖ₑ ^ p := fun x ↦ by
          have hpt : ∑ s ∈ profSet, g s x ≤ ‖G x‖ₑ ^ (2 : ℝ) := by
            have hG_nn : 0 ≤ G x := Real.sqrt_nonneg _
            rw [← ofReal_norm, Real.norm_of_nonneg hG_nn,
              ENNReal.ofReal_rpow_of_nonneg hG_nn zero_le_two, Real.rpow_two,
              Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hf_sq_sum x)]
            have hterm_eq : ∀ s, g s x =
                ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) *
                  ‖dyadicBlockProj s f x‖ ^ 2) := fun s ↦ by
              dsimp only [g]
              rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
            simp_rw [hterm_eq]
            exact CompleteLattice.summable.sum_le_tsum profSet (fun _ _ ↦ zero_le)
          calc
            (∑ s ∈ profSet, g s x) ^ (p / 2) ≤ (‖G x‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
              ENNReal.rpow_le_rpow hpt (by positivity)
            _ = ‖G x‖ₑ ^ p := by
              rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
        rw [one_div_div]
        exact (ENNReal.rpow_le_rpow (lintegral_mono hsum_le_G) (by positivity)).trans hG_lint
      have hsum_lp_le : ∑ s ∈ profSet,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) *
            (eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ) ^ 2 ≤ 1 := by
        refine le_trans ?_ (hrm.trans hrm_rhs)
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hc : Continuous (dyadicBlockProj s f) := by fun_prop
        have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          hc.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_natCast _ 2,
          Nat.cast_ofNat, ← ENNReal.rpow_mul, one_div_mul_eq_div, one_div_div]
        have hgs_pow : ∀ x, (g s x) ^ (p / 2) =
            ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) ^ (p / 2) *
              ‖dyadicBlockProj s f x‖ₑ ^ p := fun x ↦ by
          dsimp only [g]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (p / 2) = p by ring]
        simp_rw [hgs_pow]
        rw [lintegral_const_mul'' _ (hc.aestronglyMeasurable.eNorm.pow_const p),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (p / 2) * (2 / p) = 1 by field_simp [hp_pos.ne'], ENNReal.rpow_one]
      -- Convert each block's `L_p` norm to `L_2` norm via `eLpNorm_dyadicBlockProj_two_le`
      have hfin_en : ∑ s ∈ profSet,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ρ * (ℓ : ℝ))) *
            ENNReal.ofReal (∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) ≤ 1 := by
        refine (Finset.sum_le_sum fun s hs ↦ ?_).trans hsum_lp_le
        have hmem_s : MemLp (dyadicBlockProj s f) 2 μ := by
          have hc : Continuous (dyadicBlockProj s f) := by fun_prop
          obtain ⟨M_b, hM_b⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact MemLp.of_bound hc.aestronglyMeasurable M_b
            (Eventually.of_forall fun x ↦ hM_b x (Set.mem_univ x))
        have hl2_eq : ENNReal.ofReal (∑ k ∈ dyadicFreqBlock s,
          ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) =
            (eLpNorm (dyadicBlockProj s f) 2 μ) ^ 2 := by
          rw [← eLpNorm_dyadicBlockProj_two_sq s f, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hmem_s.eLpNorm_lt_top.ne]
        rw [hl2_eq]
        have hbern := eLpNorm_dyadicBlockProj_two_le hp s f
        rw [hmax_val] at hbern
        have hbern_sq : (eLpNorm (dyadicBlockProj s f) 2 μ) ^ 2 ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) *
              (eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ) ^ 2 := by
          have h2 := pow_le_pow_left₀ (zero_le) hbern 2
          rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le] at h2
          refine h2.trans_eq ?_
          congr 3
          push_cast; ring
        have hexp_le : (2 : ℝ) ^ (2 * ρ * (ℓ : ℝ)) ≤
            (2 : ℝ) ^ (2 * ρ * (∑ j : Fin d, s j : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
          have hcast : (ℓ : ℝ) ≤ (∑ j : Fin d, s j : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast hprof_ge s hs
          nlinarith
        calc
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ρ * (ℓ : ℝ))) * (eLpNorm (dyadicBlockProj s f) 2 μ) ^ 2
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * ρ * (∑ j : Fin d, s j : ℝ))) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (2 * (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) *
                    (eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ) ^ 2) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hexp_le) hbern_sq
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ))) *
                (eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ) ^ 2 := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
            congr 3; dsimp only [ρ]; ring
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)] at hfin_en
      have hreal_prod : (2 : ℝ) ^ (2 * ρ * (ℓ : ℝ)) *
          (∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hfin_en
        rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at this
      have hsum_F_le : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 ≤
          ∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
        rw [← Finset.sum_biUnion hdisj]
        have hmap_eq : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 =
            ∑ x ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩,
              ‖UnitAddTorus.mFourierCoeff f x‖ ^ 2 :=
          (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
            (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)).symm
        rw [hmap_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ ↦ sq_nonneg _)
      calc
        ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2
            ≤ ∑ s ∈ profSet, ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
          hsum_F_le
        _ ≤ (2 : ℝ) ^ (-2 * ρ * (ℓ : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hreal_prod
            (by positivity : 0 ≤ (2 : ℝ) ^ (-2 * ρ * (ℓ : ℝ)))
          rw [← mul_assoc, ← Real.rpow_add two_pos] at hmul
          have h0 : -2 * ρ * (ℓ : ℝ) + 2 * ρ * (ℓ : ℝ) = 0 := by ring
          simpa [h0] using hmul
    have hsum_f : Summable fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff
        ((ContinuousMap.mk f hf_cont).toLp 2 μ ℂ)).summable.congr
        fun k ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
          (UnitAddTorus.mFourierCoeff_toLp (ContinuousMap.mk f hf_cont) k)
    have htail : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
        ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤ (2 : ℝ) ^ (-2 * ρ * (ℓ : ℝ)) :=
      (hsum_f.subtype _).tsum_le_of_sum_le hblock_sum
    rw [← eLpNorm_sub_hyperbolicCrossProj_two_sq hf_cont] at htail
    have hrem_mem : MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ := by
      have hc : Continuous (fun x ↦ f x - hyperbolicCrossProj ℓ f x) := by fun_prop
      obtain ⟨M_bd, hM_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable M_bd
        (Eventually.of_forall fun x ↦ hM_bd x (Set.mem_univ x))
    have hreal_le : (eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ).toReal ≤
        (2 : ℝ) ^ (-ρ * (ℓ : ℝ)) := by
      have hsq_rhs : ((2 : ℝ) ^ (-ρ * (ℓ : ℝ))) ^ 2 = (2 : ℝ) ^ (-2 * ρ * (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [← hsq_rhs] at htail
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ),
        (by positivity : 0 ≤ (2 : ℝ) ^ (-ρ * (ℓ : ℝ)))]
    rw [← ENNReal.ofReal_toReal hrem_mem.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hreal_le


/-- **Dũng–Temlyakov–Ullrich Kolmogorov $L_2$ Width Lower Bound for
$\mathbf{H}^r_p(\mathbb{T}^d)$** (proved unconditionally under standard Lean axioms via shifted
Fejér kernel dyadic atoms; D. Dũng, V. Temlyakov, and T. Ullrich,
*"Hyperbolic Cross Approximation"*, Advanced Courses in Mathematics — CRM Barcelona,
Birkhäuser/Springer, Cham, 2018, Theorem 4.3.1, `doi:10.1007/978-3-319-92240-9`):
for every dimension $d \ge 1$, exponent $1 < p < \infty$, and mixed smoothness
$r > \max(1 / 2, 1 / p)$, there exists a constant $c > 0$ such that for every integer $m \ge 2$
and every subspace $V \subseteq L_2(\mathbb{T}^d)$ of dimension at most $m$, there exists
$f \in \mathbf{H}^r_p(\mathbb{T}^d)$ satisfying
$$\inf_{g \in V} \|f - g\|_{L_2(\mathbb{T}^d)} \ge
  c \, m^{-(r - (1/p - 1/2)_+)} (\log_2 m)^{(d-1)(r + 1/2 - (1/p - 1/2)_+)}.$$ -/
theorem dung_temlyakov_ullrich_nikolskii_besov_kolmogorov_l2_lower
    {d : ℕ} (hd : 0 < d) {r p : ℝ} (hp : 1 < p) (hr : max (1 / 2) (1 / p) < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ), 2 ≤ m →
        ∀ (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V],
          Module.finrank ℂ V ≤ m →
          ∃ (f : UnitAddTorus (Fin d) → ℂ), f ∈ nikolskiiBesovBall d r p ∧
            ∀ g ∈ V,
              ENNReal.ofReal
                (c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
                  (Real.logb 2 (m : ℝ)) ^
                    ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ)))) ≤
                eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2
                  (torusHaarMeasure d) := by
  rcases le_or_gt 2 p with hp2 | hp_lt2
  · exact nikolskiiBesovBall_kolmogorov_l2_lower_of_two_le hd hp2 hr
  · exact nikolskiiBesovBall_kolmogorov_l2_lower_of_lt_two hd hp hp_lt2 hr

/-- **Sharp $L_2$ linear sampling lower bound for $\mathbf{H}^r_p(\mathbb{T}^d)$**
($1 < p < \infty$, $r > \max(1/2, 1/p)$):
`c * m ^ (-(r - (1/p - 1/2)_+)) * (log_2 m) ^ ((d - 1) * (r + 1/2 - (1/p - 1/2)_+)) ≤
  linearSamplingNumber m (nikolskiiBesovBall d r p) 2 μ` for all `m ≥ 2`. -/
theorem nikolskiiBesovBall_sampling_l2_lower {d : ℕ} (hd : 0 < d) {r p : ℝ}
    (hp : 1 < p) (hr : max (1 / 2) (1 / p) < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℕ, 2 ≤ m →
        c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
          (Real.logb 2 (m : ℝ)) ^
            ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ))) ≤
          linearSamplingNumber m (nikolskiiBesovBall d r p) 2 (torusHaarMeasure d) := by
  classical
  obtain ⟨c, hc_pos, hc_kolm⟩ :=
    dung_temlyakov_ullrich_nikolskii_besov_kolmogorov_l2_lower hd hp hr
  refine ⟨c, hc_pos, fun m hm ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  have hen_le : ENNReal.ofReal
      (c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
        (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ)))) ≤
      eLinearSamplingNumber m (nikolskiiBesovBall d r p) 2 (torusHaarMeasure d) := by
    refine le_iInf₂ fun x φ ↦ ?_
    let V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d)) := Submodule.span ℂ (Set.range φ)
    let _instFD : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
    have hV_eq : V = Submodule.span ℂ ((Finset.univ.image φ : Finset _) : Set _) := by
      simp [V]
    have hV_dim : Module.finrank ℂ V ≤ m := by
      rw [hV_eq]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    obtain ⟨f, hf_mem, hf_dist⟩ := hc_kolm m hm V hV_dim
    let g : Lp ℂ 2 (torusHaarMeasure d) := ∑ i : Fin m, f (x i) • φ i
    have hg_mem : g ∈ V :=
      Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
    have hae_g : ((g : Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) →
      ℂ) =ᵐ[torusHaarMeasure d]
        fun t ↦ ∑ i : Fin m, f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t := by
      have h1 := lp_coeFn_finset_sum Finset.univ fun i : Fin m ↦ f (x i) • φ i
      have h2 : ∀ᵐ t ∂torusHaarMeasure d, ∀ i : Fin m,
          ((f (x i) • φ i : Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) → ℂ) t =
            f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t :=
        eventually_all.mpr fun i ↦ by
          filter_upwards [Lp.coeFn_smul (f (x i)) (φ i)] with t hsm
          rw [hsm, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h1, h2] with t ht1 ht2
      exact ht1.trans (Finset.sum_congr rfl fun i _ ↦ ht2 i)
    have hae_sub : (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) =ᵐ[torusHaarMeasure d]
        fun t ↦ f t - ∑ i : Fin m, f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t := by
      filter_upwards [hae_g] with t ht; rw [ht]
    calc
      ENNReal.ofReal (c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
          (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ))))
          ≤ eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2 (torusHaarMeasure d) :=
        hf_dist g hg_mem
      _ = eLpNorm (fun t ↦ f t - ∑ i : Fin m, f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t) 2
            (torusHaarMeasure d) := eLpNorm_congr_ae hae_sub
      _ ≤ samplingOperatorError (nikolskiiBesovBall d r p) 2 (torusHaarMeasure d) x φ :=
        le_biSup (fun h : UnitAddTorus (Fin d) → ℂ ↦
          eLpNorm (fun t ↦ h t - ∑ i : Fin m, h (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t) 2
            (torusHaarMeasure d)) hf_mem
  have hfin_samp : eLinearSamplingNumber m (nikolskiiBesovBall d r p) 2 (torusHaarMeasure d) ≠
    ⊤ := by
    obtain ⟨C_nb, _, hC_nb⟩ := nikolskiiBesovBall_hyperbolicCross_l2_le hd hp hr
    refine (lt_of_le_of_lt (eLinearSamplingNumber_le_iSup_eLpNorm m (nikolskiiBesovBall d r p) 2
      (torusHaarMeasure d)) ?_).ne
    have hsup_le : (⨆ f ∈ nikolskiiBesovBall d r p, eLpNorm f 2 (torusHaarMeasure d)) ≤
        ENNReal.ofReal (C_nb * ((0 + 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2)) * ((0 : ℕ) : ℝ))) + 1 := by
      refine iSup₂_le fun f hf ↦ ?_
      have hsplit : f = (fun x ↦ f x - hyperbolicCrossProj 0 f x) + hyperbolicCrossProj 0 f := by
        ext x; simp
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add (hC_nb 0 hf) ?_)
      rw [hyperbolicCrossProj_zero_eq_dyadicBlockProj]
      have h1 := eLpNorm_dyadicBlockProj_two_le hp 0 f
      have h2 := hf.2 0
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul] at h1 h2
      exact h1.trans h2
    exact lt_of_le_of_lt hsup_le (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.one_lt_top⟩)
  have htr := ENNReal.toReal_mono hfin_samp hen_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Sharp $L_2$ linear sampling lower bound on $\mathbf{H}^r_2(\mathbb{T}^d)$**
($p = 2$ specialization of `nikolskiiBesovBall_sampling_l2_lower`): for `d ≥ 1` and `r > 1 / 2`,
there exists `c > 0` such that for all `m ≥ 2`,
`c * m ^ (-r) * (log_2 m) ^ ((d - 1) * (r + 1 / 2)) ≤
  linearSamplingNumber m (nikolskiiBesovBall d r 2) 2 μ`. -/
theorem nikolskiiBesovBall_sampling_l2_lower_of_p_eq_two {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : 1 / 2 < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℕ, 2 ≤ m →
        c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ))) ≤
          linearSamplingNumber m (nikolskiiBesovBall d r 2) 2 (torusHaarMeasure d) := by
  simpa using nikolskiiBesovBall_sampling_l2_lower hd one_lt_two (by simpa using hr)

end PaperLib.Fourier
