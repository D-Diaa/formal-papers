module

public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dyadic Haar Schauder Bases on `L^p([0, 1])` (`[RCLike 𝕜]`, `1 ≤ p < ∞`)

This module upgrades `SchauderBasis` instances with uniformly bounded finite-subset projections
to `UnconditionalSchauderBasis`, and constructs the real and complex Haar `SchauderBasis` on
`Lp 𝕜 p (volume : Measure unitInterval)` (`1 ≤ p < ∞`) together with exact coordinate formulas
and sharp dual norms.

## Main declarations

* `SchauderBasis.hasSum_of_exists_norm_proj_le`, `SchauderBasis.toUnconditionalSchauderBasis`,
  `SchauderBasis.nnnormProjBound_toUnconditionalSchauderBasis_le`
* `MeasureTheory.unitInterval.haarFunLp`, `MeasureTheory.unitInterval.norm_haarFunLp`,
  `MeasureTheory.unitInterval.dyadicProjLp`, `MeasureTheory.unitInterval.haarSchauderBasis`,
  `MeasureTheory.unitInterval.haarSchauderBasis_coord_apply`,
  `MeasureTheory.unitInterval.haarSchauderBasis_real`,
  `MeasureTheory.unitInterval.haarBasis_coord_apply`,
  `MeasureTheory.unitInterval.norm_haarSchauderBasis_coord`
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 1: Upgrading Schauder bases with bounded finite projections -/

namespace SchauderBasis
section Upgrade
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A `SchauderBasis` with uniformly bounded projections expands unconditionally. -/
theorem hasSum_of_exists_norm_proj_le (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) (x : X) :
    HasSum (fun i ↦ b.coord i x • b i) x := by
  obtain ⟨C, hC⟩ := hproj
  have hC0 : 0 ≤ C := by simpa [GeneralSchauderBasis.proj_empty] using hC ∅
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (b.tendsto_proj x) (ε / (2 * C + 2)) (by positivity)
  refine ⟨Finset.range N₀, fun B hB ↦ ?_⟩
  let M : ℕ := max N₀ (B.sup id + 1)
  have hBM : B ⊆ Finset.range M := fun k hk ↦ Finset.mem_range.2
    ((Finset.le_sup (f := id) hk).trans_lt ((Nat.lt_succ_self _).trans_le (le_max_right _ _)))
  have hsplit : ∑ i ∈ B, b.coord i x • b i = b.proj N₀ x +
      GeneralSchauderBasis.proj b (B \ Finset.range N₀) (b.proj M x - b.proj N₀ x) := by
    rw [← Finset.sum_sdiff hB, add_comm, ← b.proj_apply]; congr 1
    rw [GeneralSchauderBasis.proj_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN₀ : i ∉ Finset.range N₀ := (Finset.mem_sdiff.1 hi).2
    simp only [map_sub, b.proj_apply, map_sum, map_smul, b.ortho, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem i (hBM (Finset.mem_sdiff.1 hi).1) (fun j _ hj ↦ by
        simp [Ne.symm hj]), ite_eq_left rfl, smul_eq_mul, mul_one,
      Finset.sum_eq_zero fun j hj ↦ by simp [show i ≠ j from fun h ↦ hiN₀ (h ▸ hj)], sub_zero]
  have hdiff : ∑ i ∈ B, b.coord i x • b i - x = (b.proj N₀ x - x) +
      GeneralSchauderBasis.proj b (B \ Finset.range N₀) ((b.proj M x - x) - (b.proj N₀ x - x)) := by
    rw [hsplit]; abel_nf
  have h1 : ‖b.proj N₀ x - x‖ < ε / (2 * C + 2) := by simpa [dist_eq_norm] using hN₀ N₀ le_rfl
  have h2 : ‖b.proj M x - x‖ < ε / (2 * C + 2) := by
    simpa [dist_eq_norm] using hN₀ M (le_max_left _ _)
  have hbd := ((GeneralSchauderBasis.proj b (B \ Finset.range N₀)).le_of_opNorm_le
    (hC _) ((b.proj M x - x) - (b.proj N₀ x - x))).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le (b.proj M x - x) (b.proj N₀ x - x)) hC0)
  rw [dist_eq_norm, hdiff]
  calc ‖(b.proj N₀ x - x) + GeneralSchauderBasis.proj b (B \ Finset.range N₀)
        ((b.proj M x - x) - (b.proj N₀ x - x))‖
      ≤ ‖b.proj N₀ x - x‖ + ‖GeneralSchauderBasis.proj b (B \ Finset.range N₀)
          ((b.proj M x - x) - (b.proj N₀ x - x))‖ := norm_add_le _ _
    _ ≤ ‖b.proj N₀ x - x‖ + C * (‖b.proj M x - x‖ + ‖b.proj N₀ x - x‖) := by gcongr
    _ < ε / (2 * C + 2) + C * (ε / (2 * C + 2) + ε / (2 * C + 2)) :=
        add_lt_add_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (add_le_add h2.le h1.le) hC0)
    _ = ε * ((2 * C + 1) / (2 * C + 2)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
    _ = ε := mul_one ε

/-- Upgrade a `SchauderBasis` with uniformly bounded projections to an `UnconditionalSchauderBasis`.
-/
@[expose] def toUnconditionalSchauderBasis (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    UnconditionalSchauderBasis ℕ 𝕜 X where
  basis := b; coord := b.coord; ortho := b.ortho; expansion := b.hasSum_of_exists_norm_proj_le hproj

theorem toUnconditionalSchauderBasis_def (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    b.toUnconditionalSchauderBasis hproj =
      ⟨b, b.coord, b.ortho, b.hasSum_of_exists_norm_proj_le hproj⟩ := (rfl)

@[simp, grind =] theorem coe_toUnconditionalSchauderBasis (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    ⇑(b.toUnconditionalSchauderBasis hproj) = ⇑b := (rfl)

@[simp, grind =] theorem toUnconditionalSchauderBasis_coord (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    (b.toUnconditionalSchauderBasis hproj).coord = b.coord := (rfl)

@[simp, grind =] theorem toUnconditionalSchauderBasis_proj (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) (A : Finset ℕ) :
    (b.toUnconditionalSchauderBasis hproj).proj A = GeneralSchauderBasis.proj b A := by
  ext x; simp [GeneralSchauderBasis.proj_apply]

@[simp, grind =] theorem toUnconditionalSchauderBasis_toSchauderBasis (b : SchauderBasis 𝕜 X)
    (hproj : ∃ C : ℝ, ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    (b.toUnconditionalSchauderBasis hproj).toSchauderBasis = b := by ext i <;> simp

theorem nnnormProjBound_toUnconditionalSchauderBasis_le (b : SchauderBasis 𝕜 X)
    {C : ℝ} (hC : ∀ A : Finset ℕ, ‖GeneralSchauderBasis.proj b A‖ ≤ C) :
    (b.toUnconditionalSchauderBasis ⟨C, hC⟩).nnNormProjBound ≤ C.toNNReal := by
  have hC0 : 0 ≤ C := by simpa [GeneralSchauderBasis.proj_empty] using hC ∅
  refine ciSup_le fun A ↦ ?_
  rw [toUnconditionalSchauderBasis_proj, ← NNReal.coe_le_coe, Real.coe_toNNReal C hC0, coe_nnNorm]
  exact hC A

end Upgrade
end SchauderBasis

/-! ### Section 2: Real and complex Haar Schauder bases on `L^p([0, 1])` -/

namespace MeasureTheory.unitInterval
open TauCeti.unitInterval
section HaarRCLike
open TauCeti.MeasureTheory

theorem measurable_ofReal_haarFun (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Measurable fun x : I ↦ (haarFun n x : 𝕜) :=
  RCLike.continuous_ofReal.measurable.comp (measurable_haarFun n)

theorem memLp_haarFunLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    MemLp (fun x : I ↦ (haarFun n x : 𝕜)) p :=
  MemLp.of_bound (measurable_ofReal_haarFun 𝕜 n).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [RCLike.norm_ofReal, ← Real.norm_eq_abs]; exact norm_haarFun_le n x)

/-- The `n`-th Haar function as an element of `Lp 𝕜 p (volume : Measure I)`. -/
@[expose] def haarFunLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    Lp 𝕜 p (volume : Measure I) := (memLp_haarFunLp 𝕜 p n).toLp (fun x : I ↦ (haarFun n x : 𝕜))

theorem haarFunLp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    haarFunLp 𝕜 p n = (memLp_haarFunLp 𝕜 p n).toLp (fun x : I ↦ (haarFun n x : 𝕜)) := (rfl)

theorem coeFn_haarFunLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    haarFunLp 𝕜 p n =ᵐ[volume] fun x : I ↦ (haarFun n x : 𝕜) := (memLp_haarFunLp 𝕜 p n).coeFn_toLp

theorem haarFunLp_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    haarFunLp ℝ p n = haarBasis ℝ p hp n := by rw [haarFunLp_def, haarBasis_apply]

/-- Exact `L^p` norm of `haarFunLp 𝕜 p n` (`1 ≤ p < ∞`): `2 ^ (-(Nat.log 2 n / p.toReal))`. -/
theorem norm_haarFunLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    ‖haarFunLp 𝕜 p n‖ = (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hae : (fun x : I ↦ ‖haarFunLp 𝕜 p n x‖ ^ p.toReal) =ᵐ[volume]
      fun x : I ↦ |haarFun n x| ^ p.toReal :=
    (coeFn_haarFunLp 𝕜 p n).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, RCLike.norm_ofReal]
  have hpow : ‖haarFunLp 𝕜 p n‖ ^ p.toReal = (2 : ℝ) ^ (-(Nat.log 2 n : ℝ)) := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp, integral_congr_ae hae]
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [haarFun_zero]
    have hpt : ∀ x : I, |haarFun n x| ^ p.toReal =
        (dyadicCell n).indicator (fun _ ↦ 1) x := fun x ↦ by
      by_cases hx : x ∈ dyadicCell n
      · rw [Set.indicator_of_mem hx]; rcases (dyadicCell_eq_union hn).subset hx with h2 | h21
        · rw [haarFun_eq_one hn h2, abs_one, Real.one_rpow]
        · rw [haarFun_eq_neg_one hn h21, abs_neg, abs_one, Real.one_rpow]
      · rw [Set.indicator_of_notMem hx, haarFun_eq_zero hn hx, abs_zero, Real.zero_rpow hpr.ne']
    simp_rw [hpt]; rw [integral_indicator (measurableSet_dyadicCell n), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, volume_dyadicCell hn, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_neg zero_le_two]
  rw [← Real.rpow_one ‖haarFunLp 𝕜 p n‖, ← mul_inv_cancel₀ hpr.ne', Real.rpow_mul (norm_nonneg _),
    hpow, ← Real.rpow_mul zero_le_two, neg_mul, div_eq_mul_inv]

theorem norm_haarBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    ‖haarBasis ℝ p hp n‖ = (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / p.toReal)) := by
  rw [← haarFunLp_real hp n, norm_haarFunLp ℝ hp n]

/-- Dyadic averaging projection of rank `N` on `Lp 𝕜 p (volume : Measure I)`. -/
@[expose] def dyadicProjLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I) :=
  if N = 0 then 0 else condExpLp 𝕜 (dyadicFiltration N) p volume

theorem dyadicProjLp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    dyadicProjLp 𝕜 p N = if N = 0 then 0 else condExpLp 𝕜 (dyadicFiltration N) p volume := (rfl)

@[simp, grind =] theorem dyadicProjLp_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    dyadicProjLp 𝕜 p 0 = 0 := ite_eq_left rfl

@[simp, grind =] theorem dyadicProjLp_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    dyadicProjLp ℝ p N = dyadicProj ℝ p N := by
  rcases eq_or_ne N 0 with rfl | hN <;>
    [rw [dyadicProjLp_zero, dyadicProj_zero];
     rw [dyadicProjLp_def, ite_eq_right hN, dyadicProj_of_ne_zero ℝ p hN]]

theorem dyadicProjLp_ae_eq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (hN : N ≠ 0) (f : Lp 𝕜 p (volume : Measure I)) :
    dyadicProjLp 𝕜 p N f =ᵐ[volume] volume[f | dyadicFiltration N] := by
  rw [dyadicProjLp_def, ite_eq_right hN]; exact condExpLp_ae_eq f

theorem norm_dyadicProjLp_le (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    ‖dyadicProjLp 𝕜 p N‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN <;> [simp; rw [dyadicProjLp_def, ite_eq_right hN]]
  exact norm_condExpLp_le 𝕜 _ p volume

@[simp, grind =] theorem dyadicProjLp_dyadicProjLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (n m : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    dyadicProjLp 𝕜 p n (dyadicProjLp 𝕜 p m f) = dyadicProjLp 𝕜 p (min n m) f := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have key : volume[volume[f | dyadicFiltration m] | dyadicFiltration n] =ᵐ[volume]
      volume[f | dyadicFiltration (min n m)] := by
    rcases le_total n m with h | h
    · rw [min_eq_left h]
      exact condExp_condExp_of_le (dyadicFiltration.mono h) (dyadicFiltration.le m)
    · rw [min_eq_right h]; exact (condExp_of_stronglyMeasurable (dyadicFiltration.le n)
        (stronglyMeasurable_condExp.mono (dyadicFiltration.mono h)) integrable_condExp).eventuallyEq
  exact Lp.ext (((dyadicProjLp_ae_eq 𝕜 hn _).trans
    (condExp_congr_ae (dyadicProjLp_ae_eq 𝕜 hm f))).trans
    (key.trans (dyadicProjLp_ae_eq 𝕜 (by omega : min n m ≠ 0) f).symm))

theorem tendsto_dyadicProjLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    Tendsto (fun N ↦ dyadicProjLp 𝕜 p N f) atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_condExp_dyadicFiltration Fact.out hp (Lp.memLp f)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact eLpNorm_congr_ae ((dyadicProjLp_ae_eq 𝕜 hN f).symm.sub EventuallyEq.rfl)

private lemma dyadicProjLp_haarFun (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N n : ℕ) :
    dyadicProjLp 𝕜 p N (haarFunLp 𝕜 p n) = if n < N then haarFunLp 𝕜 p n else 0 := by
  have hsucc : dyadicProjLp 𝕜 p (n + 1) (haarFunLp 𝕜 p n) = haarFunLp 𝕜 p n := by
    have hsm : StronglyMeasurable[dyadicFiltration (n + 1)] (fun x : I ↦ (haarFun n x : 𝕜)) :=
      (RCLike.continuous_ofReal.measurable.comp
        (measurable_haarFun_dyadicFiltration n)).stronglyMeasurable
    refine Lp.ext (((dyadicProjLp_ae_eq 𝕜 n.succ_ne_zero _).trans
      (condExp_congr_ae (coeFn_haarFunLp 𝕜 p n))).trans ?_)
    rw [condExp_of_stronglyMeasurable (dyadicFiltration.le _) hsm
      ((memLp_haarFunLp 𝕜 1 n).integrable le_rfl)]
    exact (coeFn_haarFunLp 𝕜 p n).symm
  have hself : dyadicProjLp 𝕜 p n (haarFunLp 𝕜 p n) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hcomp := (ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)).comp_condExp_comm
      ((memLp_haarFun 1 n).integrable le_rfl) (m := dyadicFiltration n)
    rw [show ⇑(ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)) ∘ haarFun n =
      fun x : I ↦ (haarFun n x : 𝕜) from funext fun x ↦ by
        simp [RCLike.real_smul_eq_coe_mul]] at hcomp
    refine Lp.ext (((dyadicProjLp_ae_eq 𝕜 hn.ne' _).trans
      (condExp_congr_ae (coeFn_haarFunLp 𝕜 p n))).trans ?_)
    filter_upwards [hcomp, condExp_haarFun hn, Lp.coeFn_zero 𝕜 p (volume : Measure I)] with
      x hx h0 _
    dsimp only [Function.comp_apply] at hx; rw [← hx, h0]; simp
  split_ifs with h
  · rw [← hsucc, dyadicProjLp_dyadicProjLp, min_eq_right (by omega)]
  · nth_rw 1 [show N = min N n from (min_eq_left (by omega)).symm]
    rw [← dyadicProjLp_dyadicProjLp, hself, map_zero]

private lemma haarFunLp_ne_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (n : ℕ) : haarFunLp 𝕜 p n ≠ 0 := by
  intro h; have hn := norm_haarFunLp 𝕜 hp n; rw [h, norm_zero] at hn
  exact (Real.rpow_pos_of_pos two_pos _).ne hn

private lemma finrank_range_dyadicProjLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) : Module.finrank 𝕜 (dyadicProjLp 𝕜 p N).toLinearMap.range = N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [dyadicProjLp_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]
  set R := (dyadicProjLp 𝕜 p N).toLinearMap.range
  let v (n : ℕ) : Lp 𝕜 p (volume : Measure I) :=
    indicatorConstLp p (measurableSet_dyadicCell n) (measure_ne_top _ _) (1 : 𝕜)
  have hproj_sum (f : Lp 𝕜 p (volume : Measure I)) :
      dyadicProjLp 𝕜 p N f = ∑ n ∈ Finset.Ico N (2 * N), (⨍ y in dyadicCell n, f y) • v n := by
    refine Lp.ext ?_
    have hv (n : ℕ) : ⇑((⨍ y in dyadicCell n, f y) • v n) =ᵐ[volume]
        (⨍ y in dyadicCell n, f y) • (dyadicCell n).indicator fun _ ↦ (1 : 𝕜) :=
      (Lp.coeFn_smul _ _).trans (indicatorConstLp_coeFn.const_smul _)
    filter_upwards [dyadicProjLp_ae_eq 𝕜 hN.ne' f,
      condExp_dyadicFiltration_ae_eq N ((Lp.memLp f).integrable Fact.out),
      Lp.coeFn_finsetSum (Finset.Ico N (2 * N)) fun n ↦ (⨍ y in dyadicCell n, f y) • v n,
      ae_all_iff.2 hv] with x h1 h2 h3 h4
    rw [h1, h2, h3, Finset.sum_apply, Finset.sum_eq_single_of_mem (dyadicAtom N x)
      (Finset.mem_Ico.2 (dyadicAtom_mem_Ico hN x)), h4]
    · simp [Set.indicator_of_mem (mem_dyadicCell_dyadicAtom N x)]
    · intro n hn hnx; rw [h4, Pi.smul_apply, Set.indicator_of_notMem fun hc ↦
        hnx ((dyadicAtom_eq_iff (Finset.mem_Ico.1 hn)).2 hc).symm, smul_zero]
  have hle : R ≤ Submodule.span 𝕜 ((Finset.Ico N (2 * N)).image v : Set _) := by
    rintro _ ⟨f, rfl⟩; rw [ContinuousLinearMap.coe_coe, hproj_sum]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem v hn)))
  have : FiniteDimensional 𝕜 R := Submodule.finiteDimensional_of_le hle
  refine le_antisymm ((Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans
    (Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega)))) ?_
  have hli_full : LinearIndependent 𝕜 fun i : Fin N ↦ haarFunLp 𝕜 p i := by
    refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
    have h := congrArg (dyadicProjLp 𝕜 p (i + 1) - dyadicProjLp 𝕜 p i) hg
    simp only [map_sum, map_smul, map_zero, sub_apply, dyadicProjLp_haarFun] at h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
      have := Fin.val_ne_of_ne hji; split_ifs <;> first | omega | simp] at h
    rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero] at h
    exact (smul_eq_zero.1 h).resolve_right (haarFunLp_ne_zero 𝕜 p hp i)
  have hmem : ∀ i : Fin N, haarFunLp 𝕜 p i ∈ R := fun i ↦ ⟨haarFunLp 𝕜 p i, by
    rw [ContinuousLinearMap.coe_coe, dyadicProjLp_haarFun, ite_eq_left i.2]⟩
  have hli' : LinearIndependent 𝕜 (R.subtype ∘ fun i : Fin N ↦ ⟨haarFunLp 𝕜 p i, hmem i⟩) := by
    simpa [Function.comp_def] using hli_full
  simpa using (LinearIndependent.of_comp R.subtype hli').fintype_card_le_finrank

/-- **The `𝕜`-linear Haar Schauder basis of `Lp 𝕜 p (volume : Measure unitInterval)`**
(`1 ≤ p < ∞`). -/
def haarSchauderBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SchauderBasis 𝕜 (Lp 𝕜 p (volume : Measure I)) :=
  SchauderBasis.RankOneDecomposition.basis
    { P := dyadicProjLp 𝕜 p, e := haarFunLp 𝕜 p, proj_zero := dyadicProjLp_zero 𝕜 p
      finrank_range := finrank_range_dyadicProjLp 𝕜 p hp, proj_comp := dyadicProjLp_dyadicProjLp 𝕜 p
      proj_tendsto := tendsto_dyadicProjLp 𝕜 hp
      e_mem_range n := ⟨haarFunLp 𝕜 p n, by
        rw [ContinuousLinearMap.coe_coe, SchauderBasis.succSub, sub_apply, dyadicProjLp_haarFun,
          dyadicProjLp_haarFun, ite_eq_left (Nat.lt_succ_self n), ite_eq_right (Nat.lt_irrefl n),
          sub_zero]⟩
      e_ne_zero := haarFunLp_ne_zero 𝕜 p hp }

@[simp, grind =] theorem haarSchauderBasis_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) : haarSchauderBasis 𝕜 p hp n = haarFunLp 𝕜 p n :=
  congrFun (SchauderBasis.RankOneDecomposition.basis_coe _) n

@[simp, grind =] theorem haarSchauderBasis_proj (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : (haarSchauderBasis 𝕜 p hp).proj = dyadicProjLp 𝕜 p :=
  SchauderBasis.RankOneDecomposition.basis_proj _

theorem integrable_mul_haarFun {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp 𝕜 p (volume : Measure I)) (n : ℕ) :
    Integrable (fun x : I ↦ f x * (haarFun n x : 𝕜)) :=
  ((Lp.memLp f).integrable Fact.out).mul_bdd (measurable_ofReal_haarFun 𝕜 n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [RCLike.norm_ofReal, ← Real.norm_eq_abs]; exact norm_haarFun_le n x)

/-- Exact integral formula for the Haar coordinate functionals. -/
theorem haarSchauderBasis_coord_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (n : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    (haarSchauderBasis 𝕜 p hp).coord n f =
      ((2 ^ Nat.log 2 n : ℕ) : 𝕜) * ∫ x : I, f x * (haarFun n x : 𝕜) := by
  have hL2 : ∫ x : I, (haarFun n x : 𝕜) * (haarFun n x : 𝕜) = (((2 ^ Nat.log 2 n : ℕ) : 𝕜))⁻¹ := by
    rw [show (fun x : I ↦ (haarFun n x : 𝕜) * (haarFun n x : 𝕜)) =
        fun x : I ↦ ((haarFun n x ^ 2 : ℝ) : 𝕜) by ext x; push_cast; ring, integral_ofReal]
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [haarFun_zero]
    have hpt : ∀ x : I, haarFun n x ^ 2 = (dyadicCell n).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ dyadicCell n
      · rw [Set.indicator_of_mem hx]; rcases (dyadicCell_eq_union hn).subset hx with h2 | h21
        · rw [haarFun_eq_one hn h2, one_pow]
        · rw [haarFun_eq_neg_one hn h21, neg_one_sq]
      · rw [Set.indicator_of_notMem hx, haarFun_eq_zero hn hx, sq, mul_zero]
    simp_rw [hpt]; rw [integral_indicator (measurableSet_dyadicCell n), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, volume_dyadicCell hn, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]; push_cast; rfl
  have hproj_sub : (haarSchauderBasis 𝕜 p hp).coord n f • haarFunLp 𝕜 p n =
      dyadicProjLp 𝕜 p (n + 1) f - dyadicProjLp 𝕜 p n f := by
    rw [← haarSchauderBasis_proj 𝕜 hp, SchauderBasis.proj_apply, SchauderBasis.proj_apply,
      Finset.sum_range_succ, add_sub_cancel_left, haarSchauderBasis_apply]
  have hcond_succ : ∫ x : I, (dyadicProjLp 𝕜 p (n + 1) f x) * (haarFun n x : 𝕜) =
      ∫ x : I, f x * (haarFun n x : 𝕜) := by
    have hae_mul : (fun x : I ↦ (dyadicProjLp 𝕜 p (n + 1) f x) * (haarFun n x : 𝕜)) =ᵐ[volume]
        fun x : I ↦ haarFun n x • volume[f | dyadicFiltration (n + 1)] x :=
      (dyadicProjLp_ae_eq 𝕜 n.succ_ne_zero f).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, mul_comm, RCLike.real_smul_eq_coe_mul]
    have hint_smul : Integrable (fun x : I ↦ haarFun n x • f x) :=
      (integrable_mul_haarFun f n).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [mul_comm, RCLike.real_smul_eq_coe_mul])
    have hcond_smul' : (fun x : I ↦ haarFun n x • volume[f | dyadicFiltration (n + 1)] x) =ᵐ[volume]
        volume[fun x : I ↦ haarFun n x • f x | dyadicFiltration (n + 1)] :=
      (condExp_smul_of_aestronglyMeasurable_left
        (measurable_haarFun_dyadicFiltration n).stronglyMeasurable.aestronglyMeasurable hint_smul
        ((Lp.memLp f).integrable Fact.out) (m := dyadicFiltration (n + 1))).symm
    rw [integral_congr_ae hae_mul, integral_congr_ae hcond_smul',
      integral_condExp (dyadicFiltration.le (n + 1))]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [RCLike.real_smul_eq_coe_mul, mul_comm])
  have h_n : ∫ x : I, (dyadicProjLp 𝕜 p n f x) * (haarFun n x : 𝕜) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hae_proj : (fun x : I ↦ (dyadicProjLp 𝕜 p n f x) * (haarFun n x : 𝕜)) =ᵐ[volume]
        fun x : I ↦ haarFun n x • volume[f | dyadicFiltration n] x :=
      (dyadicProjLp_ae_eq 𝕜 hn.ne' f).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, mul_comm, RCLike.real_smul_eq_coe_mul]
    have hcond_right' :
        volume[fun x : I ↦ haarFun n x • volume[f | dyadicFiltration n] x | dyadicFiltration n]
          =ᵐ[volume]
        fun x : I ↦ volume[haarFun n | dyadicFiltration n] x • volume[f | dyadicFiltration n] x :=
      condExp_smul_of_aestronglyMeasurable_right ((memLp_haarFun 1 n).integrable le_rfl)
        ((integrable_mul_haarFun (dyadicProjLp 𝕜 p n f) n).congr hae_proj)
        (stronglyMeasurable_condExp (m := dyadicFiltration n) (f := f)).aestronglyMeasurable
    rw [integral_congr_ae hae_proj, ← integral_condExp (dyadicFiltration.le n)
        (f := fun x : I ↦ haarFun n x • volume[f | dyadicFiltration n] x),
      integral_congr_ae hcond_right']
    exact integral_eq_zero_of_ae ((condExp_haarFun hn).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, Pi.zero_apply, zero_smul]; rfl)
  have hae_sub : (fun x : I ↦ (dyadicProjLp 𝕜 p (n + 1) f - dyadicProjLp 𝕜 p n f) x *
        (haarFun n x : 𝕜)) =ᵐ[volume] fun x : I ↦
      dyadicProjLp 𝕜 p (n + 1) f x * (haarFun n x : 𝕜) -
        dyadicProjLp 𝕜 p n f x * (haarFun n x : 𝕜) :=
    (Lp.coeFn_sub _ _).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, Pi.sub_apply, sub_mul]
  have hae_lhs : (fun x : I ↦ ((haarSchauderBasis 𝕜 p hp).coord n f • haarFunLp 𝕜 p n) x *
        (haarFun n x : 𝕜)) =ᵐ[volume] fun x : I ↦
      (haarSchauderBasis 𝕜 p hp).coord n f * ((haarFun n x : 𝕜) * (haarFun n x : 𝕜)) := by
    filter_upwards [Lp.coeFn_smul ((haarSchauderBasis 𝕜 p hp).coord n f) (haarFunLp 𝕜 p n),
      coeFn_haarFunLp 𝕜 p n] with x hs hh
    rw [hs, Pi.smul_apply, hh, smul_eq_mul, mul_assoc]
  have hlhs : ∫ x : I, ((dyadicProjLp 𝕜 p (n + 1) f - dyadicProjLp 𝕜 p n f) x) *
      (haarFun n x : 𝕜) = (haarSchauderBasis 𝕜 p hp).coord n f * (((2 ^ Nat.log 2 n : ℕ) : 𝕜))⁻¹ :=
    by rw [← hproj_sub, integral_congr_ae hae_lhs, integral_const_mul, hL2]
  have hint_eq : ∫ x : I, ((dyadicProjLp 𝕜 p (n + 1) f - dyadicProjLp 𝕜 p n f) x) *
      (haarFun n x : 𝕜) = ∫ x : I, f x * (haarFun n x : 𝕜) := by
    rw [integral_congr_ae hae_sub,
      integral_sub (integrable_mul_haarFun _ n) (integrable_mul_haarFun _ n),
      hcond_succ, h_n, sub_zero]
  rw [← hint_eq, hlhs, mul_comm ((haarSchauderBasis 𝕜 p hp).coord n f), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_mul]

/-- Over `ℝ`, `haarSchauderBasis ℝ p hp` coincides with `TauCeti.MeasureTheory.haarBasis ℝ p hp`. -/
theorem haarSchauderBasis_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    haarSchauderBasis ℝ p hp = haarBasis ℝ p hp := by
  ext n f
  · rw [haarSchauderBasis_apply ℝ hp n, haarFunLp_real hp n]
  · change (haarSchauderBasis ℝ p hp).coord n f = (haarBasis ℝ p hp).coord n f
    have hdiff1 : (haarSchauderBasis ℝ p hp).coord n f • haarFunLp ℝ p n =
        dyadicProj ℝ p (n + 1) f - dyadicProj ℝ p n f := by
      rw [← dyadicProjLp_real p (n + 1), ← dyadicProjLp_real p n, ← haarSchauderBasis_proj ℝ hp,
        SchauderBasis.proj_apply, SchauderBasis.proj_apply, Finset.sum_range_succ,
        add_sub_cancel_left, haarSchauderBasis_apply]
    have hdiff2 : (haarBasis ℝ p hp).coord n f • haarFunLp ℝ p n =
        dyadicProj ℝ p (n + 1) f - dyadicProj ℝ p n f := by
      rw [← haarBasis_proj hp, SchauderBasis.proj_apply, SchauderBasis.proj_apply,
        Finset.sum_range_succ, add_sub_cancel_left, haarFunLp_real]
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hdiff1, hdiff2, sub_self])).resolve_right
      (haarFunLp_ne_zero ℝ p hp n))

theorem haarBasis_coord_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ)
    (f : Lp ℝ p (volume : Measure I)) :
    (haarBasis ℝ p hp).coord n f = ((2 ^ Nat.log 2 n : ℕ) : ℝ) * ∫ x : I, f x * haarFun n x := by
  rw [← haarSchauderBasis_real hp]; exact haarSchauderBasis_coord_apply ℝ hp n f

/-- Exact dual norm of the Haar coordinate functionals: `2 ^ (Nat.log 2 n / p.toReal)`. -/
theorem norm_haarSchauderBasis_coord (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (n : ℕ) :
    ‖(haarSchauderBasis 𝕜 p hp).coord n‖ = (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlower :
      (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / p.toReal) ≤ ‖(haarSchauderBasis 𝕜 p hp).coord n‖ := by
    have hortho := (haarSchauderBasis 𝕜 p hp).ortho n n
    simp only [Pi.single_eq_same, haarSchauderBasis_apply] at hortho
    have h1 : (1 : ℝ) ≤ ‖(haarSchauderBasis 𝕜 p hp).coord n‖ * ‖haarFunLp 𝕜 p n‖ :=
      calc (1 : ℝ) = ‖(haarSchauderBasis 𝕜 p hp).coord n (haarFunLp 𝕜 p n)‖ := by
            rw [hortho, norm_one]
        _ ≤ ‖(haarSchauderBasis 𝕜 p hp).coord n‖ * ‖haarFunLp 𝕜 p n‖ :=
            ((haarSchauderBasis 𝕜 p hp).coord n).le_opNorm _
    rwa [norm_haarFunLp 𝕜 hp n, ← div_le_iff₀ (Real.rpow_pos_of_pos two_pos _), one_div,
      ← Real.rpow_neg zero_le_two, neg_neg] at h1
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_) hlower
  rw [haarSchauderBasis_coord_apply 𝕜 hp n f, norm_mul, RCLike.norm_natCast, Nat.cast_pow,
    Nat.cast_ofNat]
  rcases eq_or_ne p 1 with rfl | hp1
  · simp only [ENNReal.toReal_one, div_one, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    rw [L1.norm_eq_integral_norm]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((Lp.memLp f).integrable le_rfl).norm (ae_of_all _ fun x ↦ by
        dsimp only; rw [norm_mul, RCLike.norm_ofReal, ← Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_haarFun_le n x))
  · let q : ℝ≥0∞ := p.conjExponent
    have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one (p := q) (q := p)).mpr hp1
    have hq_fact : Fact (1 ≤ q) := ⟨hconj.symm.one_le⟩
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hconj.symm.ne_zero hq_top
    have hhaar_q : (eLpNorm (fun x : I ↦ (haarFun n x : 𝕜)) q volume).toReal =
        (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / q.toReal)) := by
      rw [← eLpNorm_congr_ae (coeFn_haarFunLp 𝕜 q n), ← Lp.norm_def, norm_haarFunLp 𝕜 hq_top n]
    have hreal_holder : ‖∫ x : I, f x * (haarFun n x : 𝕜)‖ ≤
        ‖f‖ * (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / q.toReal)) := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (memLp_haarFunLp 𝕜 q n).eLpNorm_ne_top)
        (TauCeti.enorm_integral_mul_le (μ := (volume : Measure I)) (p := p) (q := q)
          (u := f) (v := fun x : I ↦ (haarFun n x : 𝕜)))
      rwa [toReal_eNorm, ENNReal.toReal_mul, ← Lp.norm_def, hhaar_q] at htoReal
    have h1_div : 1 / p.toReal + 1 / q.toReal = 1 := by
      simpa [one_div] using
        (ENNReal.HolderTriple.toReal (p := p) (q := q) (r := 1) hpr hqr).inv_add_inv_eq_inv
    calc (2 : ℝ) ^ Nat.log 2 n * ‖∫ x : I, f x * (haarFun n x : 𝕜)‖
        ≤ (2 : ℝ) ^ Nat.log 2 n * (‖f‖ * (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / q.toReal))) :=
          mul_le_mul_of_nonneg_left hreal_holder (by positivity)
      _ = ((2 : ℝ) ^ (Nat.log 2 n : ℝ) * (2 : ℝ) ^ (-((Nat.log 2 n : ℝ) / q.toReal))) * ‖f‖ := by
          rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / p.toReal) * ‖f‖ := by
          rw [← Real.rpow_add two_pos]; congr 2
          rw [show (Nat.log 2 n : ℝ) + -((Nat.log 2 n : ℝ) / q.toReal) =
            (Nat.log 2 n : ℝ) * (1 - 1 / q.toReal) by ring,
            show (1 - 1 / q.toReal) = 1 / p.toReal by linarith, mul_one_div]

end HaarRCLike
end MeasureTheory.unitInterval
