module

public import PaperLib.Analysis.Fourier.CircleDistribution.HomogeneousSobolev
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complete Zero-Mean Homogeneous Sobolev Banach Spaces on the Circle

This module defines the zero-mean homogeneous Sobolev Banach space
`AddCircle.ZeroMeanHomogeneousSobolev T 𝕜 s` ($\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$ for
`T > 0`, `[RCLike 𝕜]`, and $s \in \mathbb{R}$), embeds it isometrically into
`lp (fun _ : ℤ ↦ ℂ) 2` via `AddCircle.ZeroMeanHomogeneousSobolev.toLpSeq`, establishes uniform
finite-order $C^N$-seminorm bounds and weak-$*$ continuity into `AddCircle.Distribution T 𝕜`,
proves completeness (`CompleteSpace`), and defines the continuous Sobolev inclusion `toLowerCLM`
and differentiation operator `derivCLM` under standard Lean axioms.

## Main declarations

* `AddCircle.ZeroMeanHomogeneousSobolev`: zero-mean distributions `u : Distribution T 𝕜`
  satisfying `u 1 = 0` and `MemHomogeneousSobolev s u`.
* `AddCircle.ZeroMeanHomogeneousSobolev.toLpSeq`: isometric additive embedding into
  `lp (fun _ : ℤ ↦ ℂ) 2`.
* `AddCircle.ZeroMeanHomogeneousSobolev.exists_seminorm_bound_uniform`,
  `AddCircle.ZeroMeanHomogeneousSobolev.continuous_toDist`: uniform finite-order $C^N$ bound and
  weak-$*$ continuity of `toDist`.
* `AddCircle.ZeroMeanHomogeneousSobolev.instCompleteSpace`: completeness of
  `ZeroMeanHomogeneousSobolev T 𝕜 s`.
* `AddCircle.ZeroMeanHomogeneousSobolev.toLowerCLM`,
  `AddCircle.ZeroMeanHomogeneousSobolev.derivCLM`: bounded linear Sobolev inclusion (`s₁ ≤ s₂`)
  and differentiation operator ($\dot{H}^s_0 \to \dot{H}^{s-1}_0$).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace AddCircle

/-! ### Private helpers -/

private theorem norm_rclikeMap {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  rw [RCLike.map_apply]; exact RCLike.norm_to_complex z

private theorem smoothMap_finset_sum_apply {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (f : ι → SmoothMap T 𝕜) (x : AddCircle T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum
    ({ toFun := fun φ : SmoothMap T 𝕜 ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      SmoothMap T 𝕜 →+ 𝕜) f s

/-! ### Zero-mean homogeneous Sobolev Banach space -/

section ZeroMeanSpace

/-- The **zero-mean homogeneous Sobolev space** $\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$ of
mean-free periodic distributions with finite $\dot{H}^s(\mathbb{T}_T)$ norm. -/
structure ZeroMeanHomogeneousSobolev (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] (s : ℝ) where
  /-- Underlying periodic distribution in `Distribution T 𝕜`. -/
  toDist : Distribution T 𝕜
  /-- Zero-mean condition $u(1) = 0$ ($\widehat{u}(0) = 0$). -/
  zero_mean : toDist 1 = 0
  /-- Homogeneous Sobolev membership
  $\sum_{\xi \neq 0} |\xi|^{2s} |\widehat{u}(\xi)|^2 < \infty$. -/
  mem : MemHomogeneousSobolev s toDist

namespace ZeroMeanHomogeneousSobolev
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] {s : ℝ}

@[ext] theorem ext {u v : ZeroMeanHomogeneousSobolev T 𝕜 s} (h : u.toDist = v.toDist) :
    u = v := by
  cases u; cases v; congr

instance instZero : Zero (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨⟨0, rfl, memHomogeneousSobolev_zero s⟩⟩

instance instInhabited : Inhabited (ZeroMeanHomogeneousSobolev T 𝕜 s) := ⟨0⟩

instance instAdd : Add (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun u v ↦ ⟨u.toDist + v.toDist, by simp [Distribution.add_apply, u.zero_mean, v.zero_mean],
    u.mem.add v.mem⟩⟩

instance instNeg : Neg (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun u ↦ ⟨-u.toDist, by simp [Distribution.neg_apply, u.zero_mean], u.mem.neg⟩⟩

instance instSub : Sub (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun u v ↦ ⟨u.toDist - v.toDist, by simp [Distribution.sub_apply, u.zero_mean, v.zero_mean],
    u.mem.sub v.mem⟩⟩

instance instSMul : SMul 𝕜 (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun c u ↦ ⟨c • u.toDist, by simp [Distribution.smul_apply, u.zero_mean], u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun n u ↦ (n : 𝕜) • u⟩

instance instSMulInt : SMul ℤ (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  ⟨fun n u ↦ (n : 𝕜) • u⟩

@[simp] theorem zero_toDist : (0 : ZeroMeanHomogeneousSobolev T 𝕜 s).toDist = 0 := rfl

@[simp] theorem add_toDist (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (u + v).toDist = u.toDist + v.toDist := rfl

@[simp] theorem neg_toDist (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (-u).toDist = -u.toDist := rfl

@[simp] theorem sub_toDist (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (u - v).toDist = u.toDist - v.toDist := rfl

@[simp] theorem smul_toDist (c : 𝕜) (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (c • u).toDist = c • u.toDist := rfl

theorem toDist_injective :
    Function.Injective (toDist : ZeroMeanHomogeneousSobolev T 𝕜 s → Distribution T 𝕜) :=
  fun _ _ h ↦ ext h

instance instAddCommGroup : AddCommGroup (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  toDist_injective.addCommGroup toDist rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : 𝕜) • u.toDist = n • u.toDist; exact Nat.cast_smul_eq_nsmul 𝕜 n _)
    (fun u n ↦ by change (n : 𝕜) • u.toDist = n • u.toDist; exact Int.cast_smul_eq_zsmul 𝕜 n _)

instance instModule : Module 𝕜 (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  toDist_injective.module 𝕜 ⟨⟨toDist, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_toLpSeq (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    Memℓp (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℂ) else
      ((|(ξ : ℝ)| ^ s : ℝ) : ℂ) * distribFourierCoeffRCLike u.toDist ξ) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hmem := u.mem
  rw [memHomogeneousSobolev_iff] at hmem
  refine hmem.congr fun ξ ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s), mul_pow,
      ← Real.rpow_natCast (|(ξ : ℝ)| ^ s) 2,
      ← Real.rpow_mul (abs_nonneg (ξ : ℝ))]
    congr 2; ring

/-- Isometric `AddMonoidHom` embedding $\iota_s \colon \dot{H}^s_0(\mathbb{T}_T, \mathbb{K}) \to
\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def toLpSeq : ZeroMeanHomogeneousSobolev T 𝕜 s →+ lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun ξ ↦ if ξ = 0 then 0 else
    ((|(ξ : ℝ)| ^ s : ℝ) : ℂ) * distribFourierCoeffRCLike u.toDist ξ, memℓp_toLpSeq u⟩
  map_zero' := by ext ξ; simp
  map_add' u v := by
    ext ξ; by_cases hξ : ξ = 0
    · subst hξ; simp only [lp.coeFn_add, Pi.add_apply]; simp
    · simp only [lp.coeFn_add, Pi.add_apply, add_toDist, distribFourierCoeffRCLike_add,
        ite_eq_right_iff.mpr fun h ↦ absurd h hξ]; ring

@[simp] theorem toLpSeq_apply (u : ZeroMeanHomogeneousSobolev T 𝕜 s) (ξ : ℤ) :
    toLpSeq u ξ = if ξ = 0 then 0 else
      ((|(ξ : ℝ)| ^ s : ℝ) : ℂ) * distribFourierCoeffRCLike u.toDist ξ := by rfl

theorem toLpSeq_smul (c : 𝕜) (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    toLpSeq (c • u) = RCLike.map 𝕜 ℂ c • toLpSeq u := by
  ext ξ; by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [toLpSeq_apply, smul_toDist, distribFourierCoeffRCLike_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hξ]; ring

theorem toLpSeq_injective :
    Function.Injective (toLpSeq : ZeroMeanHomogeneousSobolev T 𝕜 s → lp (fun _ : ℤ ↦ ℂ) 2) := by
  intro u v huv
  refine toDist_injective (distribFourierCoeffRCLike_injective (funext fun ξ ↦ ?_))
  by_cases hξ : ξ = 0
  · subst hξ; simp [distribFourierCoeffRCLike_zero_mode, u.zero_mean, v.zero_mean]
  · have hξc : (((|(ξ : ℝ)| ^ s : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hξ)) s).ne'
    have hcoeff := congr_arg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z ξ) huv
    simp only [toLpSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hξ] at hcoeff
    exact mul_left_cancel₀ hξc hcoeff

instance instNormedAddCommGroup : NormedAddCommGroup (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toLpSeq toLpSeq_injective

@[simp] theorem norm_eq (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    ‖u‖ = homogeneousSobolevNorm s u.toDist := by
  have hnorm : ‖u‖ = ‖toLpSeq u‖ := rfl
  rw [hnorm, homogeneousSobolevNorm_def, homogeneousSobolevSqNorm_def,
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  congr 1; refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [toLpSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s), Real.rpow_two,
      mul_pow, ← Real.rpow_natCast (|(ξ : ℝ)| ^ s) 2, ← Real.rpow_mul (abs_nonneg (ξ : ℝ))]
    congr 2; ring

instance instNormedSpace : NormedSpace 𝕜 (ZeroMeanHomogeneousSobolev T 𝕜 s) where
  norm_smul_le c u := by
    rw [norm_eq, norm_eq, smul_toDist, homogeneousSobolevNorm_smul]

/-- Uniform finite-order $C^N$ seminorm bound on the distributional evaluation `u.toDist φ`. -/
theorem exists_seminorm_bound_uniform (s : ℝ) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (u : ZeroMeanHomogeneousSobolev T 𝕜 s) (φ : SmoothMap T 𝕜),
      ‖u.toDist φ‖ ≤ K * ‖u‖ *
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ smoothSeminorm T 𝕜 k φ) := by
  have hT : 0 < T := Fact.out
  let N : ℕ := Nat.ceil (max 0 (-s)) + 2
  have hsum2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let S2 : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) ^ 2)
  let C1 : ℝ := 4 * (T / (2 * Real.pi)) ^ N * S2
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨N, 2 * C1, by positivity, fun u φ ↦ ?_⟩
  have hreal_bd : ∀ ψ : SmoothMap T ℝ,
      ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 ψ)‖ ≤
        C1 * ‖u‖ * smoothSeminorm T ℝ N ψ := fun ψ ↦ by
    have hcoeff_le : ∀ m : ℤ, m ≠ 0 →
        ‖distribFourierCoeffRCLike u.toDist m‖ ≤ |(m : ℝ)| ^ (-s) * ‖u‖ := fun m hm ↦ by
      have hterm := lp.norm_apply_le_norm (p := 2) (by norm_num) (toLpSeq u) m
      rw [toLpSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s)] at hterm
      have hpos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have hpow_pos : (0 : ℝ) < |(m : ℝ)| ^ s := Real.rpow_pos_of_pos hpos s
      have heq_neg : |(m : ℝ)| ^ (-s) = (|(m : ℝ)| ^ s)⁻¹ := Real.rpow_neg hpos.le s
      rw [heq_neg, inv_mul_eq_div, le_div_iff₀' hpow_pos]
      exact hterm
    have hpart_le : ∀ K : ℕ,
        ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum K))‖ ≤ C1 * ‖u‖ *
          smoothSeminorm T ℝ N ψ := fun K ↦ by
      rw [SmoothMap.realPartialSum_eq_cosChar_sinChar]
      have hlin : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T (fourierCoeff (⇑ψ.ofReal) 0).re +
          ∑ m ∈ Finset.Icc 1 K,
            ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) • SmoothMap.cosChar T m -
              (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) • SmoothMap.sinChar T m)) =
          (fourierCoeff (⇑ψ.ofReal) 0).re • (1 : SmoothMap T 𝕜) +
            ∑ m ∈ Finset.Icc 1 K,
              ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
                  SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
                (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
                  SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m)) := by
        ext x
        simp only [IsAddApply.add_apply, SmoothMap.ofRealRCLike_apply, SmoothMap.const_apply,
          IsSMulApply.smul_apply, RCLike.real_smul_eq_coe_mul, SmoothMap.one_apply]
        rw [smoothMap_finset_sum_apply, smoothMap_finset_sum_apply]
        simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply,
          smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal, map_add, map_sum,
          map_sub, map_mul, map_ofNat, mul_one]
      rw [hlin, map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, u.zero_mean,
        smul_zero, zero_add, map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ m ∈ Finset.Icc 1 K,
          ‖u.toDist ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
              SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
            (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
              SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m))‖ ≤
          (4 * (T / (2 * Real.pi)) ^ N * ‖u‖ * smoothSeminorm T ℝ N ψ) *
            ((1 : ℝ) / ((m : ℝ) ^ 2)) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm0 : (m : ℤ) ≠ 0 := by omega
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
        have habs_m : |((m : ℤ) : ℝ)| = (m : ℝ) := by simp [abs_of_pos hmpos]
        have hcos := (cos_sin_eval_of_distribFourierCoeffRCLike u.toDist (m : ℤ)).1
        have hsin := (cos_sin_eval_of_distribFourierCoeffRCLike u.toDist (m : ℤ)).2
        have hnc : ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m))‖ ≤
            (m : ℝ) ^ (-s) * ‖u‖ := by
          rw [← norm_rclikeMap, hcos, norm_div, Complex.norm_ofNat]
          have hc1 := hcoeff_le (m : ℤ) hm0
          have hc2 := hcoeff_le (-(m : ℤ)) (neg_ne_zero.mpr hm0)
          rw [Int.cast_neg, abs_neg, habs_m] at hc2
          rw [habs_m] at hc1
          linarith [(norm_add_le _ _).trans (add_le_add hc1 hc2)]
        have hns : ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m))‖ ≤
            (m : ℝ) ^ (-s) * ‖u‖ := by
          rw [← norm_rclikeMap, hsin, norm_div, norm_mul, Complex.norm_ofNat,
            Complex.norm_I, mul_one]
          have hc1 := hcoeff_le (m : ℤ) hm0
          have hc2 := hcoeff_le (-(m : ℤ)) (neg_ne_zero.mpr hm0)
          rw [Int.cast_neg, abs_neg, habs_m] at hc2
          rw [habs_m] at hc1
          linarith [(norm_sub_le _ _).trans (add_le_add hc2 hc1)]
        have hre_le : |(fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re| ≤
            ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ := Complex.abs_re_le_norm _
        have him_le : |(fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im| ≤
            ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ := Complex.abs_im_le_norm _
        have hdecay := SmoothMap.pow_mul_norm_fourierCoeff_ofReal_le N ψ (m : ℤ)
        rw [habs_m] at hdecay
        have hpow_le : (m : ℝ) ^ (-s) ≤ (m : ℝ) ^ ((N - 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by
            have hce : -s ≤ (Nat.ceil (max 0 (-s)) : ℝ) :=
              (le_max_right 0 (-s)).trans (Nat.le_ceil _)
            simpa [N] using hce)
        have hmN : (m : ℝ) ^ (-s) * ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ ≤
            (T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
          have hfac : (0 : ℝ) < (2 * Real.pi / T) ^ N := by positivity
          have hmf : ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ ≤
              (T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ / (m : ℝ) ^ N := by
            rw [le_div_iff₀ (pow_pos hmpos N), mul_comm ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖]
            have h1 := hdecay
            rw [show (2 * Real.pi * (m : ℝ) / T) ^ N =
                (2 * Real.pi / T) ^ N * (m : ℝ) ^ N by rw [← mul_pow]; congr 1; ring,
              mul_assoc] at h1
            exact ((le_div_iff₀' hfac).mpr h1).trans_eq
              (by rw [div_pow, div_div_eq_mul_div, div_pow]; ring)
          calc (m : ℝ) ^ (-s) * ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖
              ≤ (m : ℝ) ^ ((N - 2 : ℕ) : ℝ) *
                  ((T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ / (m : ℝ) ^ N) :=
                mul_le_mul hpow_le hmf (norm_nonneg _) (by positivity)
            _ = (T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ *
                  ((m : ℝ) ^ (N - 2) / (m : ℝ) ^ N) := by
                rw [Real.rpow_natCast]; ring
            _ = (T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ *
                  ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
                congr 1
                have hN2 : N = (N - 2) + 2 := by omega
                conv_lhs => rhs; rw [hN2, pow_add]
                field_simp [hmpos.ne']
        have hstep1 :
            ‖u.toDist ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
                SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
              (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
                SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m))‖ ≤
              2 * |(fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re| *
                  ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m))‖ +
                2 * |(fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im| *
                  ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m))‖ := by
          rw [map_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_mul, RCLike.norm_ofReal, abs_mul, abs_two]
        calc _ ≤ 2 * ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ * ((m : ℝ) ^ (-s) * ‖u‖) +
                2 * ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖ * ((m : ℝ) ^ (-s) * ‖u‖) :=
              hstep1.trans (add_le_add
                (mul_le_mul (by gcongr) hnc (norm_nonneg _) (by positivity))
                (mul_le_mul (by gcongr) hns (norm_nonneg _) (by positivity)))
          _ = 4 * ‖u‖ * ((m : ℝ) ^ (-s) * ‖fourierCoeff (⇑ψ.ofReal) (m : ℤ)‖) := by ring
          _ ≤ 4 * ‖u‖ * ((T / (2 * Real.pi)) ^ N * smoothSeminorm T ℝ N ψ *
                ((1 : ℝ) / ((m : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hmN (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      have hsum_le : (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ S2 :=
        hsum2.sum_le_tsum (Finset.Icc 1 K) fun _ _ ↦ by positivity
      calc (4 * (T / (2 * Real.pi)) ^ N * ‖u‖ * smoothSeminorm T ℝ N ψ) *
            ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 2)
          ≤ (4 * (T / (2 * Real.pi)) ^ N * ‖u‖ * smoothSeminorm T ℝ N ψ) * S2 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C1 * ‖u‖ * smoothSeminorm T ℝ N ψ := by dsimp only [C1]; ring
    have hcont_ofReal := SmoothMap.continuous_ofRealRCLike (T := T) 𝕜
    have htend : Tendsto
        (fun K : ℕ ↦ ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum K))‖) atTop
        (𝓝 ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 ψ)‖) :=
      ((continuous_norm.comp ((map_continuous u.toDist).comp hcont_ofReal)).tendsto ψ).comp
        ψ.tendsto_realPartialSum
    exact le_of_tendsto htend (Eventually.of_forall hpart_le)
  let S : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ smoothSeminorm T 𝕜 k φ)
  have hN_mem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
  have hS_re : smoothSeminorm T ℝ N φ.reRCLike ≤ S :=
    (SmoothMap.smoothSeminorm_reRCLike_le N φ).trans
      (Finset.le_sup' (fun k ↦ smoothSeminorm T 𝕜 k φ) hN_mem)
  have hS_im : smoothSeminorm T ℝ N φ.imRCLike ≤ S :=
    (SmoothMap.smoothSeminorm_imRCLike_le N φ).trans
      (Finset.le_sup' (fun k ↦ smoothSeminorm T 𝕜 k φ) hN_mem)
  conv_lhs => rw [← SmoothMap.ofRealRCLike_re_add_I_im φ, map_add, map_smul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h1 := (hreal_bd φ.reRCLike).trans (mul_le_mul_of_nonneg_left hS_re (by positivity))
  have h2 := (hreal_bd φ.imRCLike).trans (mul_le_mul_of_nonneg_left hS_im (by positivity))
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1I
    · simp [h0]
    · rw [← RCLike.norm_to_complex, RCLike.I_re, h1I]; simp
  have h2' : ‖(RCLike.I : 𝕜)‖ * ‖u.toDist (SmoothMap.ofRealRCLike 𝕜 φ.imRCLike)‖ ≤
      C1 * ‖u‖ * S :=
    (mul_le_mul hI_le h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith

/-- Weak-$*$ continuity of the canonical inclusion
`ZeroMeanHomogeneousSobolev T 𝕜 s → Distribution T 𝕜`. -/
theorem continuous_toDist :
    Continuous (toDist : ZeroMeanHomogeneousSobolev T 𝕜 s → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ Metric.continuous_iff.mpr fun u ε hε ↦ ?_
  obtain ⟨N, K, hK, hbd⟩ := exists_seminorm_bound_uniform (T := T) (𝕜 := 𝕜) s
  let S : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ smoothSeminorm T 𝕜 k φ)
  have hden : 0 < K * S + 1 := by
    have hS : 0 ≤ S := le_trans (apply_nonneg _ _)
      (Finset.le_sup' (fun k ↦ smoothSeminorm T 𝕜 k φ)
        (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    positivity
  refine ⟨ε / (K * S + 1), div_pos hε hden, fun v hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hsub : v.toDist φ - u.toDist φ = (v - u).toDist φ := rfl
  rw [hsub]
  calc ‖(v - u).toDist φ‖ ≤ K * ‖v - u‖ * S := hbd (v - u) φ
    _ = (K * S) * ‖v - u‖ := by ring
    _ ≤ (K * S + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K * S + 1) * (ε / (K * S + 1)) := mul_lt_mul_of_pos_left hdist hden
    _ = ε := mul_div_cancel₀ _ hden.ne'

private theorem isClosed_range_toLpSeq :
    IsClosed (Set.range (toLpSeq : ZeroMeanHomogeneousSobolev T 𝕜 s → lp (fun _ : ℤ ↦ ℂ) 2)) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  obtain ⟨N, K, hK, hbd⟩ := exists_seminorm_bound_uniform (T := T) (𝕜 := 𝕜) s
  have hcauchy_u : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    exact fun ε hε ↦ by
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hfy.cauchySeq ε hε
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hdist : dist (u m) (u n) = dist (f m) (f n) := by
        rw [dist_eq_norm, dist_eq_norm, ← hu m, ← hu n, ← map_sub]
        rfl
      rw [hdist]
      exact hM m hm n hn
  have hL_lim : ∀ φ : SmoothMap T 𝕜, ∃ l : 𝕜, Tendsto (fun n ↦ (u n).toDist φ) atTop (𝓝 l) :=
    fun φ ↦ by
      let S : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ smoothSeminorm T 𝕜 k φ)
      have hS : 0 ≤ S := le_trans (apply_nonneg _ _)
        (Finset.le_sup' (fun k ↦ smoothSeminorm T 𝕜 k φ)
          (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      have hden : 0 < K * S + 1 := by positivity
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hcauchy_u (ε / (K * S + 1)) (div_pos hε hden)
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, show (u m).toDist φ - (u n).toDist φ = (u m - u n).toDist φ from rfl]
      calc ‖(u m - u n).toDist φ‖ ≤ K * ‖u m - u n‖ * S := hbd (u m - u n) φ
        _ ≤ (K * S + 1) * dist (u m) (u n) := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (u m - u n)]
        _ < (K * S + 1) * (ε / (K * S + 1)) := mul_lt_mul_of_pos_left (hM m hm n hn) hden
        _ = ε := mul_div_cancel₀ _ hden.ne'
  choose L_fun hL_tend using hL_lim
  let L : SmoothMap T 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := L_fun
      map_add' := fun φ ψ ↦ tendsto_nhds_unique (hL_tend (φ + ψ))
        (((hL_tend φ).add (hL_tend ψ)).congr fun n ↦ (map_add (u n).toDist φ ψ).symm)
      map_smul' := fun c φ ↦ tendsto_nhds_unique (hL_tend (c • φ))
        (((hL_tend φ).const_smul c).congr fun n ↦ (map_smul (u n).toDist c φ).symm) }
  let uLim_dist : Distribution T 𝕜 := Distribution.ofSeminormBound L N (K * ‖y‖)
    (mul_nonneg hK (norm_nonneg y)) fun φ ↦ by
      have hnorm_tend : Tendsto (fun n ↦ ‖(u n).toDist φ‖) atTop (𝓝 ‖L φ‖) :=
        continuous_norm.tendsto _ |>.comp (hL_tend φ)
      have hrhs_tend : Tendsto (fun n ↦ K * ‖u n‖ *
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ smoothSeminorm T 𝕜 k φ)) atTop
          (𝓝 (K * ‖y‖ * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ smoothSeminorm T 𝕜 k φ))) := by
        have hny : Tendsto (fun n ↦ ‖toLpSeq (u n)‖) atTop (𝓝 ‖y‖) :=
          continuous_norm.tendsto _ |>.comp (hfy.congr fun n ↦ (hu n).symm)
        exact ((hny.const_mul K).congr fun _ ↦ rfl).mul_const _
      exact le_of_tendsto_of_tendsto hnorm_tend hrhs_tend
        (Eventually.of_forall fun n ↦ hbd (u n) φ)
  have huLim_0 : uLim_dist 1 = 0 :=
    (Distribution.ofSeminormBound_apply _ _ _ _ _ 1).trans
      (tendsto_nhds_unique (hL_tend 1) (tendsto_const_nhds.congr fun n ↦ (u n).zero_mean.symm))
  have heval_lp (ξ : ℤ) : Continuous (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z ξ) := by
    rw [Metric.continuous_iff]
    exact fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ by
      rw [dist_eq_norm] at hw ⊢
      exact (lp.norm_apply_le_norm (by norm_num) (w - z) ξ).trans_lt hw⟩
  have hy_coord (ξ : ℤ) : Tendsto (fun n ↦ toLpSeq (u n) ξ) atTop (𝓝 (y ξ)) :=
    ((heval_lp ξ).tendsto y).comp (hfy.congr fun n ↦ (hu n).symm)
  have hfc_lim (ξ : ℤ) : Tendsto (fun n ↦ distribFourierCoeffRCLike (u n).toDist ξ) atTop
      (𝓝 (distribFourierCoeffRCLike uLim_dist ξ)) := by
    simp only [distribFourierCoeffRCLike_def, uLim_dist, Distribution.ofSeminormBound_apply]
    exact (((RCLike.map 𝕜 ℂ).continuous.tendsto _).comp (hL_tend _)).sub
      ((((RCLike.map 𝕜 ℂ).continuous.tendsto _).comp (hL_tend _)).const_mul Complex.I)
  have hcoord_eq (ξ : ℤ) :
      (if ξ = 0 then (0 : ℂ) else
        ((|(ξ : ℝ)| ^ s : ℝ) : ℂ) * distribFourierCoeffRCLike uLim_dist ξ) = y ξ := by
    by_cases hξ : ξ = 0
    · subst hξ
      have h0_tend : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (y 0)) :=
        (hy_coord 0).congr fun n ↦ by simp
      simpa using (tendsto_nhds_unique tendsto_const_nhds h0_tend)
    · have hprod : Tendsto (fun n ↦ ((|(ξ : ℝ)| ^ s : ℝ) : ℂ) *
          distribFourierCoeffRCLike (u n).toDist ξ) atTop
          (𝓝 (((|(ξ : ℝ)| ^ s : ℝ) : ℂ) * distribFourierCoeffRCLike uLim_dist ξ)) :=
        (hfc_lim ξ).const_mul ((|(ξ : ℝ)| ^ s : ℝ) : ℂ)
      simpa [hξ] using tendsto_nhds_unique hprod
        ((hy_coord ξ).congr fun n ↦ by simp [toLpSeq_apply, hξ])
  have huLim_mem : MemHomogeneousSobolev s uLim_dist := by
    rw [memHomogeneousSobolev_iff]
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    refine hy_sum.congr fun ξ ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← hcoord_eq ξ]
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s), mul_pow,
        ← Real.rpow_natCast (|(ξ : ℝ)| ^ s) 2, ← Real.rpow_mul (abs_nonneg (ξ : ℝ))]
      congr 2; ring
  refine ⟨⟨uLim_dist, huLim_0, huLim_mem⟩, ?_⟩
  ext ξ; exact hcoord_eq ξ

/-- `ZeroMeanHomogeneousSobolev T 𝕜 s` is a complete Banach space over `𝕜`. -/
instance instCompleteSpace : CompleteSpace (ZeroMeanHomogeneousSobolev T 𝕜 s) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm toLpSeq fun _ ↦ rfl).isUniformInducing).2
    isClosed_range_toLpSeq.isComplete

/-- Continuous inclusion $\dot{H}^{s_2}_0(\mathbb{T}_T, \mathbb{K}) \to
\dot{H}^{s_1}_0(\mathbb{T}_T, \mathbb{K})$ for `s₁ ≤ s₂`. -/
def toLowerCLM {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    ZeroMeanHomogeneousSobolev T 𝕜 s₂ →L[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 s₁ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.toDist, u.zero_mean, u.mem.of_le hs⟩,
      fun _ _ ↦ ext rfl⟩, fun _ _ ↦ ext rfl⟩
    1 fun u ↦ by
      rw [one_mul, norm_eq, norm_eq]
      exact homogeneousSobolevNorm_le_of_le hs u.mem

@[simp] theorem toLowerCLM_toDist {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s₂) : (toLowerCLM hs u).toDist = u.toDist := by rfl

/-- Continuous differentiation operator
$\partial \colon \dot{H}^s_0(\mathbb{T}_T, \mathbb{K}) \to
\dot{H}^{s-1}_0(\mathbb{T}_T, \mathbb{K})$. -/
def derivCLM (s : ℝ) :
    ZeroMeanHomogeneousSobolev T 𝕜 s →L[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 (s - 1) :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨distribDeriv u.toDist, by
        have h1d : (1 : SmoothMap T 𝕜).deriv = 0 := SmoothMap.ext_coe fun _ ↦ by simp
        simp [distribDeriv_apply, h1d], u.mem.distribDeriv⟩,
      fun _ _ ↦ ext (distribDeriv_add _ _)⟩,
      fun _ _ ↦ ext (distribDeriv_smul _ _)⟩
    (2 * Real.pi / T) fun u ↦ by
      rw [norm_eq, norm_eq]; exact le_of_eq (homogeneousSobolevNorm_distribDeriv s u.toDist)

@[simp] theorem derivCLM_toDist (s : ℝ) (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (derivCLM s u).toDist = distribDeriv u.toDist := by rfl

end ZeroMeanHomogeneousSobolev
end ZeroMeanSpace

end AddCircle
end
