/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Basic
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Multivariate Polytorus Parseval Identity and $H^2(\mathbb{D}^n)$ Taylor Criterion

This module proves orthogonality of trigonometric monomials on `PolydiscHardyCore.unitCircleMeasure`
and `polydiscTorusMeasure n`, the general Parseval identity on `polydiscTorusMeasure n`, the
poly-radial $L^2$ Parseval expansion `Complex.polydiscRadialMean_two_eq_tsum`, and the raw
holomorphic Taylor-summability characterization `Complex.satisfiesPolydiscHardyBound_two_iff`.

## Main declarations

* `Complex.integral_circleChar_pow_mul_star_pow`
* `Complex.integral_polydiscTorusMeasure_prod_circleChar_mul_star`
* `Complex.integral_polydiscTorusMeasure_norm_sq_eq_tsum`
* `Complex.polydiscRadialMean_two_eq_tsum`
* `Complex.satisfiesPolydiscHardyBound_two_iff`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

private lemma continuous_finset_prod_local {X ι E : Type*} [TopologicalSpace X]
    [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_local {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fourier_int_eq_ite (m : ℤ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) m θ : ℂ) ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases hm : m = 0
  · subst hm; simp [MeasureTheory.probReal_univ]
  · have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-m)
    rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hm)] at hc
    simpa [fourierCoeff, fourier_neg, smul_eq_mul, hm] using hc

/-- Orthonormality of 1D trigonometric monomials on `PolydiscHardyCore.unitCircleMeasure`. -/
theorem integral_circleChar_pow_mul_star_pow (k j : ℕ) :
    ∫ θ : AddCircle (1 : ℝ),
      (PolydiscHardyCore.circleChar θ ^ k) * star (PolydiscHardyCore.circleChar θ ^ j)
      ∂PolydiscHardyCore.unitCircleMeasure = if k = j then 1 else 0 := by
  have heq : (fun θ : AddCircle (1 : ℝ) ↦
      (PolydiscHardyCore.circleChar θ ^ k) * star (PolydiscHardyCore.circleChar θ ^ j)) =
      fun θ ↦ (fourier (T := 1) ((k : ℤ) - j) θ : ℂ) := by
    funext θ
    rw [PolydiscHardyCore.circleChar_pow, PolydiscHardyCore.circleChar_pow,
      show star (fourier (T := 1) (j : ℤ) θ : ℂ) = (fourier (T := 1) (-(j : ℤ)) θ : ℂ) by
        rw [fourier_neg]; rfl,
      ← fourier_add, sub_eq_add_neg]
  rw [heq, PolydiscHardyCore.unitCircleMeasure_def, integral_fourier_int_eq_ite]
  by_cases hkj : k = j <;> simp [hkj, sub_eq_zero]

private lemma integrable_and_integral_finset_sum_local {X ι E : Type*}
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

private lemma tendsto_sum_piFinset_range_of_hasSum {n : ℕ} {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] {f : (Fin n → ℕ) → E} {L : E}
    (hf : HasSum f L) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1), f m)
      atTop (𝓝 L) := by
  refine hf.comp (Filter.tendsto_atTop_atTop.mpr fun s₀ ↦
    ⟨s₀.sup fun m ↦ Finset.univ.sup m, fun N hN m hm ↦
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_⟩)
  have h1 : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
  have h2 : Finset.univ.sup m ≤ s₀.sup fun m ↦ Finset.univ.sup m :=
    Finset.le_sup (f := fun m : Fin n → ℕ ↦ Finset.univ.sup m) hm
  omega

private lemma summable_fin_prod_of_nonneg :
    ∀ {n : ℕ} {f : Fin n → ℕ → ℝ}, (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, f i (m i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, f, hnn, hsum => by
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun m ↦ (m 0, fun i ↦ m i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun m ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.summable_iff]
    have ih := summable_fin_prod_of_nonneg (f := fun i : Fin n ↦ f i.succ)
      (fun i k ↦ hnn i.succ k) fun i ↦ hsum i.succ
    have hprod : Summable fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      refine (summable_prod_of_nonneg fun p : ℕ × (Fin n → ℕ) ↦ mul_nonneg (hnn 0 p.1)
        (Finset.prod_nonneg fun i _ ↦ hnn i.succ (p.2 i))).mpr
        ⟨fun k ↦ ih.mul_left (f 0 k), ?_⟩
      simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _
    exact hprod.congr fun p : ℕ × (Fin n → ℕ) ↦ by
      dsimp [Function.comp_def, e]; rw [Fin.prod_univ_succ]; rfl

/-- Orthonormality of $n$-torus monomials on `polydiscTorusMeasure n`. -/
theorem integral_polydiscTorusMeasure_prod_circleChar_mul_star :
    ∀ {n : ℕ} (m m' : Fin n → ℕ),
      ∫ θ : Fin n → AddCircle (1 : ℝ),
        (∏ i : Fin n, PolydiscHardyCore.circleChar (θ i) ^ m i) *
          star (∏ i : Fin n, PolydiscHardyCore.circleChar (θ i) ^ m' i)
        ∂polydiscTorusMeasure n = if m = m' then 1 else 0
  | 0, m, m' => by simp [Subsingleton.elim m m', integral_const]
  | n + 1, m, m' => by
    have hcont : Continuous (fun θ : Fin (n + 1) → AddCircle (1 : ℝ) ↦
        (∏ i : Fin (n + 1), PolydiscHardyCore.circleChar (θ i) ^ m i) *
          star (∏ i : Fin (n + 1), PolydiscHardyCore.circleChar (θ i) ^ m' i)) :=
      (continuous_finset_prod_local Finset.univ _ fun i _ ↦
        (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply i)).pow _).mul
        ((continuous_finset_prod_local Finset.univ _ fun i _ ↦
          (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply i)).pow _).star)
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont]
    have hsplit (θ₀ : AddCircle (1 : ℝ)) :
        (∫ θ' : Fin n → AddCircle (1 : ℝ),
          (∏ i : Fin (n + 1),
            PolydiscHardyCore.circleChar (Fin.cons (α := fun _ ↦ AddCircle 1) θ₀ θ' i) ^ m i) *
            star (∏ i : Fin (n + 1),
              PolydiscHardyCore.circleChar (Fin.cons (α := fun _ ↦ AddCircle 1) θ₀ θ' i) ^ m' i)
          ∂polydiscTorusMeasure n) =
        ((PolydiscHardyCore.circleChar θ₀ ^ m 0) *
            star (PolydiscHardyCore.circleChar θ₀ ^ m' 0)) *
          ∫ θ' : Fin n → AddCircle (1 : ℝ),
            (∏ i : Fin n, PolydiscHardyCore.circleChar (θ' i) ^ m i.succ) *
              star (∏ i : Fin n, PolydiscHardyCore.circleChar (θ' i) ^ m' i.succ)
            ∂polydiscTorusMeasure n := by
      rw [← integral_const_mul]
      congr 1; funext θ'
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, star_mul]; ring
    simp_rw [hsplit]
    rw [integral_mul_const, integral_circleChar_pow_mul_star_pow,
      integral_polydiscTorusMeasure_prod_circleChar_mul_star (fun i ↦ m i.succ)
        (fun i ↦ m' i.succ)]
    by_cases h0 : m 0 = m' 0
    · by_cases hs : (fun i : Fin n ↦ m i.succ) = fun i ↦ m' i.succ
      · have hfull : m = m' := funext (Fin.cases h0 fun i ↦ congrFun hs i)
        simp [hfull]
      · have hne : m ≠ m' := fun h ↦ hs (funext fun i ↦ congrFun h i.succ)
        simp [h0, hs, hne]
    · have hne : m ≠ m' := fun h ↦ h0 (congrFun h 0)
      simp [h0, hne]

/-- Multivariate Parseval identity: if `a` is absolutely summable and represents `g` on the
$n$-torus, then `∫ ‖g θ‖^2 dσ_n = ∑' m, ‖a m‖^2`. -/
theorem integral_polydiscTorusMeasure_norm_sq_eq_tsum {n : ℕ} {g : (Fin n → AddCircle (1 : ℝ)) → ℂ}
    {a : (Fin n → ℕ) → ℂ} (ha : Summable fun m ↦ ‖a m‖)
    (hrep : ∀ θ : Fin n → AddCircle (1 : ℝ),
      HasSum (fun m ↦ a m * ∏ i : Fin n, PolydiscHardyCore.circleChar (θ i) ^ m i) (g θ)) :
    ∫ θ, ‖g θ‖ ^ 2 ∂polydiscTorusMeasure n = ∑' m : Fin n → ℕ, ‖a m‖ ^ 2 := by
  let χ : (Fin n → ℕ) → (Fin n → AddCircle (1 : ℝ)) → ℂ :=
    fun m θ ↦ ∏ i : Fin n, PolydiscHardyCore.circleChar (θ i) ^ m i
  let φ (m : Fin n → ℕ) (θ : Fin n → AddCircle (1 : ℝ)) : ℂ := a m * χ m θ
  have hχ_cont (m : Fin n → ℕ) : Continuous (χ m) :=
    continuous_finset_prod_local Finset.univ _ fun i _ ↦
      (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply i)).pow _
  have hφ_cont (m : Fin n → ℕ) : Continuous (φ m) := continuous_const.mul (hχ_cont m)
  have hfin (S : Finset (Fin n → ℕ)) :
      ∫ θ, ‖∑ m ∈ S, φ m θ‖ ^ 2 ∂polydiscTorusMeasure n = ∑ m ∈ S, ‖a m‖ ^ 2 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert m s hms ih =>
      simp_rw [Finset.sum_insert hms]
      let g_s : (Fin n → AddCircle (1 : ℝ)) → ℂ := fun θ ↦ ∑ m' ∈ s, φ m' θ
      have hg_cont : Continuous g_s :=
        continuous_finset_sum_local s (fun m' θ ↦ φ m' θ) fun m' _ ↦ hφ_cont m'
      have hsq_eq : (fun θ ↦ ‖φ m θ + g_s θ‖ ^ 2) =
          fun θ ↦ (‖a m‖ ^ 2 + ‖g_s θ‖ ^ 2) + 2 * (φ m θ * star (g_s θ)).re := by
        funext θ
        have hφ_norm : ‖φ m θ‖ ^ 2 = ‖a m‖ ^ 2 := by
          simp [φ, χ, norm_prod, PolydiscHardyCore.norm_circleChar]
        have hre_c (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have h4 : (g_s θ * star (φ m θ)).re = (φ m θ * star (g_s θ)).re := by
          rw [← Complex.conj_re (g_s θ * star (φ m θ)), map_mul]
          rw [show starRingEnd ℂ (star (φ m θ)) = φ m θ from star_star _, mul_comm]; rfl
        rw [hre_c (φ m θ + g_s θ), ← hφ_norm, hre_c (φ m θ), hre_c (g_s θ), star_add]
        simp only [add_mul, mul_add, Complex.add_re]; linarith
      have hcross_term (m' : Fin n → ℕ) :
          Integrable (fun θ ↦ (a m * star (a m')) * (χ m θ * star (χ m' θ)))
            (polydiscTorusMeasure n) :=
        (continuous_const.mul ((hχ_cont m).mul (hχ_cont m').star)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcross_int : Integrable (fun θ ↦ φ m θ * star (g_s θ)) (polydiscTorusMeasure n) :=
        ((hφ_cont m).mul hg_cont.star).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcross_zero : ∫ θ, φ m θ * star (g_s θ) ∂polydiscTorusMeasure n = 0 := by
        have hsum_fn : (fun θ ↦ φ m θ * star (g_s θ)) =
            fun θ ↦ ∑ m' ∈ s, (a m * star (a m')) * (χ m θ * star (χ m' θ)) := by
          funext θ; simp only [g_s, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_; dsimp [φ]; rw [map_mul]; ring
        rw [hsum_fn, (integrable_and_integral_finset_sum_local s _ fun m' _ ↦ hcross_term m').2]
        refine Finset.sum_eq_zero fun m' hm' ↦ ?_
        have hne : m ≠ m' := fun h ↦ hms (h ▸ hm')
        rw [integral_const_mul, integral_polydiscTorusMeasure_prod_circleChar_mul_star]
        split_ifs with h <;> [exact absurd h hne; simp]
      have hre_zero : ∫ θ, (φ m θ * star (g_s θ)).re ∂polydiscTorusMeasure n = 0 := by
        change ∫ θ, Complex.reCLM (φ m θ * star (g_s θ)) ∂_ = 0
        rw [Complex.reCLM.integral_comp_comm hcross_int, hcross_zero, map_zero]
      have hg_int : Integrable (fun θ ↦ ‖g_s θ‖ ^ 2) (polydiscTorusMeasure n) :=
        (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1_int : Integrable (fun _ : Fin n → AddCircle (1 : ℝ) ↦ ‖a m‖ ^ 2)
          (polydiscTorusMeasure n) := integrable_const _
      have h1g : Integrable (fun θ ↦ ‖a m‖ ^ 2 + ‖g_s θ‖ ^ 2) (polydiscTorusMeasure n) :=
        h1_int.add hg_int
      have hc2 : Integrable (fun θ ↦ 2 * (φ m θ * star (g_s θ)).re) (polydiscTorusMeasure n) :=
        (Complex.reCLM.integrable_comp hcross_int).const_mul 2
      rw [hsq_eq, integral_add h1g hc2, integral_add h1_int hg_int, integral_const,
        MeasureTheory.probReal_univ, one_smul, ih, integral_const_mul, hre_zero, mul_zero,
        add_zero]
  let M : ℝ := ∑' m : Fin n → ℕ, ‖a m‖
  let S : ℕ → Finset (Fin n → ℕ) :=
    fun N ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1)
  have hcont_S (N : ℕ) :
      Continuous fun θ : Fin n → AddCircle (1 : ℝ) ↦ ‖∑ m ∈ S N, φ m θ‖ ^ 2 :=
    ((continuous_finset_sum_local (S N) (fun m θ ↦ φ m θ) fun m _ ↦ hφ_cont m).norm).pow 2
  have htend_int : Tendsto (fun N : ℕ ↦
      ∫ θ, ‖∑ m ∈ S N, φ m θ‖ ^ 2 ∂polydiscTorusMeasure n)
      atTop (𝓝 (∫ θ, ‖g θ‖ ^ 2 ∂polydiscTorusMeasure n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun N ↦ (hcont_S N).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro N; filter_upwards with θ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∑ m ∈ S N, φ m θ‖ ≤ ∑ m ∈ S N, ‖φ m θ‖ := norm_sum_le (S N) _
        _ = ∑ m ∈ S N, ‖a m‖ := Finset.sum_congr rfl fun m _ ↦ by
            simp [φ, χ, norm_prod, PolydiscHardyCore.norm_circleChar]
        _ ≤ M := ha.sum_le_tsum (S N) (fun _ _ ↦ norm_nonneg _)
    · filter_upwards with θ
      exact (tendsto_sum_piFinset_range_of_hasSum (hrep θ)).norm.pow 2
  have ha_sq : Summable fun m : Fin n → ℕ ↦ ‖a m‖ ^ 2 :=
    ((ha.mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ calc
      ‖a m‖ ^ 2 = ‖a m‖ * ‖a m‖ := sq _
      _ ≤ M * ‖a m‖ := mul_le_mul_of_nonneg_right (ha.le_tsum m fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _))
  simp_rw [hfin] at htend_int
  exact tendsto_nhds_unique htend_int (tendsto_sum_piFinset_range_of_hasSum ha_sq.hasSum)

/-- Radial $L^2$ Parseval identity on `polydiscRadialMean 2 F r` for holomorphic functions on
`unitPolydisc n`. -/
theorem polydiscRadialMean_two_eq_tsum {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Ico (0 : ℝ) 1) :
    polydiscRadialMean 2 F r =
      ∑' m : Fin n → ℕ, (∏ i : Fin n, r i ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 := by
  let ρ : Fin n → ℝ := fun i ↦ (r i + 1) / 2
  have hρ_pos : ∀ i, 0 < ρ i := fun i ↦ by dsimp [ρ]; linarith [(hr i).1]
  have hρ_sub : (Set.univ.pi fun i ↦ closedBall (0 : ℂ) (ρ i)) ⊆ unitPolydisc n := fun z hz ↦
    mem_unitPolydisc_iff.mpr fun i ↦
      (mem_closedBall_zero_iff.mp (hz i trivial)).trans_lt (by dsimp [ρ]; linarith [(hr i).2])
  obtain ⟨M, hM⟩ :=
    (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℂ) (ρ i)).exists_bound_of_continuousOn
      (hF.continuousOn.mono hρ_sub)
  have hbd : ∀ m : Fin n → ℕ, ‖holomorphicTaylorCoeff F 0 m‖ ≤ M / ∏ i, ρ i ^ m i := fun m ↦
    (norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) hF hρ_pos hρ_sub
      (fun ζ hζ ↦ hM ζ fun i hi ↦ sphere_subset_closedBall (hζ i hi)) m).trans_eq
      (by
        rw [div_eq_mul_inv]; congr 1
        exact (Finset.prod_congr rfl fun j _ ↦ inv_pow (ρ j) (m j)).trans
          (Finset.prod_inv_distrib (fun j ↦ ρ j ^ m j)))
  let a : (Fin n → ℕ) → ℂ := fun m ↦
    holomorphicTaylorCoeff F 0 m * ∏ i : Fin n, (r i : ℂ) ^ m i
  have ha_summ : Summable fun m : Fin n → ℕ ↦ ‖a m‖ := by
    have hprod : Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, (r i / ρ i) ^ m i :=
      summable_fin_prod_of_nonneg (fun i k ↦ pow_nonneg (div_nonneg (hr i).1 (hρ_pos i).le) k)
        fun i ↦ summable_geometric_of_lt_one (div_nonneg (hr i).1 (hρ_pos i).le)
          ((div_lt_one (hρ_pos i)).mpr (by dsimp [ρ]; linarith [(hr i).2]))
    refine (hprod.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp [a]; rw [norm_mul, norm_prod]
    calc ‖holomorphicTaylorCoeff F 0 m‖ * ∏ i, ‖(r i : ℂ) ^ m i‖
        ≤ (M / ∏ i, ρ i ^ m i) * ∏ i, r i ^ m i := by
          refine mul_le_mul (hbd m) (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (div_nonneg (by
              have h0 := hM 0 fun i _ ↦ mem_closedBall_zero_iff.mpr
                (by rw [Pi.zero_apply, norm_zero]; exact (hρ_pos i).le)
              exact (norm_nonneg _).trans h0)
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ_pos i).le _))
          rw [norm_pow, Complex.norm_of_nonneg (hr i).1]
      _ = M * ∏ i, (r i / ρ i) ^ m i := by
          rw [div_eq_mul_inv, mul_assoc, mul_comm (∏ i, ρ i ^ m i)⁻¹, ← div_eq_mul_inv,
            ← Finset.prod_div_distrib]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ (div_pow _ _ _).symm
  have hrep : ∀ θ : Fin n → AddCircle (1 : ℝ),
      HasSum (fun m ↦ a m * ∏ i : Fin n, PolydiscHardyCore.circleChar (θ i) ^ m i)
        (F (polydiscRadialPoint r θ)) := fun θ ↦ by
    have hz := polydiscRadialPoint_mem_unitPolydisc hr θ
    refine (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_unitPolydisc n)
      (isCompleteReinhardt_unitPolydisc n) hF hz).congr_fun fun m ↦ ?_
    dsimp [a]
    simp_rw [polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def, mul_pow,
      Finset.prod_mul_distrib]
    ring
  rw [polydiscRadialMean_def]
  simp_rw [Real.rpow_two]
  rw [integral_polydiscTorusMeasure_norm_sq_eq_tsum ha_summ hrep]
  refine tsum_congr fun m ↦ ?_
  dsimp [a]; rw [norm_mul, norm_prod, mul_pow]
  have hp : (∏ i : Fin n, ‖(r i : ℂ) ^ m i‖) ^ 2 = ∏ i : Fin n, r i ^ (2 * m i) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_pow, Complex.norm_of_nonneg (hr i).1, ← pow_mul, mul_comm (m i) 2]
  rw [hp, mul_comm]

/-- $H^2(\mathbb{D}^n)$ Taylor characterization: `F` satisfies `SatisfiesPolydiscHardyBound 2 n F`
iff `∑' m, ‖holomorphicTaylorCoeff F 0 m‖^2` converges. -/
theorem satisfiesPolydiscHardyBound_two_iff {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) :
    SatisfiesPolydiscHardyBound 2 n F ↔
      Summable fun m : Fin n → ℕ ↦ ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 := by
  rw [satisfiesPolydiscHardyBound_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine summable_of_sum_le (c := M) (fun _ ↦ sq_nonneg _) fun S ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ ∑ m ∈ S,
        (∏ i : Fin n, t ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 :=
      continuous_finset_sum_local S _ fun m _ ↦
        (continuous_finset_prod_local Finset.univ _ fun i _ ↦
          continuous_pow (2 * m i)).mul continuous_const
    have h_lim : Tendsto (fun t : ℝ ↦ ∑ m ∈ S,
        (∏ i : Fin n, t ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ m ∈ S, ‖holomorphicTaylorCoeff F 0 m‖ ^ 2)) := by
      simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h_lim ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    have hsumm : Summable fun m : Fin n → ℕ ↦
        (∏ i : Fin n, t ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 := by
      let ρ : ℝ := (t + 1) / 2
      have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [ht.1]
      have hsub : (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) ρ) ⊆ unitPolydisc n :=
        fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
          (mem_closedBall_zero_iff.mp (hz i trivial)).trans_lt (by dsimp [ρ]; linarith [ht.2])
      obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin n ↦
        isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
      have hbd : ∀ m, ‖holomorphicTaylorCoeff F 0 m‖ ≤ B / ∏ i, ρ ^ m i := fun m ↦
        (norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) hF (fun _ ↦ hρ0) hsub
          (fun ζ hζ ↦ hB ζ fun i hi ↦ sphere_subset_closedBall (hζ i hi)) m).trans_eq
          (by
            rw [div_eq_mul_inv]; congr 1
            exact (Finset.prod_congr rfl fun j _ ↦ inv_pow ρ (m j)).trans
              (Finset.prod_inv_distrib (fun j ↦ ρ ^ m j)))
      have hlt : t / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith [ht.2])
      have hnn : 0 ≤ t / ρ := div_nonneg ht.1 hρ0.le
      have hsq_lt : (t / ρ) ^ 2 < 1 := by nlinarith
      have h1_sum : Summable fun k : ℕ ↦ (t / ρ) ^ (2 * k) :=
        (summable_geometric_of_lt_one (sq_nonneg (t / ρ)) hsq_lt).congr fun k ↦ by
          rw [← pow_mul]
      have hgp : Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, (t / ρ) ^ (2 * m i) :=
        summable_fin_prod_of_nonneg (f := fun _ k ↦ (t / ρ) ^ (2 * k))
          (fun _ _ ↦ pow_nonneg hnn _) fun _ ↦ h1_sum
      have hgp_b : Summable fun m : Fin n → ℕ ↦ B ^ 2 * ∏ i : Fin n, (t / ρ) ^ (2 * m i) :=
        hgp.mul_left (B ^ 2)
      refine hgp_b.of_nonneg_of_le (fun _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht.1 _) (sq_nonneg _)) fun m ↦ ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbd m) 2
      have heq_rhs : (∏ i : Fin n, t ^ (2 * m i)) * (B / ∏ i : Fin n, ρ ^ m i) ^ 2 =
          B ^ 2 * ∏ i : Fin n, (t / ρ) ^ (2 * m i) := by
        calc (∏ i : Fin n, t ^ (2 * m i)) * (B / ∏ i : Fin n, ρ ^ m i) ^ 2
            = B ^ 2 * ((∏ i : Fin n, t ^ (2 * m i)) / ∏ i : Fin n, ρ ^ (2 * m i)) := by
              rw [div_pow, ← Finset.prod_pow]
              simp_rw [← pow_mul, mul_comm (m _) 2]
              ring
          _ = B ^ 2 * ∏ i : Fin n, (t / ρ) ^ (2 * m i) := by
              rw [← Finset.prod_div_distrib]
              congr 1; exact Finset.prod_congr rfl fun i _ ↦ (div_pow _ _ _).symm
      exact (mul_le_mul_of_nonneg_left hsq
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht.1 _)).trans_eq heq_rhs
    calc ∑ m ∈ S, (∏ i, t ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2
        ≤ ∑' m : Fin n → ℕ, (∏ i, t ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 :=
          hsumm.sum_le_tsum S (fun _ _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht.1 _) (sq_nonneg _))
      _ = polydiscRadialMean 2 F (fun _ ↦ t) := (polydiscRadialMean_two_eq_tsum hF fun _ ↦ ht).symm
      _ ≤ M := hM (fun _ ↦ t) (fun _ ↦ ht)
  · intro hs
    refine ⟨∑' m : Fin n → ℕ, ‖holomorphicTaylorCoeff F 0 m‖ ^ 2, fun r hr ↦ ?_⟩
    rw [polydiscRadialMean_two_eq_tsum hF hr]
    have hle_m : ∀ m : Fin n → ℕ,
        (∏ i : Fin n, r i ^ (2 * m i)) * ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 ≤
          ‖holomorphicTaylorCoeff F 0 m‖ ^ 2 := fun m ↦ by
      have hp : ∏ i : Fin n, r i ^ (2 * m i) ≤ 1 :=
        (Finset.prod_le_prod₀ (f := fun i ↦ r i ^ (2 * m i)) (g := fun _ ↦ (1 : ℝ))
          (fun i _ ↦ pow_nonneg (hr i).1 _)
          (fun i _ ↦ pow_le_one₀ (hr i).1 (hr i).2.le)).trans_eq Finset.prod_const_one
      simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    exact Summable.tsum_le_tsum hle_m
      (hs.of_nonneg_of_le (fun _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hr _).1 _) (sq_nonneg _)) hle_m) hs

end Complex
