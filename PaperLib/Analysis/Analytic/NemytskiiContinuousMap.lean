module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Real-Analytic Nemytskii Composition Operators on `C(K, ℝ)`

This module establishes real-analyticity and Fréchet differentiability of the Nemytskii
(superposition) operator `v ↦ f ∘ v` on the Banach algebra `C(K, ℝ)` of continuous real-valued
functions on any compact topological space `K`, together with the existence of a real-analytic
antiderivative on an open interval enlarging a compact interval `[m, M]`.

## Main definitions

* `PaperLib.ContinuousMap.nemytskii`: the Nemytskii operator `v ↦ f ∘ v` on `C(K, ℝ)`, falling
  back to `0` when `f ∘ v` is not continuous.

## Main results

* `PaperLib.ContinuousMap.analyticAt_nemytskii`: if `f : ℝ → ℝ` is real-analytic at `w x` for
  every `x : K`, then `PaperLib.ContinuousMap.nemytskii f` is real-analytic at `w ∈ C(K, ℝ)`.
* `PaperLib.ContinuousMap.hasFDerivAt_nemytskii`: under the same hypothesis, the Fréchet
  derivative of `PaperLib.ContinuousMap.nemytskii f` at `w` is multiplication by
  `PaperLib.ContinuousMap.nemytskii (deriv f) w`.
* `PaperLib.AnalyticOnNhd.exists_open_Ioo_antideriv`: if `f : ℝ → ℝ` is real-analytic on an open
  set `U` containing `[m, M]`, then `s ↦ ∫ r in m..s, f r` is real-analytic on an open interval
  `(m - δ, M + δ) ⊆ U` with derivative `f`.

All proofs use only the standard Lean axioms.
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal Nat

namespace PaperLib.ContinuousMap

/-- The Nemytskii composition operator `v ↦ f ∘ v` on `C(K, ℝ)`, falling back to `0` when
`x ↦ f (v x)` is not continuous. -/
def nemytskii {K : Type*} [TopologicalSpace K] (f : ℝ → ℝ) (v : C(K, ℝ)) : C(K, ℝ) :=
  _root_.ContinuousMap.mkD (fun x ↦ f (v x)) 0

/-- Unfolding identity for `PaperLib.ContinuousMap.nemytskii`. -/
theorem nemytskii_def {K : Type*} [TopologicalSpace K] (f : ℝ → ℝ) (v : C(K, ℝ)) :
    PaperLib.ContinuousMap.nemytskii f v = _root_.ContinuousMap.mkD (fun x ↦ f (v x)) 0 := by rfl

/-- Pointwise evaluation of `ContinuousMap.nemytskii` when `x ↦ f (v x)` is continuous. -/
@[simp]
theorem nemytskii_apply {K : Type*} [TopologicalSpace K] {f : ℝ → ℝ} {v : C(K, ℝ)}
    (hf : Continuous (fun x ↦ f (v x))) (x : K) :
    ContinuousMap.nemytskii f v x = f (v x) := by
  rw [nemytskii_def]
  exact ContinuousMap.mkD_apply_of_continuous hf

/-- Pointwise evaluation of `ContinuousMap.nemytskii` when `f` is continuous on the range of `v`. -/
theorem nemytskii_apply_of_continuousOn {K : Type*} [TopologicalSpace K] {f : ℝ → ℝ}
    {v : C(K, ℝ)} (hf : ContinuousOn f (Set.range v)) (x : K) :
    ContinuousMap.nemytskii f v x = f (v x) :=
  nemytskii_apply (hf.comp_continuous v.continuous Set.mem_range_self) x

/-- When `x ↦ f (v x)` is not continuous, `ContinuousMap.nemytskii f v` evaluates to `0`. -/
theorem nemytskii_of_not_continuous {K : Type*} [TopologicalSpace K] {f : ℝ → ℝ} {v : C(K, ℝ)}
    (hf : ¬ Continuous (fun x ↦ f (v x))) :
    ContinuousMap.nemytskii f v = 0 := by
  rw [nemytskii_def]
  exact ContinuousMap.mkD_of_not_continuous hf

/-- Local uniform Cauchy bounds and Taylor expansion around a point of real-analyticity. -/
private lemma exists_local_uniform_taylor_bound {f : ℝ → ℝ} {a : ℝ} (hfa : AnalyticAt ℝ f a) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball a (δ : ℝ),
        (∀ n : ℕ, ‖iteratedDeriv n f y / (n ! : ℝ)‖ * (δ : ℝ) ^ n ≤ C) ∧
        (∀ t : ℝ, ‖t‖ < (δ : ℝ) →
          HasSum (fun n : ℕ ↦ (iteratedDeriv n f y / (n ! : ℝ)) * t ^ n) (f (y + t))) := by
  obtain ⟨p, r, hp⟩ := hfa
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₀_pos' : (0 : ℝ≥0) < r₀ := by exact_mod_cast hr₀_pos
  set δ : ℝ≥0 := r₀ / 2 with hδ_def
  have hδ_pos : (0 : ℝ≥0) < δ := half_pos hr₀_pos'
  have hδ_add : ((δ + δ : ℝ≥0) : ℝ≥0∞) < r := by
    have : δ + δ = r₀ := add_halves r₀
    simpa [this] using hr₀_lt
  have hδ_add_rad : ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) < p.radius := by
    have h1 : ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) < r := by exact_mod_cast hδ_add
    exact lt_of_lt_of_le h1 hp.r_le
  have hsum := p.changeOriginSeries_summable_aux₁ (r := δ) (r' := δ) hδ_add_rad
  set C₀ : ℝ≥0 :=
    ∑' s : Σ k l : ℕ, { t : Finset (Fin (k + l)) // t.card = l },
      ‖p (s.1 + s.2.1)‖₊ * δ ^ s.2.1 * δ ^ s.1
  refine ⟨δ, hδ_pos, (C₀ : ℝ), C₀.coe_nonneg, ?_⟩
  intro y hy
  have hya_lt : ‖y - a‖₊ < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact_mod_cast hy
  have hya_le : ‖y - a‖₊ ≤ δ := hya_lt.le
  have hya_r : (‖y - a‖₊ : ℝ≥0∞) < r := by
    have h1 : (‖y - a‖₊ : ℝ≥0∞) < (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      calc (‖y - a‖₊ : ℝ≥0∞) < (δ : ℝ≥0∞) := by exact_mod_cast hya_lt
        _ ≤ (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := le_self_add
    exact lt_trans h1 (by exact_mod_cast hδ_add)
  have hya_rad : (‖y - a‖₊ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hya_r hp.r_le
  have hδ_le_sub : (δ : ℝ≥0∞) ≤ r - (‖y - a‖₊ : ℝ≥0∞) := by
    refine ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top ?_
    have h1 : (δ : ℝ≥0∞) + (‖y - a‖₊ : ℝ≥0∞) ≤ (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      gcongr
    exact le_trans h1 (by exact_mod_cast hδ_add.le)
  have hpy0 : HasFPowerSeriesOnBall f (p.changeOrigin (y - a)) (a + (y - a)) (r - ‖y - a‖₊) :=
    hp.changeOrigin hya_r
  rw [add_sub_cancel] at hpy0
  have hpy : HasFPowerSeriesOnBall f (p.changeOrigin (y - a)) y (δ : ℝ≥0∞) :=
    hpy0.mono (by exact_mod_cast hδ_pos) hδ_le_sub
  constructor
  · intro n
    have hfac := hpy.factorial_smul (y := (1 : ℝ)) n
    have hiter : iteratedDeriv n f y / (n ! : ℝ) = p.changeOrigin (y - a) n (fun _ ↦ 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac, nsmul_eq_mul, mul_div_cancel_left₀]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnorm1 : ‖iteratedDeriv n f y / (n ! : ℝ)‖ ≤ ‖p.changeOrigin (y - a) n‖ := by
      rw [hiter]
      simp
    have hnn : ‖p.changeOrigin (y - a) n‖₊ * δ ^ n ≤ C₀ := by
      have h1 := p.nnNorm_changeOrigin_le n hya_rad
      have hsum_y := p.changeOriginSeries_summable_aux₂ hya_rad n
      have hsum_δ := p.changeOriginSeries_summable_aux₂
        (lt_of_le_of_lt le_self_add hδ_add_rad) n
      calc ‖p.changeOrigin (y - a) n‖₊ * δ ^ n
          ≤ (∑' s : Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l },
              ‖p (n + s.1)‖₊ * ‖y - a‖₊ ^ s.1) * δ ^ n := by
            gcongr
        _ = ∑' s : Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l },
              ‖p (n + s.1)‖₊ * ‖y - a‖₊ ^ s.1 * δ ^ n :=
            tsum_mul_right.symm
        _ ≤ ∑' s : Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l },
              ‖p (n + s.1)‖₊ * δ ^ s.1 * δ ^ n := by
            refine (hsum_y.mul_right (δ ^ n)).tsum_le_tsum (fun s ↦ ?_) (hsum_δ.mul_right (δ ^ n))
            gcongr
        _ ≤ C₀ := by
            let emb : (Σ l : ℕ, { t : Finset (Fin (n + l)) // t.card = l }) →
                (Σ k l : ℕ, { t : Finset (Fin (k + l)) // t.card = l }) :=
              fun s ↦ ⟨n, s⟩
            have hemb : Function.Injective emb := by
              intro s₁ s₂ h
              simpa [emb] using h
            exact NNReal.tsum_comp_le_tsum_of_inj hsum hemb
    calc ‖iteratedDeriv n f y / (n ! : ℝ)‖ * (δ : ℝ) ^ n
        ≤ ‖p.changeOrigin (y - a) n‖ * (δ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hnorm1 (pow_nonneg δ.coe_nonneg n)
      _ = ((‖p.changeOrigin (y - a) n‖₊ * δ ^ n : ℝ≥0) : ℝ) := by simp
      _ ≤ (C₀ : ℝ) := by exact_mod_cast hnn
  · intro t ht
    have hte : t ∈ Metric.eball (0 : ℝ) (δ : ℝ≥0∞) := by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast ht)
    have htsum := hpy.hasSum_iteratedFDeriv hte
    refine htsum.congr_fun fun n ↦ ?_
    have hmult : iteratedFDeriv ℝ n f y (fun _ : Fin n ↦ t) =
        t ^ n * iteratedDeriv n f y := by
      have h1 : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℝ) := by
        ext i; simp
      rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv]
    rw [hmult, smul_eq_mul]
    ring

/-- Global uniform Cauchy bounds and pointwise Taylor expansion along a continuous map `w`
on a compact space `K`. -/
private lemma exists_uniform_taylor_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {f : ℝ → ℝ} {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : K,
        (∀ n : ℕ, ‖iteratedDeriv n f (w x) / (n ! : ℝ)‖ * (ρ : ℝ) ^ n ≤ C) ∧
        (∀ t : ℝ, ‖t‖ < (ρ : ℝ) →
          HasSum (fun n : ℕ ↦ (iteratedDeriv n f (w x) / (n ! : ℝ)) * t ^ n) (f (w x + t))) := by
  choose δ hδ_pos C hC_nonneg hbound using
    fun x : K ↦ exists_local_uniform_taylor_bound (hf x)
  have hopen : ∀ x : K, IsOpen (w ⁻¹' Metric.ball (w x) (δ x : ℝ)) :=
    fun x ↦ Metric.isOpen_ball.preimage w.continuous
  have hcover : (Set.univ : Set K) ⊆ ⋃ x : K, w ⁻¹' Metric.ball (w x) (δ x : ℝ) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by exact_mod_cast hδ_pos x)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty K›
    have hx₀ : x₀ ∈ ⋃ x ∈ s, w ⁻¹' Metric.ball (w x) (δ x : ℝ) := hs_cov (Set.mem_univ x₀)
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp hx₀
    exact ⟨x, hx⟩
  set ρ : ℝ≥0 := s.inf' hs_ne δ
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hδ_pos x
  set M : ℝ := s.sup' hs_ne C
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hs_ne
    exact le_trans (hC_nonneg x₀) (Finset.le_sup' C hx₀)
  refine ⟨ρ, hρ_pos, M, hM_nonneg, ?_⟩
  intro x
  have hx_mem : x ∈ ⋃ y ∈ s, w ⁻¹' Metric.ball (w y) (δ y : ℝ) := hs_cov (Set.mem_univ x)
  obtain ⟨y, hys, hyx⟩ := Set.mem_iUnion₂.mp hx_mem
  have hρ_le : (ρ : ℝ) ≤ (δ y : ℝ) := by exact_mod_cast Finset.inf'_le δ hys
  have hC_le : C y ≤ M := Finset.le_sup' C hys
  obtain ⟨hbn, hts⟩ := hbound y (w x) hyx
  refine ⟨fun n ↦ ?_, fun t ht ↦ hts t (lt_of_lt_of_le ht hρ_le)⟩
  calc ‖iteratedDeriv n f (w x) / (n ! : ℝ)‖ * (ρ : ℝ) ^ n
      ≤ ‖iteratedDeriv n f (w x) / (n ! : ℝ)‖ * (δ y : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ.coe_nonneg hρ_le n) (norm_nonneg _)
    _ ≤ C y := hbn n
    _ ≤ M := hC_le

/-- Continuity of the `n`-th Taylor coefficient map `x ↦ iteratedDeriv n f (w x) / n!`. -/
private lemma continuous_taylor_coeff {K : Type*} [TopologicalSpace K] {f : ℝ → ℝ}
    {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) (n : ℕ) :
    Continuous (fun x : K ↦ iteratedDeriv n f (w x) / (n ! : ℝ)) := by
  refine Continuous.div_const ?_ _
  rw [continuous_iff_continuousAt]
  intro x
  have hiter : AnalyticAt ℝ (iteratedDeriv n f) (w x) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf x).iterated_deriv n
  exact hiter.continuousAt.comp (w.continuousAt x)

/-- The formal Taylor series of the Nemytskii operator `ContinuousMap.nemytskii f` at `w`. -/
private def nemytskiiSeries {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℝ → ℝ} {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) :
    FormalMultilinearSeries ℝ C(K, ℝ) C(K, ℝ) :=
  fun n ↦
    (ContinuousLinearMap.mul ℝ C(K, ℝ)
      ⟨fun x : K ↦ iteratedDeriv n f (w x) / (n ! : ℝ),
        continuous_taylor_coeff hf n⟩).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(K, ℝ))

private lemma nemytskiiSeries_apply_const {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℝ → ℝ} {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) (n : ℕ) (h : C(K, ℝ)) :
    nemytskiiSeries hf n (fun _ ↦ h) =
      (⟨fun x : K ↦ iteratedDeriv n f (w x) / (n ! : ℝ),
        continuous_taylor_coeff hf n⟩ : C(K, ℝ)) * h ^ n := by
  simp [nemytskiiSeries, ContinuousLinearMap.mul_apply',
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]

/-- Power-series expansion of `ContinuousMap.nemytskii f` around `w` when `K` is compact and
nonempty. -/
private lemma hasFPowerSeriesAt_nemytskii_of_nonempty {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] {f : ℝ → ℝ} {w : C(K, ℝ)}
    (hf : ∀ x : K, AnalyticAt ℝ f (w x)) :
    HasFPowerSeriesAt (ContinuousMap.nemytskii f) (nemytskiiSeries hf) w := by
  obtain ⟨ρ, hρ_pos, C, hC_nonneg, hbound⟩ := exists_uniform_taylor_bound hf
  have hQ_bound : ∀ n : ℕ, ‖nemytskiiSeries hf n‖ * (ρ : ℝ) ^ n ≤ C := by
    intro n
    set a : C(K, ℝ) :=
      ⟨fun x : K ↦ iteratedDeriv n f (w x) / (n ! : ℝ), continuous_taylor_coeff hf n⟩
    have ha_norm : ‖a‖ * (ρ : ℝ) ^ n ≤ C := by
      have hρn_pos : (0 : ℝ) < (ρ : ℝ) ^ n := pow_pos (by exact_mod_cast hρ_pos) n
      rw [← le_div_iff₀ hρn_pos]
      rw [ContinuousMap.norm_le a (div_nonneg hC_nonneg hρn_pos.le)]
      intro x
      rw [le_div_iff₀ hρn_pos]
      exact (hbound x).1 n
    have hnorm_one : ‖(1 : C(K, ℝ))‖ ≤ 1 := by
      rw [ContinuousMap.norm_le (1 : C(K, ℝ)) zero_le_one]
      intro x
      simp
    have hmk_le : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(K, ℝ)‖ ≤ 1 :=
      le_trans ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (max_le le_rfl hnorm_one)
    have hQn : ‖nemytskiiSeries hf n‖ ≤ ‖a‖ := by
      calc ‖nemytskiiSeries hf n‖
          ≤ ‖ContinuousLinearMap.mul ℝ C(K, ℝ) a‖ *
              ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(K, ℝ)‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ ‖a‖ * 1 :=
            mul_le_mul (ContinuousLinearMap.opNorm_mul_apply_le ℝ C(K, ℝ) a) hmk_le
              (norm_nonneg _) (norm_nonneg _)
        _ = ‖a‖ := mul_one _
    exact le_trans (mul_le_mul_of_nonneg_right hQn (pow_nonneg ρ.coe_nonneg n)) ha_norm
  refine ⟨(ρ : ℝ≥0∞), ?_⟩
  refine
    { r_le := FormalMultilinearSeries.le_radius_of_bound (nemytskiiSeries hf) C hQ_bound
      r_pos := by exact_mod_cast hρ_pos
      hasSum := ?_ }
  intro h hh
  have hh_lt : ‖h‖ < (ρ : ℝ) := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm] at hh
    exact_mod_cast ENNReal.coe_lt_coe.mp hh
  have hρ_real_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
  have hgeom : Summable (fun n : ℕ ↦ C * (‖h‖ / (ρ : ℝ)) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg h) hρ_real_pos.le)
      ((div_lt_one hρ_real_pos).mpr hh_lt)).mul_left C
  have hsum_C : Summable (fun n : ℕ ↦ nemytskiiSeries hf n (fun _ ↦ h)) := by
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    have h1 : ‖nemytskiiSeries hf n (fun _ ↦ h)‖ ≤ ‖nemytskiiSeries hf n‖ * ‖h‖ ^ n := by
      simpa using (nemytskiiSeries hf n).le_opNorm (fun _ : Fin n ↦ h)
    have h2 : ‖nemytskiiSeries hf n‖ * ‖h‖ ^ n ≤ C * (‖h‖ / (ρ : ℝ)) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hρ_real_pos n)]
      calc ‖nemytskiiSeries hf n‖ * ‖h‖ ^ n * (ρ : ℝ) ^ n
          = (‖nemytskiiSeries hf n‖ * (ρ : ℝ) ^ n) * ‖h‖ ^ n := by ring
        _ ≤ C * ‖h‖ ^ n := mul_le_mul_of_nonneg_right (hQ_bound n) (pow_nonneg (norm_nonneg h) n)
    exact le_trans h1 h2
  set S : C(K, ℝ) := ∑' n : ℕ, nemytskiiSeries hf n (fun _ ↦ h)
  have hS_hasSum : HasSum (fun n : ℕ ↦ nemytskiiSeries hf n (fun _ ↦ h)) S := hsum_C.hasSum
  have hS_eq : ∀ x : K, S x = f ((w + h) x) := by
    intro x
    have heval : HasSum (fun n : ℕ ↦ (nemytskiiSeries hf n (fun _ ↦ h)) x) (S x) :=
      hS_hasSum.map (ContinuousMap.evalCLM ℝ (M := ℝ) x).toLinearMap.toAddMonoidHom
        (ContinuousMap.evalCLM ℝ (M := ℝ) x).continuous
    have heval' :
        HasSum (fun n : ℕ ↦ (iteratedDeriv n f (w x) / (n ! : ℝ)) * (h x) ^ n) (S x) := by
      refine heval.congr_fun fun n ↦ ?_
      rw [nemytskiiSeries_apply_const]
      simp
    have hpt :
        HasSum (fun n : ℕ ↦ (iteratedDeriv n f (w x) / (n ! : ℝ)) * (h x) ^ n) (f (w x + h x)) :=
      (hbound x).2 (h x) (lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm h x) hh_lt)
    exact heval'.unique hpt
  have hcont_wh : Continuous (fun x : K ↦ f ((w + h) x)) := by
    have hfun : (fun x : K ↦ f ((w + h) x)) = ⇑S := funext fun x ↦ (hS_eq x).symm
    rw [hfun]
    exact S.continuous
  have hnem_eq : ContinuousMap.nemytskii f (w + h) = S := by
    ext x
    rw [nemytskii_apply hcont_wh, hS_eq]
  rw [hnem_eq]
  exact hS_hasSum

/-- If `f : ℝ → ℝ` is real-analytic at `w x` for every `x` in a compact space `K`, then the
Nemytskii operator `ContinuousMap.nemytskii f : C(K, ℝ) → C(K, ℝ)` is real-analytic at `w`. -/
theorem analyticAt_nemytskii {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℝ → ℝ} {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) :
    AnalyticAt ℝ (ContinuousMap.nemytskii f) w := by
  by_cases hK : Nonempty K
  · exact ⟨nemytskiiSeries hf, hasFPowerSeriesAt_nemytskii_of_nonempty hf⟩
  · have : IsEmpty K := not_nonempty_iff.mp hK
    have hconst : ContinuousMap.nemytskii f = fun _ ↦ (0 : C(K, ℝ)) := by
      funext v
      exact Subsingleton.elim _ _
    rw [hconst]
    exact analyticAt_const

/-- If `f : ℝ → ℝ` is real-analytic at `w x` for every `x` in a compact space `K`, then the
Nemytskii operator `ContinuousMap.nemytskii f` has Fréchet derivative at `w` equal to pointwise
multiplication by `ContinuousMap.nemytskii (deriv f) w`. -/
theorem hasFDerivAt_nemytskii {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : ℝ → ℝ} {w : C(K, ℝ)} (hf : ∀ x : K, AnalyticAt ℝ f (w x)) :
    HasFDerivAt (ContinuousMap.nemytskii f)
      (ContinuousLinearMap.mul ℝ C(K, ℝ) (ContinuousMap.nemytskii (deriv f) w)) w := by
  by_cases hK : Nonempty K
  · have hps := hasFPowerSeriesAt_nemytskii_of_nonempty hf
    have hfd := hps.hasFDerivAt
    have hcont_deriv : Continuous (fun x : K ↦ deriv f (w x)) := by
      simpa [iteratedDeriv_one] using continuous_taylor_coeff hf 1
    have hlin :
        continuousMultilinearCurryFin1 ℝ C(K, ℝ) C(K, ℝ) (nemytskiiSeries hf 1) =
          ContinuousLinearMap.mul ℝ C(K, ℝ) (ContinuousMap.nemytskii (deriv f) w) := by
      ext h x
      simp only [continuousMultilinearCurryFin1_apply, ContinuousLinearMap.mul_apply']
      have hfin : (Fin.snoc (0 : Fin 0 → C(K, ℝ)) h) = fun _ : Fin 1 ↦ h := by
        ext i
        fin_cases i
        simp
      rw [hfin, nemytskiiSeries_apply_const]
      simp [iteratedDeriv_one, nemytskii_apply hcont_deriv]
    rwa [hlin] at hfd
  · have : IsEmpty K := not_nonempty_iff.mp hK
    have hconst : ContinuousMap.nemytskii f = fun _ ↦ (0 : C(K, ℝ)) := by
      funext v
      exact Subsingleton.elim _ _
    have hzero :
        ContinuousLinearMap.mul ℝ C(K, ℝ) (ContinuousMap.nemytskii (deriv f) w) = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hconst, hzero]
    exact hasFDerivAt_const (0 : C(K, ℝ)) w

/-- Base witness: the exponential Nemytskii operator is real-analytic at every continuous
function on `[0, 1]`. -/
private theorem analyticAt_nemytskii_exp_witness (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    AnalyticAt ℝ (ContinuousMap.nemytskii Real.exp) w :=
  analyticAt_nemytskii fun _ ↦ analyticAt_rexp

/-- Base witness: the squaring Nemytskii operator on `C([0, 1], ℝ)` has Fréchet derivative
multiplication by `2 • w` at `w`. -/
private theorem hasFDerivAt_nemytskii_sq_witness (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    HasFDerivAt (ContinuousMap.nemytskii (fun t : ℝ ↦ t ^ 2))
      (ContinuousLinearMap.mul ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ((2 : ℝ) • w)) w := by
  have hf : ∀ x : Set.Icc (0 : ℝ) 1, AnalyticAt ℝ (fun t : ℝ ↦ t ^ 2) (w x) :=
    fun _ ↦ (analyticAt_id (𝕜 := ℝ)).pow 2
  have hfd := hasFDerivAt_nemytskii hf
  have hderiv : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    funext t
    simp [(hasDerivAt_pow 2 t).deriv]
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ deriv (fun t : ℝ ↦ t ^ 2) (w x)) := by
    rw [hderiv]
    exact continuous_const.mul w.continuous
  have hmul_eq : ContinuousMap.nemytskii (deriv (fun t : ℝ ↦ t ^ 2)) w = (2 : ℝ) • w := by
    ext x
    rw [nemytskii_apply hcont, hderiv]
    simp
  rwa [hmul_eq] at hfd

/-- Sharpness witness: the Nemytskii operator of `abs : ℝ → ℝ` fails to be Fréchet
differentiable (and hence fails to be real-analytic) at `0 ∈ C([0, 1], ℝ)`. -/
private theorem not_differentiableAt_nemytskii_abs_witness :
    ¬ DifferentiableAt ℝ (ContinuousMap.nemytskii (abs : ℝ → ℝ))
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  intro hdiff
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let ι : ℝ →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
  let ev : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := _root_.ContinuousMap.evalCLM ℝ (M := ℝ) x₀
  have hcomp :
      DifferentiableAt ℝ (ev ∘ ContinuousMap.nemytskii (abs : ℝ → ℝ) ∘ ι) 0 := by
    have hι0 : ι 0 = 0 := map_zero ι
    have h1 :
        DifferentiableAt ℝ (ContinuousMap.nemytskii (abs : ℝ → ℝ) ∘ ι) 0 :=
      DifferentiableAt.comp (0 : ℝ) (by rwa [hι0]) ι.differentiableAt
    exact ev.differentiableAt.comp (0 : ℝ) h1
  have heq :
      (ev ∘ ContinuousMap.nemytskii (abs : ℝ → ℝ) ∘ ι) = (abs : ℝ → ℝ) := by
    funext t
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ |(ι t) x|) :=
      continuous_abs.comp (ι t).continuous
    change (ContinuousMap.nemytskii (abs : ℝ → ℝ) (ι t)) x₀ = |t|
    rw [nemytskii_apply hcont]
    simp [ι]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end PaperLib.ContinuousMap

namespace PaperLib.AnalyticOnNhd

/-- If `f : ℝ → ℝ` is real-analytic on an open set `U` containing `[m, M]`, then there exists
`δ > 0` such that `(m - δ, M + δ) ⊆ U` and the antiderivative `s ↦ ∫ r in m..s, f r` is
real-analytic on `(m - δ, M + δ)` with derivative `f`. -/
theorem exists_open_Ioo_antideriv {m M : ℝ} {U : Set ℝ} {f : ℝ → ℝ}
    (hmM : m ≤ M) (hU : IsOpen U) (hsub : Set.Icc m M ⊆ U)
    (hf : AnalyticOnNhd ℝ f U) :
    ∃ δ > (0 : ℝ), Set.Ioo (m - δ) (M + δ) ⊆ U ∧
      AnalyticOnNhd ℝ (fun s ↦ ∫ r in m..s, f r) (Set.Ioo (m - δ) (M + δ)) ∧
      ∀ s ∈ Set.Ioo (m - δ) (M + δ),
        HasDerivAt (fun t ↦ ∫ r in m..t, f r) (f s) s := by
  obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  have hIoo_sub : Set.Ioo (m - δ) (M + δ) ⊆ U := by
    intro s hs
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hsm : s < m
    · refine ⟨m, ⟨le_rfl, hmM⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsm)]
      linarith [hs.1]
    · by_cases hsM : M < s
      · refine ⟨M, ⟨hmM, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsM)]
        linarith [hs.2]
      · exact ⟨s, ⟨not_lt.mp hsm, not_lt.mp hsM⟩, by simpa using hδ_pos⟩
  have hcont_Ioo : ContinuousOn f (Set.Ioo (m - δ) (M + δ)) :=
    hf.continuousOn.mono hIoo_sub
  have hm_mem : m ∈ Set.Ioo (m - δ) (M + δ) := ⟨by linarith, by linarith⟩
  have huIcc_sub : ∀ {a b : ℝ}, a ∈ Set.Ioo (m - δ) (M + δ) → b ∈ Set.Ioo (m - δ) (M + δ) →
      Set.uIcc a b ⊆ Set.Ioo (m - δ) (M + δ) := by
    intro a b ha hb x hx
    exact ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩
  have hint : ∀ {a b : ℝ}, a ∈ Set.Ioo (m - δ) (M + δ) → b ∈ Set.Ioo (m - δ) (M + δ) →
      IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hb ↦ (hcont_Ioo.mono (huIcc_sub ha hb)).intervalIntegrable
  refine ⟨δ, hδ_pos, hIoo_sub, ?_, ?_⟩
  · intro c hc
    have hformula : ∀ s ∈ Set.Ioo (m - δ) (M + δ),
        (∫ r in m..s, f r) =
          (∫ r in m..c, f r) + (s - c) * ∫ t in (0 : ℝ)..1, f (c + t * (s - c)) := by
      intro s hs
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint hm_mem hc) (hint hc hs)]
      congr 1
      by_cases hsc : s = c
      · simp [hsc]
      · have hsub_ne : s - c ≠ 0 := sub_ne_zero.mpr hsc
        have hcomp :=
          intervalIntegral.integral_comp_mul_right (fun r ↦ f (c + r)) hsub_ne (a := (0 : ℝ))
            (b := 1)
        simp only [zero_mul, one_mul] at hcomp
        have hshift :=
          intervalIntegral.integral_comp_add_left f c (a := (0 : ℝ)) (b := s - c)
        simp only [add_zero, add_sub_cancel] at hshift
        rw [hcomp, hshift, smul_eq_mul, mul_inv_cancel_left₀ hsub_ne]
    let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
    have hL_meas : MeasureTheory.AEStronglyMeasurable L
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      (continuous_id.smul continuous_const).aestronglyMeasurable
    have hL_norm : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      calc ‖L t‖ = ‖t‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul t _
        _ ≤ 1 * 1 := by
            gcongr
            · rw [Real.norm_eq_abs, abs_of_pos ht.1]
              exact ht.2
            · exact ContinuousLinearMap.norm_id_le
        _ = 1 := one_mul 1
    have h_comp_an : AnalyticAt ℝ (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, f (c + t * (s - c))) c := by
      simpa [L, smul_eq_mul] using (hf c (hIoo_sub hc)).intervalIntegral_comp hL_meas hL_norm
    have h_sub_an : AnalyticAt ℝ (fun s : ℝ ↦ s - c) c :=
      (analyticAt_id (𝕜 := ℝ)).sub analyticAt_const
    have h_rhs_an :
        AnalyticAt ℝ
          (fun s : ℝ ↦ (∫ r in m..c, f r) + (s - c) * ∫ t in (0 : ℝ)..1, f (c + t * (s - c))) c :=
      analyticAt_const.add (h_sub_an.mul h_comp_an)
    exact h_rhs_an.congr
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo (m - δ) (M + δ), isOpen_Ioo.mem_nhds hc, fun s hs ↦ (hformula s hs).symm⟩)
  · intro s hs
    exact intervalIntegral.integral_hasDerivAt_right (hint hm_mem hs)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hcont_Ioo.aestronglyMeasurable isOpen_Ioo.measurableSet) (isOpen_Ioo.mem_nhds hs))
      (hf s (hIoo_sub hs)).continuousAt

end PaperLib.AnalyticOnNhd

end
end
