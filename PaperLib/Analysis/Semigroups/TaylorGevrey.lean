module

public import PaperLib.Analysis.Semigroups.GevreyClass

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Semigroups.KorevaarNewman
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Taylor's Gevrey Semigroup Theorem and the Liu–Zheng Analyticity Criterion

Imaginary-axis spectral regularity theorems for complex-linear strongly continuous semigroups
(`StronglyContinuousSemigroup`) and contraction semigroups (`ContractionSemigroup`): Taylor's
Hilbert-space Gevrey semigroup theorem via high-order polynomial cutoff integration by parts and
the vector-valued Bochner–Plancherel identity, the Liu–Zheng imaginary-axis `limsup`
characterization of analytic semigroups on complex Banach spaces, and contraction-semigroup
corollaries.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup`:
  `isGevreySemigroup_of_resolvent_rpow_imag`, `isGevreySemigroup_of_limsup_rpow_resolvent_imag`,
  `isAnalyticSemigroup_iff_limsup_smul_resolvent_imag`
* `TauCeti.Semigroups.ContractionSemigroup`:
  `isGevreySemigroup_of_resolvent_rpow_imag`, `isGevreySemigroup_of_limsup_rpow_resolvent_imag`,
  `isAnalyticSemigroup_iff_limsup_smul_resolvent_imag`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval NNReal Real

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section TaylorGevrey

private lemma clm_norm_pow_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (A : X →L[𝕜] X) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [_root_.pow_zero, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X))
  · exact norm_pow_le' A (Nat.pos_of_ne_zero hn)

private lemma realOperator_resolvent_pow_comm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet)
    (j : ℕ) (t : ℝ) (v : X) :
    S.realOperator t (((S.complexGenerator hS).resolvent z ^ j) v) =
      ((S.complexGenerator hS).resolvent z ^ j) (S.realOperator t v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      S.realOperator_resolvent_comm hS hz t v]

private lemma exists_bound_outside_compact_of_limsup_lt_top
    {f : ℝ → ℝ} (hlim : Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ) < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ ω : ℝ in Filter.cocompact ℝ, f ω ≤ a := by
  obtain ⟨a, ha_pos, ha⟩ : ∃ a : ℝ, 0 < a ∧
      Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ) < (a : EReal) := by
    rcases eq_or_ne (Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ)) ⊥ with
      hbot | hne_bot
    · exact ⟨1, zero_lt_one, by rw [hbot]; exact EReal.bot_lt_coe 1⟩
    · set r : ℝ := (Filter.limsup (fun ω : ℝ ↦ (f ω : EReal)) (Filter.cocompact ℝ)).toReal
      refine ⟨max r 0 + 1, by positivity, ?_⟩
      rw [← EReal.coe_toReal hlim.ne hne_bot, EReal.coe_lt_coe_iff]
      linarith [le_max_left r 0]
  exact ⟨a, ha_pos, (Filter.eventually_lt_of_limsup_lt ha).mono fun _ h ↦
    (EReal.coe_lt_coe_iff.mp h).le⟩

private lemma cutoffPoly_endpoints (k : ℕ) :
    let φ : ℝ → ℝ := fun u ↦ (u * (1 - u)) ^ (k + 1)
    ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ r : ℕ, r ≤ k → iteratedDeriv r φ 0 = 0) ∧
      (∀ r : ℕ, r ≤ k → iteratedDeriv r φ 1 = 0) := by
  intro φ
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by dsimp only [φ]; fun_prop
  have h0 : ∀ r : ℕ, r ≤ k → iteratedDeriv r φ 0 = 0 := fun r hr ↦ by
    have heq : φ = fun u : ℝ ↦ u ^ (k + 1) * (1 - u) ^ (k + 1) := by
      ext u; dsimp only [φ]; rw [mul_pow]
    rw [heq, iteratedDeriv_fun_mul
      (by fun_prop : ContDiff ℝ r (fun u : ℝ ↦ u ^ (k + 1))).contDiffAt
      (by fun_prop : ContDiff ℝ r (fun u : ℝ ↦ (1 - u) ^ (k + 1))).contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero, mul_zero, zero_mul]
  have h1 : ∀ r : ℕ, r ≤ k → iteratedDeriv r φ 1 = 0 := fun r hr ↦ by
    have hsymm : (fun u : ℝ ↦ φ (1 - u)) = φ := by ext u; dsimp only [φ]; congr 1; ring
    have hsub := congrFun (iteratedDeriv_comp_const_sub r φ 1) 0
    rw [hsymm, sub_zero, h0 r hr] at hsub
    exact (smul_eq_zero.mp hsub.symm).resolve_left (pow_ne_zero r (by norm_num))
  exact ⟨hφ_cd, h0, h1⟩

private lemma resolvent_pow_factor_and_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A₁ : X →ₗ.[ℂ] X} {K₁ η : ℝ} (hK₁ : 0 < K₁) (hη0 : 0 < η) (hη1 : η < 1)
    (h_imag : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ A₁.resolventSet)
    (hbound : ∀ ω : ℝ, ‖A₁.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₁ * (1 + |ω|) ^ (-η))
    {q k : ℕ} (hqk : q ≤ k) (hkη : (q : ℝ) ≤ (k : ℝ) * η) :
    let R0 : X →L[ℂ] X := A₁.resolvent 0
    ∃ M_op : ℝ → X →L[ℂ] X,
      (∀ ω : ℝ, A₁.resolvent ((ω : ℂ) * Complex.I) ^ k = (M_op ω).comp (R0 ^ q)) ∧
      (∀ ω : ℝ, ‖M_op ω‖ ≤ K₁ ^ (k - q) * (1 + K₁) ^ q) := by
  intro R0; have h0 : (0 : ℂ) ∈ A₁.resolventSet := by simpa using h_imag 0
  let M_op : ℝ → X →L[ℂ] X := fun ω ↦
    let z : ℂ := (ω : ℂ) * Complex.I
    (A₁.resolvent z ^ (k - q)) * ((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q
  refine ⟨M_op, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · set z : ℂ := (ω : ℂ) * Complex.I; have hz := h_imag ω
    have hid1 := LinearPMap.resolvent_sub_resolvent hz h0
    have hid2 := LinearPMap.resolvent_sub_resolvent h0 hz
    rw [zero_sub] at hid1; rw [sub_zero] at hid2
    have hcomm_R : Commute (A₁.resolvent z) R0 := by
      change A₁.resolvent z * R0 = R0 * A₁.resolvent z
      by_cases hz0 : z = 0
      · rw [hz0]
      · apply smul_right_injective (M := X →L[ℂ] X) hz0
        change z • (A₁.resolvent z ∘L R0) = z • (R0 ∘L A₁.resolvent z)
        rw [show z • (A₁.resolvent z ∘L R0) = R0 - A₁.resolvent z by
          simpa [neg_sub] using (congrArg Neg.neg hid1).symm, ← hid2]
    have hfac1 : ((1 : X →L[ℂ] X) - z • A₁.resolvent z) * R0 = A₁.resolvent z := by
      rw [sub_mul, one_mul, smul_mul_assoc, ContinuousLinearMap.mul_def]
      change R0 - z • (A₁.resolvent z ∘L R0) = A₁.resolvent z
      have h1 : -(z • (A₁.resolvent z ∘L R0)) = A₁.resolvent z - R0 := by
        simpa [neg_smul] using hid1.symm
      rw [sub_eq_add_neg, h1, add_sub_cancel]
    have hfac_q : A₁.resolvent z ^ q =
        ((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q * R0 ^ q := by
      rw [← ((Commute.one_left R0).sub_left (hcomm_R.smul_left z)).mul_pow, hfac1]
    change A₁.resolvent z ^ k =
      ((A₁.resolvent z ^ (k - q)) * ((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q) * (R0 ^ q)
    rw [mul_assoc, ← hfac_q, ← pow_add, Nat.sub_add_cancel hqk]
  · set z : ℂ := (ω : ℂ) * Complex.I
    have h1ω_ge1 : (1 : ℝ) ≤ 1 + |ω| := by linarith [abs_nonneg ω]
    have h1ω_pos : (0 : ℝ) < 1 + |ω| := by positivity
    have hpow1 : ‖A₁.resolvent z ^ (k - q)‖ ≤
        K₁ ^ (k - q) * (1 + |ω|) ^ (-(((k - q : ℕ) : ℝ) * η)) := by
      calc ‖A₁.resolvent z ^ (k - q)‖ ≤ (K₁ * (1 + |ω|) ^ (-η)) ^ (k - q) :=
            (clm_norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hbound ω) _)
        _ = K₁ ^ (k - q) * (1 + |ω|) ^ (-(((k - q : ℕ) : ℝ) * η)) := by
            rw [mul_pow, ← Real.rpow_natCast ((1 + |ω|) ^ (-η)), ← Real.rpow_mul h1ω_pos.le]
            congr 2; ring
    have hfac_single : ‖(1 : X →L[ℂ] X) - z • A₁.resolvent z‖ ≤
        (1 + K₁) * (1 + |ω|) ^ (1 - η) := by
      have h1_le : (1 : ℝ) ≤ (1 + |ω|) ^ (1 - η) := Real.one_le_rpow h1ω_ge1 (by linarith)
      have hω_rpow : (1 + |ω|) * (1 + |ω|) ^ (-η) = (1 + |ω|) ^ (1 - η) := by
        rw [show (1 + |ω|) * (1 + |ω|) ^ (-η) = (1 + |ω|) ^ (1 : ℝ) * (1 + |ω|) ^ (-η) by
          rw [Real.rpow_one], ← Real.rpow_add h1ω_pos, sub_eq_add_neg]
      have hz_norm : ‖z‖ = |ω| := by simp [z]
      calc ‖(1 : X →L[ℂ] X) - z • A₁.resolvent z‖
          ≤ 1 + |ω| * ‖A₁.resolvent z‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [ContinuousLinearMap.one_def, norm_smul, hz_norm]
            exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
        _ ≤ 1 + (1 + |ω|) * (K₁ * (1 + |ω|) ^ (-η)) := by
            have := hbound ω; gcongr; linarith
        _ = 1 + K₁ * (1 + |ω|) ^ (1 - η) := by rw [← hω_rpow]; ring
        _ ≤ (1 + K₁) * (1 + |ω|) ^ (1 - η) := by linarith
    have hpow2 : ‖((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q‖ ≤
        (1 + K₁) ^ q * (1 + |ω|) ^ ((q : ℝ) * (1 - η)) := by
      calc ‖((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q‖
          ≤ ((1 + K₁) * (1 + |ω|) ^ (1 - η)) ^ q :=
            (clm_norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hfac_single _)
        _ = (1 + K₁) ^ q * (1 + |ω|) ^ ((q : ℝ) * (1 - η)) := by
            rw [mul_pow, ← Real.rpow_natCast ((1 + |ω|) ^ (1 - η)), ← Real.rpow_mul h1ω_pos.le,
              mul_comm (1 - η)]
    have hrpow_le1 : (1 + |ω|) ^ ((q : ℝ) - (k : ℝ) * η) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le h1ω_ge1 (show (q : ℝ) - (k : ℝ) * η ≤ 0 by linarith)
    dsimp only [M_op]
    calc ‖(A₁.resolvent z ^ (k - q)) * ((1 : X →L[ℂ] X) - z • A₁.resolvent z) ^ q‖
        ≤ (K₁ ^ (k - q) * (1 + |ω|) ^ (-(((k - q : ℕ) : ℝ) * η))) *
            ((1 + K₁) ^ q * (1 + |ω|) ^ ((q : ℝ) * (1 - η))) :=
          (norm_mul_le _ _).trans (mul_le_mul hpow1 hpow2 (norm_nonneg _) (by positivity))
      _ = (K₁ ^ (k - q) * (1 + K₁) ^ q) * (1 + |ω|) ^ ((q : ℝ) - (k : ℝ) * η) := by
          rw [show (q : ℝ) - (k : ℝ) * η = -(((k - q : ℕ) : ℝ) * η) + (q : ℝ) * (1 - η) by
            rw [Nat.cast_sub hqk]; ring, Real.rpow_add h1ω_pos]; ring
      _ ≤ K₁ ^ (k - q) * (1 + K₁) ^ q := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)

private lemma norm_realOperator_le_rpow_norm_resolvent_zero_pow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S₁ : StronglyContinuousSemigroup H} (hS₁ : S₁.IsComplexLinear)
    {M K₁ η : ℝ} (hb₁ : S₁.HasGrowthBound 0 M) (hK₁ : 0 < K₁) (hη0 : 0 < η) (hη1 : η < 1)
    (h_imag : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (S₁.complexGenerator hS₁).resolventSet)
    (hbound : ∀ ω : ℝ,
      ‖(S₁.complexGenerator hS₁).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₁ * (1 + |ω|) ^ (-η))
    {q k : ℕ} (hqk : q ≤ k) (hkη : (q : ℝ) ≤ (k : ℝ) * η) :
    ∃ D : ℝ, 0 < D ∧ ∀ {τ : ℝ}, 0 < τ → ∀ v : H,
      ‖S₁.realOperator τ v‖ ≤
        D * τ ^ (-(k : ℝ)) * ‖((S₁.complexGenerator hS₁).resolvent 0 ^ q) v‖ := by
  set A₁ := S₁.complexGenerator hS₁
  have h0 : (0 : ℂ) ∈ A₁.resolventSet := by simpa using h_imag 0
  set R0 : H →L[ℂ] H := A₁.resolvent 0
  have hM_pos : 0 < M := zero_lt_one.trans_le hb₁.one_le
  obtain ⟨M_op, hM_fac, hM_norm⟩ :=
    resolvent_pow_factor_and_bound hK₁ hη0 hη1 h_imag hbound hqk hkη
  let B : ℝ := K₁ ^ (k - q) * (1 + K₁) ^ q; have hB_pos : 0 < B := by dsimp only [B]; positivity
  let φ : ℝ → ℝ := fun u ↦ (u * (1 - u)) ^ (k + 1)
  obtain ⟨hφ_cd, hφ0, hφ1⟩ := cutoffPoly_endpoints k
  have hφ_iter_diff : ∀ r : ℕ, Differentiable ℝ (iteratedDeriv r φ) := fun r ↦
    hφ_cd.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r))
  obtain ⟨C_k_raw, hCk_raw⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hφ_iter_diff k).continuous.continuousOn
  let C_k : ℝ := max C_k_raw 1
  have hCk_pos : 0 < C_k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCk_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k φ u| ≤ C_k := fun u hu ↦ by
    have h1 := hCk_raw u hu; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  let W : ℕ → ℝ → ℝ → ℝ := fun r T t ↦ (-1 : ℝ) ^ r * (T ^ r)⁻¹ * iteratedDeriv r φ (t / T)
  have hW_cont : ∀ (r : ℕ) (T : ℝ), Continuous (W r T) := fun r T ↦
    continuous_const.mul ((hφ_iter_diff r).continuous.comp (continuous_id.div_const T))
  have hW_deriv : ∀ (r : ℕ) {T : ℝ}, 0 < T → ∀ t : ℝ, HasDerivAt (W r T) (-W (r + 1) T t) t := by
    intro r T hT t; dsimp only [W]
    have hcomp : HasDerivAt (fun u : ℝ ↦ iteratedDeriv r φ (u / T))
        (iteratedDeriv (r + 1) φ (t / T) * T⁻¹) t := by
      rw [iteratedDeriv_succ]
      have h1 := ((hφ_iter_diff r (t / T)).hasDerivAt).comp t ((hasDerivAt_id t).div_const T)
      rwa [mul_one_div] at h1
    refine (hcomp.const_mul ((-1 : ℝ) ^ r * (T ^ r)⁻¹)).congr_deriv ?_
    rw [pow_succ, pow_succ, mul_inv]; ring
  have hW_zero : ∀ {r : ℕ}, r ≤ k → ∀ {T : ℝ}, 0 < T → W r T 0 = 0 := fun {_} hr {_} _ ↦ by
    dsimp only [W]; rw [zero_div, hφ0 _ hr, mul_zero]
  have hW_T : ∀ {r : ℕ}, r ≤ k → ∀ {T : ℝ}, 0 < T → W r T T = 0 := fun {_} hr {_} hT ↦ by
    dsimp only [W]; rw [div_self hT.ne', hφ1 _ hr, mul_zero]
  let D : ℝ := 16 ^ (k + 1) * (3 / 4 : ℝ) ^ k * (2 * M ^ 2 * B * C_k)
  have hdom_est : ∀ {T : ℝ}, 0 < T → ∀ v : A₁.domain,
      ‖S₁.realOperator (3 * T / 4) (v : H)‖ ≤
        16 ^ (k + 1) * (2 * M ^ 2 * B * C_k) * T ^ (-(k : ℝ)) * ‖(R0 ^ q) (v : H)‖ := by
    intro T hT v
    have hvol : volume (Set.Ioc (0 : ℝ) T) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hcont_W : ∀ (r : ℕ) (w : H),
        ContinuousOn (fun t : ℝ ↦ W r T t • S₁.realOperator t w) (Set.Icc 0 T) := fun r w ↦
      (hW_cont r T).continuousOn.smul ((S₁.realOperator_continuousOn_Ici w).mono fun _ ht ↦ ht.1)
    have hint_W : ∀ (r : ℕ) (z : ℂ) (w : H),
        IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • (W r T t • S₁.realOperator t w))
          volume 0 T := fun r z w ↦ by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
      exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))).continuousOn.smul
        (hcont_W r w)
    have hmemLp_W : ∀ (r : ℕ) (w : H) (p : ℝ≥0∞),
        MemLp ((Set.Ioc 0 T).indicator fun t ↦ W r T t • S₁.realOperator t w) p volume :=
      fun r w _ ↦ by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
          (hcont_W r w)
        exact TauCeti.memLp_indicator_of_continuousOn_of_norm_le measurableSet_Ioc hvol
          ((hcont_W r w).mono Set.Ioc_subset_Icc_self)
          fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)
    have hv_dom : (v : H) ∈ S₁.domain := by
      have hv' : (v : H) ∈ S₁.complexDomain hS₁ := by
        rw [← S₁.complexGenerator_domain hS₁]; exact v.property
      exact (S₁.mem_complexDomain_iff hS₁ _).mp hv'
    have hibp : ∀ (r : ℕ), r < k → ∀ ω : ℝ,
        (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W r T t • S₁.realOperator t (v : H))) =
        -(A₁.resolvent ((ω : ℂ) * Complex.I))
          (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W (r + 1) T t • S₁.realOperator t (v : H))) := by
      intro r hr ω; set z : ℂ := (ω : ℂ) * Complex.I; have hz := h_imag ω
      let F : ℝ → H := fun t ↦
        Complex.exp (-(z * (t : ℂ))) • (W r T t • S₁.realOperator t (v : H))
      let F' : ℝ → H := fun t ↦
        Complex.exp (-(z * (t : ℂ))) • (W r T t • S₁.realOperator t (A₁ v - z • (v : H))) -
          Complex.exp (-(z * (t : ℂ))) • (W (r + 1) T t • S₁.realOperator t (v : H))
      have hF_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(z * (u : ℂ))) (-z) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg
        have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
            (-z * Complex.exp (-(z * (t : ℂ)))) t := by
          simpa [Function.comp_def, mul_comm] using
            (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t hlin
        have horb : HasDerivAt (fun u : ℝ ↦ S₁.realOperator u (v : H))
            (S₁.realOperator t (A₁ v)) t := by
          have hd := (S₁.realOperator_hasDerivWithinAt_Ici ⟨(v : H), hv_dom⟩ ht.1.le).hasDerivAt
            (Ici_mem_nhds ht.1)
          have hgen : S₁.generator ⟨S₁.realOperator t (v : H), by
                rw [S₁.generator_domain]; exact S₁.realOperator_mem_domain hv_dom⟩ =
              S₁.realOperator t (A₁ v) := by
            rw [S₁.realOperator_generator_map ⟨(v : H), hv_dom⟩]
            exact congrArg (S₁.realOperator t) (S₁.complexGenerator_apply hS₁ v).symm
          rwa [hgen] at hd
        refine (hexp.smul (((hW_deriv r hT t).fun_smul horb).congr_deriv
          (add_comm _ _))).congr_deriv ?_
        dsimp only [F']
        simp only [map_sub, hS₁.realOperator_map_smul, smul_sub, smul_add, smul_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ)]
        module
      have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
        (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))).continuousOn.smul
          (hcont_W r (v : H))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_deriv
        ((hint_W r z (A₁ v - z • (v : H))).sub (hint_W (r + 1) z (v : H)))
      have hF0 : F 0 = 0 := by dsimp only [F]; rw [hW_zero (by omega) hT, zero_smul, smul_zero]
      have hFT : F T = 0 := by dsimp only [F]; rw [hW_T (by omega) hT, zero_smul, smul_zero]
      rw [hF0, hFT, sub_self, intervalIntegral.integral_sub (hint_W r z _) (hint_W (r + 1) z _)]
        at hftc
      have hRz_app := congrArg (A₁.resolvent z) (sub_eq_zero.mp hftc)
      rw [← (A₁.resolvent z).intervalIntegral_comp_comm (hint_W r z _)] at hRz_app
      have hpull : ∀ t : ℝ,
          A₁.resolvent z (Complex.exp (-(z * (t : ℂ))) •
              (W r T t • S₁.realOperator t (A₁ v - z • (v : H)))) =
          -(Complex.exp (-(z * (t : ℂ))) • (W r T t • S₁.realOperator t (v : H))) := fun t ↦ by
        rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          ← S₁.realOperator_resolvent_comm hS₁ hz t]
        have hres_v : A₁.resolvent z (A₁ v - z • (v : H)) = -(v : H) := by
          rw [← neg_sub (z • (v : H)) (A₁ v), map_neg, LinearPMap.resolvent_smul_sub_apply hz v]
        rw [hres_v, map_neg, smul_neg, smul_neg, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp_rw [hpull] at hRz_app; rw [intervalIntegral.integral_neg] at hRz_app
      have hneg := congrArg Neg.neg hRz_app; rw [neg_neg] at hneg
      have hexp_eq : ∀ t : ℝ, -(z * (t : ℂ)) = -((t * ω : ℝ) : ℂ) * Complex.I := fun t ↦ by
        dsimp only [z]; push_cast; ring
      simpa only [hexp_eq] using hneg
    have hibp_iter : ∀ j : ℕ, j ≤ k → ∀ ω : ℝ,
        (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W 0 T t • S₁.realOperator t (v : H))) =
        ((-1 : ℂ) ^ j • (A₁.resolvent ((ω : ℂ) * Complex.I) ^ j))
          (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W j T t • S₁.realOperator t (v : H))) := by
      intro j; induction j with
      | zero => intro _ _; simp
      | succ j ihj =>
        intro hj ω
        rw [ihj (Nat.le_of_succ_le hj) ω, hibp j (Nat.lt_of_succ_le hj) ω, smul_apply, map_neg,
          smul_neg, pow_succ', neg_one_mul, neg_smul, neg_apply, smul_apply, pow_succ,
          mul_apply_eq_comp]
    let g₀ : ℝ → H := (Set.Ioc 0 T).indicator fun t ↦ W 0 T t • S₁.realOperator t (v : H)
    let gk : ℝ → H :=
      (Set.Ioc 0 T).indicator fun t ↦ W k T t • S₁.realOperator t ((R0 ^ q) (v : H))
    have hg₀_memLp := hmemLp_W 0 (v : H); have hgk_memLp := hmemLp_W k ((R0 ^ q) (v : H))
    have hg₀_int : Integrable g₀ volume := memLp_one_iff_integrable.mp (hg₀_memLp 1)
    have hgk_int : Integrable gk volume := memLp_one_iff_integrable.mp (hgk_memLp 1)
    have hF_bound : ∀ ω : ℝ, ‖bochnerFourier g₀ ω‖ ≤ B * ‖bochnerFourier gk ω‖ := fun ω ↦ by
      have hbf_eq : ∀ (f : ℝ → H), bochnerFourier ((Set.Ioc 0 T).indicator f) ω =
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
            ∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) • f t := fun f ↦ by
        rw [bochnerFourier_apply, Module.finrank_self, Nat.cast_one]; congr 1
        have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * Complex.I) •
            (Set.Ioc 0 T).indicator f t) =
            (Set.Ioc 0 T).indicator
              (fun t : ℝ ↦ Complex.exp (-(t * ω : ℝ) * Complex.I) • f t) := by
          ext t; by_cases ht : t ∈ Set.Ioc 0 T <;> simp [ht, mul_comm]
        rw [hind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hT.le]
      rw [hbf_eq, hbf_eq, hibp_iter k le_rfl ω, hM_fac ω]
      have hexp_eq : ∀ t : ℝ, -(((ω : ℂ) * Complex.I) * (t : ℂ)) =
          -((t * ω : ℝ) : ℂ) * Complex.I := fun t ↦ by push_cast; ring
      have hint_k := hint_W k ((ω : ℂ) * Complex.I) (v : H); simp_rw [hexp_eq] at hint_k
      have hR0q_comm : (R0 ^ q) (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W k T t • S₁.realOperator t (v : H))) =
          ∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
            (W k T t • S₁.realOperator t ((R0 ^ q) (v : H))) := by
        rw [← (R0 ^ q).intervalIntegral_comp_comm hint_k]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          realOperator_resolvent_pow_comm hS₁ h0 q t (v : H),
          ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rw [smul_apply, ContinuousLinearMap.comp_apply, hR0q_comm,
        RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ),
        RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ),
        norm_smul, norm_smul, norm_smul, Complex.norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖(((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)‖ *
              ‖(M_op ω) (∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
                (W k T t • S₁.realOperator t ((R0 ^ q) (v : H))))‖
          ≤ ‖(((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)‖ *
              (B * ‖∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
                (W k T t • S₁.realOperator t ((R0 ^ q) (v : H)))‖) :=
            mul_le_mul_of_nonneg_left (((M_op ω).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM_norm ω) (norm_nonneg _))) (norm_nonneg _)
        _ = B * (‖(((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)‖ *
              ‖∫ t in (0 : ℝ)..T, Complex.exp (-(t * ω : ℝ) * Complex.I) •
                (W k T t • S₁.realOperator t ((R0 ^ q) (v : H)))‖) := by ring
    have hF0_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier g₀ ω‖ ^ 2) volume := by
      simpa using (hg₀_int.memLp_bochnerFourier_two (hg₀_memLp 2)).integrable_norm_rpow
        (by norm_num) ENNReal.ofNat_ne_top
    have hFk_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier gk ω‖ ^ 2) volume := by
      simpa using (hgk_int.memLp_bochnerFourier_two (hgk_memLp 2)).integrable_norm_rpow
        (by norm_num) ENNReal.ofNat_ne_top
    have hL2_le : ∫ t : ℝ, ‖g₀ t‖ ^ 2 ≤ B ^ 2 * ∫ t : ℝ, ‖gk t‖ ^ 2 := by
      rw [← hg₀_int.integral_norm_sq_bochnerFourier_eq (hg₀_memLp 2),
        ← hgk_int.integral_norm_sq_bochnerFourier_eq (hgk_memLp 2), ← integral_const_mul]
      refine integral_mono hF0_sq (hFk_sq.const_mul (B ^ 2)) fun ω ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hF_bound ω) 2
    have hLHS_ge : (T / 2) * (16 ^ (-(k + 1 : ℤ)) / M) ^ 2 *
        ‖S₁.realOperator (3 * T / 4) (v : H)‖ ^ 2 ≤ ∫ t : ℝ, ‖g₀ t‖ ^ 2 := by
      have hg₀_sq_int : Integrable (fun t : ℝ ↦ ‖g₀ t‖ ^ 2) volume := by
        simpa using (hg₀_memLp 2).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      have hle_pt : ∀ t ∈ Set.Ioc (T / 4) (3 * T / 4),
          (16 ^ (-(k + 1 : ℤ)) / M) ^ 2 * ‖S₁.realOperator (3 * T / 4) (v : H)‖ ^ 2 ≤
            ‖g₀ t‖ ^ 2 := fun t ht ↦ by
        have ht_in : t ∈ Set.Ioc 0 T := Set.Ioc_subset_Ioc (by linarith) (by linarith) ht
        rw [show g₀ t = W 0 T t • S₁.realOperator t (v : H) from Set.indicator_of_mem ht_in _,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hu1 : (1 / 4 : ℝ) ≤ t / T := (le_div_iff₀ hT).mpr (by linarith [ht.1])
        have hu2 : t / T ≤ 3 / 4 := (div_le_iff₀ hT).mpr (by linarith [ht.2])
        have hW0_ge : (16 : ℝ) ^ (-(k + 1 : ℤ)) ≤ W 0 T t := by
          dsimp only [W, φ]
          simp only [_root_.pow_zero, inv_one, mul_one, one_mul, iteratedDeriv_zero]
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16)
            (show (1 / 16 : ℝ) ≤ (t / T) * (1 - t / T) by nlinarith) (k + 1)
          rwa [one_div, inv_pow, ← zpow_natCast, ← zpow_neg] at hpow
        have hS_le : ‖S₁.realOperator (3 * T / 4) (v : H)‖ ≤ M * ‖S₁.realOperator t (v : H)‖ := by
          have hdiff_nn : 0 ≤ 3 * T / 4 - t := by linarith [ht.2]
          have hsplit : S₁.realOperator (3 * T / 4) (v : H) =
              S₁.realOperator (3 * T / 4 - t) (S₁.realOperator t (v : H)) := by
            rw [S₁.realOperator_def, S₁.realOperator_def, S₁.realOperator_def,
              ← S₁.map_add_apply, ← Real.toNNReal_add hdiff_nn ht_in.1.le, sub_add_cancel]
          rw [hsplit]
          exact ((S₁.realOperator _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by simpa [zero_mul] using hb₁.bound _ hdiff_nn)
              (norm_nonneg _))
        have hstep : (16 ^ (-(k + 1 : ℤ)) / M) * ‖S₁.realOperator (3 * T / 4) (v : H)‖ ≤
            W 0 T t * ‖S₁.realOperator t (v : H)‖ :=
          (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans (by
            rw [← mul_assoc, div_mul_cancel₀ _ hM_pos.ne']
            exact mul_le_mul_of_nonneg_right hW0_ge (norm_nonneg _))
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hstep 2
      have hmono := (setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        hg₀_sq_int.integrableOn measurableSet_Ioc hle_pt).trans
        (setIntegral_le_integral hg₀_sq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
      linarith
    have hRHS_le : ∫ t : ℝ, ‖gk t‖ ^ 2 ≤
        T * (C_k * T ^ (-(k : ℝ)) * M * ‖(R0 ^ q) (v : H)‖) ^ 2 := by
      have hgk_sq_eq : (fun t : ℝ ↦ ‖gk t‖ ^ 2) = (Set.Ioc 0 T).indicator
          (fun t : ℝ ↦ ‖W k T t • S₁.realOperator t ((R0 ^ q) (v : H))‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Set.Ioc 0 T <;> simp [gk, ht]
      rw [hgk_sq_eq, integral_indicator measurableSet_Ioc]
      have hgk_sq_int : IntegrableOn
          (fun t : ℝ ↦ ‖W k T t • S₁.realOperator t ((R0 ^ q) (v : H))‖ ^ 2)
          (Set.Ioc 0 T) volume := by
        have h1 : Integrable (fun t : ℝ ↦ ‖gk t‖ ^ 2) volume := by
          simpa using (hgk_memLp 2).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
        rwa [hgk_sq_eq, integrable_indicator_iff measurableSet_Ioc] at h1
      have hle_pt : ∀ t ∈ Set.Ioc 0 T,
          ‖W k T t • S₁.realOperator t ((R0 ^ q) (v : H))‖ ^ 2 ≤
            (C_k * T ^ (-(k : ℝ)) * M * ‖(R0 ^ q) (v : H)‖) ^ 2 := fun t ht ↦ by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [norm_smul, Real.norm_eq_abs]
        have hWk_le : |W k T t| ≤ C_k * T ^ (-(k : ℝ)) := by
          dsimp only [W]
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_inv,
            abs_pow, abs_of_pos hT, Real.rpow_neg hT.le, Real.rpow_natCast, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hCk_le (t / T) ⟨div_nonneg ht.1.le hT.le, (div_le_one hT).mpr ht.2⟩) (by positivity)
        have hS_le : ‖S₁.realOperator t ((R0 ^ q) (v : H))‖ ≤ M * ‖(R0 ^ q) (v : H)‖ :=
          ((S₁.realOperator t).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by simpa [zero_mul] using hb₁.bound t ht.1.le)
              (norm_nonneg _))
        exact (mul_le_mul hWk_le hS_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      calc ∫ t in Set.Ioc 0 T, ‖W k T t • S₁.realOperator t ((R0 ^ q) (v : H))‖ ^ 2
          ≤ ∫ _ in Set.Ioc 0 T, (C_k * T ^ (-(k : ℝ)) * M * ‖(R0 ^ q) (v : H)‖) ^ 2 :=
            setIntegral_mono_on hgk_sq_int (integrableOn_const hvol) measurableSet_Ioc hle_pt
        _ = T * (C_k * T ^ (-(k : ℝ)) * M * ‖(R0 ^ q) (v : H)‖) ^ 2 := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hcomb := hLHS_ge.trans (hL2_le.trans (mul_le_mul_of_nonneg_left hRHS_le (sq_nonneg B)))
    have hdiv := (le_div_iff₀' (by positivity : 0 < (T / 2) * (16 ^ (-(k + 1 : ℤ)) / M) ^ 2)).mpr
      hcomb
    have h16_eq : (16 : ℝ) ^ (-(k + 1 : ℤ)) = ((16 : ℝ) ^ (k + 1))⁻¹ := by
      rw [zpow_neg]; norm_cast
    have hEq : B ^ 2 * (T * (C_k * T ^ (-(k : ℝ)) * M * ‖(R0 ^ q) (v : H)‖) ^ 2) /
          ((T / 2) * (16 ^ (-(k + 1 : ℤ)) / M) ^ 2) =
        2 * ((16 : ℝ) ^ (k + 1) * M ^ 2 * B * C_k * T ^ (-(k : ℝ)) * ‖(R0 ^ q) (v : H)‖) ^ 2 := by
      rw [h16_eq]; field_simp [hT.ne', hM_pos.ne']
    rw [hEq] at hdiv
    nlinarith [sq_nonneg ((16 : ℝ) ^ (k + 1) * M ^ 2 * B * C_k * T ^ (-(k : ℝ)) *
      ‖(R0 ^ q) (v : H)‖)]
  refine ⟨D, by dsimp only [D]; positivity, fun {τ} hτ v ↦ ?_⟩
  have hdense : Dense (A₁.domain : Set H) := by
    rw [S₁.complexGenerator_domain hS₁]; exact S₁.dense_complexDomain hS₁
  have hclosed : IsClosed {w : H | ‖S₁.realOperator τ w‖ ≤ D * τ ^ (-(k : ℝ)) * ‖(R0 ^ q) w‖} :=
    isClosed_le (S₁.realOperator τ).continuous.norm
      (continuous_const.mul (R0 ^ q).continuous.norm)
  refine hclosed.closure_subset_iff.mpr (fun w hw ↦ ?_) (hdense v)
  let T : ℝ := 4 * τ / 3; have hT : 0 < T := by dsimp only [T]; positivity
  have h1 := hdom_est hT ⟨w, hw⟩
  have hTrpow : T ^ (-(k : ℝ)) = (3 / 4 : ℝ) ^ k * τ ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hT.le, Real.rpow_neg hτ.le, Real.rpow_natCast, Real.rpow_natCast]
    dsimp only [T]
    rw [show 4 * τ / 3 = (4 / 3 : ℝ) * τ by ring, mul_pow, mul_inv, ← inv_pow, inv_div]
  rw [show 3 * T / 4 = τ by dsimp only [T]; ring, hTrpow] at h1
  exact h1.trans_eq (by dsimp only [D]; ring)

/-- **Taylor's Gevrey Semigroup Theorem**: if a uniformly bounded complex-linear $C_0$-semigroup `S`
on a complex Hilbert space `H` has imaginary-axis resolvent decay `|ω| ^ η * ‖R(iω, A)‖ ≤ K₀`
(`0 < η < 1`, `R₀ ≤ |ω|`), then `S` is of Gevrey class `s` for every `s > 1 / η`. -/
theorem isGevreySemigroup_of_resolvent_rpow_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {M η R₀ K₀ : ℝ} (hb : S.HasGrowthBound 0 M) (hη0 : 0 < η) (hη1 : η < 1)
    (hR₀ : 0 < R₀) (hK₀ : 0 < K₀)
    (hmem : ∀ ω : ℝ, R₀ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      |ω| ^ η *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K₀)
    {s : ℝ} (hs : 1 / η < s) :
    S.IsGevreySemigroup s := by
  let S₁ : StronglyContinuousSemigroup H := S.expShift 1
  have hS₁ : S₁.IsComplexLinear := hS.expShift 1
  set A := S.complexGenerator hS; set A₁ := S₁.complexGenerator hS₁
  have hA₁_eq : A₁ = LinearPMap.subScalar A (1 : ℂ) := by
    simpa [A₁, S₁] using S.complexGenerator_expShift hS 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hb₁ : S₁.HasGrowthBound 0 M := (hb.expShift (lambda := 1)).mono_omega (by norm_num)
  have h1iω_mem : ∀ ω : ℝ, (1 : ℂ) + (ω : ℂ) * Complex.I ∈ A.resolventSet := fun ω ↦
    S.mem_resolventSet_complexGenerator hS hb (by simp)
  have h_imag : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ A₁.resolventSet := fun ω ↦ by
    rw [hA₁_eq, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, add_comm]; exact h1iω_mem ω
  have hres_shift : ∀ ω : ℝ,
      A₁.resolvent ((ω : ℂ) * Complex.I) =
        A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) := fun ω ↦ by
    rw [hA₁_eq, TauCeti.LinearPMap.resolvent_subScalar (by rw [add_comm]; exact h1iω_mem ω),
      add_comm]
  have hres_le_M : ∀ ω : ℝ, ‖A₁.resolvent ((ω : ℂ) * Complex.I)‖ ≤ M := fun ω ↦ by
    rw [hres_shift ω]
    simpa using S.norm_resolvent_complexGenerator_le hS hb
      (lambda := (1 : ℂ) + (ω : ℂ) * Complex.I) (by simp)
  let R₁ : ℝ := max R₀ 1
  let K₁ : ℝ := max (M * (1 + R₁) ^ η) ((1 + M) * K₀ * (2 : ℝ) ^ η)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbound₁ : ∀ ω : ℝ, ‖A₁.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₁ * (1 + |ω|) ^ (-η) := by
    intro ω; have h1ω_pos : (0 : ℝ) < 1 + |ω| := by positivity
    by_cases hω : |ω| < R₁
    · have h1 : (1 + |ω|) ^ η ≤ (1 + R₁) ^ η :=
        Real.rpow_le_rpow h1ω_pos.le (by linarith) hη0.le
      calc ‖A₁.resolvent ((ω : ℂ) * Complex.I)‖
          ≤ M * ((1 + |ω|) ^ η * (1 + |ω|) ^ (-η)) := by
            rw [← Real.rpow_add h1ω_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            exact hres_le_M ω
        _ ≤ M * ((1 + R₁) ^ η * (1 + |ω|) ^ (-η)) := by gcongr
        _ ≤ K₁ * (1 + |ω|) ^ (-η) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hω
      have hω_R₀ : R₀ ≤ |ω| := (le_max_left R₀ 1).trans hω
      have hω_pos : 0 < |ω| := zero_lt_one.trans_le ((le_max_right R₀ 1).trans hω)
      have hres_id := LinearPMap.resolvent_sub_resolvent (h1iω_mem ω) (hmem ω hω_R₀)
      rw [show ((ω : ℂ) * Complex.I) - ((1 : ℂ) + (ω : ℂ) * Complex.I) = -1 by ring,
        neg_one_smul] at hres_id
      have hfac : A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) =
          ((1 : H →L[ℂ] H) - A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I)).comp
            (A.resolvent ((ω : ℂ) * Complex.I)) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_comp, sub_eq_add_neg, ← hres_id, add_sub_cancel]
      have h1M : ‖(1 : H →L[ℂ] H) - A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I)‖ ≤ 1 + M := by
        refine (norm_sub_le _ _).trans ?_
        rw [ContinuousLinearMap.one_def, ← hres_shift ω]
        exact add_le_add ContinuousLinearMap.norm_id_le (hres_le_M ω)
      have hRω : ‖A.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₀ * |ω| ^ (-η) := by
        rw [Real.rpow_neg hω_pos.le, ← div_eq_mul_inv,
          le_div_iff₀' (Real.rpow_pos_of_pos hω_pos η)]
        exact hbound ω hω_R₀
      have hpow_cmp : |ω| ^ (-η) ≤ (2 : ℝ) ^ η * (1 + |ω|) ^ (-η) := by
        have h1 := Real.rpow_le_rpow_of_nonpos h1ω_pos
          (show 1 + |ω| ≤ 2 * |ω| by linarith [(le_max_right R₀ 1).trans hω])
          (by linarith : -η ≤ 0)
        rw [Real.mul_rpow (by norm_num) hω_pos.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) η)
        rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
          Real.rpow_zero, one_mul] at h2
      rw [hres_shift ω, hfac]
      calc ‖((1 : H →L[ℂ] H) - A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I)).comp
              (A.resolvent ((ω : ℂ) * Complex.I))‖
          ≤ (1 + M) * (K₀ * |ω| ^ (-η)) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul h1M hRω (norm_nonneg _) (by positivity))
        _ ≤ (1 + M) * (K₀ * ((2 : ℝ) ^ η * (1 + |ω|) ^ (-η))) := by gcongr
        _ ≤ K₁ * (1 + |ω|) ^ (-η) := by
            rw [show (1 + M) * (K₀ * ((2 : ℝ) ^ η * (1 + |ω|) ^ (-η))) =
              ((1 + M) * K₀ * (2 : ℝ) ^ η) * (1 + |ω|) ^ (-η) by ring]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h0 : (0 : ℂ) ∈ A₁.resolventSet := by simpa using h_imag 0
  set R0 : H →L[ℂ] H := A₁.resolvent 0
  let k₁ : ℕ := ⌊1 / η⌋₊ + 1
  have hk₁_eta : (1 : ℝ) ≤ (k₁ : ℝ) * η :=
    ((div_lt_iff₀ hη0).mp (by dsimp only [k₁]; push_cast; exact Nat.lt_floor_add_one (1 / η))).le
  obtain ⟨D₁, hD₁_pos, hD₁⟩ :=
    norm_realOperator_le_rpow_norm_resolvent_zero_pow hS₁ hb₁ hK₁_pos hη0 hη1 h_imag hbound₁
      (q := 1) (k := k₁) (Nat.succ_le_succ (Nat.zero_le _)) (by simpa using hk₁_eta)
  have hS₁_dom_of_mem : ∀ {τ : ℝ} {w : H}, w ∈ A₁.domain → S₁.realOperator τ w ∈ A₁.domain :=
    fun hw ↦ by
      rw [S₁.complexGenerator_domain hS₁, S₁.mem_complexDomain_iff hS₁] at hw ⊢
      exact S₁.realOperator_mem_domain hw
  have hcomm_A₁ : ∀ {τ : ℝ} {w : H} (hw : w ∈ A₁.domain),
      A₁ ⟨S₁.realOperator τ w, hS₁_dom_of_mem hw⟩ = S₁.realOperator τ (A₁ ⟨w, hw⟩) := by
    intro τ w hw
    have hw_r : w ∈ S₁.domain := by
      have hw_c : w ∈ S₁.complexDomain hS₁ := by rwa [← S₁.complexGenerator_domain hS₁]
      exact (S₁.mem_complexDomain_iff hS₁ _).mp hw_c
    rw [S₁.complexGenerator_apply hS₁, S₁.realOperator_generator_map ⟨w, hw_r⟩,
      S₁.complexGenerator_apply hS₁]
  have hdense_A₁ : Dense (A₁.domain : Set H) := by
    rw [S₁.complexGenerator_domain hS₁]; exact S₁.dense_complexDomain hS₁
  have hdense_sub : DenseRange (A₁.domain.restrictScalars ℝ).subtype := by
    change Dense (Set.range (A₁.domain.restrictScalars ℝ).subtype)
    simpa [Submodule.coe_subtype] using hdense_A₁
  let f₁ : ℝ → (A₁.domain.restrictScalars ℝ) →ₗ[ℝ] H := fun τ ↦
    { toFun := fun u ↦ S₁.realOperator τ (A₁ ⟨(u : H), u.property⟩)
      map_add' := fun u v ↦ by
        rw [show A₁ ⟨((u + v : A₁.domain.restrictScalars ℝ) : H), (u + v).property⟩ =
            A₁ ⟨(u : H), u.property⟩ + A₁ ⟨(v : H), v.property⟩ from
          A₁.map_add ⟨(u : H), u.property⟩ ⟨(v : H), v.property⟩, (S₁.realOperator τ).map_add]
      map_smul' := fun c u ↦ by
        have hsm : A₁ ⟨((c • u : A₁.domain.restrictScalars ℝ) : H), (c • u).property⟩ =
            c • A₁ ⟨(u : H), u.property⟩ := by
          have h1 := A₁.map_smul (c : ℂ) ⟨(u : H), u.property⟩
          have hsub_eq : (c : ℂ) • (⟨(u : H), u.property⟩ : A₁.domain) =
              ⟨((c • u : A₁.domain.restrictScalars ℝ) : H), (c • u).property⟩ :=
            Subtype.ext (RCLike.real_smul_eq_coe_smul (K := ℂ) c (u : H))
          rw [hsub_eq, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h1; exact h1
        rw [hsm, RingHom.id_apply, (S₁.realOperator τ).map_smul] }
  let B₁ : ℝ → H →L[ℝ] H := fun τ ↦ (f₁ τ).extendOfNorm (A₁.domain.restrictScalars ℝ).subtype
  have hB₁_bd_all : ∀ {τ : ℝ}, 0 < τ →
      ∀ u : A₁.domain.restrictScalars ℝ, ‖f₁ τ u‖ ≤ (D₁ * τ ^ (-(k₁ : ℝ))) * ‖(u : H)‖ :=
    fun hτ u ↦ by
      change ‖S₁.realOperator _ (A₁ ⟨(u : H), u.property⟩)‖ ≤ _
      rw [← norm_neg (S₁.realOperator _ _), ← map_neg]
      have hbd := hD₁ hτ (-A₁ ⟨(u : H), u.property⟩)
      rwa [pow_one, show R0 (-A₁ ⟨(u : H), u.property⟩) = (u : H) by
        simpa [R0] using LinearPMap.resolvent_smul_sub_apply h0 ⟨(u : H), u.property⟩] at hbd
  have hB₁_norm : ∀ {τ : ℝ}, 0 < τ → ‖B₁ τ‖ ≤ D₁ * τ ^ (-(k₁ : ℝ)) := fun hτ ↦
    LinearMap.opNorm_extendOfNorm_le hdense_sub (by positivity) (hB₁_bd_all hτ)
  have hB₁_graph : ∀ {τ : ℝ}, 0 < τ → ∀ x : H,
      (S₁.realOperator τ x, B₁ τ x) ∈ (A₁.graph : Set (H × H)) := fun {τ} hτ x ↦ by
    refine ((S₁.isClosed_complexGenerator hS₁).preimage
      ((S₁.realOperator τ).continuous.prodMk (B₁ τ).continuous)).closure_subset_iff.mpr
      (fun u hu ↦ ?_) (hdense_A₁ x)
    change (S₁.realOperator τ u, B₁ τ u) ∈ A₁.graph; rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨S₁.realOperator τ u, hS₁_dom_of_mem hu⟩, rfl, ?_⟩
    have hB₁_u : B₁ τ ((A₁.domain.restrictScalars ℝ).subtype ⟨u, hu⟩) =
        S₁.realOperator τ (A₁ ⟨u, hu⟩) :=
      LinearMap.extendOfNorm_eq hdense_sub ⟨D₁ * τ ^ (-(k₁ : ℝ)), hB₁_bd_all hτ⟩ ⟨u, hu⟩
    rw [show B₁ τ u = S₁.realOperator τ (A₁ ⟨u, hu⟩) from hB₁_u, hcomm_A₁ hu]
  have hdom_S₁ : ∀ {τ : ℝ}, 0 < τ → ∀ x : H, S₁.realOperator τ x ∈ S₁.domain := fun hτ x ↦ by
    have hg := hB₁_graph hτ x; change (_, _) ∈ A₁.graph at hg; rw [LinearPMap.mem_graph_iff] at hg
    obtain ⟨y, hy1, _⟩ := hg; dsimp only at hy1
    have hmem : S₁.realOperator _ x ∈ A₁.domain := hy1 ▸ y.property
    rwa [S₁.complexGenerator_domain hS₁, S₁.mem_complexDomain_iff hS₁] at hmem
  have hB₁_eq : ∀ {τ : ℝ} (hτ : 0 < τ) (x : H),
      S₁.generator ⟨S₁.realOperator τ x, by rw [S₁.generator_domain]; exact hdom_S₁ hτ x⟩ =
        B₁ τ x := fun hτ x ↦ by
    have hg := hB₁_graph hτ x; change (_, _) ∈ A₁.graph at hg; rw [LinearPMap.mem_graph_iff] at hg
    obtain ⟨y, hy1, hy2⟩ := hg; dsimp only at hy1 hy2
    rw [← hy2, show y = ⟨S₁.realOperator _ x, by
      rw [S₁.complexGenerator_domain hS₁, S₁.mem_complexDomain_iff hS₁]; exact hdom_S₁ hτ x⟩ from
      Subtype.ext hy1, S₁.complexGenerator_apply hS₁]
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (1 / (s - 1 / η))
  let q : ℕ := q₀ + 1; have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp only [q]; positivity
  have hq_inv_lt : 1 / (q : ℝ) < s - 1 / η := by
    rw [div_lt_iff₀ hq_pos]
    have h1 := (div_lt_iff₀ (sub_pos.mpr hs)).mp
      (hq₀.trans (by dsimp only [q]; push_cast; linarith : (q₀ : ℝ) < (q : ℝ)))
    linarith
  let k : ℕ := ⌊(q : ℝ) / η⌋₊ + 1
  have hk_eta : (q : ℝ) ≤ (k : ℝ) * η :=
    ((div_lt_iff₀ hη0).mp (by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _)).le
  have hqk : q ≤ k := by exact_mod_cast (show (q : ℝ) < (k : ℝ) by nlinarith).le
  have hp_lt : (k : ℝ) / (q : ℝ) < s := by
    have hk_le : (k : ℝ) ≤ (q : ℝ) / η + 1 := by
      dsimp only [k]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (q : ℝ) / η)]
    calc (k : ℝ) / (q : ℝ) ≤ ((q : ℝ) / η + 1) / (q : ℝ) :=
          div_le_div_of_nonneg_right hk_le hq_pos.le
      _ = 1 / η + 1 / (q : ℝ) := by field_simp [hq_pos.ne', hη0.ne']
      _ < s := by linarith
  obtain ⟨Dq, hDq_pos, hDq⟩ :=
    norm_realOperator_le_rpow_norm_resolvent_zero_pow hS₁ hb₁ hK₁_pos hη0 hη1 h_imag hbound₁
      hqk hk_eta
  obtain ⟨_, hderiv, hcomp⟩ :=
    contDiffOn_and_iteratedDeriv_comp_of_generatorOp hb₁ B₁ hdom_S₁ hB₁_eq
  have hiter_R0q : ∀ (j : ℕ) {τ : ℝ}, 0 < τ → ∀ v : H,
      iteratedDeriv j S₁.realOperator τ ((R0 ^ j) v) = (-1 : ℝ) ^ j • S₁.realOperator τ v := by
    intro j; induction j with
    | zero => intro _ _ _; simp
    | succ j ihj =>
      intro τ hτ v; have hτ2 : 0 < τ / 2 := half_pos hτ
      have hc := hcomp j 1 (u := τ / 2) (v := τ / 2) hτ2 hτ2
      rw [add_halves, iteratedDeriv_one, (hderiv hτ2).deriv] at hc
      have hB1_R0 : ∀ w : H, B₁ (τ / 2) (R0 w) = -S₁.realOperator (τ / 2) w := fun w ↦ by
        have hmem_w : R0 w ∈ A₁.domain := LinearPMap.resolvent_mem_domain h0 w
        have hRw_dom : R0 w ∈ S₁.domain := by
          rwa [S₁.complexGenerator_domain hS₁, S₁.mem_complexDomain_iff hS₁] at hmem_w
        have hA_Rw : A₁ ⟨R0 w, hmem_w⟩ = -w := by
          simpa [R0] using neg_eq_iff_eq_neg.mp
            (by simpa [R0] using LinearPMap.smul_sub_apply_resolvent h0 w)
        rw [← hB₁_eq hτ2 (R0 w), S₁.realOperator_generator_map ⟨R0 w, hRw_dom⟩,
          ← S₁.complexGenerator_apply hS₁ ⟨R0 w, hmem_w⟩, hA_Rw, map_neg]
      rw [hc, ContinuousLinearMap.comp_apply, pow_succ', mul_apply_eq_comp, hB1_R0 ((R0 ^ j) v),
        map_neg, realOperator_resolvent_pow_comm hS₁ h0 j (τ / 2) v,
        ihj hτ2 (S₁.realOperator (τ / 2) v),
        show S₁.realOperator (τ / 2) (S₁.realOperator (τ / 2) v) = S₁.realOperator τ v by
          rw [S₁.realOperator_def, S₁.realOperator_def, ← S₁.map_add_apply,
            ← Real.toNNReal_add hτ2.le hτ2.le, add_halves],
        pow_succ', neg_one_mul, neg_smul]
  have hdense_R0 : DenseRange R0 := by
    change Dense (Set.range R0)
    rw [show Set.range R0 = (A₁.domain : Set H) from Set.ext fun u ↦
      ⟨fun ⟨w, hw⟩ ↦ hw ▸ LinearPMap.resolvent_mem_domain h0 w,
        fun hu ↦ ⟨-A₁ ⟨u, hu⟩,
          by simpa [R0] using LinearPMap.resolvent_smul_sub_apply h0 ⟨u, hu⟩⟩⟩]
    exact hdense_A₁
  have hdense_R0q : ∀ j : ℕ, DenseRange (R0 ^ j) := fun j ↦ by
    induction j with
    | zero => exact Function.Surjective.denseRange fun x ↦ ⟨x, rfl⟩
    | succ j ihj => rw [pow_succ']; exact hdense_R0.comp ihj R0.continuous
  have hq_op_bound : ∀ {τ : ℝ}, 0 < τ →
      ‖iteratedDeriv q S₁.realOperator τ‖ ≤ Dq * τ ^ (-(k : ℝ)) := fun {τ} hτ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
      (hdense_R0q q).induction_on x
        (isClosed_le (iteratedDeriv q S₁.realOperator τ).continuous.norm
          (continuous_const.mul continuous_norm)) fun v ↦ ?_
    change ‖iteratedDeriv q S₁.realOperator τ ((R0 ^ q) v)‖ ≤ _
    rw [hiter_R0q q hτ v, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact hDq hτ v
  have hS₁_gev : S₁.IsGevreySemigroup s :=
    isGevreySemigroup_of_iteratedDeriv_pow_bound hb₁ hD₁_pos hDq_pos
      (Nat.succ_le_succ (Nat.zero_le _)) hqk hp_lt B₁ hdom_S₁ hB₁_eq hB₁_norm hq_op_bound
  simpa only [S₁, expShift_expShift, add_neg_cancel, expShift_zero] using hS₁_gev.expShift (-1)

/-- **Taylor's Gevrey Semigroup Theorem (`limsup` form)**: if a uniformly bounded complex-linear
$C_0$-semigroup `S` on a complex Hilbert space `H` satisfies `(iω) ∈ ρ(A)` eventually along
`Filter.cocompact ℝ` and `limsup_{|ω| → ∞} (|ω| ^ η * ‖R(iω, A)‖) < ⊤` (`0 < η < 1`), then `S` is
of Gevrey class `s` for every `s > 1 / η`. -/
theorem isGevreySemigroup_of_limsup_rpow_resolvent_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {M η : ℝ} (hb : S.HasGrowthBound 0 M) (hη0 : 0 < η) (hη1 : η < 1)
    (hmem : ∀ᶠ ω : ℝ in Filter.cocompact ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hlim : Filter.limsup (fun ω : ℝ ↦
      ((|ω| ^ η *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : ℝ) : EReal))
      (Filter.cocompact ℝ) < ⊤)
    {s : ℝ} (hs : 1 / η < s) :
    S.IsGevreySemigroup s := by
  obtain ⟨K₀, hK₀_pos, hev⟩ := exists_bound_outside_compact_of_limsup_lt_top hlim
  obtain ⟨sK, hsK_comp, hsK_out⟩ :=
    Filter.hasBasis_cocompact.eventually_iff.mp (hmem.and hev)
  obtain ⟨R, hR⟩ := hsK_comp.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 0 + 1
  have hout : ∀ ω : ℝ, R₀ ≤ |ω| → ω ∉ sK := fun ω hω hm ↦ by
    have hb0 := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb0
    dsimp only [R₀] at hω; linarith [le_max_left R 0]
  exact S.isGevreySemigroup_of_resolvent_rpow_imag hS hb hη0 hη1 (by dsimp only [R₀]; positivity)
    hK₀_pos (fun ω hω ↦ (hsK_out (hout ω hω)).1) (fun ω hω ↦ (hsK_out (hout ω hω)).2) hs

end TaylorGevrey

section LiuZhengAnalytic

/-- **Liu–Zheng Analytic Semigroup Theorem**: a uniformly bounded complex-linear $C_0$-semigroup
`S` on a complex Banach space `X` whose complex generator resolvent set contains the imaginary axis
`iℝ` is an analytic semigroup if and only if the cocompact `limsup` of
`‖((ω : ℂ) * Complex.I) • R(iω, A)‖` is finite. -/
theorem isAnalyticSemigroup_iff_limsup_smul_resolvent_imag
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h_imag : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) :
    S.IsAnalyticSemigroup hS ↔
      Filter.limsup (fun ω : ℝ ↦
        (‖((ω : ℂ) * Complex.I) •
          LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) < ⊤ := by
  set G := S.complexGenerator hS
  constructor
  · intro ha
    obtain ⟨r, θ, ⟨hθ0, _⟩, hsec⟩ :=
      (isAnalyticSemigroup_iff_exists_isSectorialOfAngle S hS).mp ha
    set A₀ := -LinearPMap.subScalar G (r : ℂ)
    let θ' : ℝ := (θ + Real.pi / 2) / 2
    have hθ_lt : θ < θ' := by dsimp only [θ']; linarith
    have hθ'_lt : θ' < Real.pi / 2 := by dsimp only [θ']; linarith
    obtain ⟨_, _, _, _, _, hsec_bound⟩ := (LinearPMap.isSectorialOfAngle_iff A₀ θ).mp hsec
    obtain ⟨C, _, hC⟩ := hsec_bound θ' hθ_lt (by linarith [Real.pi_pos])
    let R_cut : ℝ := max 1 (|r| * Real.tan θ' + 1)
    have hev : ∀ᶠ ω : ℝ in Filter.cocompact ℝ,
        (‖((ω : ℂ) * Complex.I) • G.resolvent ((ω : ℂ) * Complex.I)‖ : EReal) ≤ (C : EReal) := by
      rw [Filter.hasBasis_cocompact.eventually_iff]
      refine ⟨Set.Icc (-R_cut) R_cut, isCompact_Icc, fun ω hω ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hω_gt : R_cut < |ω| := by by_contra hle; push Not at hle; exact hω (abs_le.mp hle)
      have hω_pos : 0 < |ω| := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hω_gt)
      let μ : ℂ := (r : ℂ) - (ω : ℂ) * Complex.I
      have hμ_re : μ.re = r := by simp [μ]
      have hμ_im : μ.im = -ω := by simp [μ]
      have hμ_ne : μ ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        rw [hμ_im, Complex.zero_im, neg_eq_zero] at him
        subst him; simp at hω_pos
      have hμ_not_sec : μ ∉ Complex.closedSector θ' := by
        rw [Complex.mem_closedSector_iff]; rintro (h0 | harg)
        · exact hμ_ne h0
        · rcases le_or_gt r 0 with hr | hr
          · have hcos : 0 < Real.cos μ.arg := by
              rw [← Real.cos_abs]
              exact Real.cos_pos_of_mem_Ioo
                ⟨by linarith [abs_nonneg μ.arg, Real.pi_pos], harg.trans_lt hθ'_lt⟩
            have hre : 0 < μ.re := by
              rw [← Complex.norm_mul_cos_arg μ]; exact mul_pos (norm_pos_iff.mpr hμ_ne) hcos
            linarith [hμ_re]
          · have harg_lt : |μ.arg| < Real.pi / 2 :=
              Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rwa [hμ_re]))
            have htan_le : Real.tan |μ.arg| ≤ Real.tan θ' := Real.strictMonoOn_tan.monotoneOn
              ⟨by linarith [abs_nonneg μ.arg, Real.pi_pos], harg_lt⟩
              ⟨by linarith [Real.pi_pos], hθ'_lt⟩ harg
            have hsin_abs : |Real.sin μ.arg| = Real.sin |μ.arg| := by
              have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg μ.arg)
                (by linarith [Real.pi_pos, harg_lt])
              rcases le_or_gt 0 μ.arg with ha0 | ha0
              · rw [abs_of_nonneg ha0] at hsn ⊢; exact abs_of_nonneg hsn
              · rw [abs_of_neg ha0, Real.sin_neg] at hsn ⊢; exact abs_of_nonpos (by linarith)
            have htan_eq : Real.tan |μ.arg| = |ω| / r := by
              rw [Real.tan_eq_sin_div_cos, ← hsin_abs, Real.cos_abs,
                ← mul_div_mul_left _ _ (norm_pos_iff.mpr hμ_ne).ne',
                ← abs_norm μ, ← abs_mul, Complex.norm_mul_sin_arg, abs_norm,
                Complex.norm_mul_cos_arg, hμ_im, hμ_re, abs_neg]
            rw [htan_eq, div_le_iff₀ hr] at htan_le
            have hgt2 := lt_of_le_of_lt (le_max_right _ _) hω_gt
            rw [abs_of_pos hr] at hgt2; linarith
      have hC_μ := hC μ hμ_not_sec
      have hshift_eq : -μ + (r : ℂ) = (ω : ℂ) * Complex.I := by dsimp [μ]; ring
      have hres_eq : A₀.resolvent μ = -G.resolvent ((ω : ℂ) * Complex.I) := by
        dsimp only [A₀]
        have hshift_mem : -μ + (r : ℂ) ∈ G.resolventSet := by rw [hshift_eq]; exact h_imag ω
        rw [show μ = -(-μ) from (neg_neg μ).symm,
          LinearPMap.resolvent_neg (by
            rwa [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff]),
          TauCeti.LinearPMap.resolvent_subScalar hshift_mem, hshift_eq]
      rw [hres_eq, smul_neg, norm_neg, norm_smul] at hC_μ
      rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (by simpa [hμ_im] using Complex.abs_im_le_norm μ : |ω| ≤ ‖μ‖) (norm_nonneg _)).trans hC_μ
    exact (Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev).trans_lt (EReal.coe_lt_top C)
  · intro hlim
    let f : ℝ → ℝ := fun ω ↦ ‖((ω : ℂ) * Complex.I) • G.resolvent ((ω : ℂ) * Complex.I)‖
    obtain ⟨a, -, hev⟩ := exists_bound_outside_compact_of_limsup_lt_top hlim
    obtain ⟨sK, hsK_comp, hsK_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
    obtain ⟨R, hR⟩ := hsK_comp.isBounded.subset_closedBall (0 : ℝ)
    have hcont_f : Continuous f := by
      have hmap : Continuous (fun ω : ℝ ↦ (ω : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.mul continuous_const
      exact (hmap.smul (((LinearPMap.analyticOnNhd_resolvent G).continuousOn).comp_continuous hmap
        h_imag)).norm
    let R₁ : ℝ := max R 1
    obtain ⟨C_in, hC_in⟩ :=
      (isCompact_Icc (a := -R₁) (b := R₁)).exists_bound_of_continuousOn hcont_f.continuousOn
    let K : ℝ := max (max C_in a) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hf_le : ∀ ω : ℝ, |ω| * ‖G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := fun ω ↦ by
      have hfeq : |ω| * ‖G.resolvent ((ω : ℂ) * Complex.I)‖ = f ω := by
        dsimp only [f]
        rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [hfeq]
      by_cases hω : ω ∈ Set.Icc (-R₁) R₁
      · have h1 := hC_in ω hω; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans ((le_max_left C_in a).trans (le_max_left _ 1))
      · have hnot : ω ∉ sK := fun hm ↦ hω <| by
          have hb0 := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb0
          exact ⟨by linarith [le_max_left R 1], by linarith [le_max_left R 1]⟩
        exact (hsK_out hnot).trans ((le_max_right C_in a).trans (le_max_left _ 1))
    let M' : ℝ := (1 + 2 * K) * M; have hM1 : 1 ≤ M := hb.one_le
    have hM'_pos : 0 < M' := by dsimp only [M']; positivity
    have hbound_half : ∀ z : ℂ, (0 : ℝ) < z.re → ‖z • G.resolvent z‖ ≤ M' := fun z hz ↦ by
      let ω : ℝ := z.im; rw [norm_smul]
      by_cases hsmall : z.re < |ω| / (2 * K)
      · have hω_pos : 0 < |ω| := by
          by_contra hle; push Not at hle
          rw [le_antisymm hle (abs_nonneg ω), zero_div] at hsmall; linarith
        let lam : ℂ := (ω : ℂ) * Complex.I
        have hsub : ‖z - lam‖ = z.re := by
          rw [show z - lam = (z.re : ℂ) by apply Complex.ext <;> simp [lam, ω],
            Complex.norm_real, Real.norm_of_nonneg hz.le]
        have hRlam : ‖G.resolvent lam‖ ≤ K / |ω| := (le_div_iff₀' hω_pos).mpr (hf_le ω)
        have hq_lt : ‖z - lam‖ * ‖G.resolvent lam‖ < 1 / 2 := by
          rw [hsub]
          calc z.re * ‖G.resolvent lam‖
              ≤ z.re * (K / |ω|) := mul_le_mul_of_nonneg_left hRlam hz.le
            _ < (|ω| / (2 * K)) * (K / |ω|) :=
                mul_lt_mul_of_pos_right hsmall (div_pos hK_pos hω_pos)
            _ = 1 / 2 := by field_simp [hK_pos.ne', hω_pos.ne']
        have hneum :=
          LinearPMap.norm_resolvent_sub_sum_le (h_imag ω) (hq_lt.trans (by norm_num)) 0
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, _root_.pow_zero,
          mul_one] at hneum
        have hRz : ‖G.resolvent z‖ ≤ 2 * K / |ω| := by
          calc ‖G.resolvent z‖ ≤ (K / |ω|) / (1 / 2) :=
                hneum.trans (div_le_div₀ (by positivity) hRlam (by norm_num) (by linarith))
            _ = 2 * K / |ω| := by ring
        have hnorm_z : ‖z‖ ≤ (1 / (2 * K) + 1) * |ω| := by
          have htri := Complex.norm_le_abs_re_add_abs_im z; rw [abs_of_pos hz] at htri
          have h1 : z.re ≤ 1 / (2 * K) * |ω| := by simpa only [one_div_mul_eq_div] using hsmall.le
          dsimp only [ω] at h1 ⊢; linarith
        calc ‖z‖ * ‖G.resolvent z‖ ≤ ((1 / (2 * K) + 1) * |ω|) * (2 * K / |ω|) :=
              mul_le_mul hnorm_z hRz (norm_nonneg _) (by positivity)
          _ = (1 + 2 * K) * 1 := by field_simp [hK_pos.ne', hω_pos.ne']
          _ ≤ M' := mul_le_mul_of_nonneg_left hM1 (by positivity)
      · push Not at hsmall
        have hω_le : |ω| ≤ 2 * K * z.re := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hsmall; linarith
        have hnorm_z : ‖z‖ ≤ (1 + 2 * K) * z.re := by
          have htri := Complex.norm_le_abs_re_add_abs_im z; rw [abs_of_pos hz] at htri
          dsimp only [ω] at hω_le; linarith
        have hhy : ‖G.resolvent z‖ ≤ M / z.re := by
          simpa only [sub_zero] using S.norm_resolvent_complexGenerator_le hS hb hz
        calc ‖z‖ * ‖G.resolvent z‖ ≤ ((1 + 2 * K) * z.re) * (M / z.re) :=
              mul_le_mul hnorm_z hhy (norm_nonneg _) (by positivity)
          _ = M' := by dsimp only [M']; field_simp [hz.ne']
    rw [isAnalyticSemigroup_iff_exists_isSectorialOfAngle]
    refine ⟨1, Real.pi / 2 - Real.arctan (1 / (2 * M')),
      ⟨by linarith [Real.arctan_lt_pi_div_two (1 / (2 * M'))],
        by linarith [Real.arctan_pos.mpr (by positivity : (0 : ℝ) < 1 / (2 * M'))]⟩,
      LinearPMap.isSectorialOfAngle_neg_subScalar_of_re_gt (r₀ := 0) (r' := 1)
        (by rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS)
        zero_lt_one zero_le_one hM'_pos
        (S.setOf_lt_re_subset_resolventSet_complexGenerator hS hb) hbound_half⟩

end LiuZhengAnalytic

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-- **Taylor's Gevrey Semigroup Theorem for Contraction Semigroups (explicit bound form)**. -/
theorem isGevreySemigroup_of_resolvent_rpow_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {η R₀ K₀ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR₀ : 0 < R₀) (hK₀ : 0 < K₀)
    (hmem : ∀ ω : ℝ, R₀ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈
        LinearPMap.resolventSet (S.toStronglyContinuousSemigroup.complexGenerator hS))
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      |ω| ^ η *
        ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
          ((ω : ℂ) * Complex.I)‖ ≤ K₀)
    {s : ℝ} (hs : 1 / η < s) :
    S.toStronglyContinuousSemigroup.IsGevreySemigroup s :=
  S.toStronglyContinuousSemigroup.isGevreySemigroup_of_resolvent_rpow_imag hS
    S.hasGrowthBound hη0 hη1 hR₀ hK₀ hmem hbound hs

/-- **Taylor's Gevrey Semigroup Theorem for Contraction Semigroups (`limsup` form)**. -/
theorem isGevreySemigroup_of_limsup_rpow_resolvent_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hmem : ∀ᶠ ω : ℝ in Filter.cocompact ℝ,
      ((ω : ℂ) * Complex.I) ∈
        LinearPMap.resolventSet (S.toStronglyContinuousSemigroup.complexGenerator hS))
    (hlim : Filter.limsup (fun ω : ℝ ↦
      ((|ω| ^ η *
        ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
          ((ω : ℂ) * Complex.I)‖ : ℝ) : EReal))
      (Filter.cocompact ℝ) < ⊤)
    {s : ℝ} (hs : 1 / η < s) :
    S.toStronglyContinuousSemigroup.IsGevreySemigroup s :=
  S.toStronglyContinuousSemigroup.isGevreySemigroup_of_limsup_rpow_resolvent_imag hS
    S.hasGrowthBound hη0 hη1 hmem hlim hs

/-- **Liu–Zheng Analytic Semigroup Characterization for Contraction Semigroups**. -/
theorem isAnalyticSemigroup_iff_limsup_smul_resolvent_imag
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ ω : ℝ,
      ((ω : ℂ) * Complex.I) ∈
        LinearPMap.resolventSet (S.toStronglyContinuousSemigroup.complexGenerator hS)) :
    S.toStronglyContinuousSemigroup.IsAnalyticSemigroup hS ↔
      Filter.limsup (fun ω : ℝ ↦
        (‖((ω : ℂ) * Complex.I) •
          LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
            ((ω : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) < ⊤ :=
  S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_limsup_smul_resolvent_imag hS
    S.hasGrowthBound h_imag

end TauCeti.Semigroups.ContractionSemigroup

end
