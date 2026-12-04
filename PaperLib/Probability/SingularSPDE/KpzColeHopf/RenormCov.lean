module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WienerPathLaw
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.FeynmanKac
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mollifier Autocorrelation and Periodized Covariance Identity

This module develops the autocorrelation kernel of a 1D parabolic mollifier and proves its exact
periodized $L^2(\mathbb{R} \times \mathbb{T}^1)$ covariance identity:

* `ProbabilityTheory.KpzColeHopf.integral_periodized_eq_real`: gluing a periodized sum of a
  continuous compactly supported function on $\mathbb{R}$ over $\mathbb{T}^1$ recovers its
  Lebesgue integral on $\mathbb{R}$.
* `ProbabilityTheory.KpzColeHopf.mollCov`: the autocorrelation kernel
  $K(\tau, y) = \int \rho(a, b)\,\rho(a - \tau, b - y)\,\mathrm{d}a\,\mathrm{d}b$.
* `ProbabilityTheory.KpzColeHopf.integral_torusPeriodizedKernel_mul`: exact inner product identity
  $\langle \rho_\varepsilon^{\mathrm{per}}(t - u - \cdot, x_1 - \cdot),
  \rho_\varepsilon^{\mathrm{per}}(t - v - \cdot, x_2 - \cdot) \rangle_{L^2}
  = K_\varepsilon^{\mathrm{per}}(u - v, x_1 - x_2)$.
* `ProbabilityTheory.KpzColeHopf.integral_abs_torusPeriodizedKernel_mollCov_le` and
  `exists_mollCov_support_bound`: $\varepsilon$-uniform $L^1$ and support/supremum bounds.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section Helpers

private lemma integral_finOne_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 1 → ℝ) → E) :
    ∫ y : Fin 1 → ℝ, f y = ∫ r : ℝ, f (fun _ ↦ r) := by
  have hrew : f = fun y : Fin 1 → ℝ ↦ (fun r : ℝ ↦ f (fun _ ↦ r)) (y 0) :=
    funext fun y ↦ congrArg f (funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)
  conv_lhs => rw [hrew]
  exact (MeasureTheory.measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).integral_comp'
    (g := fun r : ℝ ↦ f (fun _ ↦ r))

private lemma torusLift_torusQuotient_sub_floor (r : ℝ) :
    torusLift (torusQuotient 1 fun _ ↦ r) 0 = r - (⌊r⌋ : ℝ) := by
  have hq : ((r - (⌊r⌋ : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
    have hfl : ((⌊r⌋ : ℝ) : AddCircle (1 : ℝ)) = (⌊r⌋ : ℤ) • ((1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one]
    rw [QuotientAddGroup.mk_sub, hfl, AddCircle.coe_period, smul_zero, sub_zero]
  have hmem : r - (⌊r⌋ : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  rw [torusLift_apply, torusQuotient_apply, ← hq, AddCircle.equivIco_coe_eq hmem]

private lemma abs_torusLift_le_one (x : UnitAddTorus (Fin 1)) : |torusLift x 0| ≤ 1 := by
  rw [torusLift_apply]
  have hl := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2
  exact abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩

private lemma tsum_periodized_torusQuotient (g : ℝ → ℝ) (y : Fin 1 → ℝ) :
    (∑' k : ℤ, g (torusLift (torusQuotient 1 y) 0 + (k : ℝ))) =
      ∑' k : ℤ, g (y 0 + (k : ℝ)) := by
  have hlift : torusLift (torusQuotient 1 y) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
    conv_lhs => rw [hy]
    exact torusLift_torusQuotient_sub_floor (y 0)
  have hcongr : (fun k : ℤ ↦ g (torusLift (torusQuotient 1 y) 0 + (k : ℝ))) =
      fun k ↦ g (y 0 + ((k - ⌊y 0⌋ : ℤ) : ℝ)) := funext fun k ↦ by
    rw [hlift, Int.cast_sub]; ring_nf
  rw [hcongr]
  exact (Equiv.subRight ⌊y 0⌋).tsum_eq fun k : ℤ ↦ g (y 0 + (k : ℝ))

private lemma continuous_periodized_tsum {g : ℝ → ℝ} (hg_c : Continuous g)
    {R : ℝ} (hg_zero : ∀ r : ℝ, R < |r| → g r = 0) :
    Continuous fun x : UnitAddTorus (Fin 1) ↦ ∑' k : ℤ, g (torusLift x 0 + (k : ℝ)) := by
  refine (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr ?_
  rw [continuous_iff_continuousAt]
  intro y₀
  let K : ℕ := Nat.ceil (max 0 R + |y₀ 0| + 1) + 2
  let B : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsum_c : Continuous fun y : Fin 1 → ℝ ↦ ∑ k ∈ B, g (y 0 + (k : ℝ)) :=
    continuous_finsetSum B fun k _ ↦ hg_c.comp ((continuous_apply 0).add continuous_const)
  refine hsum_c.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
  change (∑ k ∈ B, g (y 0 + (k : ℝ))) =
    ∑' k : ℤ, g (torusLift (torusQuotient 1 y) 0 + (k : ℝ))
  rw [tsum_periodized_torusQuotient]
  symm
  refine tsum_eq_sum fun k hk ↦ hg_zero _ ?_
  have hy_bd : |y 0| ≤ |y₀ 0| + 1 := by
    have hd : |y 0 - y₀ 0| < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y - y₀) 0)).trans_lt hy
    linarith [abs_sub_abs_le_abs_sub (y 0) (y₀ 0)]
  simp only [B, Finset.mem_Icc, not_and_or, not_le] at hk
  have habs : (K : ℝ) < |(k : ℝ)| := by
    rcases hk with h1 | h2
    · rw [abs_of_neg (by exact_mod_cast (by omega : k < 0))]
      exact_mod_cast (by omega : (K : ℤ) < -k)
    · rw [abs_of_pos (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast h2
  have hK : max 0 R + |y₀ 0| + 1 ≤ (K : ℝ) := by
    have : max 0 R + |y₀ 0| + 1 ≤ (Nat.ceil (max 0 R + |y₀ 0| + 1) : ℝ) := Nat.le_ceil _
    have hcast : (K : ℝ) = (Nat.ceil (max 0 R + |y₀ 0| + 1) : ℝ) + 2 := by simp [K]
    linarith
  have htri := abs_sub_abs_le_abs_add (k : ℝ) (y 0); rw [add_comm] at htri
  linarith [le_max_right (0 : ℝ) R]

private lemma continuous_parabolicRescale {K : ℝ × (Fin 1 → ℝ) → ℝ} (hKc : Continuous K) (ε : ℝ) :
    Continuous (parabolicRescale 1 K ε) := by
  by_cases hε : 0 < ε
  · have heq : parabolicRescale 1 K ε = fun tx ↦ (ε ^ 3)⁻¹ * K (tx.1 / ε ^ 2, ε⁻¹ • tx.2) :=
      funext fun tx ↦ by simp [parabolicRescale_of_pos _ hε]
    rw [heq]
    exact continuous_const.mul (hKc.comp ((continuous_fst.div_const _).prodMk
      (continuous_snd.const_smul ε⁻¹)))
  · have heq : parabolicRescale 1 K ε = 0 := funext fun tx ↦ by simp [parabolicRescale, hε]
    rw [heq]; exact continuous_const

private lemma abs_gt_of_not_mem_Icc {K : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(K : ℤ)) (K : ℤ)) : (K : ℝ) < |(k : ℝ)| := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with h1 | h2
  · rw [abs_of_neg (by exact_mod_cast (by omega : k < 0))]
    exact_mod_cast (by omega : (K : ℤ) < -k)
  · rw [abs_of_pos (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast h2

end Helpers

section MollifierCovariance

/-- Gluing a periodized sum of a continuous compactly supported function on $\mathbb{R}$ over
$\mathbb{T}^1$ recovers its full Lebesgue integral on $\mathbb{R}$. -/
public theorem integral_periodized_eq_real {g : ℝ → ℝ} (hg_c : Continuous g)
    (hg_cs : HasCompactSupport g) :
    ∫ x : UnitAddTorus (Fin 1), (∑' k : ℤ, g (torusLift x 0 + (k : ℝ))) = ∫ y : ℝ, g y := by
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ y : ℝ, max 0 R < |y| → g y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_right (0 : ℝ) R]
  let M : ℕ := Nat.ceil (max 0 R) + 1
  have hM_gt : max 0 R < (M : ℝ) := by
    have : max 0 R ≤ (Nat.ceil (max 0 R) : ℝ) := Nat.le_ceil _
    have hcast : (M : ℝ) = (Nat.ceil (max 0 R) : ℝ) + 1 := by simp [M]
    linarith
  let S : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) (M : ℤ)
  have htsum_eq : ∀ y ∈ Ioc (0 : ℝ) 1,
      (∑' k : ℤ, g (torusLift (torusQuotient 1 fun _ ↦ y) 0 + (k : ℝ))) =
        ∑ k ∈ S, g (y + (k : ℝ)) := fun y hy ↦ by
    rw [tsum_periodized_torusQuotient]
    refine tsum_eq_sum fun k hk ↦ hzero _ ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -(M : ℝ) - 2 := by exact_mod_cast (by omega : k ≤ -(M : ℤ) - 2)
      have habs : (M : ℝ) < |y + (k : ℝ)| := by
        rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
      exact hM_gt.trans habs
    · have hk_ge : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (M : ℤ) + 1 ≤ k)
      have habs : (M : ℝ) < |y + (k : ℝ)| := by
        rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
      exact hM_gt.trans habs
  rw [integral_torus1D_eq_Ioc _ 0, zero_add, setIntegral_congr_fun measurableSet_Ioc htsum_eq,
    integral_finsetSum S (f := fun k y ↦ g (y + (k : ℝ))) fun k _ ↦
      (hg_c.comp (continuous_id.add continuous_const)).integrableOn_Ioc]
  have hpiece : ∀ k : ℤ, ∫ y in Ioc (0 : ℝ) 1, g (y + (k : ℝ)) =
      ∫ z in Ioc (k : ℝ) ((k : ℝ) + 1), g z := fun k ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right g (k : ℝ),
      zero_add, add_comm (1 : ℝ) (k : ℝ),
      intervalIntegral.integral_of_le (by linarith)]
  simp_rw [hpiece]
  have hdisj : PairwiseDisjoint (S : Set ℤ) fun k : ℤ ↦ Ioc (k : ℝ) ((k : ℝ) + 1) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro z ⟨hi, hj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hj.2, hi.1]
  rw [← MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hdisj
    (fun k _ ↦ hg_c.integrableOn_Ioc)]
  have hunion : (⋃ k ∈ S, Ioc (k : ℝ) ((k : ℝ) + 1)) = Ioc (-(M : ℝ) - 1) ((M : ℝ) + 1) := by
    ext z; simp only [mem_iUnion, mem_Ioc, S, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hz1, hz2⟩
      have hk1' : -(M : ℝ) - 1 ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk2' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨⌈z⌉ - 1, ⟨?_, ?_⟩, ?_, ?_⟩
      · have hlt : (-(M : ℤ) - 1 : ℤ) < ⌈z⌉ := by rw [Int.lt_ceil]; exact_mod_cast hz1
        omega
      · have hle : ⌈z⌉ ≤ (M : ℤ) + 1 := Int.ceil_le.mpr (by exact_mod_cast hz2)
        omega
      · push_cast; linarith [Int.ceil_lt_add_one z]
      · push_cast; linarith [Int.le_ceil z]
  rw [hunion]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hzero z ?_
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hz
  rcases hz with h1 | h2
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Autocorrelation kernel $K(\tau, y) = \int_{\mathbb{R} \times \mathbb{R}}
\rho(a, b)\,\rho(a - \tau, b - y)\,\mathrm{d}a\,\mathrm{d}b$ of a 1D parabolic mollifier $\rho$. -/
public noncomputable def mollCov (ρ : ℝ × (Fin 1 → ℝ) → ℝ)
    (τy : ℝ × (Fin 1 → ℝ)) : ℝ :=
  ∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τy.1, z.2 - τy.2)

@[simp] public lemma mollCov_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (τy : ℝ × (Fin 1 → ℝ)) :
    mollCov ρ τy = ∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τy.1, z.2 - τy.2) := by rfl

private lemma integrable_mollCov_integrand {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (τ : ℝ) (y : Fin 1 → ℝ) :
    Integrable (fun z : ℝ × (Fin 1 → ℝ) ↦ ρ z * ρ (z.1 - τ, z.2 - y)) := by
  obtain ⟨C, hC⟩ := hρ.1.continuous.bounded_above_of_compact_support hρ.2.1
  refine (hρ.integrable.norm.const_mul C).mono'
    ((hρ.1.continuous.mul (hρ.1.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)))).aestronglyMeasurable)
    (.of_forall fun z ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

public lemma mollCov_continuous {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) :
    Continuous (mollCov ρ) := by
  obtain ⟨C, hC⟩ := hρ.1.continuous.bounded_above_of_compact_support hρ.2.1
  refine continuous_of_dominated
    (bound := fun z ↦ C * ‖ρ z‖)
    (fun τy ↦ ((hρ.1.continuous.mul (hρ.1.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)))).aestronglyMeasurable))
    (fun τy ↦ .of_forall fun z ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (hρ.integrable.norm.const_mul C)
    (.of_forall fun z ↦ continuous_const.mul (hρ.1.continuous.comp
      ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd))))

public lemma mollCov_hasCompactSupport {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) :
    HasCompactSupport (mollCov ρ) := by
  obtain ⟨R, hR⟩ := hρ.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin 1 → ℝ))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × (Fin 1 → ℝ))
    (2 * max 0 R)) fun τy hne ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  refine hne ?_
  have hzero : ∀ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τy.1, z.2 - τy.2) = 0 := fun z ↦ by
    by_cases hz : ‖z‖ ≤ max 0 R
    · have hsub : max 0 R < ‖(z.1 - τy.1, z.2 - τy.2)‖ := by
        have htri : ‖τy‖ ≤ ‖z‖ + ‖(z.1 - τy.1, z.2 - τy.2)‖ := by
          have : τy = z - (z.1 - τy.1, z.2 - τy.2) := by
            ext
            · simp
            · simp
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        linarith
      have h2 : ρ (z.1 - τy.1, z.2 - τy.2) = 0 := by
        by_contra hnz
        have hm := hR (subset_tsupport ρ hnz)
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        linarith [le_max_right (0 : ℝ) R]
      rw [h2, mul_zero]
    · have h1 : ρ z = 0 := by
        by_contra hnz
        have hm := hR (subset_tsupport ρ hnz)
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hz (hm.trans (le_max_right _ _))
      rw [h1, zero_mul]
  rw [mollCov_apply]
  simp_rw [hzero, integral_zero]

public lemma mollCov_neg {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    (τ : ℝ) (y : Fin 1 → ℝ) :
    mollCov ρ (-τ, -y) = mollCov ρ (τ, y) := by
  have h1 := integrable_mollCov_integrand hρ (-τ) (-y)
  have h2 := integrable_mollCov_integrand hρ τ y
  rw [mollCov_apply, mollCov_apply]
  change (∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - -τ, z.2 - -y) ∂(volume.prod volume)) =
    ∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τ, z.2 - y) ∂(volume.prod volume)
  rw [integral_prod _ h1, integral_prod _ h2]
  have hinner : ∀ a : ℝ, (∫ b : Fin 1 → ℝ, ρ (a, b) * ρ (a - -τ, b - -y)) =
      ∫ b : Fin 1 → ℝ, ρ (a + τ, b) * ρ (a, b - y) := fun a ↦ by
    rw [integral_finOne_eq, integral_finOne_eq]
    have hrew : (fun r : ℝ ↦ ρ (a, fun _ ↦ r) * ρ (a - -τ, (fun _ ↦ r) - -y)) =
        fun r ↦ (fun s : ℝ ↦ ρ (a + τ, fun _ ↦ s) * ρ (a, (fun _ ↦ s) - y)) (r + y 0) :=
      funext fun r ↦ by
        have h1' : (fun _ : Fin 1 ↦ r) - -y = fun _ ↦ r + y 0 := by
          ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
        have h2' : (fun _ : Fin 1 ↦ r + y 0) - y = fun _ ↦ r := by
          ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
        dsimp only
        rw [sub_neg_eq_add, h1', h2', mul_comm]
    rw [hrew]
    exact integral_add_right_eq_self
      (fun s : ℝ ↦ ρ (a + τ, fun _ ↦ s) * ρ (a, (fun _ ↦ s) - y)) (y 0)
  simp_rw [hinner]
  have houter : (fun a : ℝ ↦ ∫ b : Fin 1 → ℝ, ρ (a + τ, b) * ρ (a, b - y)) =
      fun a ↦ (fun a' : ℝ ↦ ∫ b : Fin 1 → ℝ, ρ (a', b) * ρ (a' - τ, b - y)) (a + τ) :=
    funext fun a ↦ by simp only [add_sub_cancel_right]
  rw [houter]
  exact integral_add_right_eq_self
    (fun a' : ℝ ↦ ∫ b : Fin 1 → ℝ, ρ (a', b) * ρ (a' - τ, b - y)) τ

public lemma mollCov_even_space {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (τ : ℝ) (y : Fin 1 → ℝ) :
    mollCov ρ (τ, -y) = mollCov ρ (τ, y) := by
  have hint := integrable_mollCov_integrand hρ.1 τ (-y)
  have hint' := integrable_mollCov_integrand hρ.1 τ y
  rw [mollCov_apply, mollCov_apply]
  change (∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τ, z.2 - -y) ∂(volume.prod volume)) =
    ∫ z : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τ, z.2 - y) ∂(volume.prod volume)
  rw [integral_prod _ hint, integral_prod _ hint']
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  rw [integral_finOne_eq, integral_finOne_eq]
  have hneg : (fun r : ℝ ↦ ρ (a, fun _ ↦ r) * ρ (a - τ, (fun _ ↦ r) - -y)) =
      fun r ↦ (fun s : ℝ ↦ ρ (a, fun _ ↦ s) * ρ (a - τ, (fun _ ↦ s) - y)) (-r) :=
    funext fun r ↦ by
      dsimp only
      have h1 : (fun _ : Fin 1 ↦ -r) = -(fun _ : Fin 1 ↦ r) := by ext; simp
      have h2 : (-(fun _ : Fin 1 ↦ r)) - y = -((fun _ : Fin 1 ↦ r) - -y) := by ext; simp; ring
      rw [h1, h2, hρ.2 a _, hρ.2 (a - τ) _]
  rw [hneg]
  exact integral_neg_eq_self (fun s : ℝ ↦ ρ (a, fun _ ↦ s) * ρ (a - τ, (fun _ ↦ s) - y)) volume

public lemma mollCov_even_time {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (τ : ℝ) (y : Fin 1 → ℝ) :
    mollCov ρ (-τ, y) = mollCov ρ (τ, y) := by
  rw [← mollCov_even_space hρ (-τ) y, mollCov_neg hρ.1]

private lemma integral_sub_left_prod {f : ℝ × (Fin 1 → ℝ) → ℝ} (hf : Integrable f volume)
    (z : ℝ × (Fin 1 → ℝ)) :
    ∫ w : ℝ × (Fin 1 → ℝ), f (z.1 - w.1, z.2 - w.2) = ∫ w : ℝ × (Fin 1 → ℝ), f w := by
  have hmp1 : MeasurePreserving (fun a : ℝ ↦ z.1 - a) volume volume :=
    Measure.measurePreserving_sub_left volume z.1
  have hmp2 : MeasurePreserving (fun b : Fin 1 → ℝ ↦ z.2 - b) volume volume :=
    Measure.measurePreserving_sub_left volume z.2
  have hmp : MeasurePreserving (fun w : ℝ × (Fin 1 → ℝ) ↦ (z.1 - w.1, z.2 - w.2))
      (volume.prod volume) (volume.prod volume) := hmp1.prod hmp2
  have hf' : Integrable f (volume.prod volume) := hf
  have hshift_int : Integrable (fun w : ℝ × (Fin 1 → ℝ) ↦ f (z.1 - w.1, z.2 - w.2))
      (volume.prod volume) := hmp.integrable_comp_of_integrable hf'
  change (∫ w : ℝ × (Fin 1 → ℝ), f (z.1 - w.1, z.2 - w.2) ∂(volume.prod volume)) =
    ∫ w : ℝ × (Fin 1 → ℝ), f w ∂(volume.prod volume)
  rw [integral_prod _ hshift_int, integral_prod _ hf']
  have hinner : ∀ a : ℝ, (∫ b : Fin 1 → ℝ, f (z.1 - a, z.2 - b)) =
      ∫ b : Fin 1 → ℝ, f (z.1 - a, b) := fun a ↦
    integral_sub_left_eq_self (fun b : Fin 1 → ℝ ↦ f (z.1 - a, b)) volume z.2
  simp_rw [hinner]
  exact integral_sub_left_eq_self (fun a : ℝ ↦ ∫ b : Fin 1 → ℝ, f (a, b)) volume z.1

private lemma integrable_mollCov_joint {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) :
    Integrable (fun p : (ℝ × (Fin 1 → ℝ)) × (ℝ × (Fin 1 → ℝ)) ↦
      |ρ p.2| * |ρ (p.2.1 - p.1.1, p.2.2 - p.1.2)|) := by
  have hc : Continuous fun p : (ℝ × (Fin 1 → ℝ)) × (ℝ × (Fin 1 → ℝ)) ↦
      |ρ p.2| * |ρ (p.2.1 - p.1.1, p.2.2 - p.1.2)| :=
    (hρ.1.continuous.comp continuous_snd).abs.mul
      (hρ.1.continuous.comp
        (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)))).abs
  change Integrable (fun p : (ℝ × (Fin 1 → ℝ)) × (ℝ × (Fin 1 → ℝ)) ↦
      |ρ p.2| * |ρ (p.2.1 - p.1.1, p.2.2 - p.1.2)|) (volume.prod volume)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  have hslice : ∀ z : ℝ × (Fin 1 → ℝ),
      Integrable (fun τy : ℝ × (Fin 1 → ℝ) ↦ |ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)|) := fun z ↦ by
    have hmp : MeasurePreserving (fun τy : ℝ × (Fin 1 → ℝ) ↦ (z.1 - τy.1, z.2 - τy.2))
        (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_sub_left volume z.1).prod
        (Measure.measurePreserving_sub_left volume z.2)
    have habs : Integrable (fun w : ℝ × (Fin 1 → ℝ) ↦ |ρ w|) (volume.prod volume) :=
      hρ.integrable.abs
    exact (hmp.integrable_comp_of_integrable habs).const_mul |ρ z|
  refine ⟨.of_forall hslice, ?_⟩
  have hnorm_eq : (fun z : ℝ × (Fin 1 → ℝ) ↦
      ∫ τy : ℝ × (Fin 1 → ℝ), ‖|ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)|‖) =
      fun z ↦ |ρ z| * ∫ w, |ρ w| := funext fun z ↦ by
    have hpos : ∀ τy : ℝ × (Fin 1 → ℝ),
        ‖|ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)|‖ = |ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)| :=
      fun _ ↦ Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    simp_rw [hpos, integral_const_mul]
    congr 1
    exact integral_sub_left_prod hρ.integrable.abs z
  change Integrable (fun z : ℝ × (Fin 1 → ℝ) ↦
      ∫ τy : ℝ × (Fin 1 → ℝ), ‖|ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)|‖) volume
  rw [hnorm_eq]
  exact hρ.integrable.abs.mul_const _

public lemma integral_mollCov {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) :
    ∫ τy : ℝ × (Fin 1 → ℝ), mollCov ρ τy = 1 := by
  have hint_prod : Integrable (fun p : (ℝ × (Fin 1 → ℝ)) × (ℝ × (Fin 1 → ℝ)) ↦
      ρ p.2 * ρ (p.2.1 - p.1.1, p.2.2 - p.1.2)) := by
    refine (integrable_mollCov_joint hρ).mono'
      (((hρ.1.continuous.comp continuous_snd).mul
        (hρ.1.continuous.comp
          (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_snd).sub
              (continuous_snd.comp continuous_fst))))).aestronglyMeasurable)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_mul])
  simp_rw [mollCov_apply]
  change (∫ τy : ℝ × (Fin 1 → ℝ), ∫ z : ℝ × (Fin 1 → ℝ),
      ρ z * ρ (z.1 - τy.1, z.2 - τy.2)) = 1
  rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  have hinner : ∀ z : ℝ × (Fin 1 → ℝ),
      ∫ τy : ℝ × (Fin 1 → ℝ), ρ z * ρ (z.1 - τy.1, z.2 - τy.2) = ρ z := fun z ↦ by
    rw [integral_const_mul, integral_sub_left_prod hρ.integrable z, hρ.2.2, mul_one]
  simp_rw [hinner]
  exact hρ.2.2

public lemma integral_abs_mollCov_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) :
    ∫ τy : ℝ × (Fin 1 → ℝ), |mollCov ρ τy| ≤ (∫ z : ℝ × (Fin 1 → ℝ), |ρ z|) ^ 2 := by
  have hint_abs := integrable_mollCov_joint hρ
  have hpt : ∀ τy : ℝ × (Fin 1 → ℝ), |mollCov ρ τy| ≤
      ∫ z : ℝ × (Fin 1 → ℝ), |ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)| := fun τy ↦ by
    rw [mollCov_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    hint_abs.integral_prod_left (.of_forall hpt)).trans_eq ?_
  rw [← integral_prod _ hint_abs, integral_prod_symm _ hint_abs]
  have hinner : ∀ z : ℝ × (Fin 1 → ℝ),
      ∫ τy : ℝ × (Fin 1 → ℝ), |ρ z| * |ρ (z.1 - τy.1, z.2 - τy.2)| =
        |ρ z| * ∫ w : ℝ × (Fin 1 → ℝ), |ρ w| := fun z ↦ by
    rw [integral_const_mul, integral_sub_left_prod hρ.integrable.abs z]
  simp_rw [hinner, integral_mul_const, sq]

public lemma torusPeriodizedKernel_even_space {K : ℝ × (Fin 1 → ℝ) → ℝ}
    (hK : ∀ t y, K (t, -y) = K (t, y)) (ε : ℝ) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    torusPeriodizedKernel 1 K ε (t, -x) = torusPeriodizedKernel 1 K ε (t, x) := by
  have hx : x = torusQuotient 1 (torusLift x) := (torusQuotient_torusLift x).symm
  have hnx : -x = torusQuotient 1 (-torusLift x) := by
    rw [hx]; ext i; simp [torusQuotient_apply]
  rw [hnx, torusPeriodizedKernel_torusQuotient]
  conv_rhs => rw [hx, torusPeriodizedKernel_torusQuotient]
  have hcongr : (fun k : Fin 1 → ℤ ↦
      parabolicRescale 1 K ε (t, -torusLift x + fun i ↦ (k i : ℝ))) =
      fun k ↦ parabolicRescale 1 K ε (t, torusLift x + fun i ↦ ((-k) i : ℝ)) := funext fun k ↦ by
    by_cases hε : 0 < ε
    · simp only [parabolicRescale_of_pos _ hε]
      congr 1
      rw [← hK]
      congr 2; ext i
      change -(ε⁻¹ * (-torusLift x i + (k i : ℝ))) = ε⁻¹ * (torusLift x i + ((-k) i : ℝ))
      simp only [Pi.neg_apply, Int.cast_neg]; ring
    · simp [parabolicRescale, hε]
  rw [hcongr]
  exact (Equiv.neg (Fin 1 → ℤ)).tsum_eq fun k ↦
    parabolicRescale 1 K ε (t, torusLift x + fun i ↦ (k i : ℝ))

public lemma continuous_torusPeriodizedKernel_of_continuous {K : ℝ × (Fin 1 → ℝ) → ℝ}
    (hKc : Continuous K) (hKcs : HasCompactSupport K) (ε : ℝ) :
    Continuous (torusPeriodizedKernel 1 K ε) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
  refine hq.isQuotientMap.continuous_iff.mpr ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  obtain ⟨R, hR⟩ :=
    (parabolicRescale_hasCompactSupport hKcs ε).isCompact.isBounded.subset_closedBall 0
  let M : ℕ := Nat.ceil (max 0 R + ‖y₀‖) + 1
  let S : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hres_c := continuous_parabolicRescale hKc ε
  have hsum_c : Continuous fun w : ℝ × (Fin 1 → ℝ) ↦
      ∑ k ∈ S, parabolicRescale 1 K ε (w.1, w.2 + fun i ↦ (k i : ℝ)) :=
    continuous_finsetSum S fun k _ ↦ hres_c.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  refine hsum_c.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (t₀, y₀) zero_lt_one] with ⟨t, y⟩ hty
  change (∑ k ∈ S, parabolicRescale 1 K ε (t, y + fun i ↦ (k i : ℝ))) =
    torusPeriodizedKernel 1 K ε (t, torusQuotient 1 y)
  rw [torusPeriodizedKernel_torusQuotient]
  symm
  refine tsum_eq_sum fun k hk ↦ ?_
  by_contra hne
  have hmem := hR (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hy : ‖y - y₀‖ < 1 := (le_max_right _ _).trans_lt
    (by simpa [Prod.dist_eq, dist_eq_norm] using hty)
  have hyn : ‖y‖ ≤ ‖y₀‖ + 1 := by linarith [norm_sub_norm_le y y₀]
  refine hk (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
  have hi : |y i + (k i : ℝ)| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y + fun j ↦ (k j : ℝ)) i)).trans
      ((le_max_right _ _).trans hmem)
  have hyi : |y i| ≤ ‖y₀‖ + 1 :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y i)).trans hyn
  have htri := abs_sub_abs_le_abs_add (k i : ℝ) (y i); rw [add_comm] at htri
  have hceil : max 0 R + ‖y₀‖ ≤ (Nat.ceil (max 0 R + ‖y₀‖) : ℝ) := Nat.le_ceil _
  have hM : (M : ℝ) = (Nat.ceil (max 0 R + ‖y₀‖) : ℝ) + 1 := by simp [M]
  have hkabs : |(k i : ℝ)| ≤ (M : ℝ) := by linarith [le_max_right (0 : ℝ) R]
  exact ⟨by exact_mod_cast (abs_le.mp hkabs).1, by exact_mod_cast (abs_le.mp hkabs).2⟩

/-- Compact time-support vanishing for any periodized compactly supported kernel. -/
public lemma exists_time_support_torusPeriodizedKernel {K : ℝ × (Fin 1 → ℝ) → ℝ}
    (hKcs : HasCompactSupport K) (ε : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ τ : ℝ, R < |τ| → ∀ x : UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 K ε (τ, x) = 0 := by
  obtain ⟨R₀, hR₀⟩ :=
    (parabolicRescale_hasCompactSupport hKcs ε).isCompact.isBounded.subset_closedBall 0
  refine ⟨max 0 R₀, le_max_left _ _, fun τ hτ x ↦ ?_⟩
  rw [torusPeriodizedKernel_apply]
  have h0 : ∀ k : Fin 1 → ℤ, parabolicRescale 1 K ε (τ, torusLift x + fun i ↦ (k i : ℝ)) = 0 := by
    intro k
    by_contra hne
    have hmem := hR₀ (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |τ| ≤ R₀ := ((Real.norm_eq_abs _).symm.trans_le (le_max_left _ _)).trans hmem
    linarith [le_max_right (0 : ℝ) R₀]
  simp_rw [h0, tsum_zero]

/-- Global uniform bound for any continuous compactly supported periodized kernel. -/
public lemma exists_bound_torusPeriodizedKernel {K : ℝ × (Fin 1 → ℝ) → ℝ}
    (hKc : Continuous K) (hKcs : HasCompactSupport K) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × UnitAddTorus (Fin 1), ‖torusPeriodizedKernel 1 K ε z‖ ≤ C := by
  obtain ⟨R, hR_nn, hR⟩ := exists_time_support_torusPeriodizedKernel hKcs ε
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hKc hKcs ε
  have hcomp : IsCompact (Icc (-(R + 1)) (R + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hper_c.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun z ↦ ?_⟩
  by_cases hz : |z.1| ≤ R + 1
  · exact (hC z ⟨abs_le.mp hz, mem_univ _⟩).trans (le_max_right _ _)
  · rw [hR z.1 (by linarith) z.2, norm_zero]; exact le_max_left _ _

/-- **Periodized mollifier covariance identity**: the $L^2(\mathbb{R} \times \mathbb{T}^1)$ inner
product of two shifted periodized mollifier kernels equals the periodized autocorrelation kernel
`torusPeriodizedKernel 1 (mollCov ρ) ε`. -/
public theorem integral_torusPeriodizedKernel_mul {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) (t u v : ℝ)
    (x₁ x₂ : UnitAddTorus (Fin 1)) :
    ∫ z : ℝ × UnitAddTorus (Fin 1),
        torusPeriodizedKernel 1 ρ ε (t - u - z.1, x₁ - z.2) *
        torusPeriodizedKernel 1 ρ ε (t - v - z.1, x₂ - z.2) ∂torusSpaceTimeMeasure 1 =
      torusPeriodizedKernel 1 (mollCov ρ) ε (u - v, x₁ - x₂) := by
  have hρ_cont : Continuous (torusPeriodizedKernel 1 ρ ε) :=
    continuous_torusPeriodizedKernel_of_continuous hρ.1.1.continuous hρ.1.2.1 ε
  obtain ⟨Rρ, hRρ⟩ :=
    (parabolicRescale_hasCompactSupport hρ.1.2.1 ε).isCompact.isBounded.subset_closedBall 0
  have hres_c := continuous_parabolicRescale hρ.1.1.continuous ε
  have hres_zero_t : ∀ s : ℝ, ∀ y : Fin 1 → ℝ, max 0 Rρ < |s| →
      parabolicRescale 1 ρ ε (s, y) = 0 := fun s y hs ↦ by
    by_contra hne
    have hmem := hRρ (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |s| ≤ Rρ := ((Real.norm_eq_abs _).symm.trans_le (le_max_left _ _)).trans hmem
    linarith [le_max_right (0 : ℝ) Rρ]
  have hres_zero : ∀ s b : ℝ, max 0 Rρ < |b| →
      parabolicRescale 1 ρ ε (s, fun _ ↦ b) = 0 := fun s b hb ↦ by
    by_contra hne
    have hmem := hRρ (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |b| ≤ Rρ :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (fun _ : Fin 1 ↦ b) 0)).trans
        ((le_max_right _ _).trans hmem)
    linarith [le_max_right (0 : ℝ) Rρ]
  have hker_zero : ∀ τ : ℝ, max 0 Rρ < |τ| → ∀ x : UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 ρ ε (τ, x) = 0 := fun τ hτ x ↦ by
    rw [torusPeriodizedKernel_apply]
    have h0 : ∀ k : Fin 1 → ℤ, parabolicRescale 1 ρ ε (τ, torusLift x + fun i ↦ (k i : ℝ)) = 0 :=
      fun k ↦ hres_zero_t τ _ hτ
    simp_rw [h0, tsum_zero]
  have hprod_int : Integrable (fun z : ℝ × UnitAddTorus (Fin 1) ↦
      torusPeriodizedKernel 1 ρ ε (t - u - z.1, x₁ - z.2) *
      torusPeriodizedKernel 1 ρ ε (t - v - z.1, x₂ - z.2))
      ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) := by
    have hcont : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦
        torusPeriodizedKernel 1 ρ ε (t - u - z.1, x₁ - z.2) *
        torusPeriodizedKernel 1 ρ ε (t - v - z.1, x₂ - z.2) :=
      (hρ_cont.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd))).mul
      (hρ_cont.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (t - u) (max 0 Rρ + 1)).prod isCompact_univ) fun z hz ↦ ?_)
    refine ⟨?_, mem_univ _⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
    by_contra hgt; push Not at hgt
    refine hz ?_
    dsimp only
    rw [hker_zero (t - u - z.1) (by linarith) (x₁ - z.2), zero_mul]
  change ∫ z : ℝ × UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 ρ ε (t - u - z.1, x₁ - z.2) *
      torusPeriodizedKernel 1 ρ ε (t - v - z.1, x₂ - z.2)
    ∂((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) = _
  rw [integral_prod _ hprod_int]
  -- Shift time `s ↦ t - u - s` and space `y ↦ y - x₁` using spatial evenness
  have htime_shift : (∫ s : ℝ, ∫ y : UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 ρ ε (t - u - s, x₁ - y) *
      torusPeriodizedKernel 1 ρ ε (t - v - s, x₂ - y)) =
      ∫ s : ℝ, ∫ y : UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 ρ ε (s, y) *
      torusPeriodizedKernel 1 ρ ε (s + (u - v), y + (x₁ - x₂)) := by
    let F : ℝ → ℝ := fun s' ↦ ∫ y : UnitAddTorus (Fin 1),
      torusPeriodizedKernel 1 ρ ε (s', y) *
      torusPeriodizedKernel 1 ρ ε (s' + (u - v), y + (x₁ - x₂))
    have h1 : (fun s : ℝ ↦ ∫ y : UnitAddTorus (Fin 1),
        torusPeriodizedKernel 1 ρ ε (t - u - s, x₁ - y) *
        torusPeriodizedKernel 1 ρ ε (t - v - s, x₂ - y)) =
        fun s ↦ F (t - u - s) := funext fun s ↦ by
      dsimp only [F]
      have hts : t - u - s + (u - v) = t - v - s := by ring
      rw [hts]
      have hsp : (fun y : UnitAddTorus (Fin 1) ↦
          torusPeriodizedKernel 1 ρ ε (t - u - s, x₁ - y) *
          torusPeriodizedKernel 1 ρ ε (t - v - s, x₂ - y)) =
          fun y ↦ (fun y' : UnitAddTorus (Fin 1) ↦
            torusPeriodizedKernel 1 ρ ε (t - u - s, y') *
            torusPeriodizedKernel 1 ρ ε (t - v - s, y' + (x₁ - x₂))) (y + -x₁) := funext fun y ↦ by
        rw [← torusPeriodizedKernel_even_space hρ.2 ε (t - u - s) (x₁ - y),
          ← torusPeriodizedKernel_even_space hρ.2 ε (t - v - s) (x₂ - y)]
        have ha1 : -(x₁ - y) = y + -x₁ := by abel
        have ha2 : -(x₂ - y) = y + -x₁ + (x₁ - x₂) := by abel
        rw [ha1, ha2]
      rw [hsp]
      exact integral_add_right_eq_self (fun y' : UnitAddTorus (Fin 1) ↦
        torusPeriodizedKernel 1 ρ ε (t - u - s, y') *
        torusPeriodizedKernel 1 ρ ε (t - v - s, y' + (x₁ - x₂))) (-x₁)
    rw [h1]
    exact integral_sub_left_eq_self F volume (t - u)
  rw [htime_shift]
  let w : Fin 1 → ℝ := torusLift (x₁ - x₂)
  let K : ℕ := Nat.ceil (max 0 Rρ) + 3
  let Bk : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let L : Finset ℤ := Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ))
  have hw_bd : |w 0| ≤ 1 := abs_torusLift_le_one (x₁ - x₂)
  have hK_gt : max 0 Rρ + 2 < (K : ℝ) := by
    have : max 0 Rρ ≤ (Nat.ceil (max 0 Rρ) : ℝ) := Nat.le_ceil _
    have hcast : (K : ℝ) = (Nat.ceil (max 0 Rρ) : ℝ) + 3 := by simp [K]
    linarith
  have hslice : ∀ s : ℝ,
      (∫ y : UnitAddTorus (Fin 1),
          torusPeriodizedKernel 1 ρ ε (s, y) *
          torusPeriodizedKernel 1 ρ ε (s + (u - v), y + (x₁ - x₂))) =
        ∑ l ∈ L, ∫ b : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ)) := fun s ↦ by
    have hpoint : ∀ y : UnitAddTorus (Fin 1),
        torusPeriodizedKernel 1 ρ ε (s, y) *
          torusPeriodizedKernel 1 ρ ε (s + (u - v), y + (x₁ - x₂)) =
        ∑ l ∈ L, ∑' k : ℤ, parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) *
          parabolicRescale 1 ρ ε (s + (u - v),
            fun _ ↦ torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ)) := fun y ↦ by
      have hyl : |torusLift y 0| ≤ 1 := abs_torusLift_le_one y
      have hy2 : y + (x₁ - x₂) = torusQuotient 1 (torusLift y + w) := by
        rw [torusQuotient_add, torusQuotient_torusLift, torusQuotient_torusLift]
      have hfac1 : torusPeriodizedKernel 1 ρ ε (s, y) =
          ∑ k ∈ Bk, parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) := by
        rw [torusPeriodizedKernel_apply, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
        have heq : (fun k : ℤ ↦ parabolicRescale 1 ρ ε
              (s, torusLift y + fun i ↦ ((Equiv.funUnique (Fin 1) ℤ).symm k i : ℝ))) =
            fun k : ℤ ↦ parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) :=
          funext fun k ↦ by
            congr 2; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
        rw [heq]
        refine tsum_eq_sum fun k hk ↦ hres_zero _ _ ?_
        have habs := abs_gt_of_not_mem_Icc hk
        have htri := abs_sub_abs_le_abs_add (k : ℝ) (torusLift y 0); rw [add_comm] at htri
        linarith
      have hfac2 : torusPeriodizedKernel 1 ρ ε (s + (u - v), y + (x₁ - x₂)) =
          ∑ m ∈ Bk, parabolicRescale 1 ρ ε
            (s + (u - v), fun _ ↦ torusLift y 0 + w 0 + (m : ℝ)) := by
        rw [hy2, torusPeriodizedKernel_torusQuotient, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
        have heq : (fun m : ℤ ↦ parabolicRescale 1 ρ ε
              (s + (u - v),
                (torusLift y + w) + fun i ↦ ((Equiv.funUnique (Fin 1) ℤ).symm m i : ℝ))) =
            fun m : ℤ ↦ parabolicRescale 1 ρ ε
              (s + (u - v), fun _ ↦ torusLift y 0 + w 0 + (m : ℝ)) :=
          funext fun m ↦ by
            congr 2; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
        rw [heq]
        refine tsum_eq_sum fun m hm ↦ hres_zero _ _ ?_
        have habs := abs_gt_of_not_mem_Icc hm
        have htri := abs_sub_abs_le_abs_add (m : ℝ) (torusLift y 0 + w 0)
        rw [add_comm (m : ℝ)] at htri
        have hbw : |torusLift y 0 + w 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        linarith
      rw [hfac1, hfac2, Finset.sum_mul_sum]
      have hrhs_tsum : ∀ l ∈ L, (∑' k : ℤ,
            parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) *
            parabolicRescale 1 ρ ε (s + (u - v),
              fun _ ↦ torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ))) =
          ∑ k ∈ Bk, parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) *
            parabolicRescale 1 ρ ε (s + (u - v),
              fun _ ↦ torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ)) := fun l _ ↦
        tsum_eq_sum fun k hk ↦ by
          have h0 : parabolicRescale 1 ρ ε (s, fun _ ↦ torusLift y 0 + (k : ℝ)) = 0 := by
            refine hres_zero _ _ ?_
            have habs := abs_gt_of_not_mem_Icc hk
            have htri := abs_sub_abs_le_abs_add (k : ℝ) (torusLift y 0); rw [add_comm] at htri
            linarith
          rw [h0, zero_mul]
      conv_rhs => rw [Finset.sum_congr rfl hrhs_tsum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      symm
      refine Finset.sum_bij_ne_zero (fun l _ _ ↦ k + l) (fun l _ hne ↦ ?_)
        (fun _ _ _ _ _ _ h ↦ by omega) (fun m hm hne ↦ ?_) (fun l _ _ ↦ ?_)
      · simp only [Bk, Finset.mem_Icc]
        have hnz : parabolicRescale 1 ρ ε (s + (u - v),
            fun _ ↦ torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ)) ≠ 0 := right_ne_zero_of_mul hne
        have hle : |torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ)| ≤ max 0 Rρ := by
          by_contra hgt; exact hnz (hres_zero _ _ (not_le.mp hgt))
        have htri := abs_sub_abs_le_abs_add ((k + l : ℤ) : ℝ) (torusLift y 0 + w 0)
        have hrew : ((k + l : ℤ) : ℝ) + (torusLift y 0 + w 0) =
            torusLift y 0 + (k : ℝ) + w 0 + (l : ℝ) := by push_cast; ring
        rw [hrew] at htri
        have hbw : |torusLift y 0 + w 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        have hkl := abs_le.mp (by linarith : |((k + l : ℤ) : ℝ)| ≤ (K : ℝ))
        exact ⟨by exact_mod_cast hkl.1, by exact_mod_cast hkl.2⟩
      · refine ⟨m - k, ?_, ?_, by omega⟩
        · simp only [L, Finset.mem_Icc]
          simp only [Bk, Finset.mem_Icc] at hk hm
          exact ⟨by omega, by omega⟩
        · convert hne using 4; ext _; push_cast; ring
      · congr 3; ext _; push_cast; ring
    simp_rw [hpoint]
    have hgl_props : ∀ l : ℤ, Continuous (fun b : ℝ ↦ parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ))) ∧
        (∀ b : ℝ, max 0 Rρ < |b| → parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ)) = 0) := fun l ↦
      ⟨(hres_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).mul
        (hres_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦
          (continuous_id.add continuous_const).add continuous_const))),
       fun b hb ↦ by rw [hres_zero s b hb, zero_mul]⟩
    rw [integral_finsetSum L fun l _ ↦
      (continuous_periodized_tsum (hgl_props l).1 (hgl_props l).2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun l _ ↦ integral_periodized_eq_real (hgl_props l).1
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max 0 Rρ + 1))
        fun b hb ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          by_contra hgt; push Not at hgt
          exact hb ((hgl_props l).2 b (by linarith)))
  simp_rw [hslice]
  -- Swap finite sum over `l ∈ L` with `∫ s : ℝ` and evaluate each term via parabolic rescaling
  have hterm_eval : ∀ l : ℤ,
      Integrable (fun s : ℝ ↦ ∫ b : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
        parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ))) volume ∧
      (∫ s : ℝ, ∫ b : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
        parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ))) =
      parabolicRescale 1 (mollCov ρ) ε (u - v, w + fun _ ↦ (l : ℝ)) := fun l ↦ by
    have hjoint_int : Integrable (fun p : ℝ × ℝ ↦
        parabolicRescale 1 ρ ε (p.1, fun _ ↦ p.2) *
        parabolicRescale 1 ρ ε (p.1 + (u - v), fun _ ↦ p.2 + w 0 + (l : ℝ))) := by
      have hc : Continuous fun p : ℝ × ℝ ↦
          parabolicRescale 1 ρ ε (p.1, fun _ ↦ p.2) *
          parabolicRescale 1 ρ ε (p.1 + (u - v), fun _ ↦ p.2 + w 0 + (l : ℝ)) :=
        (hres_c.comp (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))).mul
        (hres_c.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_pi fun _ ↦ (continuous_snd.add continuous_const).add continuous_const)))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall (0 : ℝ) (max 0 Rρ + 1)).prod
            (isCompact_closedBall (0 : ℝ) (max 0 Rρ + 1))) fun p hp ↦ ?_)
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra hgt; push Not at hgt
        exact hp (by dsimp only; rw [hres_zero_t p.1 _ (by linarith), zero_mul])
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra hgt; push Not at hgt
        exact hp (by dsimp only; rw [hres_zero p.1 p.2 (by linarith), zero_mul])
    refine ⟨hjoint_int.integral_prod_left, ?_⟩
    have hinner_scale : ∀ s : ℝ,
        (∫ b : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ))) =
        ε ^ (-5 : ℤ) * ∫ r : ℝ, ρ (s / ε ^ 2, fun _ ↦ r) *
          ρ ((s + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε) := fun s ↦ by
      have hscale := Measure.integral_comp_mul_left
        (fun b : ℝ ↦ parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ))) ε
      rw [abs_inv, abs_of_pos hε] at hscale
      have hmul : ∫ b : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ b) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ b + w 0 + (l : ℝ)) =
          ε * ∫ r : ℝ, parabolicRescale 1 ρ ε (s, fun _ ↦ ε * r) *
            parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ ε * r + w 0 + (l : ℝ)) := by
        rw [hscale, smul_eq_mul, mul_inv_cancel_left₀ hε.ne']
      rw [hmul]
      have hcongr : (fun r : ℝ ↦ parabolicRescale 1 ρ ε (s, fun _ ↦ ε * r) *
          parabolicRescale 1 ρ ε (s + (u - v), fun _ ↦ ε * r + w 0 + (l : ℝ))) =
          fun r ↦ (ε ^ 3)⁻¹ * (ε ^ 3)⁻¹ * (ρ (s / ε ^ 2, fun _ ↦ r) *
            ρ ((s + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε)) := funext fun r ↦ by
        simp only [parabolicRescale_of_pos _ hε]
        have h1 : ε⁻¹ • (fun _ : Fin 1 ↦ ε * r) = fun _ ↦ r := by
          ext _; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hε.ne']
        have h2 : ε⁻¹ • (fun _ : Fin 1 ↦ ε * r + w 0 + (l : ℝ)) =
            fun _ ↦ r + (w 0 + (l : ℝ)) / ε := by
          ext _; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hε.ne']; ring
        rw [h1, h2]; ring
      rw [hcongr, integral_const_mul, ← mul_assoc]
      congr 1; field_simp [hε.ne']
    simp_rw [hinner_scale, integral_const_mul]
    have houter := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ ∫ r : ℝ, ρ (s / ε ^ 2, fun _ ↦ r) *
        ρ ((s + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε)) (ε ^ 2)
    rw [abs_inv, abs_of_pos (sq_pos_of_pos hε)] at houter
    have hmul2 : (∫ s : ℝ, ∫ r : ℝ, ρ (s / ε ^ 2, fun _ ↦ r) *
        ρ ((s + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε)) =
        ε ^ 2 * ∫ a : ℝ, ∫ r : ℝ, ρ (a, fun _ ↦ r) *
          ρ (a - -(u - v) / ε ^ 2, fun _ ↦ r - -(w 0 + (l : ℝ)) / ε) := by
      have hmul2' : (∫ s : ℝ, ∫ r : ℝ, ρ (s / ε ^ 2, fun _ ↦ r) *
          ρ ((s + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε)) =
          ε ^ 2 * ∫ x : ℝ, ∫ r : ℝ, ρ (ε ^ 2 * x / ε ^ 2, fun _ ↦ r) *
            ρ ((ε ^ 2 * x + (u - v)) / ε ^ 2, fun _ ↦ r + (w 0 + (l : ℝ)) / ε) := by
        rw [houter, smul_eq_mul, mul_inv_cancel_left₀ (sq_pos_of_pos hε).ne']
      rw [hmul2']
      congr 1
      refine integral_congr_ae (.of_forall fun a ↦ integral_congr_ae (.of_forall fun r ↦ ?_))
      dsimp only
      have h1 : ε ^ 2 * a / ε ^ 2 = a := mul_div_cancel_left₀ a (sq_pos_of_pos hε).ne'
      have h2 : (ε ^ 2 * a + (u - v)) / ε ^ 2 = a - -(u - v) / ε ^ 2 := by
        field_simp [hε.ne']; ring
      have h3 : r + (w 0 + (l : ℝ)) / ε = r - -(w 0 + (l : ℝ)) / ε := by ring
      rw [h1, h2, h3]
    rw [hmul2, ← mul_assoc]
    have hcov_eq : (∫ a : ℝ, ∫ r : ℝ, ρ (a, fun _ ↦ r) *
        ρ (a - -(u - v) / ε ^ 2, fun _ ↦ r - -(w 0 + (l : ℝ)) / ε)) =
        mollCov ρ ((u - v) / ε ^ 2, ε⁻¹ • (w + fun _ ↦ (l : ℝ))) := by
      rw [← mollCov_neg hρ.1, mollCov_apply]
      have hint_cov := integrable_mollCov_integrand hρ.1 (-((u - v) / ε ^ 2))
        (-(ε⁻¹ • (w + fun _ ↦ (l : ℝ))))
      change _ = ∫ z : ℝ × (Fin 1 → ℝ),
        ρ z * ρ (z.1 - -((u - v) / ε ^ 2), z.2 - -(ε⁻¹ • (w + fun _ ↦ (l : ℝ))))
          ∂(volume.prod volume)
      rw [integral_prod _ hint_cov]
      refine integral_congr_ae (.of_forall fun a ↦ ?_)
      dsimp only
      rw [integral_finOne_eq]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      congr 2
      exact Prod.ext (by rw [neg_div]) (by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hε.ne'])
    rw [hcov_eq, parabolicRescale_of_pos _ hε]
    congr 1; field_simp [hε.ne']
  rw [integral_finsetSum L fun l _ ↦ (hterm_eval l).1]
  rw [Finset.sum_congr rfl fun l _ ↦ (hterm_eval l).2]
  rw [torusPeriodizedKernel_apply, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  have heq_tsum : (fun l : ℤ ↦ parabolicRescale 1 (mollCov ρ) ε
        (u - v, w + fun i ↦ ((Equiv.funUnique (Fin 1) ℤ).symm l i : ℝ))) =
      fun l : ℤ ↦ parabolicRescale 1 (mollCov ρ) ε (u - v, w + fun _ ↦ (l : ℝ)) :=
    funext fun l ↦ rfl
  rw [heq_tsum]
  symm
  refine tsum_eq_sum fun l hl ↦ ?_
  rw [parabolicRescale_of_pos _ hε]
  have hzero_cov : mollCov ρ ((u - v) / ε ^ 2, ε⁻¹ • (w + fun _ ↦ (l : ℝ))) = 0 := by
    rw [mollCov_apply]
    have hfun0 : ∀ z : ℝ × (Fin 1 → ℝ),
        ρ z * ρ (z.1 - (u - v) / ε ^ 2, z.2 - ε⁻¹ • (w + fun _ ↦ (l : ℝ))) = 0 := fun z ↦ by
      by_cases h1 : ρ z = 0
      · rw [h1, zero_mul]
      · have hz2 : |ε * z.2 0| ≤ max 0 Rρ := by
          by_contra hgt; push Not at hgt
          have h0 := hres_zero (ε ^ 2 * z.1) (ε * z.2 0) hgt
          rw [parabolicRescale_of_pos _ hε] at h0
          have hs1 : ε ^ 2 * z.1 / ε ^ 2 = z.1 := mul_div_cancel_left₀ _ (sq_pos_of_pos hε).ne'
          have hs2 : ε⁻¹ • (fun _ : Fin 1 ↦ ε * z.2 0) = z.2 := by
            ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
            simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hε.ne']
          rw [hs1, hs2] at h0
          exact h1 ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 3 hε.ne')))
        have h2 : ρ (z.1 - (u - v) / ε ^ 2, z.2 - ε⁻¹ • (w + fun _ ↦ (l : ℝ))) = 0 := by
          by_contra hnz
          have hz2' : |ε * z.2 0 - (w 0 + (l : ℝ))| ≤ max 0 Rρ := by
            by_contra hgt; push Not at hgt
            have h0 := hres_zero (ε ^ 2 * (z.1 - (u - v) / ε ^ 2))
              (ε * z.2 0 - (w 0 + (l : ℝ))) hgt
            rw [parabolicRescale_of_pos _ hε] at h0
            have hs1 : ε ^ 2 * (z.1 - (u - v) / ε ^ 2) / ε ^ 2 = z.1 - (u - v) / ε ^ 2 :=
              mul_div_cancel_left₀ _ (sq_pos_of_pos hε).ne'
            have hs2 : ε⁻¹ • (fun _ : Fin 1 ↦ ε * z.2 0 - (w 0 + (l : ℝ))) =
                z.2 - ε⁻¹ • (w + fun _ ↦ (l : ℝ)) := by
              ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
              simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
              field_simp [hε.ne']
            rw [hs1, hs2] at h0
            exact hnz ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 3 hε.ne')))
          have hwl : |w 0 + (l : ℝ)| ≤ 2 * max 0 Rρ := by
            have := abs_sub_le (ε * z.2 0) 0 (ε * z.2 0 - (w 0 + (l : ℝ)))
            have hrew : ε * z.2 0 - (ε * z.2 0 - (w 0 + (l : ℝ))) = w 0 + (l : ℝ) := by ring
            rw [hrew, sub_zero, zero_sub, abs_neg] at this
            linarith
          have hK_bd : 2 * (K : ℝ) < |(l : ℝ)| := by
            have hcast : L = Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ) := by
              simp [L, Nat.cast_mul]
            rw [hcast] at hl
            simpa [Nat.cast_mul] using abs_gt_of_not_mem_Icc hl
          have htri := abs_sub_abs_le_abs_add (l : ℝ) (w 0); rw [add_comm] at htri
          linarith
        rw [h2, mul_zero]
    simp_rw [hfun0, integral_zero]
  rw [hzero_cov, mul_zero]

/-- Uniform $L^1(\mathbb{R} \times \mathbb{T}^1)$ bound on the periodized autocorrelation kernel,
completely independent of $\varepsilon > 0$. -/
public theorem integral_abs_torusPeriodizedKernel_mollCov_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ × UnitAddTorus (Fin 1), |torusPeriodizedKernel 1 (mollCov ρ) ε z|
        ∂torusSpaceTimeMeasure 1 ≤
      (∫ z : ℝ × (Fin 1 → ℝ), |ρ z|) ^ 2 := by
  have hKc := mollCov_continuous hρ
  have hKcs := mollCov_hasCompactSupport hρ
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hKc hKcs ε
  have hres_c := continuous_parabolicRescale hKc ε
  have hres_cs := parabolicRescale_hasCompactSupport hKcs ε
  obtain ⟨R, hR⟩ := hres_cs.isCompact.isBounded.subset_closedBall 0
  have hres_zero_t : ∀ s : ℝ, ∀ y : Fin 1 → ℝ, max 0 R < |s| →
      parabolicRescale 1 (mollCov ρ) ε (s, y) = 0 := fun s y hs ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |s| ≤ R := ((Real.norm_eq_abs _).symm.trans_le (le_max_left _ _)).trans hmem
    linarith [le_max_right (0 : ℝ) R]
  have hres_zero_x : ∀ s b : ℝ, max 0 R < |b| →
      parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b) = 0 := fun s b hb ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |b| ≤ R := ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (fun _ : Fin 1 ↦ b) 0)).trans ((le_max_right _ _).trans hmem)
    linarith [le_max_right (0 : ℝ) R]
  have hint_lhs : Integrable (fun z : ℝ × UnitAddTorus (Fin 1) ↦
      |torusPeriodizedKernel 1 (mollCov ρ) ε z|)
      ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) := by
    refine hper_c.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : ℝ) (max 0 R + 1)).prod isCompact_univ)
        fun z hz ↦ ⟨?_, mem_univ _⟩)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hgt; push Not at hgt
    refine hz ?_; dsimp only; rw [torusPeriodizedKernel_apply, abs_eq_zero]
    have h0 : ∀ k : Fin 1 → ℤ,
        parabolicRescale 1 (mollCov ρ) ε (z.1, torusLift z.2 + fun i ↦ (k i : ℝ)) = 0 :=
      fun k ↦ hres_zero_t z.1 _ (by linarith)
    simp_rw [h0, tsum_zero]
  change ∫ z : ℝ × UnitAddTorus (Fin 1), |torusPeriodizedKernel 1 (mollCov ρ) ε z|
    ∂((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) ≤ _
  rw [integral_prod _ hint_lhs]
  have hslice_le : ∀ s : ℝ,
      (∫ y : UnitAddTorus (Fin 1), |torusPeriodizedKernel 1 (mollCov ρ) ε (s, y)|) ≤
        ∫ b : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)| := fun s ↦ by
    have hg_c : Continuous fun b : ℝ ↦ |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)| :=
      (hres_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).abs
    have hg_zero : ∀ b : ℝ, max 0 R < |b| →
        |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)| = 0 := fun b hb ↦ by
      rw [hres_zero_x s b hb, abs_zero]
    have hg_cs : HasCompactSupport fun b : ℝ ↦ |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)| :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max 0 R + 1))
        fun b hb ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          by_contra hgt; push Not at hgt; exact hb (hg_zero b (by linarith))
    rw [← integral_periodized_eq_real hg_c hg_cs]
    obtain ⟨S, hS⟩ := torusPeriodizedKernel_eq_sum_of_hasCompactSupport hKcs ε
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      ((continuous_periodized_tsum hg_c hg_zero).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hS (s, y)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let Sℤ : Finset ℤ := S.image fun f : Fin 1 → ℤ ↦ f 0
    have hsum_eq : ∑ k ∈ S, |parabolicRescale 1 (mollCov ρ) ε
          (s, torusLift y + fun i ↦ (k i : ℝ))| =
        ∑ k ∈ Sℤ, |parabolicRescale 1 (mollCov ρ) ε
          (s, fun _ ↦ torusLift y 0 + (k : ℝ))| := by
      dsimp only [Sℤ]
      rw [Finset.sum_image (fun a _ b _ hab ↦ funext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 3; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
    rw [hsum_eq]
    let K : ℕ := Nat.ceil (max 0 R) + 2
    refine Summable.sum_le_tsum Sℤ (fun _ _ ↦ abs_nonneg _)
      (summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) fun k hk ↦ hg_zero _ ?_)
    have hyl := abs_torusLift_le_one y
    have habs := abs_gt_of_not_mem_Icc hk
    have hceil : max 0 R ≤ (Nat.ceil (max 0 R) : ℝ) := Nat.le_ceil _
    have hK : (K : ℝ) = (Nat.ceil (max 0 R) : ℝ) + 2 := by simp [K]
    have htri := abs_sub_abs_le_abs_add (k : ℝ) (torusLift y 0); rw [add_comm] at htri
    linarith
  have hint_res : Integrable (fun z : ℝ × (Fin 1 → ℝ) ↦ |parabolicRescale 1 (mollCov ρ) ε z|) :=
    hres_c.abs.integrable_of_hasCompactSupport hres_cs.abs
  have hrhs_eq : (∫ s : ℝ, ∫ b : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)|) =
      ∫ z : ℝ × (Fin 1 → ℝ), |mollCov ρ z| := by
    have h1 : (∫ s : ℝ, ∫ b : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)|) =
        ∫ z : ℝ × (Fin 1 → ℝ), |parabolicRescale 1 (mollCov ρ) ε z| := by
      change _ = ∫ z : ℝ × (Fin 1 → ℝ), |parabolicRescale 1 (mollCov ρ) ε z| ∂(volume.prod volume)
      rw [integral_prod _ hint_res]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only
      exact (integral_finOne_eq fun y : Fin 1 → ℝ ↦
        |parabolicRescale 1 (mollCov ρ) ε (s, y)|).symm
    rw [h1]
    change (∫ z : ℝ × (Fin 1 → ℝ), |parabolicRescale 1 (mollCov ρ) ε z| ∂(volume.prod volume)) = _
    rw [integral_prod _ hint_res]
    have h2 : ∀ s : ℝ, (∫ y : Fin 1 → ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, y)|) =
        ε ^ (-2 : ℤ) * ∫ w : Fin 1 → ℝ, |mollCov ρ (s / ε ^ 2, w)| := fun s ↦ by
      rw [integral_finOne_eq, integral_finOne_eq]
      have hsc := Measure.integral_comp_mul_left
        (fun b : ℝ ↦ |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)|) ε
      rw [abs_inv, abs_of_pos hε] at hsc
      have hmul : ∫ b : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)| =
          ε * ∫ r : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ ε * r)| := by
        rw [hsc, smul_eq_mul, mul_inv_cancel_left₀ hε.ne']
      rw [hmul]
      have hcongr : (fun r : ℝ ↦ |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ ε * r)|) =
          fun r ↦ (ε ^ 3)⁻¹ * |mollCov ρ (s / ε ^ 2, fun _ ↦ r)| := funext fun r ↦ by
        rw [parabolicRescale_of_pos _ hε, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε 3))]
        congr 3
        exact Prod.ext rfl (by ext _; simp [inv_mul_cancel_left₀ hε.ne'])
      rw [hcongr, integral_const_mul, ← mul_assoc]
      congr 1; field_simp [hε.ne']
    simp_rw [h2, integral_const_mul]
    have hsc2 := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ ∫ w : Fin 1 → ℝ, |mollCov ρ (s / ε ^ 2, w)|) (ε ^ 2)
    rw [abs_inv, abs_of_pos (sq_pos_of_pos hε)] at hsc2
    have hmul2 : ∫ s : ℝ, (∫ w : Fin 1 → ℝ, |mollCov ρ (s / ε ^ 2, w)|) =
        ε ^ 2 * ∫ a : ℝ, ∫ w : Fin 1 → ℝ, |mollCov ρ (a, w)| := by
      have hmul2' : ∫ s : ℝ, (∫ w : Fin 1 → ℝ, |mollCov ρ (s / ε ^ 2, w)|) =
          ε ^ 2 * ∫ x : ℝ, ∫ w : Fin 1 → ℝ, |mollCov ρ (ε ^ 2 * x / ε ^ 2, w)| := by
        rw [hsc2, smul_eq_mul, mul_inv_cancel_left₀ (sq_pos_of_pos hε).ne']
      rw [hmul2']
      congr 1; refine integral_congr_ae (.of_forall fun a ↦ ?_)
      dsimp only
      rw [mul_div_cancel_left₀ a (sq_pos_of_pos hε).ne']
    have hcancel : ε ^ (-2 : ℤ) * ε ^ 2 = 1 := by field_simp [hε.ne']
    rw [hmul2, ← mul_assoc, hcancel, one_mul]
    exact (integral_prod _ (hKc.abs.integrable_of_hasCompactSupport hKcs.abs)).symm
  have hint_rhs_s : Integrable (fun s : ℝ ↦
      ∫ b : ℝ, |parabolicRescale 1 (mollCov ρ) ε (s, fun _ ↦ b)|) volume :=
    hint_res.integral_prod_left.congr (.of_forall fun s ↦ integral_finOne_eq _)
  refine (integral_mono_of_nonneg (.of_forall fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    hint_rhs_s (.of_forall hslice_le)).trans ?_
  rw [hrhs_eq]
  exact integral_abs_mollCov_le hρ

/-- Common support radius $R_0 \ge 1$ and supremum bound $M_K \ge 0$ for $\rho$ and `mollCov ρ`. -/
public theorem exists_mollCov_support_bound {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) :
    ∃ R₀ M_K : ℝ, 1 ≤ R₀ ∧ 0 ≤ M_K ∧
      (∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → ρ (τ, y) = 0 ∧ mollCov ρ (τ, y) = 0) ∧
      (∀ z : ℝ × (Fin 1 → ℝ), |mollCov ρ z| ≤ M_K) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
        (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
        |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3) := by
  obtain ⟨R₁, hR₁⟩ := hρ.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin 1 → ℝ))
  obtain ⟨R₂, hR₂⟩ :=
    (mollCov_hasCompactSupport hρ).isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin 1 → ℝ))
  obtain ⟨M₀, hM₀⟩ :=
    (mollCov_continuous hρ).bounded_above_of_compact_support (mollCov_hasCompactSupport hρ)
  let R₀ : ℝ := max 1 (max R₁ R₂ + 1)
  let M_K : ℝ := max 0 M₀
  have hzero_both : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) →
      ρ (τ, y) = 0 ∧ mollCov ρ (τ, y) = 0 := fun τ y hge ↦ by
    have hnorm : max R₁ R₂ < ‖(τ, y)‖ := by
      have hge' : max R₁ R₂ + 1 ≤ max |τ| |y 0| := by
        rcases hge with h1 | h2
        · exact ((le_max_right 1 _).trans h1).trans (le_max_left _ _)
        · exact ((le_max_right 1 _).trans h2).trans (le_max_right _ _)
      have hle_n : max |τ| |y 0| ≤ ‖(τ, y)‖ := max_le
        ((Real.norm_eq_abs _).symm.trans_le (le_max_left _ _))
        (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y 0)).trans (le_max_right _ _))
      linarith
    constructor
    · by_contra hne
      have hm := hR₁ (subset_tsupport ρ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      linarith [le_max_left R₁ R₂]
    · by_contra hne
      have hm := hR₂ (subset_tsupport (mollCov ρ) hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      linarith [le_max_right R₁ R₂]
  refine ⟨R₀, M_K, le_max_left _ _, le_max_left _ _, hzero_both,
    fun z ↦ (Real.norm_eq_abs _).symm.trans_le ((hM₀ z).trans (le_max_right _ _)), ?_⟩
  intro ε hε τ x
  have hε_pos : 0 < ε := hε.1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · intro hτ
    rw [torusPeriodizedKernel_apply]
    have h0 : ∀ k : Fin 1 → ℤ,
        parabolicRescale 1 (mollCov ρ) ε (τ, torusLift x + fun i ↦ (k i : ℝ)) = 0 := fun k ↦ by
      rw [parabolicRescale_of_pos _ hε_pos]
      have hdiv : R₀ ≤ |τ / ε ^ 2| := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hε_pos), le_div_iff₀ (sq_pos_of_pos hε_pos)]
        exact hτ
      rw [(hzero_both _ _ (Or.inl hdiv)).2, mul_zero]
    simp_rw [h0, tsum_zero]
  · rw [torusPeriodizedKernel_apply, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    have heq_tsum : (fun k : ℤ ↦ parabolicRescale 1 (mollCov ρ) ε
          (τ, torusLift x + fun i ↦ ((Equiv.funUnique (Fin 1) ℤ).symm k i : ℝ))) =
        fun k : ℤ ↦ parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ torusLift x 0 + (k : ℝ)) :=
      funext fun k ↦ by
        congr 2; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
    rw [heq_tsum]
    let K : ℕ := Nat.floor (R₀ * ε) + 1
    let Bk : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hyl := abs_torusLift_le_one x
    have htsum_fin : (∑' k : ℤ, parabolicRescale 1 (mollCov ρ) ε
          (τ, fun _ ↦ torusLift x 0 + (k : ℝ))) =
        ∑ k ∈ Bk, parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ torusLift x 0 + (k : ℝ)) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [parabolicRescale_of_pos _ hε_pos]
      have hy_big : R₀ ≤ |(ε⁻¹ • (fun _ : Fin 1 ↦ torusLift x 0 + (k : ℝ))) 0| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hε_pos]
        rw [← div_eq_inv_mul, le_div_iff₀ hε_pos]
        simp only [Bk, Finset.mem_Icc, not_and_or, not_le] at hk
        have hk_big : (K : ℝ) + 1 ≤ |(k : ℝ)| := by
          rcases hk with h1 | h2
          · rw [abs_of_neg (by exact_mod_cast (by omega : k < 0))]
            exact_mod_cast (by omega : (K : ℤ) + 1 ≤ -k)
          · rw [abs_of_pos (by exact_mod_cast (by omega : 0 < k))]
            exact_mod_cast (by omega : (K : ℤ) + 1 ≤ k)
        have hfl : R₀ * ε < (Nat.floor (R₀ * ε) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hK_eq : (K : ℝ) = (Nat.floor (R₀ * ε) : ℝ) + 1 := by simp [K]
        have htri := abs_sub_abs_le_abs_add (k : ℝ) (torusLift x 0); rw [add_comm] at htri
        linarith
      rw [(hzero_both _ _ (Or.inr hy_big)).2, mul_zero]
    rw [htsum_fin]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Bk, |parabolicRescale 1 (mollCov ρ) ε
          (τ, fun _ ↦ torusLift x 0 + (k : ℝ))| ≤ M_K / ε ^ 3 := fun k _ ↦ by
      rw [parabolicRescale_of_pos _ hε_pos, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε_pos 3))]
      calc (ε ^ 3)⁻¹ * |mollCov ρ (τ / ε ^ 2, ε⁻¹ • fun _ ↦ torusLift x 0 + (k : ℝ))|
          ≤ (ε ^ 3)⁻¹ * M_K := mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.trans_le ((hM₀ _).trans (le_max_right _ _)))
              (by positivity)
        _ = M_K / ε ^ 3 := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (le_max_left _ _))
      (by positivity)
    have hcard : (Bk.card : ℝ) = 2 * (K : ℝ) + 1 := by
      have h1 : Bk.card = 2 * K + 1 := by simp [Bk]; omega
      exact_mod_cast h1
    rw [hcard]
    have hfl : (Nat.floor (R₀ * ε) : ℝ) ≤ R₀ * ε := Nat.floor_le (by positivity)
    have hK_eq : (K : ℝ) = (Nat.floor (R₀ * ε) : ℝ) + 1 := by simp [K]
    have hRε : R₀ * ε ≤ R₀ := mul_le_of_le_one_right hR₀_pos.le hε.2
    linarith

end MollifierCovariance

end ProbabilityTheory.KpzColeHopf
