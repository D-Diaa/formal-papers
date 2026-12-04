module

public import PaperLib.Analysis.PassiveScalarTransport.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.PassiveScalarTransport.Mollifier
import PaperLib.Analysis.PDE.PassiveScalarTransport.ShearMixing
import PaperLib.Analysis.PDE.PassiveScalarTransport.ShearSchedule
import PaperLib.Analysis.PDE.PassiveScalarTransport.ParabolicExistence
import PaperLib.Analysis.PDE.PassiveScalarTransport.TorusFourier

/-!
# Drivas–Elgindi–Iyer–Jeong Universal Anomalous Dissipation Theorem

This module assembles the alternating-shear schedule (`ShearSchedule.lean`), quantitative shear
high-frequency energy transfer (`ShearMixing.lean`), periodic heat-flow dissipation estimates
(`TorusFourier.lean`), and global weak energy advection-diffusion solutions
(`ParabolicExistence.lean`) to prove the Drivas–Elgindi–Iyer–Jeong anomalous dissipation theorem
for every non-constant `L²(𝕋ᵈ)` initial datum in dimension `d ≥ 2` and Hölder exponent `α < 1`.

## Main results

- `PaperLib.PassiveScalarTransport.drivas_elgindi_iyer_jeong_anomalousDissipation`:
  for every `d ≥ 2`, `α < 1`, `T > 0`, and non-constant `θ₀ ∈ L²(𝕋ᵈ)`, there exist an admissible
  half-time velocity `uStar`, a constant `c > 0`, and a family `θFam` of global weak energy
  advection-diffusion solutions for `timeReversedVelocity T uStar` exhibiting anomalous dissipation
  with constant `c` on `[0, T / 2]`.
-/

open MeasureTheory Filter UnitAddTorus
open scoped ContDiff NNReal Topology

namespace PaperLib.PassiveScalarTransport

/-! ### Elementary `L²`, high-frequency, and heat-flow helpers -/

private lemma highFreqEnergy_eq_tsum_subtype {d : ℕ} (ℓ : Fin d) (K : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) :
    highFreqEnergy ℓ K f =
      ∑' k : {k : Fin d → ℤ // K ≤ |(k ℓ : ℝ)|}, ‖realFourierCoeff f k.1‖ ^ 2 := by
  change (∑' k : Fin d → ℤ, if K ≤ |(k ℓ : ℝ)| then ‖realFourierCoeff f k‖ ^ 2 else 0) =
    ∑' k : ↑{k : Fin d → ℤ | K ≤ |(k ℓ : ℝ)|}, ‖realFourierCoeff f k.1‖ ^ 2
  rw [tsum_subtype {k : Fin d → ℤ | K ≤ |(k ℓ : ℝ)|} (fun k ↦ ‖realFourierCoeff f k‖ ^ 2)]
  congr 1 with k

private lemma l2NormSq_sub_le_two_mul {d : ℕ} {f g h : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    l2NormSq (fun x ↦ f x - h x) ≤
      2 * l2NormSq (fun x ↦ f x - g x) + 2 * l2NormSq (fun x ↦ g x - h x) := by
  have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (f x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf.sub hh).aestronglyMeasurable).mp (hf.sub hh)
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (f x - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have h3 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (g x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hg.sub hh).aestronglyMeasurable).mp (hg.sub hh)
  rw [l2NormSq_def, l2NormSq_def, l2NormSq_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul 2) (h3.const_mul 2)]
  exact integral_mono h1 ((h2.const_mul 2).add (h3.const_mul 2)) fun x ↦ by
    nlinarith [sq_nonneg (f x - 2 * g x + h x)]

private lemma highFreqEnergy_le_two_add_l2NormSq {d : ℕ} (i : Fin d) (K : ℝ)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    highFreqEnergy i K g ≤ 2 * highFreqEnergy i K f + 2 * l2NormSq (fun x ↦ f x - g x) := by
  have hf_int : Integrable f volume := hf.integrable one_le_two
  have hg_int : Integrable g volume := hg.integrable one_le_two
  have hfg : MemLp (fun x ↦ f x - g x) 2 volume := hf.sub hg
  have hs_g : Summable (fun k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|} ↦
      ‖realFourierCoeff g k.1‖ ^ 2) :=
    (summable_sq_realFourierCoeff hg).comp_injective Subtype.val_injective
  have hs_f : Summable (fun k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|} ↦
      2 * ‖realFourierCoeff f k.1‖ ^ 2) :=
    ((summable_sq_realFourierCoeff hf).comp_injective Subtype.val_injective).mul_left 2
  have hs_fg : Summable (fun k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|} ↦
      2 * ‖realFourierCoeff (fun x ↦ f x - g x) k.1‖ ^ 2) :=
    ((summable_sq_realFourierCoeff hfg).comp_injective Subtype.val_injective).mul_left 2
  have hpt : ∀ k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|},
      ‖realFourierCoeff g k.1‖ ^ 2 ≤
        2 * ‖realFourierCoeff f k.1‖ ^ 2 +
          2 * ‖realFourierCoeff (fun x ↦ f x - g x) k.1‖ ^ 2 := fun k ↦ by
    have hsub : realFourierCoeff g k.1 =
        realFourierCoeff f k.1 - realFourierCoeff (fun x ↦ f x - g x) k.1 := by
      rw [realFourierCoeff_sub hf_int hg_int k.1]; ring
    have htri : ‖realFourierCoeff g k.1‖ ≤
        ‖realFourierCoeff f k.1‖ + ‖realFourierCoeff (fun x ↦ f x - g x) k.1‖ := by
      rw [hsub]; exact norm_sub_le _ _
    nlinarith [sq_nonneg (‖realFourierCoeff f k.1‖ - ‖realFourierCoeff (fun x ↦ f x - g x) k.1‖),
      norm_nonneg (realFourierCoeff g k.1)]
  have hle1 : highFreqEnergy i K g ≤
      2 * highFreqEnergy i K f + 2 * highFreqEnergy i K (fun x ↦ f x - g x) := by
    rw [highFreqEnergy_eq_tsum_subtype, highFreqEnergy_eq_tsum_subtype,
      highFreqEnergy_eq_tsum_subtype, ← tsum_mul_left, ← tsum_mul_left, ← hs_f.tsum_add hs_fg]
    exact hs_g.tsum_le_tsum hpt (hs_f.add hs_fg)
  linarith [highFreqEnergy_le_l2NormSq i K hfg]

private lemma l2NormSq_periodicHeatFlow_sub_periodicHeatFlow_le {d : ℕ} {κ t : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2NormSq (fun x ↦ periodicHeatFlow κ f t x - periodicHeatFlow κ g t x) ≤
      l2NormSq (fun x ↦ f x - g x) := by
  have hhf : MemLp (periodicHeatFlow κ f t) 2 volume :=
    (isSmoothTorus_periodicHeatFlow hκ ht f).memLp 2
  have hhg : MemLp (periodicHeatFlow κ g t) 2 volume :=
    (isSmoothTorus_periodicHeatFlow hκ ht g).memLp 2
  have hsub1 : MemLp (fun x ↦ periodicHeatFlow κ f t x - periodicHeatFlow κ g t x) 2 volume :=
    hhf.sub hhg
  have hsub2 : MemLp (fun x ↦ f x - g x) 2 volume := hf.sub hg
  rw [l2NormSq_eq_tsum_realFourierCoeff hsub1, l2NormSq_eq_tsum_realFourierCoeff hsub2]
  refine (summable_sq_realFourierCoeff hsub1).tsum_le_tsum (fun k ↦ ?_)
    (summable_sq_realFourierCoeff hsub2)
  rw [realFourierCoeff_sub (hhf.integrable one_le_two) (hhg.integrable one_le_two) k,
    realFourierCoeff_periodicHeatFlow hκ ht f k, realFourierCoeff_periodicHeatFlow hκ ht g k,
    ← mul_sub, ← realFourierCoeff_sub (hf.integrable one_le_two) (hg.integrable one_le_two) k,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMultiplier_pos κ t k).le, mul_pow]
  have hle1 : (heatMultiplier κ t k) ^ 2 ≤ 1 := by
    have := heatMultiplier_le_one hκ.le ht.le k
    have := (heatMultiplier_pos κ t k).le
    nlinarith
  nlinarith [sq_nonneg ‖realFourierCoeff (fun x ↦ f x - g x) k‖]

private lemma dirichletEnergy_periodicHeatFlow_le {d : ℕ} {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothTorus (⊤ : ℕ∞) g) :
    dirichletEnergy (periodicHeatFlow κ g t) ≤ dirichletEnergy g := by
  have hh := isSmoothTorus_periodicHeatFlow hκ ht g
  have hdir_eq : ∀ {f : UnitAddTorus (Fin d) → ℝ}, IsSmoothTorus (⊤ : ℕ∞) f →
      dirichletEnergy f = ∑ j : Fin d, l2NormSq (coordPartialDeriv j f) := fun {f} hf ↦ by
    rw [dirichletEnergy_def]
    simp_rw [gradNormSq_def]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq ((hf.coordPartialDeriv j).memLp 2).aestronglyMeasurable).mp
        ((hf.coordPartialDeriv j).memLp 2)]
    rfl
  rw [hdir_eq hh, hdir_eq hg]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [l2NormSq_eq_tsum_realFourierCoeff ((hh.coordPartialDeriv j).memLp 2),
    l2NormSq_eq_tsum_realFourierCoeff ((hg.coordPartialDeriv j).memLp 2)]
  refine (summable_sq_realFourierCoeff ((hh.coordPartialDeriv j).memLp 2)).tsum_le_tsum
    (fun k ↦ ?_) (summable_sq_realFourierCoeff ((hg.coordPartialDeriv j).memLp 2))
  rw [realFourierCoeff_coordPartialDeriv hh j k, realFourierCoeff_coordPartialDeriv hg j k,
    realFourierCoeff_periodicHeatFlow hκ ht g k]
  have heq : ((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I *
      ((heatMultiplier κ t k : ℂ) * realFourierCoeff g k) =
      (heatMultiplier κ t k : ℂ) *
        (((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I * realFourierCoeff g k) := by ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMultiplier_pos κ t k).le, mul_pow]
  have hhm : (heatMultiplier κ t k) ^ 2 ≤ 1 := by
    have := heatMultiplier_le_one hκ.le ht.le k
    have := (heatMultiplier_pos κ t k).le
    nlinarith
  nlinarith [sq_nonneg ‖((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I * realFourierCoeff g k‖]

private lemma l2NormSq_periodicHeatFlow_sub_le_dirichlet {d : ℕ} {κ t : ℝ} (hκ : 0 < κ)
    (ht : 0 < t) {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothTorus (⊤ : ℕ∞) g) :
    l2NormSq (fun x ↦ periodicHeatFlow κ g t x - g x) ≤ 2 * κ * t * dirichletEnergy g := by
  have hsub := l2NormSq_periodicHeatFlow_sub_le hκ ht (hg.memLp 2)
  obtain ⟨hint, hid⟩ := periodicHeatFlow_energy_identity hκ ht (hg.memLp 2)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ dirichletEnergy g) (Set.Ioc 0 t) volume :=
    integrableOn_const (by simp)
  have hle_int : (∫ s in (0 : ℝ)..t, dirichletEnergy (periodicHeatFlow κ g s)) ≤
      ∫ _s in (0 : ℝ)..t, dirichletEnergy g := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact setIntegral_mono_on hint hconst_int measurableSet_Ioc fun s hs ↦
      dirichletEnergy_periodicHeatFlow_le hκ hs.1 hg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
  have h2κ : 2 * κ * (∫ s in (0 : ℝ)..t, dirichletEnergy (periodicHeatFlow κ g s)) ≤
      2 * κ * (t * dirichletEnergy g) := mul_le_mul_of_nonneg_left hle_int (by positivity)
  linarith

/-! ### Classical solution restriction and cumulative dissipation monotonicity -/

private lemma isClassical_restrict_congr {d : ℕ} {a b a' b' κ : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) {u v : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsClassicalPeriodicADSolution a b κ u g θ)
    (huv : ∀ t ∈ Set.Ioo a' b', ∀ x, u t x = v t x) :
    IsClassicalPeriodicADSolution a' b' κ v (θ a') θ := by
  obtain ⟨_, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hsol
  have hIcc : Set.Icc a' b' ⊆ Set.Icc a b := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hIoo : Set.Ioo a' b' ⊆ Set.Ioo a b := fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  refine ⟨fun _ ↦ rfl,
    hcont.mono (Set.prod_mono hIcc subset_rfl),
    fun i ↦ (hdcont i).mono (Set.prod_mono hIcc subset_rfl),
    fun i ↦ (hd2cont i).mono (Set.prod_mono hIcc subset_rfl),
    fun t ht i ↦ hdiff t (hIcc ht) i,
    fun t ht i ↦ hdiff2 t (hIcc ht) i,
    fun t ht x ↦ ?_⟩
  have h1 := hpde t (hIoo ht) x
  have hdot : dotGrad (u t) (θ t) x = dotGrad (v t) (θ t) x := by
    simp only [dotGrad_def, huv t ht x]
  rwa [hdot] at h1

private lemma cumulativeDissipation_ge_subinterval {d : ℕ} {T κ a b : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T / 2)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    κ * (∫ s in a..b, dirichletEnergy (θ s)) ≤ cumulativeDissipation κ (T / 2) θ := by
  have hint_T : IntervalIntegrable (fun s : ℝ ↦ dirichletEnergy (θ s)) volume 0 T :=
    (hsol.ae_dirichletEnergy_integrable hT.le).2
  have hsub : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ T →
      IntervalIntegrable (fun s : ℝ ↦ dirichletEnergy (θ s)) volume p q := fun hp hpq hq ↦
    hint_T.mono_set (by
      rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hT.le]
      exact fun x hx ↦ ⟨hp.trans hx.1, hx.2.trans hq⟩)
  have hbT : b ≤ T := by linarith
  have haT : a ≤ T := hab.trans hbT
  have hhalfT : T / 2 ≤ T := by linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl ha haT) (hsub ha hab hbT)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl (ha.trans hab) hbT) (hsub (ha.trans hab) hb hhalfT)
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a, dirichletEnergy (θ s) :=
    intervalIntegral.integral_nonneg ha fun s _ ↦ dirichletEnergy_nonneg (θ s)
  have hnn2 : 0 ≤ ∫ s in b..(T / 2), dirichletEnergy (θ s) :=
    intervalIntegral.integral_nonneg hb fun s _ ↦ dirichletEnergy_nonneg (θ s)
  rw [cumulativeDissipation_def]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ.le

private lemma shearVel_classical_hyps {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {a b A : ℝ} (hab : a < b) (m : ℕ) (r : ℝ) :
    (∀ t ∈ Set.Ioo a b, IsDivergenceFree (shearVel i j a b A m r t)) ∧
    (∀ t ∈ Set.Ioo a b, ∀ ℓ : Fin d, Continuous fun x ↦ shearVel i j a b A m r t x ℓ) ∧
    (∀ t ∈ Set.Ioo a b, ∀ ℓ : Fin d,
      Continuous (coordPartialDeriv ℓ fun x ↦ shearVel i j a b A m r t x ℓ)) ∧
    (∃ U ≥ 0, ∀ t ∈ Set.Ioo a b, ∀ x ℓ, |shearVel i j a b A m r t x ℓ| ≤ U) := by
  have hsm : ∀ t ℓ, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ shearVel i j a b A m r t x ℓ) := fun t ℓ ↦ by
    rw [isSmoothTorus_iff]
    exact (contDiff_shearVel i j a b A m r ℓ).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t _ ↦ isDivergenceFree_shearVel hij a b A m r t,
    fun t _ ℓ ↦ (hsm t ℓ).continuous,
    fun t _ ℓ ↦ ((hsm t ℓ).coordPartialDeriv ℓ).continuous,
    |A| * (2 / (b - a)), by have : 0 < b - a := sub_pos.mpr hab; positivity, fun t _ x ℓ ↦ ?_⟩
  have h1 : |shearVel i j a b A m r t x ℓ| ≤ ‖shearVel i j a b A m r t x‖ :=
    norm_le_pi_norm (shearVel i j a b A m r t x) ℓ
  have h2 := norm_shearVel_le hab i j A m r t x
  have h3 := timeBump_le hab t
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg A))

private lemma isDivergenceFree_zero_vel {d : ℕ} :
    IsDivergenceFree (fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ)) := by
  rw [isDivergenceFree_iff]; refine ⟨fun _ _ ↦ differentiableAt_const (0 : ℝ), fun x ↦ ?_⟩
  rw [div_def]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coordPartialDeriv_def]; exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

private lemma memLp_of_classical_slice {d : ℕ} {a b κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsClassicalPeriodicADSolution a b κ u g θ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    MemLp (θ t) 2 volume := by
  have hc : Continuous (θ t) :=
    hsol.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht, Set.mem_univ x⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))

/-! ### Smooth initial proxy and alternating directions -/

private lemma exists_smooth_proxy_and_dir {d : ℕ} (hd : 2 ≤ d)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    (hnonconst : ∀ b : ℝ, ¬ (θ₀ =ᵐ[volume] fun _ ↦ b)) :
    ∃ (k₀ : Fin d → ℤ) (dir : ℕ → Fin d) (θ0m : UnitAddTorus (Fin d) → ℝ),
      k₀ ≠ 0 ∧ realFourierCoeff θ₀ k₀ ≠ 0 ∧
      (∀ n, dir n ≠ dir (n + 1)) ∧
      IsSmoothTorus (⊤ : ℕ∞) θ0m ∧
      0 < highFreqEnergy (dir 0) 1 θ0m ∧
      l2NormSq (fun x ↦ θ₀ x - θ0m x) ≤ highFreqEnergy (dir 0) 1 θ0m / 5000 := by
  obtain ⟨k₀, hk₀_ne, hk₀_coeff⟩ := exists_ne_zero_realFourierCoeff_of_not_ae_const hθ₀ hnonconst
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, k₀ i ≠ 0 := Function.ne_iff.mp hk₀_ne
  let i₁ : Fin d := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁_ne : i₀ ≠ i₁ := by
    dsimp only [i₁]; split_ifs with h0
    · intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
    · intro heq; have hval := congrArg Fin.val heq; simp only at hval; exact h0 hval
  let dir : ℕ → Fin d := fun n ↦ if n % 2 = 0 then i₀ else i₁
  have hdir_ne : ∀ n, dir n ≠ dir (n + 1) := fun n ↦ by
    dsimp only [dir]; by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, hi₁_ne]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, hi₁_ne.symm]
  have hdir0 : dir 0 = i₀ := rfl
  let q₀' : ℝ := highFreqEnergy i₀ 1 θ₀
  have hq₀'_pos : 0 < q₀' := by
    have hk_mem : (1 : ℝ) ≤ |(k₀ i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    have hterm : 0 < ‖realFourierCoeff θ₀ k₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk₀_coeff)
    have hs : Summable (fun k : {k : Fin d → ℤ // (1 : ℝ) ≤ |(k i₀ : ℝ)|} ↦
        ‖realFourierCoeff θ₀ k.1‖ ^ 2) :=
      (summable_sq_realFourierCoeff hθ₀).comp_injective Subtype.val_injective
    have hle := hs.le_tsum ⟨k₀, hk_mem⟩ fun _ _ ↦ sq_nonneg _
    dsimp only [q₀']; rw [highFreqEnergy_eq_tsum_subtype]; exact hterm.trans_le hle
  have htend := tendsto_l2NormSq_periodicMollify_sub_zero hθ₀
  rw [Metric.tendsto_nhds] at htend
  have hev := (htend (q₀' / 20000) (by positivity)).and self_mem_nhdsWithin
  obtain ⟨δm, hδm_dist, _⟩ := hev.exists
  have hδm_lt : l2NormSq (fun x ↦ periodicMollify δm θ₀ x - θ₀ x) < q₀' / 20000 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2NormSq_nonneg _)] at hδm_dist
    exact hδm_dist
  let θ0m : UnitAddTorus (Fin d) → ℝ := periodicMollify δm θ₀
  have hθ0m_sm : IsSmoothTorus (⊤ : ℕ∞) θ0m :=
    isSmoothTorus_periodicMollify δm (hθ₀.integrable one_le_two)
  have htri := highFreqEnergy_le_two_add_l2NormSq i₀ 1 (hθ0m_sm.memLp 2) hθ₀
  have hq₀_ge : q₀' / 4 ≤ highFreqEnergy i₀ 1 θ0m := by dsimp only [q₀'] at htri ⊢; linarith
  have hsymm : l2NormSq (fun x ↦ θ₀ x - θ0m x) = l2NormSq (fun x ↦ θ0m x - θ₀ x) := by
    simp only [l2NormSq_def]; congr 1 with x; ring
  refine ⟨k₀, dir, θ0m, hk₀_ne, hk₀_coeff, hdir_ne, hθ0m_sm, ?_, ?_⟩
  · rw [hdir0]; linarith
  · rw [hdir0, hsymm]; linarith

/-! ### Inviscid alternating-shear cascade states and energy bounds -/

private noncomputable def inviscidState {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (θ0m : UnitAddTorus (Fin d) → ℝ) :
    ℕ → UnitAddTorus (Fin d) → ℝ
  | 0 => θ0m
  | n + 1 =>
      shearPullback (S.dir n) (S.dir (n + 1)) (S.A n) (S.m n) (S.r n) (inviscidState S θ0m n)

private lemma inviscidState_smooth {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) :
    ∀ n : ℕ, IsSmoothTorus (⊤ : ℕ∞) (inviscidState S θ0m n)
  | 0 => hθ0m
  | n + 1 => isSmoothTorus_shearPullback _ _ _ _ _ (inviscidState_smooth S hθ0m n)

private lemma inviscidState_dirichlet_le {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀) :
    ∀ n : ℕ, dirichletEnergy (inviscidState S θ0m n) ≤ S.P n * (S.K n) ^ 2 * D₀
  | 0 => by simpa [inviscidState, S.P_zero, S.K_zero] using hD₀
  | n + 1 => by
      have ih := inviscidState_dirichlet_le S hθ0m hD₀ n
      have h1 := dirichletEnergy_shearPullback_le (S.dir_ne n) (S.A n) (S.m n) (S.r n)
        (inviscidState_smooth S hθ0m n)
      have hfac := S.dirichlet_factor n (S.A n) (by rw [abs_of_pos (S.A_pos n)])
      have hD₀_nn : 0 ≤ D₀ := (dirichletEnergy_nonneg θ0m).trans hD₀
      calc dirichletEnergy (inviscidState S θ0m (n + 1))
          ≤ (2 + 32 * (|S.A n| * (S.m n : ℝ)) ^ 2) *
              (S.P n * (S.K n) ^ 2 * D₀) :=
            h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = (2 + 32 * (|S.A n| * (S.m n : ℝ)) ^ 2) * (S.P n * (S.K n) ^ 2) * D₀ := by ring
        _ ≤ S.P (n + 1) * (S.K (n + 1)) ^ 2 * D₀ := mul_le_mul_of_nonneg_right hfac hD₀_nn

private lemma inviscidSol_dirichlet_le {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)) :
    dirichletEnergy (shearInviscidSol (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n)
      (S.A n) (S.m n) (S.r n) (inviscidState S θ0m n) t) ≤
      S.P (n + 1) * (S.K (n + 1)) ^ 2 * D₀ := by
  have hts : S.tEpoch n < S.sEpoch n := by rw [S.sEpoch_eq n]; linarith [S.τ_pos n]
  have h1 := dirichletEnergy_shearPullback_le (S.dir_ne n)
    (S.A n * timeBumpInt (S.tEpoch n) (S.sEpoch n) t) (S.m n) (S.r n)
    (inviscidState_smooth S hθ0m n)
  have htb := timeBumpInt_mem_Icc hts ht
  have habs : |S.A n * timeBumpInt (S.tEpoch n) (S.sEpoch n) t| ≤ S.A n := by
    rw [abs_of_nonneg (mul_nonneg (S.A_pos n).le htb.1)]
    nlinarith [S.A_pos n, htb.2]
  have hfac := S.dirichlet_factor n _ habs
  have hD₀_nn : 0 ≤ D₀ := (dirichletEnergy_nonneg θ0m).trans hD₀
  have hih := inviscidState_dirichlet_le S hθ0m hD₀ n
  calc dirichletEnergy (shearInviscidSol (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n)
          (S.A n) (S.m n) (S.r n) (inviscidState S θ0m n) t)
      ≤ (2 + 32 * (|S.A n * timeBumpInt (S.tEpoch n) (S.sEpoch n) t| * (S.m n : ℝ)) ^ 2) *
          (S.P n * (S.K n) ^ 2 * D₀) :=
        h1.trans (mul_le_mul_of_nonneg_left hih (by positivity))
    _ = (2 + 32 * (|S.A n * timeBumpInt (S.tEpoch n) (S.sEpoch n) t| * (S.m n : ℝ)) ^ 2) *
          (S.P n * (S.K n) ^ 2) * D₀ := by ring
    _ ≤ S.P (n + 1) * (S.K (n + 1)) ^ 2 * D₀ := mul_le_mul_of_nonneg_right hfac hD₀_nn

private lemma inv_sq_sum_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℝ) / (((j : ℝ) + 1) ^ 2)) ≤ 2 := by
  have haux : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 : ℝ) / (((j : ℝ) + 1) ^ 2)) ≤
      if k = 0 then 0 else 2 - 1 / (k : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        cases m with
        | zero => norm_num
        | succ m' =>
            simp only [Nat.succ_ne_zero, ite_false] at ih ⊢
            have hm_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
            have hm1_pos : (0 : ℝ) < (m' : ℝ) + 2 := by positivity
            have hstep : (1 : ℝ) / (((m' : ℝ) + 2) ^ 2) ≤
                1 / ((m' : ℝ) + 1) - 1 / ((m' : ℝ) + 2) := by
              rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hc1 : (((m' + 1 : ℕ) : ℝ) + 1) = (m' : ℝ) + 2 := by push_cast; ring
            have hc2 : ((m' + 1 + 1 : ℕ) : ℝ) = (m' : ℝ) + 2 := by push_cast; ring
            have hc3 : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
            rw [hc1, hc2]; rw [hc3] at ih; linarith
  have h := haux n
  split_ifs at h with hn
  · linarith
  · have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private lemma half_pow_sum_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) ≤ 1 := by
  have haux : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) =
      1 - (1 : ℝ) / (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        field_simp [hpos.ne']; ring
  rw [haux n]
  have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
  linarith

private lemma inviscidState_highFreq_ge {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (hq₀ : 0 < q₀) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀)
    (hinit_q : q₀ ≤ highFreqEnergy (S.dir 0) 1 θ0m) (n : ℕ) :
    q₀ / 2 ≤ highFreqEnergy (S.dir n) (S.K n) (inviscidState S θ0m n) := by
  let errSum : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range k, (1 / (128 * ((j : ℝ) + 1) ^ 2) + 1 / (8 * (2 : ℝ) ^ (j + 1)))
  have herr_nn : ∀ k, 0 ≤ errSum k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ by positivity
  have herr_le : ∀ k, errSum k ≤ 1 / 2 := fun k ↦ by
    dsimp only [errSum]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range k, (1 : ℝ) / (128 * ((j : ℝ) + 1) ^ 2)) ≤ 2 / 128 := by
      have heq : (∑ j ∈ Finset.range k, (1 : ℝ) / (128 * ((j : ℝ) + 1) ^ 2)) =
          (1 / 128) * ∑ j ∈ Finset.range k, (1 : ℝ) / (((j : ℝ) + 1) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
      rw [heq]; linarith [inv_sq_sum_le k]
    have h2 : (∑ j ∈ Finset.range k, (1 : ℝ) / (8 * (2 : ℝ) ^ (j + 1))) ≤ 1 / 8 := by
      have heq : (∑ j ∈ Finset.range k, (1 : ℝ) / (8 * (2 : ℝ) ^ (j + 1))) =
          (1 / 8) * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
      rw [heq]; linarith [half_pow_sum_le k]
    linarith
  have hind : ∀ k : ℕ,
      (1 - errSum k) * q₀ ≤ highFreqEnergy (S.dir k) (S.K k) (inviscidState S θ0m k) := by
    intro k; induction k with
    | zero => simpa [errSum, inviscidState, S.K_zero] using hinit_q
    | succ m ih =>
        have hstep := highFreqEnergy_shearPullback_ge (S.dir_ne m) (S.A_pos m) (S.r_pos m)
          (S.r_lt m) (S.K_pos m) (S.K_pos (m + 1)) (S.m_ge_one m) (S.two_K_le_m m)
          (inviscidState_smooth S hθ0m m)
        have hosc := S.osc_err m
        have hfac_ge : 1 - 1 / (128 * ((m : ℝ) + 1) ^ 2) ≤
            1 - 2 * (1 / (2 * Real.pi * S.K m * S.A m) + 4 * S.r m) ^ 2 := by linarith
        have hfac_nn : 0 ≤ 1 - 1 / (128 * ((m : ℝ) + 1) ^ 2) := by
          have : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
          have hle : 1 / (128 * ((m : ℝ) + 1) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        have htail : 2 * highFreqEnergy (S.dir (m + 1)) (S.K (m + 1)) (inviscidState S θ0m m) ≤
            q₀ / (8 * (2 : ℝ) ^ (m + 1)) := by
          have hdir_bd := highFreqEnergy_le_dirichletEnergy (S.dir (m + 1)) (S.K_pos (m + 1))
            (inviscidState_smooth S hθ0m m)
          have hdir_le := inviscidState_dirichlet_le S hθ0m hD₀ m
          have hpos : 0 < 4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2 := by
            have := Real.pi_pos; have := S.K_pos (m + 1); positivity
          have h1 : highFreqEnergy (S.dir (m + 1)) (S.K (m + 1)) (inviscidState S θ0m m) ≤
              S.P m * (S.K m) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2) := by
            rw [le_div_iff₀ hpos]
            have h2 : (2 * Real.pi * S.K (m + 1)) ^ 2 = 4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2 := by
              ring
            nlinarith [hdir_bd, hdir_le]
          have h2rew : 2 * (S.P m * (S.K m) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2)) =
              2 * S.P m * (S.K m) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2) := by ring
          calc 2 * highFreqEnergy (S.dir (m + 1)) (S.K (m + 1)) (inviscidState S θ0m m)
              ≤ 2 * S.P m * (S.K m) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (S.K (m + 1)) ^ 2) := by
                linarith
            _ ≤ q₀ / (8 * (2 : ℝ) ^ (m + 1)) := S.high_tail_err m
        have hprod : (1 - errSum m - 1 / (128 * ((m : ℝ) + 1) ^ 2)) * q₀ ≤
            (1 - 1 / (128 * ((m : ℝ) + 1) ^ 2)) * ((1 - errSum m) * q₀) := by
          have hε_nn : 0 ≤ 1 / (128 * ((m : ℝ) + 1) ^ 2) := by positivity
          have hmul_nn : 0 ≤ errSum m * (1 / (128 * ((m : ℝ) + 1) ^ 2)) * q₀ :=
            mul_nonneg (mul_nonneg (herr_nn m) hε_nn) hq₀.le
          nlinarith
        have hE_nn : 0 ≤ highFreqEnergy (S.dir m) (S.K m) (inviscidState S θ0m m) := by
          have : 0 ≤ (1 - errSum m) * q₀ := mul_nonneg (by linarith [herr_le m]) hq₀.le
          linarith
        have hstep1 : (1 - 1 / (128 * ((m : ℝ) + 1) ^ 2)) * ((1 - errSum m) * q₀) ≤
            (1 - 2 * (1 / (2 * Real.pi * S.K m * S.A m) + 4 * S.r m) ^ 2) *
              highFreqEnergy (S.dir m) (S.K m) (inviscidState S θ0m m) := by
          calc (1 - 1 / (128 * ((m : ℝ) + 1) ^ 2)) * ((1 - errSum m) * q₀)
              ≤ (1 - 1 / (128 * ((m : ℝ) + 1) ^ 2)) *
                  highFreqEnergy (S.dir m) (S.K m) (inviscidState S θ0m m) :=
                mul_le_mul_of_nonneg_left ih hfac_nn
            _ ≤ (1 - 2 * (1 / (2 * Real.pi * S.K m * S.A m) + 4 * S.r m) ^ 2) *
                  highFreqEnergy (S.dir m) (S.K m) (inviscidState S θ0m m) :=
                mul_le_mul_of_nonneg_right hfac_ge hE_nn
        have herr_succ : errSum (m + 1) =
            errSum m + (1 / (128 * ((m : ℝ) + 1) ^ 2) + 1 / (8 * (2 : ℝ) ^ (m + 1))) :=
          Finset.sum_range_succ _ m
        change (1 - errSum (m + 1)) * q₀ ≤
          highFreqEnergy (S.dir (m + 1)) (S.K (m + 1))
            (shearPullback (S.dir m) (S.dir (m + 1)) (S.A m) (S.m m) (S.r m)
              (inviscidState S θ0m m))
        rw [herr_succ]
        have hq_rew : (1 / (8 * (2 : ℝ) ^ (m + 1))) * q₀ = q₀ / (8 * (2 : ℝ) ^ (m + 1)) := by ring
        linarith
  have h1 := hind n
  have h2 := herr_le n
  nlinarith

/-! ### Per-epoch and per-pause viscous-vs-inviscid error bounds -/

private lemma viscous_inviscid_epoch_step {d : ℕ} {α : ℝ≥0} {T q₀ D₀ κ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (hκ : 0 < κ) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀)
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (j : ℕ) (hθ_cl : IsClassicalPeriodicADSolution S.T₀ (S.sEpoch j) κ S.uStar g θ) :
    l2NormSq (fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x) ≤
      l2NormSq (fun x ↦ θ (S.tEpoch j) x - inviscidState S θ0m j x) +
        κ * (S.τ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by
  have hts : S.tEpoch j < S.sEpoch j := by rw [S.sEpoch_eq j]; linarith [S.τ_pos j]
  have hT₀_le : S.T₀ ≤ S.tEpoch j := by
    have hmono : Monotone S.tEpoch := monotone_nat_of_le_succ fun k ↦ by
      rw [S.tEpoch_succ k, S.sEpoch_eq k]; linarith [S.τ_pos k, S.δ_pos k]
    rw [← S.tEpoch_zero]; exact hmono (Nat.zero_le j)
  have hcl_j : IsClassicalPeriodicADSolution (S.tEpoch j) (S.sEpoch j) κ
      (shearVel (S.dir j) (S.dir (j + 1)) (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j))
      (θ (S.tEpoch j)) θ :=
    isClassical_restrict_congr hT₀_le le_rfl hθ_cl fun t ht x ↦
      S.uStar_epoch j t ⟨ht.1.le, ht.2.le⟩ x
  obtain ⟨hdiv, hcont, hdcont, hbd⟩ :=
    shearVel_classical_hyps (S.dir_ne j) hts (S.m j) (S.r j)
  obtain ⟨hinv_a, hinv_b, hinv_cont, hinv_diff, hinv_dcont, hinv_pde⟩ :=
    shearInviscidSol_classical (S.dir_ne j) hts (S.A j) (S.m j) (S.r j)
      (inviscidState_smooth S hθ0m j)
  have herr := classical_viscous_vs_inviscid_l2_bound hts.le hκ.le hdiv hcont hdcont hbd hcl_j
    hinv_cont hinv_dcont hinv_diff hinv_pde
  have hstart : (fun x ↦ θ (S.tEpoch j) x - shearInviscidSol (S.dir j) (S.dir (j + 1))
      (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) (S.tEpoch j) x) =
      fun x ↦ θ (S.tEpoch j) x - inviscidState S θ0m j x := funext fun x ↦ by rw [hinv_a x]
  have hend : (fun x ↦ θ (S.sEpoch j) x - shearInviscidSol (S.dir j) (S.dir (j + 1))
      (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) (S.sEpoch j) x) =
      fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x := funext fun x ↦ by
    rw [hinv_b x]; rfl
  rw [hstart, hend] at herr
  have hdir_int : IntervalIntegrable
      (fun s ↦ dirichletEnergy (shearInviscidSol (S.dir j) (S.dir (j + 1))
        (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) s))
      volume (S.tEpoch j) (S.sEpoch j) := by
    have hgrad_c : ContinuousOn (Function.uncurry fun s x ↦
        gradNormSq (shearInviscidSol (S.dir j) (S.dir (j + 1)) (S.tEpoch j) (S.sEpoch j)
          (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) s) x)
        (Set.Icc (S.tEpoch j) (S.sEpoch j) ×ˢ Set.univ) := by
      have hrew : (Function.uncurry fun s x ↦ gradNormSq (shearInviscidSol (S.dir j)
          (S.dir (j + 1)) (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j)
          (inviscidState S θ0m j) s) x) =
          fun p ↦ ∑ ℓ : Fin d, (coordPartialDeriv ℓ (shearInviscidSol (S.dir j) (S.dir (j + 1))
            (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) p.1)
            p.2) ^ 2 := by
        ext ⟨s, x⟩; simp [gradNormSq_def]
      rw [hrew]
      exact continuousOn_finsetSum Finset.univ fun ℓ _ ↦ (hinv_dcont ℓ).pow 2
    have hcont_dir : ContinuousOn (fun s ↦ dirichletEnergy (shearInviscidSol (S.dir j)
        (S.dir (j + 1)) (S.tEpoch j) (S.sEpoch j) (S.A j) (S.m j) (S.r j)
        (inviscidState S θ0m j) s)) (Set.Icc (S.tEpoch j) (S.sEpoch j)) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hgrad_c
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_of_dominated (bound := fun _ : UnitAddTorus (Fin d) ↦ Mg)
        (fun t ↦ (hgrad_c.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨t.2, Set.mem_univ x⟩).aestronglyMeasurable)
        (fun t ↦ Eventually.of_forall fun x ↦ hMg (t.1, x) ⟨t.2, Set.mem_univ x⟩)
        (integrable_const Mg)
        (Eventually.of_forall fun x ↦ hgrad_c.comp_continuous
          (continuous_subtype_val.prodMk continuous_const) fun t ↦ ⟨t.2, Set.mem_univ x⟩)
    exact hcont_dir.intervalIntegrable_of_Icc hts.le
  have hint_le : (∫ s in S.tEpoch j..S.sEpoch j,
      dirichletEnergy (shearInviscidSol (S.dir j) (S.dir (j + 1)) (S.tEpoch j) (S.sEpoch j)
        (S.A j) (S.m j) (S.r j) (inviscidState S θ0m j) s)) ≤
      S.τ j * (S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by
    have h1 := intervalIntegral.integral_mono_on hts.le hdir_int intervalIntegrable_const
      fun s hs ↦ inviscidSol_dirichlet_le S hθ0m hD₀ j hs
    have hsub : S.sEpoch j - S.tEpoch j = S.τ j := by rw [S.sEpoch_eq j]; ring
    rw [intervalIntegral.integral_const, hsub, smul_eq_mul] at h1
    exact h1
  calc l2NormSq (fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x)
      ≤ l2NormSq (fun x ↦ θ (S.tEpoch j) x - inviscidState S θ0m j x) +
          κ * (S.τ j * (S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)) :=
        herr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hκ.le))
    _ = l2NormSq (fun x ↦ θ (S.tEpoch j) x - inviscidState S θ0m j x) +
          κ * (S.τ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by ring

private lemma viscous_inviscid_pause_step {d : ℕ} {α : ℝ≥0} {T q₀ D₀ κ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (hκ : 0 < κ) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀)
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (j : ℕ) (hθ_cl : IsClassicalPeriodicADSolution S.T₀ (S.sEpoch (j + 1)) κ S.uStar g θ) :
    l2NormSq (fun x ↦ θ (S.tEpoch (j + 1)) x - inviscidState S θ0m (j + 1) x) ≤
      l2NormSq (fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x) +
        κ * (S.δ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by
  have hst : S.sEpoch j < S.tEpoch (j + 1) := by rw [S.tEpoch_succ j]; linarith [S.δ_pos j]
  have hts1 : S.tEpoch (j + 1) ≤ S.sEpoch (j + 1) := by
    rw [S.sEpoch_eq (j + 1)]; linarith [S.τ_pos (j + 1)]
  have hT₀_le : S.T₀ ≤ S.sEpoch j := by
    have h0 : S.T₀ ≤ S.sEpoch 0 := by rw [S.sEpoch_eq 0, S.tEpoch_zero]; linarith [S.τ_pos 0]
    exact h0.trans (S.sEpoch_strictMono.monotone (Nat.zero_le j))
  have hcl_p : IsClassicalPeriodicADSolution (S.sEpoch j) (S.tEpoch (j + 1)) κ
      (fun _ _ ↦ 0) (θ (S.sEpoch j)) θ :=
    isClassical_restrict_congr hT₀_le hts1 hθ_cl fun t ht x ↦
      S.uStar_pause j t ⟨ht.1.le, ht.2.le⟩ x
  have hsm := inviscidState_smooth S hθ0m (j + 1)
  have herr := classical_viscous_vs_inviscid_l2_bound
    (θ0 := fun _ x ↦ inviscidState S θ0m (j + 1) x) hst.le hκ.le
    (fun _ _ ↦ isDivergenceFree_zero_vel) (fun _ _ _ ↦ continuous_const)
    (fun _ _ i ↦ by
      have : (coordPartialDeriv i fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ) i) =
          fun _ ↦ 0 := funext fun x ↦ coordPartialDeriv_const i 0 x
      rw [this]; exact continuous_const)
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩ hcl_p
    (hsm.continuous.comp continuous_snd).continuousOn
    (fun i ↦ ((hsm.coordPartialDeriv i).continuous.comp continuous_snd).continuousOn)
    (fun _ _ i ↦ hsm.differentiableCoord i)
    (fun t _ x ↦ by
      rw [show dotGrad (fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ))
        (inviscidState S θ0m (j + 1)) x = 0 from by simp [dotGrad_def], neg_zero]
      exact hasDerivAt_const t _)
  have hsub : S.tEpoch (j + 1) - S.sEpoch j = S.δ j := by rw [S.tEpoch_succ j]; ring
  rw [intervalIntegral.integral_const, hsub, smul_eq_mul] at herr
  have hdir := inviscidState_dirichlet_le S hθ0m hD₀ (j + 1)
  have hmul : κ * (S.δ j * dirichletEnergy (inviscidState S θ0m (j + 1))) ≤
      κ * (S.δ j * (S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir (S.δ_pos j).le) hκ.le
  calc l2NormSq (fun x ↦ θ (S.tEpoch (j + 1)) x - inviscidState S θ0m (j + 1) x)
      ≤ l2NormSq (fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x) +
          κ * (S.δ j * (S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)) :=
        herr.trans (add_le_add le_rfl hmul)
    _ = l2NormSq (fun x ↦ θ (S.sEpoch j) x - inviscidState S θ0m (j + 1) x) +
          κ * (S.δ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by ring

private lemma viscous_inviscid_to_sEpoch {d : ℕ} {α : ℝ≥0} {T q₀ D₀ κ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (hκ : 0 < κ) {θ0m : UnitAddTorus (Fin d) → ℝ}
    (hθ0m : IsSmoothTorus (⊤ : ℕ∞) θ0m) (hD₀ : dirichletEnergy θ0m ≤ D₀)
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ_cl : ∀ m : ℕ, IsClassicalPeriodicADSolution S.T₀ (S.sEpoch m) κ S.uStar g θ) :
    ∀ n : ℕ, 1 ≤ n →
      l2NormSq (fun x ↦ θ (S.sEpoch (n - 1)) x - inviscidState S θ0m n x) ≤
        l2NormSq (fun x ↦ θ S.T₀ x - θ0m x) +
          κ * (S.τ 0 * S.P 1 * (S.K 1) ^ 2 * D₀) +
          κ * (∑ j ∈ Finset.Ico 1 n, S.τ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) +
          κ * (∑ j ∈ Finset.range (n - 1), S.δ j * S.P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.range_zero, Finset.sum_empty,
            mul_zero, add_zero]
          have h0 := viscous_inviscid_epoch_step S hκ hθ0m hD₀ 0 (hθ_cl 0)
          simpa [S.tEpoch_zero, inviscidState] using h0
      | succ k =>
          have hprev := ih (Nat.succ_pos k)
          have hpause := viscous_inviscid_pause_step S hκ hθ0m hD₀ k (hθ_cl (k + 1))
          have hepoch := viscous_inviscid_epoch_step S hκ hθ0m hD₀ (k + 1) (hθ_cl (k + 1))
          have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
          simp only [Nat.add_sub_cancel] at hprev ⊢
          rw [hIco, Finset.sum_insert hnot, Finset.sum_range_succ]
          linarith

/-! ### Gluing heat flow and classical-prefix weak energy solutions -/

private lemma measurePreserving_sub_right_Ioc {T₀ T : ℝ} :
    MeasurePreserving (fun t : ℝ ↦ t - T₀)
      (volume.restrict (Set.Ioc T₀ T)) (volume.restrict (Set.Ioc 0 (T - T₀))) := by
  have hmeas : Measurable (fun t : ℝ ↦ t - T₀) := measurable_id.sub_const T₀
  have hpre : (fun t : ℝ ↦ t - T₀) ⁻¹' Set.Ioc 0 (T - T₀) = Set.Ioc T₀ T := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter]
  exact (measurePreserving_sub_right volume T₀).measure_preimage
    (hs.inter measurableSet_Ioc).nullMeasurableSet

private lemma volume_restrict_Ioc_split {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT₀T : T₀ ≤ T) :
    volume.restrict (Set.Ioc 0 T) =
      volume.restrict (Set.Ioc 0 T₀) + volume.restrict (Set.Ioc T₀ T) := by
  have hunion : Set.Ioc 0 T = Set.Ioc 0 T₀ ∪ Set.Ioc T₀ T :=
    (Set.Ioc_union_Ioc_eq_Ioc hT₀ hT₀T).symm
  have hdisj : Disjoint (Set.Ioc 0 T₀) (Set.Ioc T₀ T) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc]

private lemma glue_heatFlow_weakEnergy {d : ℕ} {T₀ T κ : ℝ}
    (hT₀ : 0 < T₀) (hT₀T : T₀ < T) (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu0 : ∀ t ∈ Set.Ioc 0 T₀, ∀ x, u t x = 0)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {θ₂ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hweak2 : IsWeakEnergyAdvectionDiffusionSolution (T - T₀) κ
      (fun s ↦ u (T₀ + s)) (periodicHeatFlow κ θ₀ T₀) (fun s ↦ θ₂ (T₀ + s))) :
    IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀
      (fun t x ↦ if t ≤ T₀ then periodicHeatFlow κ θ₀ t x else θ₂ t x) := by
  let θ : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun t x ↦ if t ≤ T₀ then periodicHeatFlow κ θ₀ t x else θ₂ t x
  change IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ
  have hT_pos : 0 < T := hT₀.trans hT₀T
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - T₀)
      (volume.restrict (Set.Ioc T₀ T)) (volume.restrict (Set.Ioc 0 (T - T₀))) :=
    measurePreserving_sub_right_Ioc
  have hmp_prod : MeasurePreserving
      (Prod.map (fun t : ℝ ↦ t - T₀) (id : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)))
      ((volume.restrict (Set.Ioc T₀ T)).prod volume)
      ((volume.restrict (Set.Ioc 0 (T - T₀))).prod volume) :=
    hmp.prod (MeasurePreserving.id volume)
  have hsplit : volume.restrict (Set.Ioc 0 T) =
      volume.restrict (Set.Ioc 0 T₀) + volume.restrict (Set.Ioc T₀ T) :=
    volume_restrict_Ioc_split hT₀.le hT₀T.le
  have hsplit_prod : (volume.restrict (Set.Ioc 0 T)).prod
      (volume : Measure (UnitAddTorus (Fin d))) =
      (volume.restrict (Set.Ioc 0 T₀)).prod volume +
        (volume.restrict (Set.Ioc T₀ T)).prod volume := by
    rw [hsplit, Measure.add_prod]
  have hθ_left : ∀ t ∈ Set.Ioc 0 T₀, θ t = periodicHeatFlow κ θ₀ t := fun t ht ↦
    funext fun x ↦ by simp only [θ, ht.2, ↓reduceIte]
  have hθ_right : ∀ t ∈ Set.Ioc T₀ T, θ t = θ₂ (T₀ + (t - T₀)) := fun t ht ↦
    funext fun x ↦ by simp only [θ, not_le.mpr ht.1, ↓reduceIte, add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    let φ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦ ψ (T₀ + s) x
    have hφ : IsMacroTestFunction (T - T₀) φ := by
      refine ⟨hψ.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd), ?_⟩
      obtain ⟨τ, hτ, hvanish⟩ := hψ.2
      exact ⟨τ - T₀, by linarith, fun s hs x ↦ hvanish (T₀ + s) (by linarith) x⟩
    have htd_eq : ∀ s x, timeDeriv φ s x = timeDeriv ψ (T₀ + s) x := fun s x ↦ by
      have hd : HasDerivAt (fun r ↦ ψ r x) (timeDeriv ψ (T₀ + s) x) (T₀ + s) :=
        (differentiableAt_time_of_contDiff_lift hψ.1 (T₀ + s) x).hasDerivAt
      have hcomp := (hd.comp s ((hasDerivAt_const s T₀).add (hasDerivAt_id s))).deriv
      simp only [Function.comp_def, zero_add, mul_one] at hcomp
      simpa only [timeDeriv_def, φ] using hcomp
    obtain ⟨h2_ae, h2_ii, _, h2_eq⟩ := hweak2.1 φ hφ
    obtain ⟨h1_ii, h1_eq⟩ := heatFlow_weak_segment_identity hκ hT₀ hθ₀ hψ
    let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x
    let F₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      periodicHeatFlow κ θ₀ t x * timeDeriv ψ t x +
        κ * periodicHeatFlow κ θ₀ t x * laplacian (ψ t) x
    let F₂ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
      θ₂ (T₀ + s) x * timeDeriv φ s x + θ₂ (T₀ + s) x * dotGrad (u (T₀ + s)) (φ s) x +
        κ * θ₂ (T₀ + s) x * laplacian (φ s) x
    have hF_left : ∀ t ∈ Set.Ioc 0 T₀, F t = F₁ t := fun t ht ↦ funext fun x ↦ by
      simp only [F, F₁, hθ_left t ht, dotGrad_def, hu0 t ht x, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, mul_zero, add_zero]
    have hF_right : ∀ t ∈ Set.Ioc T₀ T, F t = F₂ (t - T₀) := fun t ht ↦ funext fun x ↦ by
      simp only [F, F₂, φ, hθ_right t ht, htd_eq (t - T₀) x, add_sub_cancel]
    have hI_ii1 : IntervalIntegrable (fun t ↦ ∫ x, F t x) volume 0 T₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀.le] at h1_ii ⊢
      exact h1_ii.congr_fun (fun t ht ↦ by simp only [hF_left t ht]; dsimp only [F₁])
        measurableSet_Ioc
    have hI_ii2 : IntervalIntegrable (fun t ↦ ∫ x, F t x) volume T₀ T := by
      have hsub := h2_ii.comp_sub_right T₀
      rw [zero_add, sub_add_cancel] at hsub
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀T.le] at hsub ⊢
      exact hsub.congr_fun (fun t ht ↦ by simp only [hF_right t ht]; dsimp only [F₂])
        measurableSet_Ioc
    have hI_eq1 : (∫ t in (0 : ℝ)..T₀, ∫ x, F t x) =
        (∫ x, periodicHeatFlow κ θ₀ T₀ x * ψ T₀ x) - (∫ x, θ₀ x * ψ 0 x) := by
      have hcongr : (∫ t in Set.Ioc 0 T₀, ∫ x, F t x) =
          ∫ t in Set.Ioc 0 T₀, ∫ x, F₁ t x :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp only [hF_left t ht]
      rw [intervalIntegral.integral_of_le hT₀.le, hcongr,
        ← intervalIntegral.integral_of_le hT₀.le, h1_eq]
    have hI_eq2 : (∫ t in T₀..T, ∫ x, F t x) = ∫ s in (0 : ℝ)..(T - T₀), ∫ x, F₂ s x := by
      have hcongr : (∫ t in Set.Ioc T₀ T, ∫ x, F t x) =
          ∫ t in Set.Ioc T₀ T, ∫ x, F₂ (t - T₀) x :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp only [hF_right t ht]
      rw [intervalIntegral.integral_of_le hT₀T.le, hcongr,
        ← intervalIntegral.integral_of_le hT₀T.le]
      have hsub := intervalIntegral.integral_comp_sub_right (fun s ↦ ∫ x, F₂ s x) T₀
        (a := T₀) (b := T)
      rwa [sub_self] at hsub
    refine ⟨?_, hI_ii1.trans hI_ii2, ?_, ?_⟩
    · rw [Set.uIoc_of_le hT_pos.le, hsplit, ae_add_measure_iff]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change Integrable (F t) volume
        rw [hF_left t ht]
        have hhf := (isSmoothTorus_periodicHeatFlow hκ ht.1 θ₀).continuous
        have htd_c : Continuous (timeDeriv ψ t) :=
          (continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous).comp
            (continuous_const.prodMk continuous_id)
        have hlap_c : Continuous (laplacian (ψ t)) := by
          rw [show laplacian (ψ t) = fun x ↦ ∑ i : Fin d,
              coordPartialDeriv i (coordPartialDeriv i (ψ t)) x from
            funext fun x ↦ laplacian_def (ψ t) x]
          exact continuous_finsetSum Finset.univ fun i _ ↦
            (((hψ.isSmoothTorus_slice t).coordPartialDeriv i).coordPartialDeriv i).continuous
        exact ((hhf.mul htd_c).add ((continuous_const.mul hhf).mul
          hlap_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · rw [Set.uIoc_of_le (sub_pos.mpr hT₀T).le] at h2_ae
        filter_upwards [hmp.quasiMeasurePreserving.ae h2_ae,
          ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
        change Integrable (F t) volume
        rw [hF_right t ht_mem]
        exact ht
    · obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn
        (hψ.isSmoothTorus_slice 0).continuous.continuousOn
      have h0c := (hψ.isSmoothTorus_slice 0).continuous
      exact ((hθ₀.integrable one_le_two).bdd_mul h0c.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hMψ x (Set.mem_univ x))).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)
    · rw [← intervalIntegral.integral_add_adjacent_intervals hI_ii1 hI_ii2, hI_eq1, hI_eq2]
      have hφ0 : φ 0 = ψ T₀ := funext fun x ↦ by simp only [φ, add_zero]
      rw [hφ0] at h2_eq
      linarith
  · rw [hsplit_prod, aestronglyMeasurable_add_measure_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousOn (Function.uncurry (periodicHeatFlow κ θ₀))
          (Set.Ioc 0 T₀ ×ˢ Set.univ) :=
        (continuousOn_periodicHeatFlow hκ θ₀).mono
          (Set.prod_mono Set.Ioc_subset_Ioi_self subset_rfl)
      have haesm : AEStronglyMeasurable (Function.uncurry (periodicHeatFlow κ θ₀))
          ((volume.restrict (Set.Ioc 0 T₀)).prod volume) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure (UnitAddTorus (Fin d)))),
          Measure.prod_restrict]
        exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
      refine haesm.congr ?_
      exact (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ by
          change periodicHeatFlow κ θ₀ p.1 p.2 = θ p.1 p.2
          rw [congrFun (hθ_left p.1 hp) p.2]
    · have haesm2 := hweak2.2.1.comp_quasiMeasurePreserving hmp_prod.quasiMeasurePreserving
      refine haesm2.congr ?_
      exact (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ by
          change θ₂ (T₀ + (p.1 - T₀)) p.2 = θ p.1 p.2
          rw [congrFun (hθ_right p.1 hp) p.2]
  · obtain ⟨E₂, hE₂_nn, hE₂_ae⟩ := hweak2.2.2.1
    refine ⟨max (l2NormSq θ₀) E₂, (l2NormSq_nonneg θ₀).trans (le_max_left _ _), ?_⟩
    rw [hsplit, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hθ_left t ht]
      refine ⟨(isSmoothTorus_periodicHeatFlow hκ ht.1 θ₀).memLp 2, ?_⟩
      exact (l2NormSq_periodicHeatFlow_le hκ ht.1 hθ₀).trans (le_max_left _ _)
    · filter_upwards [hmp.quasiMeasurePreserving.ae hE₂_ae,
        ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
      rw [hθ_right t ht_mem]
      exact ⟨ht.1, ht.2.trans (le_max_right _ _)⟩
  · intro i
    rw [hsplit_prod, memLp_add_measure]
    refine ⟨?_, ?_⟩
    · refine (periodicHeatFlow_memLp_grad_spacetime hκ hT₀ hθ₀ i).ae_eq ?_
      exact (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ by
          change coordPartialDeriv i (periodicHeatFlow κ θ₀ p.1) p.2 =
            coordPartialDeriv i (θ p.1) p.2
          rw [hθ_left p.1 hp]
    · refine ((hweak2.2.2.2.1 i).comp_measurePreserving hmp_prod).ae_eq ?_
      exact (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ by
          change coordPartialDeriv i (θ₂ (T₀ + (p.1 - T₀))) p.2 =
            coordPartialDeriv i (θ p.1) p.2
          rw [hθ_right p.1 hp]
  · rw [hsplit, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht i φ hφ
      rw [hθ_left t ht]
      have hsm := isSmoothTorus_periodicHeatFlow hκ ht.1 θ₀
      have hibp := integral_coordPartialDeriv_mul hsm.continuous hφ.continuous
        (hsm.differentiableCoord i) (hφ.differentiableCoord i)
        (hsm.coordPartialDeriv i).continuous (hφ.coordPartialDeriv i).continuous
      linarith
    · filter_upwards [hmp.quasiMeasurePreserving.ae hweak2.2.2.2.2,
        ae_restrict_mem measurableSet_Ioc] with t ht ht_mem i φ hφ
      rw [hθ_right t ht_mem]
      exact ht i φ hφ

private lemma exists_pause_weakEnergy_sol {d : ℕ} {α : ℝ≥0} {T q₀ D₀ κ : ℝ}
    (S : ShearSchedule d α T q₀ D₀) (hT : 0 < T) (hκ : 0 < κ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) :
    ∃ θ : ℝ → UnitAddTorus (Fin d) → ℝ,
      IsWeakEnergyAdvectionDiffusionSolution T κ (timeReversedVelocity T S.uStar) θ₀ θ ∧
      (∀ t ∈ Set.Ioc 0 S.T₀, θ t = periodicHeatFlow κ θ₀ t) ∧
      (∀ n : ℕ, IsClassicalPeriodicADSolution S.T₀ (S.sEpoch n) κ S.uStar
        (periodicHeatFlow κ θ₀ S.T₀) θ) := by
  have hadm := isAdmissibleSingularVelocity_timeReversedVelocity S.admissible
  have hdiv : ∀ t ∈ Set.Ioo 0 (T / 2) ∪ Set.Ioo (T / 2) T,
      IsDivergenceFree (timeReversedVelocity T S.uStar t) := fun t ht ↦
    hadm.1 t (ht.elim (fun h ↦ Or.inl ⟨h.1.le, h.2⟩) Or.inr)
  have hcd1 : ∀ i : Fin d, ContDiffOn ℝ 1
      (fun p : ℝ × (Fin d → ℝ) ↦ timeReversedVelocity T S.uStar p.1 (mk p.2) i)
      (Set.Ioo 0 (T / 2) ×ˢ Set.univ) := fun i ↦
    ((hadm.2.1.1 i).of_le (WithTop.coe_le_coe.mpr le_top)).mono
      (Set.prod_mono Set.Ioo_subset_Ico_self subset_rfl)
  have hcd2 : ∀ i : Fin d, ContDiffOn ℝ 1
      (fun p : ℝ × (Fin d → ℝ) ↦ timeReversedVelocity T S.uStar p.1 (mk p.2) i)
      (Set.Ioo (T / 2) T ×ˢ Set.univ) := fun i ↦
    (hadm.2.1.2 i).of_le (WithTop.coe_le_coe.mpr le_top)
  have hbd : ∃ U ≥ 0, ∀ t ∈ Set.Ioo 0 (T / 2) ∪ Set.Ioo (T / 2) T,
      ∀ x, ‖timeReversedVelocity T S.uStar t x‖ ≤ U := by
    obtain ⟨U, hU0, hU⟩ := S.uStar_bound
    refine ⟨U, hU0, fun t ht x ↦ ?_⟩
    rcases ht with ht | ht
    · rw [timeReversedVelocity_of_lt ht.2]
      exact hU t ⟨ht.1.le, ht.2⟩ x
    · rw [timeReversedVelocity_of_le ht.1.le, norm_neg]
      exact hU (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  obtain ⟨θ₂, hweak2, hcl2⟩ := exists_classical_prefix_weakEnergy_solution_of_smoothOffTime
    S.T₀_pos S.T₀_lt (half_lt_self hT) hκ hdiv hcd1 hcd2 hbd
    (isSmoothTorus_periodicHeatFlow hκ S.T₀_pos θ₀)
  let θ : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun t x ↦ if t ≤ S.T₀ then periodicHeatFlow κ θ₀ t x else θ₂ t x
  refine ⟨θ, glue_heatFlow_weakEnergy S.T₀_pos (S.T₀_lt.trans (half_lt_self hT)) hκ
    (fun t ht x ↦ by
      rw [timeReversedVelocity_of_lt (ht.2.trans_lt S.T₀_lt)]
      exact S.uStar_init_pause t ⟨ht.1.le, ht.2⟩ x)
    hθ₀ hweak2,
    fun t ht ↦ funext fun x ↦ by simp only [θ, ht.2, ↓reduceIte], fun n ↦ ?_⟩
  have hs0 : S.T₀ ≤ S.sEpoch 0 := by rw [S.sEpoch_eq 0, S.tEpoch_zero]; linarith [S.τ_pos 0]
  have hT₀_s : S.T₀ ≤ S.sEpoch n := hs0.trans (S.sEpoch_strictMono.monotone (Nat.zero_le n))
  have hcln := hcl2 (S.sEpoch n) ⟨hT₀_s, S.sEpoch_lt_half n⟩
  have hθ_eq : ∀ t ∈ Set.Icc S.T₀ (S.sEpoch n), θ t = θ₂ t := fun t ht ↦ funext fun x ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [θ, le_rfl, ↓reduceIte, (hcln.1 x).symm]
    · simp only [θ, not_le.mpr hlt, ↓reduceIte]
  refine ⟨fun x ↦ by simp only [θ, le_rfl, ↓reduceIte],
    hcln.2.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ congrFun (hθ_eq t ht) x,
    fun i ↦ (hcln.2.2.1 i).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      change coordPartialDeriv i (θ t) x = _; rw [hθ_eq t ht]; rfl,
    fun i ↦ (hcln.2.2.2.1 i).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      change coordPartialDeriv i (coordPartialDeriv i (θ t)) x = _; rw [hθ_eq t ht]; rfl,
    fun t ht i ↦ by rw [hθ_eq t ht]; exact hcln.2.2.2.2.1 t ht i,
    fun t ht i ↦ by rw [hθ_eq t ht]; exact hcln.2.2.2.2.2.1 t ht i,
    fun t ht x ↦ ?_⟩
  have hderiv : HasDerivAt (fun s ↦ θ s x)
      (κ * laplacian (θ₂ t) x - dotGrad (timeReversedVelocity T S.uStar t) (θ₂ t) x) t :=
    (hcln.2.2.2.2.2.2 t ht x).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
          simp only [θ, not_le.mpr hs, ↓reduceIte])
  have hu_eq : timeReversedVelocity T S.uStar t = S.uStar t := funext fun y ↦
    timeReversedVelocity_of_lt (ht.2.trans (S.sEpoch_lt_half n)) y
  rw [← hθ_eq t ⟨ht.1.le, ht.2.le⟩, hu_eq] at hderiv
  exact hderiv

/-! ### Main theorem: Drivas–Elgindi–Iyer–Jeong anomalous dissipation -/

public section

/-- **Drivas–Elgindi–Iyer–Jeong universal anomalous dissipation theorem**: in spatial dimension
`d ≥ 2`, for every Hölder exponent `α < 1`, horizon `T > 0`, and non-constant initial datum
`θ₀ ∈ L²(𝕋ᵈ)`, there exist an admissible half-time velocity `uStar`, a constant `c > 0`, and a
family `θFam` of global weak energy advection-diffusion solutions for `timeReversedVelocity T uStar`
on `[0, T] × 𝕋ᵈ` exhibiting anomalous dissipation with constant `c` on `[0, T / 2]`. -/
theorem drivas_elgindi_iyer_jeong_anomalousDissipation {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ≥0} (hα : α < 1) {T : ℝ} (hT : 0 < T)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    (hnonconst : ∀ b : ℝ, ¬ (θ₀ =ᵐ[volume] fun _ ↦ b)) :
    ∃ (uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
      (c : ℝ) (θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ),
      IsAdmissibleHalfTimeVelocity T α uStar ∧
      (∀ κ > 0, IsWeakEnergyAdvectionDiffusionSolution T κ
        (timeReversedVelocity T uStar) θ₀ (θFam κ)) ∧
      HasAnomalousDissipation (T / 2) c θFam := by
  obtain ⟨k₀, dir, θ0m, hk₀_ne, hk₀_coeff, hdir_ne, hθ0m_sm, hq₀_pos, hproxy_err⟩ :=
    exists_smooth_proxy_and_dir hd hθ₀ hnonconst
  let q₀ : ℝ := highFreqEnergy (dir 0) 1 θ0m
  let D₀ : ℝ := dirichletEnergy θ0m + 1
  have hD₀_ge1 : 1 ≤ D₀ := by dsimp only [D₀]; linarith [dirichletEnergy_nonneg θ0m]
  have hD₀_ge : dirichletEnergy θ0m ≤ D₀ := by dsimp only [D₀]; linarith
  obtain ⟨S, hS_dir⟩ := exists_shearSchedule hα hT hq₀_pos hD₀_ge1 dir hdir_ne
  have hs0 : S.T₀ ≤ S.sEpoch 0 := by rw [S.sEpoch_eq 0, S.tEpoch_zero]; linarith [S.τ_pos 0]
  have hex_sol : ∀ κ : ℝ, 0 < κ →
      ∃ θ : ℝ → UnitAddTorus (Fin d) → ℝ,
        IsWeakEnergyAdvectionDiffusionSolution T κ (timeReversedVelocity T S.uStar) θ₀ θ ∧
        (∀ t ∈ Set.Ioc 0 S.T₀, θ t = periodicHeatFlow κ θ₀ t) ∧
        (∀ n : ℕ, IsClassicalPeriodicADSolution S.T₀ (S.sEpoch n) κ S.uStar
          (periodicHeatFlow κ θ₀ S.T₀) θ) := fun κ hκ ↦
    exists_pause_weakEnergy_sol S hT hκ hθ₀
  let θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ := fun κ ↦
    @dite _ (0 < κ) (Classical.propDecidable _) (fun hκ ↦ Classical.choose (hex_sol κ hκ))
      (fun _ ↦ fun _ _ ↦ 0)
  have hθFam_spec : ∀ κ (hκ : 0 < κ),
      IsWeakEnergyAdvectionDiffusionSolution T κ (timeReversedVelocity T S.uStar) θ₀ (θFam κ) ∧
      (∀ t ∈ Set.Ioc 0 S.T₀, θFam κ t = periodicHeatFlow κ θ₀ t) ∧
      (∀ n : ℕ, IsClassicalPeriodicADSolution S.T₀ (S.sEpoch n) κ S.uStar
        (periodicHeatFlow κ θ₀ S.T₀) (θFam κ)) := fun κ hκ ↦ by
    have heq : θFam κ = Classical.choose (hex_sol κ hκ) := by dsimp only [θFam]; split_ifs; rfl
    rw [heq]; exact Classical.choose_spec (hex_sol κ hκ)
  let c₁ : ℝ := (1 / 2) * (1 - Real.exp (-(8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀))) *
    ‖realFourierCoeff θ₀ k₀‖ ^ 2
  have hc₁_pos : 0 < c₁ := by
    have h1 : 0 < 8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀ := by
      have := Real.pi_pos; have := S.κThresh_pos 1 le_rfl; have := S.T₀_pos; positivity
    have h2 : Real.exp (-(8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have h3 : 0 < ‖realFourierCoeff θ₀ k₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk₀_coeff)
    dsimp only [c₁]; positivity
  let c : ℝ := min c₁ (q₀ / 40)
  have hc_pos : 0 < c := lt_min hc₁_pos (by positivity)
  refine ⟨S.uStar, c, θFam, S.admissible, fun κ hκ ↦ (hθFam_spec κ hκ).1, hc_pos, fun κ hκ ↦ ?_⟩
  obtain ⟨hweak, hheat, hcl⟩ := hθFam_spec κ hκ
  let D : ℝ := cumulativeDissipation κ (T / 2) (θFam κ)
  change c ≤ D
  by_cases hκ_large : S.κThresh 1 ≤ κ
  · -- Case 1: Large viscosity `κ ≥ κThresh 1` dissipates during the initial heat pause `[0, T₀]`
    have hD_ge := cumulativeDissipation_ge_subinterval hT hκ le_rfl S.T₀_pos.le S.T₀_lt.le hweak
    have hint_eq : (∫ s in (0 : ℝ)..S.T₀, dirichletEnergy (θFam κ s)) =
        ∫ s in (0 : ℝ)..S.T₀, dirichletEnergy (periodicHeatFlow κ θ₀ s) := by
      rw [intervalIntegral.integral_of_le S.T₀_pos.le, intervalIntegral.integral_of_le S.T₀_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hheat s hs]
    have hid := (periodicHeatFlow_energy_identity hκ S.T₀_pos hθ₀).2
    have hdrop := l2NormSq_sub_periodicHeatFlow_ge_nonconst (S.κThresh_pos 1 le_rfl) hκ_large
      S.T₀_pos hθ₀
    have hsum_ge : ‖realFourierCoeff θ₀ k₀‖ ^ 2 ≤
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, ‖realFourierCoeff θ₀ k.1‖ ^ 2 :=
      ((summable_sq_realFourierCoeff hθ₀).comp_injective Subtype.val_injective).le_tsum
        ⟨k₀, hk₀_ne⟩ fun _ _ ↦ sq_nonneg _
    have hfac_nn : 0 ≤ 1 - Real.exp (-(8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀)) := by
      have hpos : 0 < 8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀ := by
        have := Real.pi_pos; have := S.κThresh_pos 1 le_rfl; have := S.T₀_pos; positivity
      have hexp : Real.exp (-(8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hc1_le : c₁ ≤ D := by
      have h1 : (1 - Real.exp (-(8 * Real.pi ^ 2 * S.κThresh 1 * S.T₀))) *
          ‖realFourierCoeff θ₀ k₀‖ ^ 2 ≤ 2 * D := by
        have hm := mul_le_mul_of_nonneg_left hsum_ge hfac_nn
        dsimp only [D] at hD_ge ⊢; rw [hint_eq] at hD_ge; linarith
      dsimp only [c₁]; linarith
    exact (min_le_left _ _).trans hc1_le
  · -- Case 2: Small viscosity `0 < κ < κThresh 1`, bracketed by `κThresh (n + 1) ≤ κ < κThresh n`
    push Not at hκ_large
    have hex_le : ∃ m : ℕ, 1 ≤ m ∧ S.κThresh m ≤ κ := by
      have hev := ((tendsto_order.mp S.κThresh_tendsto).2 κ hκ).and (eventually_ge_atTop 1)
      obtain ⟨m, hm_lt, hm1⟩ := hev.exists
      exact ⟨m, hm1, hm_lt.le⟩
    let m := Nat.find hex_le
    have hm_spec : 1 ≤ m ∧ S.κThresh m ≤ κ := Nat.find_spec hex_le
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      linarith [hm1 ▸ hm_spec.2]
    let n : ℕ := m - 1
    have hn_ge1 : 1 ≤ n := by omega
    have hn_succ : n + 1 = m := by omega
    have hκ_lo : S.κThresh (n + 1) ≤ κ := hn_succ ▸ hm_spec.2
    have hκ_hi : κ < S.κThresh n := by
      have hnot := Nat.find_min hex_le (show n < m by omega)
      push Not at hnot; exact hnot hn_ge1
    have hκ_hi1 : κ < S.κThresh 1 := hκ_hi.trans_le (S.κThresh_antitone le_rfl hn_ge1)
    -- Step A: Error at `T₀`
    have hT₀_err : l2NormSq (fun x ↦ θFam κ S.T₀ x - θ0m x) ≤ 7 * q₀ / 5000 := by
      have hθT0 : θFam κ S.T₀ = periodicHeatFlow κ θ₀ S.T₀ := hheat S.T₀ ⟨S.T₀_pos, le_rfl⟩
      rw [hθT0]
      have htri := l2NormSq_sub_le_two_mul
        ((isSmoothTorus_periodicHeatFlow hκ S.T₀_pos θ₀).memLp 2)
        ((isSmoothTorus_periodicHeatFlow hκ S.T₀_pos θ0m).memLp 2) (hθ0m_sm.memLp 2)
      have h1 := l2NormSq_periodicHeatFlow_sub_periodicHeatFlow_le hκ S.T₀_pos hθ₀ (hθ0m_sm.memLp 2)
      have h2 := l2NormSq_periodicHeatFlow_sub_le_dirichlet hκ S.T₀_pos hθ0m_sm
      have h3 : 2 * κ * S.T₀ * dirichletEnergy θ0m ≤ κ * T * D₀ := by
        have hT₀_le : 2 * S.T₀ ≤ T := by linarith [S.T₀_lt]
        have hmul1 : 2 * κ * S.T₀ ≤ κ * T := by nlinarith [hκ]
        exact mul_le_mul hmul1 hD₀_ge (dirichletEnergy_nonneg θ0m) (by positivity)
      have h4 := S.init_heat_err κ hκ hκ_hi1
      linarith
    -- Step B: Accumulated error from `T₀` to `sEpoch (n - 1)`
    have hsPrev_err : l2NormSq (fun x ↦ θFam κ (S.sEpoch (n - 1)) x - inviscidState S θ0m n x) ≤
        q₀ / 200 := by
      have hacc := viscous_inviscid_to_sEpoch S hκ hθ0m_sm hD₀_ge hcl n hn_ge1
      have he0 := S.epoch0_err κ hκ hκ_hi1
      by_cases hn1 : n = 1
      · rw [hn1] at hacc
        simp only [Nat.sub_self, Finset.Ico_self, Finset.range_zero, Finset.sum_empty,
          mul_zero, add_zero] at hacc
        rw [hn1]; linarith
      · have hn2 : 2 ≤ n := by omega
        have hep := S.prev_epochs_err n hn2 κ hκ hκ_hi
        have hpa := S.prev_pauses_err n hn2 κ hκ hκ_hi
        linarith
    -- Step C: Jump across pause `n - 1` (`[sEpoch (n - 1), tEpoch n]`) using `D`
    have hsub_n : (n - 1) + 1 = n := Nat.sub_add_cancel hn_ge1
    have ht_succ_prev : S.tEpoch n = S.sEpoch (n - 1) + S.δ (n - 1) := by
      have h1 := S.tEpoch_succ (n - 1); rwa [hsub_n] at h1
    have hpause_prev_jump : l2NormSq (fun x ↦ θFam κ (S.tEpoch n) x - θFam κ (S.sEpoch (n - 1)) x) ≤
        2 * D := by
      have hst : S.sEpoch (n - 1) < S.tEpoch n := by rw [ht_succ_prev]; linarith [S.δ_pos (n - 1)]
      have hT₀_le : S.T₀ ≤ S.sEpoch (n - 1) :=
        hs0.trans (S.sEpoch_strictMono.monotone (Nat.zero_le _))
      have hts_le : S.tEpoch n ≤ S.sEpoch n := by rw [S.sEpoch_eq n]; linarith [S.τ_pos n]
      have hcl_p : IsClassicalPeriodicADSolution (S.sEpoch (n - 1)) (S.tEpoch n) κ
          (fun _ _ ↦ 0) (θFam κ (S.sEpoch (n - 1))) (θFam κ) :=
        isClassical_restrict_congr hT₀_le hts_le (hcl n) fun t ht x ↦
          S.uStar_pause (n - 1) t ⟨ht.1.le, by rw [hsub_n]; exact ht.2.le⟩ x
      have hheat_p := classical_eq_periodicHeatFlow_of_zero_vel hκ hcl_p (fun _ _ _ ↦ rfl)
        (S.tEpoch n) ⟨hst, le_rfl⟩
      have hδ_eq : S.tEpoch n - S.sEpoch (n - 1) = S.δ (n - 1) := by rw [ht_succ_prev]; ring
      rw [hδ_eq] at hheat_p
      have hlp_s : MemLp (θFam κ (S.sEpoch (n - 1))) 2 volume :=
        memLp_of_classical_slice hcl_p ⟨le_rfl, hst.le⟩
      have hdiff_le := l2NormSq_periodicHeatFlow_sub_le hκ (S.δ_pos (n - 1)) hlp_s
      have hen_p := classical_energy_identity hst.le (fun _ _ ↦ isDivergenceFree_zero_vel)
        (fun _ _ _ ↦ continuous_const)
        (fun _ _ i ↦ by
          have : (coordPartialDeriv i fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ) i) =
              fun _ ↦ 0 := funext fun x ↦ coordPartialDeriv_const i 0 x
          rw [this]; exact continuous_const)
        ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩ hcl_p
      have hD_p := cumulativeDissipation_ge_subinterval hT hκ (S.T₀_pos.le.trans hT₀_le) hst.le
        (S.tEpoch_lt_half n).le hweak
      rw [hheat_p] at hen_p ⊢
      dsimp only [D] at hD_p ⊢
      linarith
    -- Step D: Error at `tEpoch n` and at `sEpoch n`
    have ht_n_err : l2NormSq (fun x ↦ θFam κ (S.tEpoch n) x - inviscidState S θ0m n x) ≤
        4 * D + q₀ / 100 := by
      have hT₀_le_s : S.T₀ ≤ S.sEpoch (n - 1) :=
        hs0.trans (S.sEpoch_strictMono.monotone (Nat.zero_le _))
      have hst : S.sEpoch (n - 1) ≤ S.tEpoch n := by rw [ht_succ_prev]; linarith [S.δ_pos (n - 1)]
      have hts_le : S.tEpoch n ≤ S.sEpoch n := by rw [S.sEpoch_eq n]; linarith [S.τ_pos n]
      have htri := l2NormSq_sub_le_two_mul
        (memLp_of_classical_slice (hcl n) ⟨hT₀_le_s.trans hst, hts_le⟩)
        (memLp_of_classical_slice (hcl n) ⟨hT₀_le_s, hst.trans hts_le⟩)
        ((inviscidState_smooth S hθ0m_sm n).memLp 2)
      linarith
    have hs_n_err : l2NormSq (fun x ↦ θFam κ (S.sEpoch n) x - inviscidState S θ0m (n + 1) x) ≤
        4 * D + q₀ / 50 := by
      have hepoch_n := viscous_inviscid_epoch_step S hκ hθ0m_sm hD₀_ge n (hcl n)
      have hcurr := S.curr_epoch_err n hn_ge1 κ hκ hκ_hi
      linarith
    -- Step E: High-frequency energy lower bound on `θFam κ (sEpoch n)`
    have hT₀_le_n : S.T₀ ≤ S.sEpoch n := hs0.trans (S.sEpoch_strictMono.monotone (Nat.zero_le n))
    have hlp_sn : MemLp (θFam κ (S.sEpoch n)) 2 volume :=
      memLp_of_classical_slice (hcl n) ⟨hT₀_le_n, le_rfl⟩
    have hinit_q : q₀ ≤ highFreqEnergy (S.dir 0) 1 θ0m := by rw [hS_dir]
    have hhigh_inv := inviscidState_highFreq_ge S hq₀_pos hθ0m_sm hD₀_ge hinit_q (n + 1)
    have hhigh_tri := highFreqEnergy_le_two_add_l2NormSq (S.dir (n + 1)) (S.K (n + 1))
      hlp_sn ((inviscidState_smooth S hθ0m_sm (n + 1)).memLp 2)
    have hhigh_sn : q₀ / 5 - 4 * D ≤
        highFreqEnergy (S.dir (n + 1)) (S.K (n + 1)) (θFam κ (S.sEpoch n)) := by linarith
    -- Step F: Heat dissipation during pause `n` (`[sEpoch n, tEpoch (n + 1)]`)
    have hst_n : S.sEpoch n < S.tEpoch (n + 1) := by rw [S.tEpoch_succ n]; linarith [S.δ_pos n]
    have hts_n1 : S.tEpoch (n + 1) ≤ S.sEpoch (n + 1) := by
      rw [S.sEpoch_eq (n + 1)]; linarith [S.τ_pos (n + 1)]
    have hcl_pn : IsClassicalPeriodicADSolution (S.sEpoch n) (S.tEpoch (n + 1)) κ
        (fun _ _ ↦ 0) (θFam κ (S.sEpoch n)) (θFam κ) :=
      isClassical_restrict_congr hT₀_le_n hts_n1 (hcl (n + 1)) fun t ht x ↦
        S.uStar_pause n t ⟨ht.1.le, ht.2.le⟩ x
    have hheat_pn := classical_eq_periodicHeatFlow_of_zero_vel hκ hcl_pn (fun _ _ _ ↦ rfl)
      (S.tEpoch (n + 1)) ⟨hst_n, le_rfl⟩
    have hδ_eq_n : S.tEpoch (n + 1) - S.sEpoch n = S.δ n := by rw [S.tEpoch_succ n]; ring
    rw [hδ_eq_n] at hheat_pn
    have hen_pn := classical_energy_identity hst_n.le (fun _ _ ↦ isDivergenceFree_zero_vel)
      (fun _ _ _ ↦ continuous_const)
      (fun _ _ i ↦ by
        have : (coordPartialDeriv i fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ) i) =
            fun _ ↦ 0 := funext fun x ↦ coordPartialDeriv_const i 0 x
        rw [this]; exact continuous_const)
      ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩ hcl_pn
    have hD_pn := cumulativeDissipation_ge_subinterval hT hκ (S.T₀_pos.le.trans hT₀_le_n) hst_n.le
      (S.tEpoch_lt_half (n + 1)).le hweak
    have hcrit : 1 ≤ κ * S.δ n * (S.K (n + 1)) ^ 2 := by
      have h1 := hκ_lo
      rw [S.κThresh_eq (n + 1) (Nat.succ_pos n), Nat.add_sub_cancel] at h1
      have h2 := (div_le_iff₀ (by have := S.K_pos (n + 1); have := S.δ_pos n; positivity)).mp h1
      linarith
    have hdrop_n := l2NormSq_sub_periodicHeatFlow_ge_high hκ (S.δ_pos n) (S.K_pos (n + 1))
      hcrit (S.dir (n + 1)) hlp_sn
    rw [← highFreqEnergy_eq_tsum_subtype] at hdrop_n
    have hexp_le : Real.exp (-(8 * Real.pi ^ 2)) ≤ 1 / 2 := by
      have h1 : 1 ≤ 8 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h2 : Real.exp (-(8 * Real.pi ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
      exact h2.trans h4
    have hhigh_nn : 0 ≤ highFreqEnergy (S.dir (n + 1)) (S.K (n + 1)) (θFam κ (S.sEpoch n)) :=
      highFreqEnergy_nonneg _ _ _
    have hhalf_drop : (1 / 2) * highFreqEnergy (S.dir (n + 1)) (S.K (n + 1)) (θFam κ (S.sEpoch n)) ≤
        2 * D := by
      have h1 : (1 / 2) * highFreqEnergy (S.dir (n + 1)) (S.K (n + 1)) (θFam κ (S.sEpoch n)) ≤
          (1 - Real.exp (-(8 * Real.pi ^ 2))) *
            highFreqEnergy (S.dir (n + 1)) (S.K (n + 1)) (θFam κ (S.sEpoch n)) :=
        mul_le_mul_of_nonneg_right (by linarith) hhigh_nn
      rw [← hheat_pn] at hdrop_n
      dsimp only [D] at hD_pn ⊢
      linarith
    have hq40 : q₀ / 40 ≤ D := by linarith
    exact (min_le_right _ _).trans hq40

end

end PaperLib.PassiveScalarTransport
