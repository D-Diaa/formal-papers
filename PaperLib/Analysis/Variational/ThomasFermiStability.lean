/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.HartreeFockMuller
public import PaperLib.Analysis.LiebThirring.ThomasFermiHydrogen
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.PotentialTheory.NewtonShell
import PaperLib.Analysis.Spectral.RuminLiebThirring
import PaperLib.Analysis.Spectral.CoherentStates
import PaperLib.Analysis.Spectral.BerezinLiebTrial
import PaperLib.Analysis.Variational.ThomasFermiScaling
import PaperLib.Analysis.Variational.MullerExchangeGap
import PaperLib.Analysis.Variational.HartreeFockBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Quantitative Thomas–Fermi Stability and Siedentop's Müller–Hartree–Fock Asymptotics

This module combines the semiclassical Berezin–Lieb upper bound
(`PaperLib.Variational.hartreeFockGroundStateEnergy_upper_bound`), the Husimi phase-space lower
bound with quantitative bathtub stability, uniform Thomas–Fermi exterior tail-mass control, and
the explicit Müller–Hartree–Fock exchange-gap estimate to prove Siedentop's theorem unconditionally
under standard Lean axioms: for every fixed spin multiplicity $q \ge 1$,
$$E_{\mathrm{M}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}) \qquad (Z \to \infty).$$

## Main declarations

* `PaperLib.Variational.muller_near_minimizer_nonIdempotency_bound`:
  uniform $o(Z)$ non-idempotency bound $\mathrm{Tr}(\gamma(1 - \gamma)) \le \delta Z$ for all
  particle-bounded Müller near-minimizers $\gamma$ at large $Z$.
* `PaperLib.Variational.muller_sub_hartreeFock_isLittleO`:
  Siedentop's theorem $E_{\mathrm{M}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3})$ as $Z \to \infty$.

## References

* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A **42** (2009), 085201, Satz 1.
* H. Siedentop, *The quantum energy agrees with the Müller energy up to third order*, in
  *Many-Electron Approaches in Physics, Chemistry and Mathematics*, Springer (2014), 207–217.
* E. H. Lieb and B. Simon, *The Thomas–Fermi theory of atoms, molecules and solids*,
  Adv. Math. **23** (1977), 22–116.
* R. L. Frank, E. H. Lieb, R. Seiringer, and H. Siedentop, *Müller's exchange-correlation energy
  in density-matrix-functional theory*, Phys. Rev. A **76** (2007), 052517.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.Variational

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Elementary Helpers -/

section Helpers

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hf', integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma volume_ball_R3_real {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure R3).real (ball (0 : R3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR 3),
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  ring

private lemma directCoulombEnergy_congr_ae {ρ₁ ρ₂ : R3 → ℝ} (h : ρ₁ =ᵐ[volume] ρ₂) :
    LiebThirring.directCoulombEnergy ρ₁ = LiebThirring.directCoulombEnergy ρ₂ := by
  rw [LiebThirring.directCoulombEnergy_def, LiebThirring.directCoulombEnergy_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

private lemma hasCompactSupport_scaledRadialWindow_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport (fun x : R3 ↦ PotentialTheory.scaledRadialWindow ℓ x ^ 2) :=
  (PotentialTheory.hasCompactSupport_scaledRadialWindow hℓ).comp_left (g := fun t : ℝ ↦ t ^ 2)
    (by norm_num)

private lemma integrable_scaledRadialWindow_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun x : R3 ↦ PotentialTheory.scaledRadialWindow ℓ x ^ 2) volume :=
  ((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_scaledRadialWindow_sq hℓ)

private lemma convolution_window_eq {ℓ : ℝ} (ρ : R3 → ℝ) (y : R3) :
    ∫ u : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 =
      ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x := by
  have h1 := MeasureTheory.integral_sub_left_eq_self
    (fun u : R3 ↦ ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2) (volume : Measure R3) y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, mul_comm]

private lemma measurePreserving_shear_sub :
    MeasurePreserving (fun p : R3 × R3 ↦ (p.1 - p.2, p.2))
      ((volume : Measure R3).prod volume) ((volume : Measure R3).prod volume) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop)),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x : R3 ↦ (x, y)) ⁻¹' ((fun p : R3 × R3 ↦ (p.1 - p.2, p.2)) ⁻¹' s) =
      (fun x : R3 ↦ x - y) ⁻¹' ((fun x : R3 ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure R3) y).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

private lemma convolution_window_integrable_and_integral {ℓ : ℝ} (hℓ : 0 < ℓ) {ρ : R3 → ℝ}
    (hρ_int : Integrable ρ volume) :
    Integrable (fun y : R3 ↦ ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x)
      volume ∧
    (∫ y : R3, ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x) =
      ∫ x : R3, ρ x := by
  have hφ_int := integrable_scaledRadialWindow_sq hℓ
  have hprod : Integrable
      (fun p : R3 × R3 ↦ ρ (p.1 - p.2) * PotentialTheory.scaledRadialWindow ℓ p.2 ^ 2)
      ((volume : Measure R3).prod volume) :=
    measurePreserving_shear_sub.integrable_comp_of_integrable (hρ_int.mul_prod hφ_int)
  have heq : (fun y : R3 ↦ ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x) =
      fun y : R3 ↦ ∫ u : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
    ext y; exact (convolution_window_eq ρ y).symm
  rw [heq]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner (u : R3) :
      ∫ y : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 =
        (∫ y : R3, ρ y) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
    rw [integral_mul_const, integral_sub_right_eq_self]
  simp_rw [hinner, integral_const_mul, PotentialTheory.integral_scaledRadialWindow_sq hℓ, mul_one]

private lemma rpow_five_thirds_sum_le {q : ℕ} (hq : 1 ≤ q) {a : Fin q → ℝ}
    (ha : ∀ σ, 0 ≤ a σ) :
    (∑ σ : Fin q, a σ) ^ (5 / 3 : ℝ) ≤
      (q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q, a σ ^ (5 / 3 : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (5 / 3 : ℝ)) :=
    convexOn_rpow (by norm_num)
  have hsum_w : ∑ _σ : Fin q, ((q : ℝ)⁻¹) = 1 := by simp [hq_pos.ne']
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin q ↦ (q : ℝ)⁻¹)
    (p := a) (fun _ _ ↦ inv_nonneg.mpr hq_pos.le) hsum_w (fun σ _ ↦ ha σ)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [Real.mul_rpow (inv_nonneg.mpr hq_pos.le) (Finset.sum_nonneg fun σ _ ↦ ha σ),
    Real.inv_rpow hq_pos.le] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hq_pos.le (5 / 3 : ℝ))
  have hl : (q : ℝ) ^ (5 / 3 : ℝ) *
      (((q : ℝ) ^ (5 / 3 : ℝ))⁻¹ * (∑ σ : Fin q, a σ) ^ (5 / 3 : ℝ)) =
      (∑ σ : Fin q, a σ) ^ (5 / 3 : ℝ) := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq_pos _).ne', one_mul]
  have hr : (q : ℝ) ^ (5 / 3 : ℝ) * ((q : ℝ)⁻¹ * ∑ σ : Fin q, a σ ^ (5 / 3 : ℝ)) =
      (q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q, a σ ^ (5 / 3 : ℝ) := by
    rw [← mul_assoc, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_pos]
    norm_num
  linarith

private lemma bathtub_young_pointwise {c d r Δ a b : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (ha : 0 < a) (hb : 0 < b)
    (hstab : c * d ^ 2 ≤ r ^ (1 / 3 : ℝ) * Δ) :
    d ≤ (1 / 2 : ℝ) * a ^ 2 * Δ + (1 / 6 : ℝ) * b ^ 6 * r +
      (1 / 3 : ℝ) * (c⁻¹ ^ (1 / 2 : ℝ) / (a * b)) ^ 3 := by
  have hd_sq : d ^ 2 ≤ c⁻¹ * r ^ (1 / 3 : ℝ) * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hstab (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
    linarith
  have hd_le_prod : d ≤ c⁻¹ ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ) * Δ ^ (1 / 2 : ℝ) := by
    have hsr := Real.sqrt_le_sqrt hd_sq
    rw [Real.sqrt_sq hd, Real.sqrt_eq_rpow,
      Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hr _)) hΔ,
      Real.mul_rpow (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hr _),
      ← Real.rpow_mul hr] at hsr
    norm_num at hsr
    exact hsr
  let X : ℝ := a ^ 2 * Δ
  let Y : ℝ := b ^ 6 * r
  let W : ℝ := (c⁻¹ ^ (1 / 2 : ℝ) / (a * b)) ^ 3
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hW : 0 ≤ W := by positivity
  have ham := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hX hY hW (by norm_num)
  have hX_pow : X ^ (1 / 2 : ℝ) = a * Δ ^ (1 / 2 : ℝ) := by
    dsimp only [X]
    rw [Real.mul_rpow (sq_nonneg a) hΔ, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    norm_num
  have hY_pow : Y ^ (1 / 6 : ℝ) = b * r ^ (1 / 6 : ℝ) := by
    dsimp only [Y]
    rw [Real.mul_rpow (pow_nonneg hb.le 6) hr, ← Real.rpow_natCast b 6, ← Real.rpow_mul hb.le]
    norm_num
  have hW_pow : W ^ (1 / 3 : ℝ) = c⁻¹ ^ (1 / 2 : ℝ) / (a * b) := by
    dsimp only [W]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hX_pow, hY_pow, hW_pow] at ham
  have hgeom : (a * Δ ^ (1 / 2 : ℝ)) * (b * r ^ (1 / 6 : ℝ)) *
      (c⁻¹ ^ (1 / 2 : ℝ) / (a * b)) =
      c⁻¹ ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ) * Δ ^ (1 / 2 : ℝ) := by
    field_simp [ha.ne', hb.ne']
  rw [hgeom] at ham
  dsimp only [X, Y, W] at ham
  linarith

private lemma spinDiagonalBlock_le_one {q : ℕ} (σ : Fin q)
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure R3 q)} (hγ_le : γ ≤ 1) :
    LiebThirring.spinDiagonalBlock σ γ ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have hinner : ⟪(1 - LiebThirring.spinDiagonalBlock σ γ) f, f⟫_ℂ =
      ⟪(1 - γ) (LiebThirring.spinEmbedCLM σ f), LiebThirring.spinEmbedCLM σ f⟫_ℂ := by
    have hsub1 : (1 - LiebThirring.spinDiagonalBlock σ γ) f =
        f - LiebThirring.spinDiagonalBlock σ γ f := rfl
    have hsub2 : (1 - γ) (LiebThirring.spinEmbedCLM σ f) =
        LiebThirring.spinEmbedCLM σ f - γ (LiebThirring.spinEmbedCLM σ f) := rfl
    rw [hsub1, hsub2, inner_sub_left, inner_sub_left, LiebThirring.spinDiagonalBlock_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← LiebThirring.adjoint_spinEmbedCLM σ, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    have hnorm := LiebThirring.norm_spinEmbedCLM_apply σ f
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]
  rw [hinner]
  exact (ContinuousLinearMap.isPositive_iff_complex (1 - γ)).mp
    (ContinuousLinearMap.le_def.mp hγ_le) _

private lemma spinKineticEnergy_eq_sum_half {q : ℕ}
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure R3 q)}
    (hγ_kin : LiebThirring.spinKineticEnergyENorm γ ≠ ∞) :
    (∀ σ : Fin q, LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ) ≠ ∞) ∧
    LiebThirring.spinKineticEnergy γ =
      ∑ σ : Fin q,
        (1 / 2 : ℝ) * LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) := by
  have hsum_fin : (∑ σ : Fin q,
      LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ)) ≠ ∞ := by
    intro htop
    rw [LiebThirring.spinKineticEnergyENorm_def, htop, ENNReal.mul_top] at hγ_kin
    · exact hγ_kin rfl
    · exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by norm_num⟩
  have hfin (σ : Fin q) :
      LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ) ≠ ∞ :=
    ((Finset.single_le_sum (f := fun τ : Fin q ↦
      LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock τ γ))
      (fun _ _ ↦ zero_le) (Finset.mem_univ σ)).trans_lt hsum_fin.lt_top).ne
  refine ⟨hfin, ?_⟩
  rw [LiebThirring.spinKineticEnergy_def, LiebThirring.spinKineticEnergyENorm_def,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun σ _ ↦ hfin σ), Finset.mul_sum]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  simp_rw [hhalf, LiebThirring.kineticEnergy_def]

private lemma thomasFermiEnergy_ge_hydrogen {ρ : R3 → ℝ}
    (hρ : LiebThirring.IsThomasFermiDensity 1 ρ) :
    LiebThirring.thomasFermiHydrogenEnergy ≤ LiebThirring.thomasFermiEnergy 1 ρ := by
  rw [LiebThirring.thomasFermiHydrogenEnergy_def]
  exact csInf_le LiebThirring.bddBelow_thomasFermiHydrogenEnergy ⟨ρ, hρ, rfl⟩

end Helpers

/-! ### 2. Husimi Lower Bound, Bathtub Stability, and Non-Idempotency Control -/

section LowerBoundAndStability

private lemma nonIdempotency_sum_le_of_tf_and_excess {q : ℕ} (hq : 1 ≤ q)
    {δ Z : ℝ} (hδ : 0 < δ) (hZ_pos : 0 < Z)
    {r d Δ : Fin q → R3 → ℝ}
    (hr_nn : ∀ σ x, 0 ≤ r σ x) (hd_nn : ∀ σ x, 0 ≤ d σ x)
    (hr_int : ∀ σ, Integrable (r σ) volume)
    (hd_int : ∀ σ, Integrable (d σ) volume)
    (hΔ_int : ∀ σ, Integrable (Δ σ) volume)
    (hd_le_r : ∀ σ, ∀ᵐ x : R3, d σ x ≤ r σ x)
    (hstab_ae : ∀ σ, ∀ᵐ x : R3,
      Spectral.bathtubStabConst * d σ x ^ 2 ≤ r σ x ^ (1 / 3 : ℝ) * Δ σ x ∧ 0 ≤ Δ σ x)
    (hρt_mass : ∫ x : R3, (∑ σ : Fin q, r σ x) ≤ Z)
    {R₀ t V₀ A_vol s ε₂ : ℝ}
    (hR₀_pos : 0 < R₀) (hR₀_bd : 1 / R₀ = tfMassDeficitConst * (δ / 3) ^ 3 / 2)
    (ht_pos : 0 < t) (ht6 : (1 / 6 : ℝ) * t ^ 6 = δ / 6)
    (hV₀_eq : V₀ = (4 / 3 : ℝ) * Real.pi * R₀ ^ 3 * (((q : ℝ) / 2) ^ 2)⁻¹)
    (hAvol_eq : A_vol = (q : ℝ) * (1 / 3 : ℝ) *
      (Spectral.bathtubStabConst⁻¹ ^ (1 / 2 : ℝ) / t) ^ 3 * V₀)
    (hs_pos : 0 < s) (hs3 : A_vol / s ^ 3 = δ / 6)
    (hε₂_tail : ε₂ ≤ tfMassDeficitConst * (δ / 3) ^ 3 / 2)
    (hε₂_kin : (1 / 2 : ℝ) * s ^ 2 * ε₂ ≤ δ / 3)
    (hρt₁_tf : LiebThirring.IsThomasFermiDensity 1
      (fun x : R3 ↦ Z⁻¹ * (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ)) ^ (-3 : ℝ) *
        (∑ σ : Fin q, r σ ((((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ))⁻¹ • x))))
    (hTF_gap : LiebThirring.thomasFermiEnergy 1
      (fun x : R3 ↦ Z⁻¹ * (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ)) ^ (-3 : ℝ) *
        (∑ σ : Fin q, r σ ((((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ))⁻¹ • x))) -
      LiebThirring.thomasFermiHydrogenEnergy ≤ ε₂)
    (hΔ_bd : (∑ σ : Fin q, ∫ x : R3, Δ σ x) ≤ ε₂ * Z ^ (7 / 3 : ℝ)) :
    (∑ σ : Fin q, ∫ x : R3, d σ x) ≤ δ * Z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hcstab_pos := Spectral.bathtubStabConst_pos
  have hcdef_pos := tfMassDeficitConst_pos
  let K : ℝ := Spectral.bathtubStabConst⁻¹
  let α : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα3 : α ^ 3 = ((q : ℝ) / 2) ^ 2 * Z := by
    dsimp only [α]
    rw [mul_pow, ← Real.rpow_natCast (((q : ℝ) / 2) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_natCast (Z ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul hq2_pos.le, ← Real.rpow_mul hZ_pos.le]
    norm_num
  let ρtilde : R3 → ℝ := fun x ↦ ∑ σ : Fin q, r σ x
  have hρt_nn (x : R3) : 0 ≤ ρtilde x := Finset.sum_nonneg fun σ _ ↦ hr_nn σ x
  have hρt_int : Integrable ρtilde volume := integrable_finset_sum_real _ fun σ _ ↦ hr_int σ
  let ρt₁ : R3 → ℝ := fun x ↦ Z⁻¹ * α ^ (-3 : ℝ) * ρtilde (α⁻¹ • x)
  let BZ : Set R3 := ball (0 : R3) (R₀ / α)
  have hsplit_d : (∑ σ : Fin q, ∫ x : R3, d σ x) =
      (∑ σ : Fin q, ∫ x in BZ, d σ x) + ∑ σ : Fin q, ∫ x in BZᶜ, d σ x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦
      (integral_add_compl isOpen_ball.measurableSet (hd_int σ)).symm
  have hext_bd : (∑ σ : Fin q, ∫ x in BZᶜ, d σ x) ≤ (δ / 3) * Z := by
    have hle_ρt : (∑ σ : Fin q, ∫ x in BZᶜ, d σ x) ≤ ∫ x in BZᶜ, ρtilde x := by
      have h1 : (∑ σ : Fin q, ∫ x in BZᶜ, d σ x) ≤ ∑ σ : Fin q, ∫ x in BZᶜ, r σ x :=
        Finset.sum_le_sum fun σ _ ↦ setIntegral_mono_ae_restrict (hd_int σ).integrableOn
          (hr_int σ).integrableOn (ae_restrict_of_ae (hd_le_r σ))
      rw [← integral_finset_sum_real _ fun σ _ ↦ (hr_int σ).integrableOn] at h1
      exact h1
    have hscale_tail : ∫ x in BZᶜ, ρtilde x =
        Z * ∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u := by
      have hset : (fun u : R3 ↦ α⁻¹ • u) '' (ball (0 : R3) R₀)ᶜ = BZᶜ := by
        ext x
        simp only [mem_image, mem_compl_iff, mem_ball, dist_zero_right, not_lt, BZ]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hα_pos.le)
        · intro hx
          refine ⟨α • x, ?_, inv_smul_smul₀ hα_pos.ne' x⟩
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact (div_le_iff₀ hα_pos).mp hx |>.trans_eq (mul_comm _ _)
      have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
      rw [← hset, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        isOpen_ball.measurableSet.compl (f := fun u : R3 ↦ α⁻¹ • u)
        (f' := fun _ ↦ α⁻¹ • ContinuousLinearMap.id ℝ R3)
        (fun u _ ↦ ((hasFDerivAt_id u).const_smul α⁻¹).hasFDerivWithinAt)
        (fun u₁ _ u₂ _ h ↦ smul_right_injective R3 (inv_ne_zero hα_pos.ne') h)]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun u _ ↦ ?_
      have hdet : (α⁻¹ • ContinuousLinearMap.id ℝ R3).det = (α⁻¹) ^ 3 := by
        change (α⁻¹ • LinearMap.id (R := ℝ) (M := R3)).det = (α⁻¹) ^ 3
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hfin]
      rw [hdet, abs_of_pos (pow_pos (inv_pos.mpr hα_pos) 3), smul_eq_mul]
      dsimp only [ρt₁]
      rw [Real.rpow_neg hα_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
      field_simp [hZ_pos.ne', hα_pos.ne']
    have htail_cube : tfMassDeficitConst *
        (∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u) ^ 3 ≤ tfMassDeficitConst * (δ / 3) ^ 3 := by
      have htb := thomasFermi_tail_mass_bound hρt₁_tf hR₀_pos
      linarith [htb, hTF_gap, hε₂_tail, hR₀_bd]
    have htail_le : ∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u ≤ δ / 3 := by
      have hcube : (∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u) ^ 3 ≤ (δ / 3) ^ 3 :=
        le_of_mul_le_mul_left htail_cube hcdef_pos
      have hnn : 0 ≤ ∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u :=
        setIntegral_nonneg isOpen_ball.measurableSet.compl fun u _ ↦
          mul_nonneg (by positivity) (hρt_nn _)
      by_contra hlt
      push Not at hlt
      have hpow : (δ / 3) ^ 3 < (∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u) ^ 3 :=
        pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    calc (∑ σ : Fin q, ∫ x in BZᶜ, d σ x)
        ≤ ∫ x in BZᶜ, ρtilde x := hle_ρt
      _ = Z * ∫ u in (ball (0 : R3) R₀)ᶜ, ρt₁ u := hscale_tail
      _ ≤ Z * (δ / 3) := mul_le_mul_of_nonneg_left htail_le hZ_pos.le
      _ = (δ / 3) * Z := mul_comm _ _
  let a : ℝ := s * Z ^ (-(2 / 3 : ℝ))
  have ha_pos : 0 < a := by positivity
  have hint_bd : (∑ σ : Fin q, ∫ x in BZ, d σ x) ≤ (2 * δ / 3) * Z := by
    have hBZ_fin : volume BZ < ∞ := measure_ball_lt_top
    have hσ_int_bd (σ : Fin q) : ∫ x in BZ, d σ x ≤
        (1 / 2 : ℝ) * a ^ 2 * (∫ x in BZ, Δ σ x) +
        (1 / 6 : ℝ) * t ^ 6 * (∫ x in BZ, r σ x) +
        (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ := by
      have h12_int : IntegrableOn (fun x : R3 ↦
          (1 / 2 : ℝ) * a ^ 2 * Δ σ x + (1 / 6 : ℝ) * t ^ 6 * r σ x) BZ volume :=
        ((hΔ_int σ).const_mul _).integrableOn.add ((hr_int σ).const_mul _).integrableOn
      have hdom_int : IntegrableOn (fun x : R3 ↦
          (1 / 2 : ℝ) * a ^ 2 * Δ σ x + (1 / 6 : ℝ) * t ^ 6 * r σ x +
            (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3) BZ volume :=
        h12_int.add (integrableOn_const (hs := hBZ_fin.ne))
      have hmono : ∫ x in BZ, d σ x ≤ ∫ x in BZ,
          ((1 / 2 : ℝ) * a ^ 2 * Δ σ x + (1 / 6 : ℝ) * t ^ 6 * r σ x +
            (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3) :=
        setIntegral_mono_ae_restrict (hd_int σ).integrableOn hdom_int
          (ae_restrict_of_ae ((hstab_ae σ).mono fun x hx ↦
            bathtub_young_pointwise hcstab_pos (hd_nn σ x) (hr_nn σ x) hx.2 ha_pos ht_pos hx.1))
      have heq : ∫ x in BZ, ((1 / 2 : ℝ) * a ^ 2 * Δ σ x + (1 / 6 : ℝ) * t ^ 6 * r σ x +
            (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3) =
          (1 / 2 : ℝ) * a ^ 2 * (∫ x in BZ, Δ σ x) +
          (1 / 6 : ℝ) * t ^ 6 * (∫ x in BZ, r σ x) +
          (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ := by
        rw [integral_add h12_int (integrableOn_const (hs := hBZ_fin.ne)),
          integral_add ((hΔ_int σ).const_mul _).integrableOn ((hr_int σ).const_mul _).integrableOn,
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
          mul_comm (volume.real BZ)]
      exact hmono.trans_eq heq
    have hsum_le : (∑ σ : Fin q, ∫ x in BZ, d σ x) ≤
        (1 / 2 : ℝ) * a ^ 2 * (∑ σ : Fin q, ∫ x in BZ, Δ σ x) +
        (1 / 6 : ℝ) * t ^ 6 * (∑ σ : Fin q, ∫ x in BZ, r σ x) +
        (q : ℝ) * ((1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ) := by
      calc (∑ σ : Fin q, ∫ x in BZ, d σ x)
          ≤ ∑ σ : Fin q, ((1 / 2 : ℝ) * a ^ 2 * (∫ x in BZ, Δ σ x) +
              (1 / 6 : ℝ) * t ^ 6 * (∫ x in BZ, r σ x) +
              (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ) :=
            Finset.sum_le_sum fun σ _ ↦ hσ_int_bd σ
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hterm1 : (1 / 2 : ℝ) * a ^ 2 * (∑ σ : Fin q, ∫ x in BZ, Δ σ x) ≤ (δ / 3) * Z := by
      have hΔ_sub : (∑ σ : Fin q, ∫ x in BZ, Δ σ x) ≤ ∑ σ : Fin q, ∫ x : R3, Δ σ x :=
        Finset.sum_le_sum fun σ _ ↦ setIntegral_le_integral (hΔ_int σ)
          ((hstab_ae σ).mono fun _ h ↦ h.2)
      have ha2 : a ^ 2 = s ^ 2 * Z ^ (-(4 / 3 : ℝ)) := by
        dsimp only [a]
        rw [mul_pow, ← Real.rpow_natCast (Z ^ (-(2 / 3 : ℝ))) 2,
          ← Real.rpow_mul hZ_pos.le]
        norm_num
      have hZpow : Z ^ (-(4 / 3 : ℝ)) * Z ^ (7 / 3 : ℝ) = Z := by
        rw [← Real.rpow_add hZ_pos]; norm_num
      calc (1 / 2 : ℝ) * a ^ 2 * (∑ σ : Fin q, ∫ x in BZ, Δ σ x)
          ≤ (1 / 2 : ℝ) * a ^ 2 * (ε₂ * Z ^ (7 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hΔ_sub.trans hΔ_bd) (by positivity)
        _ = ((1 / 2 : ℝ) * s ^ 2 * ε₂) * (Z ^ (-(4 / 3 : ℝ)) * Z ^ (7 / 3 : ℝ)) := by
            rw [ha2]; ring
        _ = ((1 / 2 : ℝ) * s ^ 2 * ε₂) * Z := by rw [hZpow]
        _ ≤ (δ / 3) * Z := mul_le_mul_of_nonneg_right hε₂_kin hZ_pos.le
    have hterm2 : (1 / 6 : ℝ) * t ^ 6 * (∑ σ : Fin q, ∫ x in BZ, r σ x) ≤ (δ / 6) * Z := by
      have hr_sub : (∑ σ : Fin q, ∫ x in BZ, r σ x) ≤ Z := by
        rw [← integral_finset_sum_real _ fun σ _ ↦ (hr_int σ).integrableOn]
        exact (setIntegral_le_integral hρt_int (ae_of_all _ hρt_nn)).trans hρt_mass
      rw [ht6]
      exact mul_le_mul_of_nonneg_left hr_sub (by positivity)
    have hterm3 : (q : ℝ) * ((1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ) =
        (δ / 6) * Z := by
      have hvol : volume.real BZ = V₀ * Z⁻¹ := by
        dsimp only [BZ]
        rw [hV₀_eq, volume_ball_R3_real (div_nonneg hR₀_pos.le hα_pos.le), div_pow, hα3]
        field_simp [hq2_pos.ne', hZ_pos.ne']
      have ha3 : a ^ 3 = s ^ 3 * Z ^ (-2 : ℝ) := by
        dsimp only [a]
        rw [mul_pow, ← Real.rpow_natCast (Z ^ (-(2 / 3 : ℝ))) 3,
          ← Real.rpow_mul hZ_pos.le]
        norm_num
      have hZ_m2 : Z ^ (-2 : ℝ) = (Z ^ 2)⁻¹ := by
        rw [Real.rpow_neg hZ_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hdiv3 : (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 =
          (K ^ (1 / 2 : ℝ) / t) ^ 3 * (s ^ 3)⁻¹ * Z ^ 2 := by
        rw [div_pow, div_pow, mul_pow, ha3, hZ_m2]
        field_simp [hs_pos.ne', ht_pos.ne', hZ_pos.ne']
      calc (q : ℝ) * ((1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / (a * t)) ^ 3 * volume.real BZ)
          = (A_vol / s ^ 3) * (Z ^ 2 * Z⁻¹) := by
            rw [hdiv3, hvol, hAvol_eq]; ring
        _ = (δ / 6) * Z := by
            rw [hs3]; field_simp [hZ_pos.ne']
    linarith [hsum_le, hterm1, hterm2, hterm3]
  linarith [hsplit_d, hext_bd, hint_bd]

/-- **Uniform $o(Z)$ non-idempotency for Müller near-minimizers**: for every fixed spin
multiplicity $q \ge 1$ and every $\delta > 0$, there exists $N_0 \in \mathbb{N}$ such that for all
$Z \ge N_0$ and every particle-bounded density matrix $\gamma \in \mathfrak{Q}_Z$ with
$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le E_{\mathrm{M}}(q, Z) + 1$,
$$\mathrm{Tr}(\gamma(1 - \gamma)) \le \delta Z.$$ -/
theorem muller_near_minimizer_nonIdempotency_bound {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ Z : ℕ, N₀ ≤ Z →
      ∀ γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
        LiebThirring.IsParticleBoundedDensityMatrix (Z : ℝ) γ →
        LiebThirring.mullerEnergy (Z : ℝ) γ ≤
          LiebThirring.mullerGroundStateEnergy q Z + 1 →
        (γ ∘L (1 - γ)).nuclearENorm.toReal ≤ δ * (Z : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  obtain ⟨C_K, hCK_pos, hCK_bd⟩ := spinKineticEnergy_le_of_mullerEnergy_nonpos hq
  obtain ⟨C_Y, hCY_pos, hCY_bd⟩ := exists_ball_coulomb_young_bound
  have hcstab_pos : 0 < Spectral.bathtubStabConst := Spectral.bathtubStabConst_pos
  have hcdef_pos : 0 < tfMassDeficitConst := tfMassDeficitConst_pos
  let K : ℝ := Spectral.bathtubStabConst⁻¹
  have hK_pos : 0 < K := inv_pos.mpr hcstab_pos
  let R₀ : ℝ := 2 / (tfMassDeficitConst * (δ / 3) ^ 3)
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_bd : 1 / R₀ = tfMassDeficitConst * (δ / 3) ^ 3 / 2 := by
    dsimp only [R₀]; field_simp [hcdef_pos.ne', hδ.ne']
  let t : ℝ := δ ^ (1 / 6 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hδ _
  have ht6 : (1 / 6 : ℝ) * t ^ 6 = δ / 6 := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hδ.le]
    norm_num; ring
  let V₀ : ℝ := (4 / 3 : ℝ) * Real.pi * R₀ ^ 3 * (((q : ℝ) / 2) ^ 2)⁻¹
  have hV₀_pos : 0 < V₀ := by have := Real.pi_pos; positivity
  let A_vol : ℝ := (q : ℝ) * (1 / 3 : ℝ) * (K ^ (1 / 2 : ℝ) / t) ^ 3 * V₀
  have hAvol_pos : 0 < A_vol := by positivity
  let s : ℝ := (6 * A_vol / δ) ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs3 : A_vol / s ^ 3 = δ / 6 := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    field_simp [hAvol_pos.ne', hδ.ne']
  let ε₂ : ℝ := min (tfMassDeficitConst * (δ / 3) ^ 3 / 2) (2 * δ / (3 * s ^ 2))
  have hε₂_pos : 0 < ε₂ := lt_min (by positivity) (by positivity)
  have hε₂_tail : ε₂ ≤ tfMassDeficitConst * (δ / 3) ^ 3 / 2 := min_le_left _ _
  have hε₂_kin : (1 / 2 : ℝ) * s ^ 2 * ε₂ ≤ δ / 3 := by
    have h1 : ε₂ ≤ 2 * δ / (3 * s ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 / 2 : ℝ) * s ^ 2 by positivity)
    have h3 : (1 / 2 : ℝ) * s ^ 2 * (2 * δ / (3 * s ^ 2)) = δ / 3 := by
      field_simp [hs_pos.ne']
    linarith
  let c_q : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ)
  have hcq_pos : 0 < c_q := by positivity
  let ε₁ : ℝ :=
    min (min (ε₂ / 2) (ε₂ / (2 * c_q))) ((-LiebThirring.thomasFermiHydrogenEnergy) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (by positivity) (by positivity))
    (by linarith [LiebThirring.thomasFermiHydrogenEnergy_neg])
  have hupp_ev := hartreeFockGroundStateEnergy_upper_bound hq hε₁_pos
  rw [Filter.eventually_atTop] at hupp_ev
  obtain ⟨N_upp, hN_upp⟩ := hupp_ev
  let cLT : ℝ := (1 / 2 : ℝ) * Spectral.ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ))
  have hcLT_pos : 0 < cLT :=
    mul_pos (mul_pos (by norm_num) Spectral.ruminConst3D_pos) (by positivity)
  let C_sub : ℝ := (11 / 2 : ℝ) + C_K / cLT + C_Y + Real.sqrt (2 * C_K) + 1
  have hCsub_pos : 0 < C_sub := by positivity
  let err_tol : ℝ := min (c_q * (ε₂ / 2)) (ε₂ / 2)
  have herr_tol_pos : 0 < err_tol := lt_min (by positivity) (by positivity)
  let neg_tol : ℝ := c_q * ((-LiebThirring.thomasFermiHydrogenEnergy) / 2)
  have hnegtol_pos : 0 < neg_tol :=
    mul_pos hcq_pos (by linarith [LiebThirring.thomasFermiHydrogenEnergy_neg])
  let N_err : ℕ := Nat.ceil ((C_sub / err_tol) ^ (48 : ℕ)) + 1
  let N_neg : ℕ := Nat.ceil (1 / neg_tol) + 1
  let N₀ : ℕ := max (max N_upp 1) (max N_err N_neg)
  refine ⟨N₀, fun Z hZ γ hγ_pb hγ_near ↦ ?_⟩
  have hZ_upp : N_upp ≤ Z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZ
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZ
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := lt_of_lt_of_le zero_lt_one hZ1
  have hZ_err : N_err ≤ Z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hZ
  have hZ_neg_lt : 1 / neg_tol < (Z : ℝ) := by
    have h1 : 1 / neg_tol < (N_neg : ℝ) := by
      dsimp only [N_neg]
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hle : N_neg ≤ Z := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hZ
    exact h1.trans_le (Nat.cast_le.mpr hle)
  have hHF_upp := hN_upp Z hZ_upp
  have hEM_le_EHF := LiebThirring.mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z
  have hE_le_upp : LiebThirring.mullerEnergy (Z : ℝ) γ ≤
      c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * (LiebThirring.thomasFermiHydrogenEnergy + ε₁) + 1 := by
    dsimp only [c_q]; linarith only [hγ_near, hEM_le_EHF, hHF_upp]
  have hE_nonpos : LiebThirring.mullerEnergy (Z : ℝ) γ ≤ 0 := by
    have hε₁_half : LiebThirring.thomasFermiHydrogenEnergy + ε₁ ≤
        LiebThirring.thomasFermiHydrogenEnergy / 2 := by
      have h1 : ε₁ ≤ (-LiebThirring.thomasFermiHydrogenEnergy) / 2 := min_le_right _ _
      linarith only [h1]
    have hZ_le73 : (Z : ℝ) ≤ (Z : ℝ) ^ (7 / 3 : ℝ) := by
      calc (Z : ℝ) = (Z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Z : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    have h1 : 1 < neg_tol * (Z : ℝ) :=
      (div_lt_iff₀ hnegtol_pos).mp hZ_neg_lt |>.trans_eq (mul_comm _ _)
    have h2 : neg_tol * (Z : ℝ) ≤ neg_tol * (Z : ℝ) ^ (7 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hZ_le73 hnegtol_pos.le
    have h3 : c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * (LiebThirring.thomasFermiHydrogenEnergy + ε₁) ≤
        -(neg_tol * (Z : ℝ) ^ (7 / 3 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hε₁_half
        (show 0 ≤ c_q * (Z : ℝ) ^ (7 / 3 : ℝ) by positivity)
      dsimp only [neg_tol]
      linarith only [hmul]
    linarith only [hE_le_upp, h1, h2, h3]
  have hT_bd : LiebThirring.spinKineticEnergy γ ≤ C_K * (Z : ℝ) ^ (7 / 3 : ℝ) :=
    hCK_bd hZ1 hγ_pb hE_nonpos
  obtain ⟨hγ_adm, hγ_N⟩ := (LiebThirring.isParticleBoundedDensityMatrix_iff (Z : ℝ) γ).mp hγ_pb
  obtain ⟨hγ_pos, hγ_le, hγ_tr, hγ_kin⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ_adm
  obtain ⟨hσ_kin_fin, hT_sum⟩ := spinKineticEnergy_eq_sum_half hγ_kin
  have hσ_pos (σ : Fin q) : 0 ≤ LiebThirring.spinDiagonalBlock σ γ :=
    LiebThirring.spinDiagonalBlock_nonneg σ hγ_pos
  have hσ_le (σ : Fin q) : LiebThirring.spinDiagonalBlock σ γ ≤ 1 :=
    spinDiagonalBlock_le_one σ hγ_le
  have hσ_tr (σ : Fin q) : (LiebThirring.spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
    ((LiebThirring.nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  have htr_sum : γ.nuclearENorm.toReal =
      ∑ σ : Fin q, (LiebThirring.spinDiagonalBlock σ γ).nuclearENorm.toReal := by
    rw [LiebThirring.nuclearENorm_eq_sum_spinDiagonalBlock hγ_pos hγ_tr,
      ENNReal.toReal_sum (fun σ _ ↦ hσ_tr σ)]
  let ℓ : ℝ := (Z : ℝ) ^ (-(1 / 2 : ℝ))
  have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hZ_pos _
  have hℓ_sq : ℓ ^ 2 = (Z : ℝ)⁻¹ := by
    dsimp only [ℓ]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  let m : Fin q → R3 → R3 → ℝ := fun σ x p ↦
    Spectral.husimiSymbol (Spectral.scaledRadialWindowLp ℓ hℓ_pos)
      (LiebThirring.spinDiagonalBlock σ γ) x p
  let r : Fin q → R3 → ℝ := fun σ x ↦ (2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, m σ x p
  let d : Fin q → R3 → ℝ := fun σ x ↦
    (2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, m σ x p * (1 - m σ x p)
  let k : Fin q → R3 → ℝ := fun σ x ↦
    (2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * m σ x p
  let Δ : Fin q → R3 → ℝ := fun σ x ↦
    k σ x - Spectral.bathtubKineticConst * r σ x ^ (5 / 3 : ℝ)
  have hm_bd (σ : Fin q) (x p : R3) : 0 ≤ m σ x p ∧ m σ x p ≤ 1 :=
    Spectral.husimiSymbol_mem_Icc (Spectral.norm_scaledRadialWindowLp ℓ hℓ_pos)
      (hσ_pos σ) (hσ_le σ) x p
  have hr_nn (σ : Fin q) (x : R3) : 0 ≤ r σ x :=
    mul_nonneg (by positivity) (integral_nonneg fun p ↦ (hm_bd σ x p).1)
  have hd_nn (σ : Fin q) (x : R3) : 0 ≤ d σ x :=
    mul_nonneg (by positivity) (integral_nonneg fun p ↦
      mul_nonneg (hm_bd σ x p).1 (sub_nonneg.mpr (hm_bd σ x p).2))
  have hk_nn (σ : Fin q) (x : R3) : 0 ≤ k σ x :=
    mul_nonneg (by positivity) (integral_nonneg fun p ↦
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hm_bd σ x p).1)
  have hr_ae_conv (σ : Fin q) :
      r σ =ᵐ[volume] fun x : R3 ↦
        ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
          LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) y :=
    (Spectral.husimiSymbol_scaledRadialWindow_momentum_integral_ae hℓ_pos
      (hσ_pos σ) (hσ_tr σ)).mono fun _ h ↦ h.2
  have hr_int (σ : Fin q) : Integrable (r σ) volume := by
    have hconv := (convolution_window_integrable_and_integral hℓ_pos
      (LiebThirring.integrable_oneBodyDensity (hσ_pos σ) (hσ_tr σ))).1
    have hsym : (fun x : R3 ↦ ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
        LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) y) =
        fun x : R3 ↦ ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
          LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) y := by
      ext x
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hneg : y - x = -(x - y) := by abel
      dsimp only
      rw [hneg, PotentialTheory.scaledRadialWindow_neg]
    have hae := hr_ae_conv σ
    rw [hsym] at hae
    exact hconv.congr hae.symm
  have hk_int (σ : Fin q) : Integrable (k σ) volume := by
    have hprod :=
      (Spectral.husimiSymbol_scaledRadialWindow_kinetic hℓ_pos (hσ_pos σ) (hσ_tr σ)
        (hσ_kin_fin σ)).1
    have hhalf : Integrable (fun z : R3 × R3 ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 * m σ z.1 z.2)
        ((volume : Measure R3).prod volume) := by
      simpa only [mul_assoc] using hprod.const_mul (1 / 2 : ℝ)
    exact hhalf.integral_prod_left.const_mul _
  have hk_sum_eq : (∑ σ : Fin q, ∫ x : R3, k σ x) =
      LiebThirring.spinKineticEnergy γ + (11 / (2 * ℓ ^ 2)) * γ.nuclearENorm.toReal := by
    have hσ_eq (σ : Fin q) : ∫ x : R3, k σ x =
        (1 / 2 : ℝ) * LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) +
          (11 / (2 * ℓ ^ 2)) * (LiebThirring.spinDiagonalBlock σ γ).nuclearENorm.toReal := by
      dsimp only [k]
      rw [integral_const_mul]
      exact (Spectral.husimiSymbol_scaledRadialWindow_kinetic hℓ_pos (hσ_pos σ) (hσ_tr σ)
        (hσ_kin_fin σ)).2
    simp_rw [hσ_eq]
    rw [Finset.sum_add_distrib, ← hT_sum, ← Finset.mul_sum, ← htr_sum]
  have hd_int (σ : Fin q) : Integrable (d σ) volume :=
    ((Spectral.husimiSymbol_nonIdempotency_le (Spectral.norm_scaledRadialWindowLp ℓ hℓ_pos)
      (hσ_pos σ) (hσ_le σ) (hσ_tr σ)).1.integral_prod_left).const_mul _
  have hd_le_r (σ : Fin q) : ∀ᵐ x : R3, d σ x ≤ r σ x := by
    filter_upwards
      [Spectral.husimiSymbol_scaledRadialWindow_momentum_integral_ae hℓ_pos
        (hσ_pos σ) (hσ_tr σ),
        (Spectral.husimiSymbol_nonIdempotency_le (Spectral.norm_scaledRadialWindowLp ℓ hℓ_pos)
          (hσ_pos σ) (hσ_le σ) (hσ_tr σ)).1.prod_right_ae] with x hx1 hx2
    dsimp only [d, r]
    refine mul_le_mul_of_nonneg_left (integral_mono hx2 hx1.1 fun p ↦ ?_) (by positivity)
    exact mul_le_of_le_one_right (hm_bd σ x p).1 (sub_le_self 1 (hm_bd σ x p).1)
  have hstab_ae (σ : Fin q) : ∀ᵐ x : R3,
      Spectral.bathtubStabConst * d σ x ^ 2 ≤ r σ x ^ (1 / 3 : ℝ) * Δ σ x ∧ 0 ≤ Δ σ x := by
    have hk_prod :=
      (Spectral.husimiSymbol_scaledRadialWindow_kinetic hℓ_pos (hσ_pos σ) (hσ_tr σ)
        (hσ_kin_fin σ)).1
    filter_upwards
      [Spectral.husimiSymbol_scaledRadialWindow_momentum_integral_ae hℓ_pos
        (hσ_pos σ) (hσ_tr σ),
        hk_prod.prod_right_ae] with x hx1 hx2
    have hcont : AEStronglyMeasurable (fun p : R3 ↦ m σ x p) volume :=
      ((Spectral.continuous_husimiSymbol (Spectral.scaledRadialWindowLp ℓ hℓ_pos)
        (LiebThirring.spinDiagonalBlock σ γ)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbat := Spectral.bathtub_kinetic_stability hcont (hm_bd σ x) hx1.1 hx2
    refine ⟨hbat, ?_⟩
    rcases eq_or_lt_of_le (hr_nn σ x) with h0 | hpos
    · dsimp only [Δ]
      rw [← h0, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0), mul_zero, sub_zero]
      exact hk_nn σ x
    · have hnn : 0 ≤ r σ x ^ (1 / 3 : ℝ) * Δ σ x :=
        le_trans (mul_nonneg hcstab_pos.le (sq_nonneg _)) hbat
      exact nonneg_of_mul_nonneg_right hnn (Real.rpow_pos_of_pos hpos _)
  have hr53_int (σ : Fin q) : Integrable (fun x : R3 ↦ r σ x ^ (5 / 3 : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : R3 ↦ r σ x ^ (5 / 3 : ℝ)) volume :=
      ((hr_int σ).aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
    have hdom := (hk_int σ).const_mul Spectral.bathtubKineticConst⁻¹
    refine hdom.mono' hmeas ?_
    filter_upwards [hstab_ae σ] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr_nn σ x) _)]
    have hc_pos : 0 < Spectral.bathtubKineticConst := by
      rw [Spectral.bathtubKineticConst_eq]
      exact mul_pos (by positivity) LiebThirring.thomasFermiKineticConst_pos
    have hle : Spectral.bathtubKineticConst * r σ x ^ (5 / 3 : ℝ) ≤ k σ x := by
      dsimp only [Δ] at hx; linarith
    have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h1
    exact h1
  have hΔ_int (σ : Fin q) : Integrable (Δ σ) volume :=
    (hk_int σ).sub ((hr53_int σ).const_mul Spectral.bathtubKineticConst)
  let ρtilde : R3 → ℝ := fun x ↦ ∑ σ : Fin q, r σ x
  have hρt_nn (x : R3) : 0 ≤ ρtilde x := Finset.sum_nonneg fun σ _ ↦ hr_nn σ x
  have hρt_int : Integrable ρtilde volume := integrable_finset_sum_real _ fun σ _ ↦ hr_int σ
  have hρt_ae_conv : ρtilde =ᵐ[volume] fun x : R3 ↦
      ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
        LiebThirring.spinOneBodyDensity γ y := by
    have hall : ∀ᵐ x : R3, ∀ σ : Fin q,
        r σ x = ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
          LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) y :=
      ae_all_iff.mpr fun σ ↦ (hr_ae_conv σ).mono fun x hx ↦ by
        rw [hx]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hneg : y - x = -(x - y) := by abel
        dsimp only
        rw [hneg, PotentialTheory.scaledRadialWindow_neg]
    filter_upwards [hall] with x hx
    dsimp only [ρtilde]
    simp_rw [hx]
    have hint_each (σ : Fin q) : Integrable (fun y : R3 ↦
        PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
          LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) y) volume := by
      obtain ⟨W, hW⟩ :=
        ((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).bounded_above_of_compact_support
          (hasCompactSupport_scaledRadialWindow_sq hℓ_pos)
      have hρσ := LiebThirring.integrable_oneBodyDensity (hσ_pos σ) (hσ_tr σ)
      refine (hρσ.const_mul W).mono'
        ((((PotentialTheory.continuous_scaledRadialWindow ℓ).comp
          (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable.mul
          hρσ.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      have hW' : PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 ≤ W := by
        simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hW (x - y)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (LiebThirring.oneBodyDensity_nonneg _ y))]
      exact mul_le_mul_of_nonneg_right hW' (LiebThirring.oneBodyDensity_nonneg _ y)
    rw [← integral_finset_sum_real _ fun σ _ ↦ hint_each σ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, ← LiebThirring.spinOneBodyDensity_def]
  have hρt_mass : ∫ x : R3, ρtilde x ≤ (Z : ℝ) := by
    rw [integral_congr_ae hρt_ae_conv,
      (convolution_window_integrable_and_integral hℓ_pos
        (LiebThirring.integrable_spinOneBodyDensity hγ_pos hγ_tr)).2,
      LiebThirring.integral_spinOneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr]
    exact hγ_N
  have hρt53_pt (x : R3) :
      (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst * ρtilde x ^ (5 / 3 : ℝ) ≤
        Spectral.bathtubKineticConst * ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ) := by
    have hj := rpow_five_thirds_sum_le hq (fun σ ↦ hr_nn σ x)
    have hconst : (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
        (q : ℝ) ^ (2 / 3 : ℝ) = Spectral.bathtubKineticConst := by
      rw [Spectral.bathtubKineticConst_eq]
      have hmul : (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ) =
          (2 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) hq_pos.le, div_mul_cancel₀ _ hq_pos.ne']
      calc (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
              (q : ℝ) ^ (2 / 3 : ℝ)
          = ((2 / (q : ℝ)) ^ (2 / 3 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ)) *
              LiebThirring.thomasFermiKineticConst := by ring
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst := by rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hj
      (mul_nonneg (show (0 : ℝ) ≤ (2 / (q : ℝ)) ^ (2 / 3 : ℝ) by positivity)
        LiebThirring.thomasFermiKineticConst_pos.le)
    calc (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
            ρtilde x ^ (5 / 3 : ℝ)
        ≤ (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
            ((q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ)) := by
              dsimp only [ρtilde]; exact h1
      _ = ((2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
            (q : ℝ) ^ (2 / 3 : ℝ)) * ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ) := by ring
      _ = Spectral.bathtubKineticConst * ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ) := by rw [hconst]
  have hρt53_int : Integrable (fun x : R3 ↦ ρtilde x ^ (5 / 3 : ℝ)) volume := by
    have hsum_int : Integrable (fun x : R3 ↦ ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ)) volume :=
      integrable_finset_sum_real _ fun σ _ ↦ hr53_int σ
    refine (hsum_int.const_mul ((q : ℝ) ^ (2 / 3 : ℝ))).mono'
      (hρt_int.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρt_nn x) _)]
    exact rpow_five_thirds_sum_le hq (fun σ ↦ hr_nn σ x)
  have hρt_tf : LiebThirring.IsThomasFermiDensity (Z : ℝ) ρtilde :=
    (LiebThirring.isThomasFermiDensity_iff (Z : ℝ) ρtilde).mpr
      ⟨hρt_nn, hρt_int, hρt53_int, hρt_mass⟩
  have hkin_low :
      (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
          (∫ x : R3, ρtilde x ^ (5 / 3 : ℝ)) +
        (∑ σ : Fin q, ∫ x : R3, Δ σ x) ≤
      LiebThirring.spinKineticEnergy γ + (11 / 2 : ℝ) * (Z : ℝ) ^ 2 := by
    have hΔ_sum : (∑ σ : Fin q, ∫ x : R3, Δ σ x) =
        (∑ σ : Fin q, ∫ x : R3, k σ x) -
          Spectral.bathtubKineticConst *
            ∫ x : R3, ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ) := by
      have h1 (σ : Fin q) : ∫ x : R3, Δ σ x =
          (∫ x : R3, k σ x) - Spectral.bathtubKineticConst * ∫ x : R3, r σ x ^ (5 / 3 : ℝ) := by
        dsimp only [Δ]
        rw [integral_sub (hk_int σ) ((hr53_int σ).const_mul _),
          integral_const_mul Spectral.bathtubKineticConst]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← integral_finset_sum_real _ fun σ _ ↦ hr53_int σ]
    have hint_le :
        (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
            (∫ x : R3, ρtilde x ^ (5 / 3 : ℝ)) ≤
          Spectral.bathtubKineticConst * ∫ x : R3, ∑ σ : Fin q, r σ x ^ (5 / 3 : ℝ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (hρt53_int.const_mul _)
        ((integrable_finset_sum_real _ fun σ _ ↦ hr53_int σ).const_mul _) hρt53_pt
    have hloc : (11 / (2 * ℓ ^ 2)) * γ.nuclearENorm.toReal ≤ (11 / 2 : ℝ) * (Z : ℝ) ^ 2 := by
      have h1 : 11 / (2 * ℓ ^ 2) = (11 / 2 : ℝ) * (Z : ℝ) := by
        rw [hℓ_sq]; field_simp [hZ_pos.ne']
      rw [h1]
      calc (11 / 2 : ℝ) * (Z : ℝ) * γ.nuclearENorm.toReal
          ≤ (11 / 2 : ℝ) * (Z : ℝ) * (Z : ℝ) := mul_le_mul_of_nonneg_left hγ_N (by positivity)
        _ = (11 / 2 : ℝ) * (Z : ℝ) ^ 2 := by ring
    linarith only [hΔ_sum, hk_sum_eq, hint_le, hloc]
  have hD_low : LiebThirring.directCoulombEnergy ρtilde ≤
      LiebThirring.directCoulombEnergy (LiebThirring.spinOneBodyDensity γ) := by
    rw [directCoulombEnergy_congr_ae hρt_ae_conv]
    have hconv_eq : (fun x : R3 ↦ ∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
        LiebThirring.spinOneBodyDensity γ y) =
        fun x : R3 ↦ ∫ u : R3, LiebThirring.spinOneBodyDensity γ (x - u) *
          PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
      ext x; exact (convolution_window_eq (LiebThirring.spinOneBodyDensity γ) x).symm
    rw [hconv_eq]
    exact PotentialTheory.directCoulombEnergy_conv_le
      (LiebThirring.spinOneBodyDensity_nonneg γ)
      (LiebThirring.integrable_spinOneBodyDensity hγ_pos hγ_tr)
      (fun u ↦ sq_nonneg _) (integrable_scaledRadialWindow_sq hℓ_pos)
      (PotentialTheory.integral_scaledRadialWindow_sq hℓ_pos)
      (LiebThirring.integrable_directCoulomb_of_isAdmissibleDensityMatrix hγ_adm).1
  have hAtt_upp : LiebThirring.spinNuclearAttraction (Z : ℝ) γ ≤
      (Z : ℝ) * (∫ x : R3, ρtilde x / ‖x‖) +
        (C_K / cLT + C_Y) * (Z : ℝ) ^ (111 / 48 : ℝ) := by
    have hρ_div : Integrable (fun x : R3 ↦ LiebThirring.spinOneBodyDensity γ x / ‖x‖) volume := by
      have h0 := (LiebThirring.integrable_and_integral_spinOneBodyDensity_div_norm_sub
        (0 : R3) zero_lt_one hγ_adm).1
      simpa only [sub_zero] using h0
    have hge := (integral_conv_window_div_norm_ge hℓ_pos
      (LiebThirring.spinOneBodyDensity_nonneg γ)
      (LiebThirring.integrable_spinOneBodyDensity hγ_pos hγ_tr) hρ_div).2
    have hconv_div_eq : (∫ x : R3, ρtilde x / ‖x‖) =
        ∫ x : R3, (∫ y : R3, PotentialTheory.scaledRadialWindow ℓ (x - y) ^ 2 *
          LiebThirring.spinOneBodyDensity γ y) / ‖x‖ :=
      integral_congr_ae (hρt_ae_conv.mono fun x hx ↦ by dsimp only; rw [hx])
    have hsplit := (integral_add_compl
      (isOpen_ball (x := (0 : R3)) (ε := ℓ)).measurableSet hρ_div).symm
    obtain ⟨hρ53_int, hLT⟩ := Spectral.liebThirring_kinetic_spin hq hγ_adm
    let η : ℝ := (Z : ℝ) ^ (-(25 / 24 : ℝ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hZ_pos _
    have hball := (hCY_bd (LiebThirring.spinOneBodyDensity_nonneg γ) hρ53_int hℓ_pos hη_pos).2
    have hρ53_bd : ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ) ≤
        (C_K / cLT) * (Z : ℝ) ^ (7 / 3 : ℝ) := by
      have h1 : cLT * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ) ≤
          C_K * (Z : ℝ) ^ (7 / 3 : ℝ) := hLT.trans hT_bd
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcLT_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcLT_pos.ne', one_mul] at h2
      simpa only [div_eq_mul_inv, mul_comm cLT⁻¹, mul_assoc] using h2
    have hterm1 : (Z : ℝ) * (η * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) ≤
        (C_K / cLT) * (Z : ℝ) ^ (111 / 48 : ℝ) := by
      have hZpow : (Z : ℝ) * (η * (Z : ℝ) ^ (7 / 3 : ℝ)) = (Z : ℝ) ^ (110 / 48 : ℝ) := by
        dsimp only [η]
        calc (Z : ℝ) * ((Z : ℝ) ^ (-(25 / 24 : ℝ)) * (Z : ℝ) ^ (7 / 3 : ℝ))
            = (Z : ℝ) ^ (1 : ℝ) * ((Z : ℝ) ^ (-(25 / 24 : ℝ)) * (Z : ℝ) ^ (7 / 3 : ℝ)) := by
              rw [Real.rpow_one]
          _ = (Z : ℝ) ^ ((1 : ℝ) + (-(25 / 24 : ℝ) + 7 / 3)) := by
              rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
          _ = (Z : ℝ) ^ (110 / 48 : ℝ) := by norm_num
      have hmono : (Z : ℝ) ^ (110 / 48 : ℝ) ≤ (Z : ℝ) ^ (111 / 48 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      calc (Z : ℝ) * (η * ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ))
          ≤ (Z : ℝ) * (η * ((C_K / cLT) * (Z : ℝ) ^ (7 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ53_bd hη_pos.le) hZ_pos.le
        _ = (C_K / cLT) * ((Z : ℝ) * (η * (Z : ℝ) ^ (7 / 3 : ℝ))) := by ring
        _ = (C_K / cLT) * (Z : ℝ) ^ (110 / 48 : ℝ) := by rw [hZpow]
        _ ≤ (C_K / cLT) * (Z : ℝ) ^ (111 / 48 : ℝ) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    have hterm2 : (Z : ℝ) * (C_Y * η ^ (-(3 / 2 : ℝ)) * ℓ ^ (1 / 2 : ℝ)) =
        C_Y * (Z : ℝ) ^ (111 / 48 : ℝ) := by
      have hηp : η ^ (-(3 / 2 : ℝ)) = (Z : ℝ) ^ (25 / 16 : ℝ) := by
        dsimp only [η]; rw [← Real.rpow_mul hZ_pos.le]; norm_num
      have hℓp : ℓ ^ (1 / 2 : ℝ) = (Z : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp only [ℓ]; rw [← Real.rpow_mul hZ_pos.le]; norm_num
      have hZpow : (Z : ℝ) * ((Z : ℝ) ^ (25 / 16 : ℝ) * (Z : ℝ) ^ (-(1 / 4 : ℝ))) =
          (Z : ℝ) ^ (111 / 48 : ℝ) := by
        calc (Z : ℝ) * ((Z : ℝ) ^ (25 / 16 : ℝ) * (Z : ℝ) ^ (-(1 / 4 : ℝ)))
            = (Z : ℝ) ^ (1 : ℝ) * ((Z : ℝ) ^ (25 / 16 : ℝ) * (Z : ℝ) ^ (-(1 / 4 : ℝ))) := by
              rw [Real.rpow_one]
          _ = (Z : ℝ) ^ ((1 : ℝ) + (25 / 16 + -(1 / 4))) := by
              rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
          _ = (Z : ℝ) ^ (111 / 48 : ℝ) := by norm_num
      calc (Z : ℝ) * (C_Y * η ^ (-(3 / 2 : ℝ)) * ℓ ^ (1 / 2 : ℝ))
          = C_Y * ((Z : ℝ) * ((Z : ℝ) ^ (25 / 16 : ℝ) * (Z : ℝ) ^ (-(1 / 4 : ℝ)))) := by
            rw [hηp, hℓp]; ring
        _ = C_Y * (Z : ℝ) ^ (111 / 48 : ℝ) := by rw [hZpow]
    rw [LiebThirring.spinNuclearAttraction_def, hsplit, mul_add, hconv_div_eq]
    have h1 := mul_le_mul_of_nonneg_left hge hZ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hball hZ_pos.le
    rw [mul_add, hterm2] at h2
    linarith only [h1, h2, hterm1]
  have hEx_upp : LiebThirring.exchangeEnergy γ.posSqrt ≤
      Real.sqrt (2 * C_K) * (Z : ℝ) ^ (111 / 48 : ℝ) := by
    have h1 := exchangeEnergy_posSqrt_le_sqrt hγ_adm
    have h2 : 2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal ≤
        (2 * C_K) * (Z : ℝ) ^ (10 / 3 : ℝ) := by
      have hZ103 : (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ) = (Z : ℝ) ^ (10 / 3 : ℝ) := by
        calc (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ)
            = (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Z : ℝ) ^ ((7 / 3 : ℝ) + 1) := (Real.rpow_add hZ_pos _ _).symm
          _ = (Z : ℝ) ^ (10 / 3 : ℝ) := by norm_num
      calc 2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal
          ≤ 2 * (C_K * (Z : ℝ) ^ (7 / 3 : ℝ)) * (Z : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT_bd (by norm_num)) hγ_N
              ENNReal.toReal_nonneg (by positivity)
        _ = (2 * C_K) * ((Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ)) := by ring
        _ = (2 * C_K) * (Z : ℝ) ^ (10 / 3 : ℝ) := by rw [hZ103]
    have h3 : Real.sqrt ((2 * C_K) * (Z : ℝ) ^ (10 / 3 : ℝ)) =
        Real.sqrt (2 * C_K) * (Z : ℝ) ^ (5 / 3 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((Z : ℝ) ^ (10 / 3 : ℝ)),
        ← Real.rpow_mul hZ_pos.le, show (10 / 3 : ℝ) * (1 / 2 : ℝ) = 5 / 3 by norm_num]
    have h4 : (Z : ℝ) ^ (5 / 3 : ℝ) ≤ (Z : ℝ) ^ (111 / 48 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    exact (h1.trans (Real.sqrt_le_sqrt h2)).trans
      (by rw [h3]; exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  let α : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (1 / 3 : ℝ)
  let ρt₁ : R3 → ℝ := fun x ↦ (Z : ℝ)⁻¹ * α ^ (-3 : ℝ) * ρtilde (α⁻¹ • x)
  obtain ⟨hρt₁_tf, hscale⟩ := thomasFermi_scaling_eq hq hZ_pos hρt_tf
  have hZ2_le : (Z : ℝ) ^ 2 ≤ (Z : ℝ) ^ (111 / 48 : ℝ) := by
    rw [← Real.rpow_natCast (Z : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
  have h1_le : (1 : ℝ) ≤ (Z : ℝ) ^ (111 / 48 : ℝ) :=
    Real.one_le_rpow hZ1 (by norm_num)
  have hsub_le : C_sub * (Z : ℝ) ^ (111 / 48 : ℝ) ≤ err_tol * (Z : ℝ) ^ (7 / 3 : ℝ) := by
    have hZ_err_lt : (C_sub / err_tol) ^ (48 : ℕ) < (Z : ℝ) := by
      have h1 : (C_sub / err_tol) ^ (48 : ℕ) < (N_err : ℝ) := by
        dsimp only [N_err]
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.le_ceil _).trans_lt (lt_add_one _)
      exact h1.trans_le (Nat.cast_le.mpr hZ_err)
    have hpow : C_sub / err_tol < (Z : ℝ) ^ (1 / 48 : ℝ) := by
      have hnn : 0 ≤ C_sub / err_tol := by positivity
      rw [← Real.rpow_natCast (C_sub / err_tol) 48] at hZ_err_lt
      have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hnn 48) hZ_err_lt
        (by norm_num : (0 : ℝ) < 1 / 48)
      rw [← Real.rpow_mul hnn, show (48 : ℝ) * (1 / 48 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hp
      exact hp
    have h1 := (div_lt_iff₀ herr_tol_pos).mp hpow
    have hZ73 : (Z : ℝ) ^ (7 / 3 : ℝ) = (Z : ℝ) ^ (1 / 48 : ℝ) * (Z : ℝ) ^ (111 / 48 : ℝ) := by
      rw [← Real.rpow_add hZ_pos]; norm_num
    rw [hZ73]
    have h2 := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hZ_pos.le (111 / 48 : ℝ))
    linarith only [h2]
  have hcomb :
      c_q * (Z : ℝ) ^ (7 / 3 : ℝ) *
          (LiebThirring.thomasFermiEnergy 1 ρt₁ - LiebThirring.thomasFermiHydrogenEnergy) +
        (∑ σ : Fin q, ∫ x : R3, Δ σ x) ≤
      c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * ε₁ + err_tol * (Z : ℝ) ^ (7 / 3 : ℝ) := by
    have hD_def : LiebThirring.directCoulombEnergy ρtilde =
        (1 / 2 : ℝ) * ∫ x : R3, ∫ y : R3, ρtilde x * ρtilde y / ‖x - y‖ :=
      LiebThirring.directCoulombEnergy_def ρtilde
    have hM_def : LiebThirring.mullerEnergy (Z : ℝ) γ =
        LiebThirring.spinKineticEnergy γ - LiebThirring.spinNuclearAttraction (Z : ℝ) γ +
          LiebThirring.directCoulombEnergy (LiebThirring.spinOneBodyDensity γ) -
          LiebThirring.exchangeEnergy γ.posSqrt :=
      LiebThirring.mullerEnergy_def (Z : ℝ) γ
    have htot_err : (11 / 2 : ℝ) * (Z : ℝ) ^ 2 + (C_K / cLT + C_Y) * (Z : ℝ) ^ (111 / 48 : ℝ) +
        Real.sqrt (2 * C_K) * (Z : ℝ) ^ (111 / 48 : ℝ) + 1 ≤
        C_sub * (Z : ℝ) ^ (111 / 48 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hZ2_le (by norm_num : (0 : ℝ) ≤ 11 / 2)
      dsimp only [C_sub]
      linarith only [ha, h1_le]
    have hscale' : (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
          (∫ x : R3, ρtilde x ^ (5 / 3 : ℝ)) -
        (Z : ℝ) * (∫ x : R3, ρtilde x / ‖x‖) +
        (1 / 2 : ℝ) * ∫ x : R3, ∫ y : R3, ρtilde x * ρtilde y / ‖x - y‖ =
        c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * LiebThirring.thomasFermiEnergy 1 ρt₁ := hscale
    linarith only [hM_def, hE_le_upp, hkin_low, hD_low, hD_def, hAtt_upp, hEx_upp, hscale',
      htot_err, hsub_le]
  have hTF_nn : 0 ≤ LiebThirring.thomasFermiEnergy 1 ρt₁ -
      LiebThirring.thomasFermiHydrogenEnergy :=
    sub_nonneg.mpr (thomasFermiEnergy_ge_hydrogen hρt₁_tf)
  have hΔ_sum_nn : 0 ≤ ∑ σ : Fin q, ∫ x : R3, Δ σ x :=
    Finset.sum_nonneg fun σ _ ↦ integral_nonneg_of_ae ((hstab_ae σ).mono fun _ h ↦ h.2)
  have hTF_gap : LiebThirring.thomasFermiEnergy 1 ρt₁ -
      LiebThirring.thomasFermiHydrogenEnergy ≤ ε₂ := by
    have h1 : c_q * (Z : ℝ) ^ (7 / 3 : ℝ) *
        (LiebThirring.thomasFermiEnergy 1 ρt₁ - LiebThirring.thomasFermiHydrogenEnergy) ≤
        c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * ε₂ := by
      have hε1_le : ε₁ ≤ ε₂ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have herr_le : err_tol ≤ c_q * (ε₂ / 2) := min_le_left _ _
      have ha := mul_le_mul_of_nonneg_left hε1_le
        (show 0 ≤ c_q * (Z : ℝ) ^ (7 / 3 : ℝ) by positivity)
      have hb := mul_le_mul_of_nonneg_right herr_le (Real.rpow_nonneg hZ_pos.le (7 / 3 : ℝ))
      linarith only [hcomb, hΔ_sum_nn, ha, hb]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hΔ_bd : (∑ σ : Fin q, ∫ x : R3, Δ σ x) ≤ ε₂ * (Z : ℝ) ^ (7 / 3 : ℝ) := by
    have hε1_le : ε₁ ≤ ε₂ / (2 * c_q) := le_trans (min_le_left _ _) (min_le_right _ _)
    have herr_le : err_tol ≤ ε₂ / 2 := min_le_right _ _
    have hcε : c_q * ε₁ ≤ ε₂ / 2 := by
      have h := mul_le_mul_of_nonneg_left hε1_le hcq_pos.le
      have heq : c_q * (ε₂ / (2 * c_q)) = ε₂ / 2 := by field_simp [hcq_pos.ne']
      linarith only [h, heq]
    have h1 : c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * ε₁ + err_tol * (Z : ℝ) ^ (7 / 3 : ℝ) ≤
        ε₂ * (Z : ℝ) ^ (7 / 3 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_right hcε (Real.rpow_nonneg hZ_pos.le (7 / 3 : ℝ))
      have hb := mul_le_mul_of_nonneg_right herr_le (Real.rpow_nonneg hZ_pos.le (7 / 3 : ℝ))
      have hre : c_q * (Z : ℝ) ^ (7 / 3 : ℝ) * ε₁ = (c_q * ε₁) * (Z : ℝ) ^ (7 / 3 : ℝ) := by ring
      linarith only [ha, hb, hre]
    have hTF_term_nn : 0 ≤ c_q * (Z : ℝ) ^ (7 / 3 : ℝ) *
        (LiebThirring.thomasFermiEnergy 1 ρt₁ - LiebThirring.thomasFermiHydrogenEnergy) :=
      mul_nonneg (by positivity) hTF_nn
    linarith only [hcomb, h1, hTF_term_nn]
  have hnonid_le : (γ ∘L (1 - γ)).nuclearENorm.toReal ≤ ∑ σ : Fin q, ∫ x : R3, d σ x := by
    refine (Spectral.spin_nonIdempotency_le_sum_diagonal hγ_pos hγ_le hγ_tr).trans ?_
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hbl := (Spectral.husimiSymbol_nonIdempotency_le
      (Spectral.norm_scaledRadialWindowLp ℓ hℓ_pos) (hσ_pos σ) (hσ_le σ) (hσ_tr σ)).2
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
      finrank_euclideanSpace_fin
    rw [hfinrank] at hbl
    simp only [Nat.cast_ofNat] at hbl
    dsimp only [d, m]
    rw [integral_const_mul]
    exact hbl
  exact hnonid_le.trans (nonIdempotency_sum_le_of_tf_and_excess hq hδ hZ_pos hr_nn hd_nn
    hr_int hd_int hΔ_int hd_le_r hstab_ae hρt_mass hR₀_pos hR₀_bd ht_pos ht6 rfl rfl hs_pos
    hs3 hε₂_tail hε₂_kin hρt₁_tf hTF_gap hΔ_bd)

end LowerBoundAndStability

/-! ### 3. Siedentop's Theorem: $E_{\mathrm{M}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3})$ -/

section MainTheorem

/-- **Siedentop's Müller–Hartree–Fock asymptotic equivalence (2009, 2014)**: for every fixed spin
multiplicity $q \ge 1$, the neutral atomic Müller ground state energy agrees with the neutral
Hartree–Fock ground state energy up to $o(Z^{5/3})$ as $Z \to \infty$:
$$E_{\mathrm{M}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}).$$ -/
theorem muller_sub_hartreeFock_isLittleO {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦
      LiebThirring.mullerGroundStateEnergy q Z -
        LiebThirring.hartreeFockGroundStateEnergy q Z) =o[Filter.atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C_K, hCK_pos, hCK_bd⟩ := spinKineticEnergy_le_of_mullerEnergy_nonpos hq
  let S : ℝ := Real.sqrt (2 * C_K)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let u : ℝ := min 1 (c / (6 * S))
  have hu_pos : 0 < u := lt_min zero_lt_one (by positivity)
  have hu_le1 : u ≤ 1 := min_le_left _ _
  have hu_le_c : 3 * S * u ≤ c / 2 := by
    have h1 : u ≤ c / (6 * S) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * S by positivity)
    have h3 : 3 * S * (c / (6 * S)) = c / 2 := by field_simp [hS_pos.ne']; ring
    linarith
  let δ : ℝ := u ^ 4
  have hδ_pos : 0 < δ := pow_pos hu_pos 4
  obtain ⟨N_nid, hN_nid⟩ := muller_near_minimizer_nonIdempotency_bound hq hδ_pos
  have hupp_ev := hartreeFockGroundStateEnergy_upper_bound hq
    (show 0 < (-LiebThirring.thomasFermiHydrogenEnergy) / 2 by
      linarith [LiebThirring.thomasFermiHydrogenEnergy_neg])
  rw [Filter.eventually_atTop] at hupp_ev
  obtain ⟨N_upp, hN_upp⟩ := hupp_ev
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  let neg_tol : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * ((-LiebThirring.thomasFermiHydrogenEnergy) / 2)
  have hnegtol_pos : 0 < neg_tol :=
    mul_pos (by positivity) (by linarith [LiebThirring.thomasFermiHydrogenEnergy_neg])
  let N_neg : ℕ := Nat.ceil (1 / neg_tol) + 1
  let N₀ : ℕ := max (max N_nid N_upp) (max 1 N_neg)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun Z hZ ↦ ?_⟩
  have hZ_nid : N_nid ≤ Z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZ
  have hZ_upp : N_upp ≤ Z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZ
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hZ
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := lt_of_lt_of_le zero_lt_one hZ1
  have hZ_neg_lt : 1 / neg_tol < (Z : ℝ) := by
    have h1 : 1 / neg_tol < (N_neg : ℝ) := by
      dsimp only [N_neg]
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hle : N_neg ≤ Z := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hZ
    exact h1.trans_le (Nat.cast_le.mpr hle)
  have hEM_le_neg1 : LiebThirring.mullerGroundStateEnergy q Z ≤ -1 := by
    have h1 := (LiebThirring.mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z).trans
      (hN_upp Z hZ_upp)
    have hZ_le73 : (Z : ℝ) ≤ (Z : ℝ) ^ (7 / 3 : ℝ) := by
      calc (Z : ℝ) = (Z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Z : ℝ) ^ (7 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    have h2 : 1 < neg_tol * (Z : ℝ) :=
      (div_lt_iff₀ hnegtol_pos).mp hZ_neg_lt |>.trans_eq (mul_comm _ _)
    have h3 : neg_tol * (Z : ℝ) ≤ neg_tol * (Z : ℝ) ^ (7 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hZ_le73 hnegtol_pos.le
    have h4 : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) *
        (LiebThirring.thomasFermiHydrogenEnergy + (-LiebThirring.thomasFermiHydrogenEnergy) / 2) =
        -(neg_tol * (Z : ℝ) ^ (7 / 3 : ℝ)) := by
      dsimp only [neg_tol]; ring
    linarith [h1, h2, h3, h4]
  let η : ℝ := min 1 ((c / 2) * (Z : ℝ) ^ (5 / 3 : ℝ))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hne : (LiebThirring.mullerEnergy (Z : ℝ) ''
      {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
        Lp ℂ 2 (LiebThirring.spinMeasure R3 q) |
        LiebThirring.IsParticleBoundedDensityMatrix (Z : ℝ) γ}).Nonempty :=
    ⟨0, 0, LiebThirring.isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
      LiebThirring.mullerEnergy_zero_op (Z : ℝ)⟩
  have hlt : sInf (LiebThirring.mullerEnergy (Z : ℝ) ''
      {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ]
        Lp ℂ 2 (LiebThirring.spinMeasure R3 q) |
        LiebThirring.IsParticleBoundedDensityMatrix (Z : ℝ) γ}) <
      LiebThirring.mullerGroundStateEnergy q Z + η := by
    rw [← LiebThirring.mullerGroundStateEnergy_def]; linarith
  obtain ⟨_, ⟨γ, hγ_pb, rfl⟩, hγ_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have hγ_near1 : LiebThirring.mullerEnergy (Z : ℝ) γ ≤
      LiebThirring.mullerGroundStateEnergy q Z + 1 :=
    le_trans hγ_lt.le (add_le_add le_rfl (min_le_left _ _))
  have hγ_nonpos : LiebThirring.mullerEnergy (Z : ℝ) γ ≤ 0 := by linarith
  have hT_bd : LiebThirring.spinKineticEnergy γ ≤ C_K * (Z : ℝ) ^ (7 / 3 : ℝ) :=
    hCK_bd hZ1 hγ_pb hγ_nonpos
  have hnid_bd : (γ ∘L (1 - γ)).nuclearENorm.toReal ≤ δ * (Z : ℝ) :=
    hN_nid Z hZ_nid γ hγ_pb hγ_near1
  obtain ⟨hγ_adm, hγ_N⟩ := (LiebThirring.isParticleBoundedDensityMatrix_iff (Z : ℝ) γ).mp hγ_pb
  have hZ103 : (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ) = (Z : ℝ) ^ (10 / 3 : ℝ) := by
    calc (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ)
        = (Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (Z : ℝ) ^ ((7 / 3 : ℝ) + 1) := (Real.rpow_add hZ_pos _ _).symm
      _ = (Z : ℝ) ^ (10 / 3 : ℝ) := by norm_num
  have hA_bd : Real.sqrt (2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal) ≤
      S * (Z : ℝ) ^ (5 / 3 : ℝ) := by
    have h1 : 2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal ≤
        (2 * C_K) * (Z : ℝ) ^ (10 / 3 : ℝ) := by
      calc 2 * LiebThirring.spinKineticEnergy γ * γ.nuclearENorm.toReal
          ≤ 2 * (C_K * (Z : ℝ) ^ (7 / 3 : ℝ)) * (Z : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT_bd (by norm_num)) hγ_N
              ENNReal.toReal_nonneg (by positivity)
        _ = (2 * C_K) * ((Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ)) := by ring
        _ = (2 * C_K) * (Z : ℝ) ^ (10 / 3 : ℝ) := by rw [hZ103]
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((Z : ℝ) ^ (10 / 3 : ℝ)),
      ← Real.rpow_mul hZ_pos.le, show (10 / 3 : ℝ) * (1 / 2 : ℝ) = 5 / 3 by norm_num]
  have hB_bd : Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
      (γ ∘L (1 - γ)).nuclearENorm.toReal) ≤ S * u ^ 2 * (Z : ℝ) ^ (5 / 3 : ℝ) := by
    have h1 : 2 * LiebThirring.spinKineticEnergy γ * (γ ∘L (1 - γ)).nuclearENorm.toReal ≤
        ((2 * C_K) * δ) * (Z : ℝ) ^ (10 / 3 : ℝ) := by
      calc 2 * LiebThirring.spinKineticEnergy γ * (γ ∘L (1 - γ)).nuclearENorm.toReal
          ≤ 2 * (C_K * (Z : ℝ) ^ (7 / 3 : ℝ)) * (δ * (Z : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT_bd (by norm_num)) hnid_bd
              ENNReal.toReal_nonneg (by positivity)
        _ = ((2 * C_K) * δ) * ((Z : ℝ) ^ (7 / 3 : ℝ) * (Z : ℝ)) := by ring
        _ = ((2 * C_K) * δ) * (Z : ℝ) ^ (10 / 3 : ℝ) := by rw [hZ103]
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show δ = (u ^ 2) ^ 2 by dsimp only [δ]; ring, Real.sqrt_sq (sq_nonneg u),
      Real.sqrt_eq_rpow ((Z : ℝ) ^ (10 / 3 : ℝ)), ← Real.rpow_mul hZ_pos.le,
      show (10 / 3 : ℝ) * (1 / 2 : ℝ) = 5 / 3 by norm_num]
  have hprod_bd : Real.sqrt (Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
        γ.nuclearENorm.toReal) *
      Real.sqrt (2 * LiebThirring.spinKineticEnergy γ *
        (γ ∘L (1 - γ)).nuclearENorm.toReal)) ≤ S * u * (Z : ℝ) ^ (5 / 3 : ℝ) := by
    have h1 := mul_le_mul hA_bd hB_bd (Real.sqrt_nonneg _) (by positivity)
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    have heq : (S * (Z : ℝ) ^ (5 / 3 : ℝ)) * (S * u ^ 2 * (Z : ℝ) ^ (5 / 3 : ℝ)) =
        (S * u * (Z : ℝ) ^ (5 / 3 : ℝ)) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hgap_γ : LiebThirring.hartreeFockEnergy (Z : ℝ) γ - LiebThirring.mullerEnergy (Z : ℝ) γ ≤
      (c / 2) * (Z : ℝ) ^ (5 / 3 : ℝ) := by
    have h1 := hartreeFockEnergy_sub_mullerEnergy_le (Z : ℝ) hγ_adm
    have hu2_le : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu_pos.le hu_le1
    have hSu2 : S * u ^ 2 * (Z : ℝ) ^ (5 / 3 : ℝ) ≤ S * u * (Z : ℝ) ^ (5 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le hS_pos.le)
        (Real.rpow_nonneg hZ_pos.le _)
    have h3 : (3 * S * u) * (Z : ℝ) ^ (5 / 3 : ℝ) ≤ (c / 2) * (Z : ℝ) ^ (5 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hu_le_c (Real.rpow_nonneg hZ_pos.le _)
    linarith [h1, hprod_bd, hB_bd, hSu2, h3]
  have hHF_le : LiebThirring.hartreeFockGroundStateEnergy q Z ≤
      LiebThirring.hartreeFockEnergy (Z : ℝ) γ := by
    rw [LiebThirring.hartreeFockGroundStateEnergy_def]
    exact csInf_le (LiebThirring.bddBelow_hartreeFockEnergy_image q (Nat.cast_nonneg Z))
      ⟨γ, hγ_pb, rfl⟩
  have hdiff_bd : LiebThirring.hartreeFockGroundStateEnergy q Z -
      LiebThirring.mullerGroundStateEnergy q Z ≤ c * (Z : ℝ) ^ (5 / 3 : ℝ) := by
    have hη_le : η ≤ (c / 2) * (Z : ℝ) ^ (5 / 3 : ℝ) := min_le_right _ _
    linarith [hHF_le, hgap_γ, hγ_lt, hη_le]
  have hnonpos : LiebThirring.mullerGroundStateEnergy q Z -
      LiebThirring.hartreeFockGroundStateEnergy q Z ≤ 0 :=
    sub_nonpos.mpr (LiebThirring.mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z)
  rw [Real.norm_of_nonpos hnonpos, Real.norm_of_nonneg (Real.rpow_nonneg hZ_pos.le _)]
  linarith

end MainTheorem

end PaperLib.Variational

end
