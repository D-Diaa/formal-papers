module

public import PaperLib.Optimization.Conic.VolumeCharacteristic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact Interval Volumes and Volume Characteristic Property for $\Lambda_2^1$ and $\mathbb{S}_+^2$

This module proves exact Lebesgue order-interval volumes and the volume characteristic property for
the $(2+1)$-dimensional Lorentz light cone $\Lambda_2^1$ and the $2 \times 2$ real positive
semidefinite cone $\mathbb{S}_+^2$ equipped with Frobenius Haar-Lebesgue measure, establishing their
common characteristic sequence $\gamma_m = \frac{24}{(3m - 1)(3m)(3m + 1)}$ via explicit Lorentz
boost scaling, polar-coordinate integration, and the linear cone isomorphism
$\mathbb{S}_+^2 \cong \Lambda_2^1$.

## Main declarations

- `Matrix.SymmFrobenius.instMeasurableSpace`, `Matrix.SymmFrobenius.instBorelSpace`: canonical
  Borel measurable space structure on `Matrix.SymmFrobenius n` (inducing Frobenius Haar-Lebesgue
  measure `MeasureTheory.volume` via Mathlib's finite-dimensional inner-product `MeasureSpace`).
- `PaperLib.Optimization.Conic.lorentzUnitVolume_two`: exact evaluation $\alpha_2 = \pi / 12$ of
  `lorentzUnitVolume 2`.
- `ProperCone.lorentzVolume_two_eq_volume_coneInterval`: exact Lebesgue volume
  `volume.real (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ) = lorentzVolume ρ`
  on $\Lambda_2^1$.
- `ProperCone.hasVolumeCharacteristic_secondOrderCone_two`: volume characteristic theorem for
  $\Lambda_2^1$ with `lorentzVolume` and `volumeCharLorentz 2`.
- `ProperCone.psdTwoLorentzEquiv`, `ProperCone.det_toMatrix_eq_lorentzQuad`,
  `ProperCone.psdTwoLorentzEquiv_mem_secondOrderCone_iff`: continuous linear cone isomorphism
  $\mathbb{S}^2 \simeq_L \mathbb{R} \oplus_2 \mathbb{R}^2$ identifying $\mathbb{S}_+^2$ with
  $\Lambda_2^1$ and $\det A$ with the Lorentz quadratic form.
- `PaperLib.Optimization.Conic.psdUnitVolume_two`: exact evaluation $\beta_2 = \sqrt{2}\pi / 6$ of
  `psdUnitVolume (Fin 2)`.
- `ProperCone.psdVolume_two_eq_volume_coneInterval`: exact Frobenius Haar-Lebesgue volume
  `volume.real (coneInterval (psdCone (Fin 2)) ρ) = psdVolume ρ`.
- `ProperCone.hasVolumeCharacteristic_psdCone_two`: volume characteristic theorem for
  $\mathbb{S}_+^2$ with `psdVolume` and `volumeCharPsd 2`.
-/

@[expose] public section

namespace Matrix.SymmFrobenius

/-- Canonical Borel measurable space structure on `Matrix.SymmFrobenius n` for finite `n`. -/
noncomputable instance instMeasurableSpace {n : Type*} [Fintype n] :
    MeasurableSpace (SymmFrobenius n) := borel (SymmFrobenius n)

/-- `Matrix.SymmFrobenius n` carries the Borel `σ`-algebra. -/
instance instBorelSpace {n : Type*} [Fintype n] :
    BorelSpace (SymmFrobenius n) := ⟨rfl⟩

end Matrix.SymmFrobenius

namespace ProperCone

open PaperLib.ProperCone (ConeLe coneLe_iff coneInterval mem_coneInterval_iff isClosed_coneInterval
  coneLe_secondOrderCone_iff HasVolumeCharacteristic)
open PaperLib.Optimization.Conic (lorentzUnitApex lorentzUnitApex_def lorentzUnitApex_fst
  lorentzUnitApex_snd lorentzUnitApex_mem_secondOrderCone lorentzUnitVolume lorentzUnitVolume_def
  lorentzUnitVolume_pos lorentzVolume lorentzVolume_apply psdUnitApex psdUnitApex_toMatrix
  psdUnitApex_mem_psdCone psdUnitVolume psdUnitVolume_eq_volume_coneInterval psdUnitVolume_pos
  psdVolume psdVolume_apply volumeCharLorentz volumeCharLorentz_two_eq volumeCharPsd
  volumeCharPsd_two_eq)

/-! ### Volume characteristic of the $(2+1)$ Lorentz light cone $\Lambda_2^1$ -/

section LorentzTwo

private noncomputable def lorentzTwoProdEquiv :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))))

private lemma lorentzTwoProdEquiv_fst (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (lorentzTwoProdEquiv z).1 = z.fst := rfl

private lemma lorentzTwoProdEquiv_snd_fst (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (lorentzTwoProdEquiv z).2.1 = z.snd.ofLp 0 := rfl

private lemma lorentzTwoProdEquiv_snd_snd (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (lorentzTwoProdEquiv z).2.2 = z.snd.ofLp 1 := rfl

private lemma measurePreserving_lorentzTwoProdEquiv :
    MeasureTheory.MeasurePreserving lorentzTwoProdEquiv
      MeasureTheory.volume MeasureTheory.volume :=
  ((MeasureTheory.MeasurePreserving.id (MeasureTheory.volume : MeasureTheory.Measure ℝ)).prod
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)))).comp
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (EuclideanSpace ℝ (Fin 2)))

private noncomputable def lorentzTwoCoordEquiv :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

private lemma measurePreserving_lorentzTwoCoordEquiv :
    MeasureTheory.MeasurePreserving lorentzTwoCoordEquiv
      MeasureTheory.volume MeasureTheory.volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.comp <|
    ((MeasureTheory.MeasurePreserving.id (MeasureTheory.volume : MeasureTheory.Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (EuclideanSpace ℝ (Fin 2)))

private lemma lorentzTwoCoordEquiv_zero (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    lorentzTwoCoordEquiv ρ 0 = ρ.fst := rfl

private lemma lorentzTwoCoordEquiv_one (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    lorentzTwoCoordEquiv ρ 1 = ρ.snd.ofLp 0 := rfl

private lemma lorentzTwoCoordEquiv_two (ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    lorentzTwoCoordEquiv ρ 2 = ρ.snd.ofLp 1 := rfl

private lemma lorentzTwo_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma mem_secondOrderCone_two_iff {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))} :
    ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ ρ.fst ∧ ρ.snd.ofLp 0 ^ 2 + ρ.snd.ofLp 1 ^ 2 ≤ ρ.fst ^ 2 := by
  rw [mem_secondOrderCone_iff, ← lorentzTwo_norm_sq]
  refine ⟨fun h ↦ ⟨(norm_nonneg ρ.snd).trans h, by nlinarith [norm_nonneg ρ.snd]⟩,
    fun ⟨h1, h2⟩ ↦ by nlinarith [norm_nonneg ρ.snd]⟩

private noncomputable def lorentzBoostMat (γ t₀ v₀ v₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => γ * t₀
    | 0, 1 => γ * v₀
    | 0, 2 => γ * v₁
    | 1, 0 => γ * v₀
    | 1, 1 => γ * (1 + v₀ ^ 2 / (1 + t₀))
    | 1, 2 => γ * (v₀ * v₁ / (1 + t₀))
    | 2, 0 => γ * v₁
    | 2, 1 => γ * (v₀ * v₁ / (1 + t₀))
    | 2, 2 => γ * (1 + v₁ ^ 2 / (1 + t₀))

private lemma lorentzBoostMat_det {γ t₀ v₀ v₁ : ℝ}
    (hnorm : t₀ ^ 2 - v₀ ^ 2 - v₁ ^ 2 = 1) (ht : 1 + t₀ ≠ 0) :
    (lorentzBoostMat γ t₀ v₀ v₁).det = γ ^ 3 := by
  rw [Matrix.det_fin_three]; dsimp [lorentzBoostMat]
  field_simp [ht]
  linear_combination γ ^ 3 * (1 + t₀) * hnorm

private lemma lorentzBoostMat_quad {γ t₀ v₀ v₁ : ℝ}
    (hnorm : t₀ ^ 2 - v₀ ^ 2 - v₁ ^ 2 = 1) (ht : 1 + t₀ ≠ 0) (z : Fin 3 → ℝ) :
    ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 0) ^ 2 -
      ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 1) ^ 2 -
      ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 2) ^ 2 =
      γ ^ 2 * (z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp [lorentzBoostMat]
  field_simp [ht]
  linear_combination
    γ ^ 2 * ((1 + t₀) * z 0 + v₀ * z 1 + v₁ * z 2) ^ 2 * hnorm

private lemma lorentzBoostMat_mul_inv {γ t₀ v₀ v₁ : ℝ}
    (hnorm : t₀ ^ 2 - v₀ ^ 2 - v₁ ^ 2 = 1) (ht : 1 + t₀ ≠ 0) (hγ : γ ≠ 0) :
    lorentzBoostMat γ⁻¹ t₀ (-v₀) (-v₁) * lorentzBoostMat γ t₀ v₀ v₁ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.isValue,
      ↓reduceIte] <;>
    dsimp [lorentzBoostMat] <;>
    field_simp [ht, hγ]
  · linear_combination hnorm
  · linear_combination v₀ * hnorm
  · linear_combination v₁ * hnorm
  · linear_combination -v₀ * hnorm
  · linear_combination -v₀ ^ 2 * hnorm
  · linear_combination -(v₀ * v₁) * hnorm
  · linear_combination -v₁ * hnorm
  · linear_combination -(v₀ * v₁) * hnorm
  · linear_combination -v₁ ^ 2 * hnorm

private lemma lorentzBoostMat_preserves_cone {γ t₀ v₀ v₁ : ℝ}
    (hγ : 0 < γ) (ht : 0 < t₀) (hnorm : t₀ ^ 2 - v₀ ^ 2 - v₁ ^ 2 = 1) {z : Fin 3 → ℝ}
    (hz0 : 0 ≤ z 0) (hzq : z 1 ^ 2 + z 2 ^ 2 ≤ z 0 ^ 2) :
    0 ≤ (lorentzBoostMat γ t₀ v₀ v₁).mulVec z 0 ∧
      ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 1) ^ 2 +
        ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 2) ^ 2 ≤
        ((lorentzBoostMat γ t₀ v₀ v₁).mulVec z 0) ^ 2 := by
  have ht1 : 1 + t₀ ≠ 0 := by linarith
  have hq := lorentzBoostMat_quad (γ := γ) hnorm ht1 z
  refine ⟨?_, by nlinarith [sq_nonneg γ]⟩
  have hcs : (v₀ * z 1 + v₁ * z 2) ^ 2 ≤ (v₀ ^ 2 + v₁ ^ 2) * (z 1 ^ 2 + z 2 ^ 2) := by
    nlinarith [sq_nonneg (v₀ * z 2 - v₁ * z 1)]
  have hle : (v₀ * z 1 + v₁ * z 2) ^ 2 ≤ (t₀ * z 0) ^ 2 := by
    have hv : v₀ ^ 2 + v₁ ^ 2 ≤ t₀ ^ 2 := by linarith
    calc (v₀ * z 1 + v₁ * z 2) ^ 2
        ≤ (v₀ ^ 2 + v₁ ^ 2) * (z 1 ^ 2 + z 2 ^ 2) := hcs
      _ ≤ t₀ ^ 2 * z 0 ^ 2 := mul_le_mul hv hzq (by positivity) (sq_nonneg t₀)
      _ = (t₀ * z 0) ^ 2 := by ring
  have hsum : 0 ≤ t₀ * z 0 + v₀ * z 1 + v₁ * z 2 := by
    nlinarith [mul_nonneg ht.le hz0]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp [lorentzBoostMat]
  nlinarith

private lemma lorentzTwo_radial_integral {s R q : ℝ} (hR0 : 0 < R) (hRs : R ≤ s) (hq : 0 ≤ q) :
    ∫ r in (0 : ℝ)..R, r * (s ^ 2 - r ^ 2) ^ q =
      ((s ^ 2) ^ (q + 1) - (s ^ 2 - R ^ 2) ^ (q + 1)) / (2 * (q + 1)) := by
  have hp : 0 < q + 1 := by linarith
  let F : ℝ → ℝ := fun r ↦ -(1 / (2 * (q + 1))) * (s ^ 2 - r ^ 2) ^ (q + 1)
  have hF_cont : ContinuousOn F (Set.Icc 0 R) :=
    (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
      (continuous_const.sub (continuous_pow 2)))).continuousOn
  have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) R, HasDerivAt F (r * (s ^ 2 - r ^ 2) ^ q) r := by
    intro r hr
    have hpos : 0 < s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ s ^ 2 - x ^ 2) (-(2 * r)) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa using hsq.const_sub (s ^ 2)
    have hrpow : HasDerivAt (fun x : ℝ ↦ (s ^ 2 - x ^ 2) ^ (q + 1))
        ((q + 1) * (s ^ 2 - r ^ 2) ^ ((q + 1) - 1) * (-(2 * r))) r := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hpos.ne')).comp r hsub
    convert hrpow.const_mul (-(1 / (2 * (q + 1)))) using 1
    rw [add_sub_cancel_right]; field_simp [hp.ne']
  have hint : IntervalIntegrable (fun r ↦ r * (s ^ 2 - r ^ 2) ^ q) MeasureTheory.volume 0 R :=
    (continuous_id.mul ((Real.continuous_rpow_const hq).comp
      (continuous_const.sub (continuous_pow 2)))).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le hF_cont hF_deriv hint]
  simp only [F, zero_pow two_ne_zero, sub_zero]; ring

private lemma lorentzTwo_disk_integral {s R q : ℝ} (hR0 : 0 < R) (hRs : R ≤ s) (hq : 0 ≤ q) :
    ∫ y : ℝ × ℝ,
        ({y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ R ^ 2}).indicator
          (fun y ↦ (s ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) ^ q) y =
      Real.pi * ((s ^ 2) ^ (q + 1) - (s ^ 2 - R ^ 2) ^ (q + 1)) / (q + 1) := by
  let D : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ R ^ 2}
  let g : ℝ × ℝ → ℝ := D.indicator fun y ↦ (s ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) ^ q
  let T : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
  rw [show (∫ y : ℝ × ℝ, g y) = ∫ p in polarCoord.target, p.1 • g (polarCoord.symm p) from
    (integral_comp_polarCoord_symm g).symm]
  have hset : ∫ p in polarCoord.target, p.1 • g (polarCoord.symm p) =
      ∫ p in T, (fun r : ℝ ↦ r * (s ^ 2 - r ^ 2) ^ q) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
      ← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet]
    congr 1; ext ⟨r, θ⟩
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have htrig : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      by_cases hr0 : 0 < r
      · have htgt : (r, θ) ∈ polarCoord.target := ⟨hr0, hθ⟩
        by_cases hrR : r ≤ R
        · have hmem : (r, θ) ∈ T := ⟨⟨hr0, hrR⟩, hθ⟩
          have hD : polarCoord.symm (r, θ) ∈ D := by
            simp only [D, polarCoord_symm_apply, Set.mem_ofPred_eq, htrig]; nlinarith
          rw [Set.indicator_of_mem htgt, Set.indicator_of_mem hmem]
          dsimp only [g]
          rw [Set.indicator_of_mem hD, polarCoord_symm_apply]
          simp only [smul_eq_mul, mul_one, htrig]
        · have hnot : (r, θ) ∉ T := fun h ↦ hrR h.1.2
          have hD : polarCoord.symm (r, θ) ∉ D := by
            simp only [D, polarCoord_symm_apply, Set.mem_ofPred_eq, htrig, not_le]; nlinarith
          rw [Set.indicator_of_mem htgt, Set.indicator_of_notMem hnot]
          dsimp only [g]
          rw [Set.indicator_of_notMem hD, smul_zero]
      · have hnot1 : (r, θ) ∉ polarCoord.target := fun h ↦ hr0 h.1
        have hnot2 : (r, θ) ∉ T := fun h ↦ hr0 h.1.1
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · have hnot1 : (r, θ) ∉ polarCoord.target := fun h ↦ hθ h.2
      have hnot2 : (r, θ) ∉ T := fun h ↦ hθ h.2
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  have hprod : ∫ p in T,
      (fun r : ℝ ↦ r * (s ^ 2 - r ^ 2) ^ q) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 =
      (∫ r in Set.Ioc (0 : ℝ) R, r * (s ^ 2 - r ^ 2) ^ q) *
        (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod_mul (fun r : ℝ ↦ r * (s ^ 2 - r ^ 2) ^ q)
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (0 : ℝ) R) (Set.Ioo (-Real.pi) Real.pi)
  rw [hset, hprod, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_of_le hR0.le, lorentzTwo_radial_integral hR0 hRs hq]
  field_simp [show q + 1 ≠ 0 by linarith]; ring

private lemma lorentzTwo_unit_interval_eq_preimage :
    coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) =
      lorentzTwoProdEquiv ⁻¹'
        {p : ℝ × (ℝ × ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (min p.1 (1 - p.1)) ^ 2} := by
  ext z
  simp only [mem_coneInterval_iff, mem_secondOrderCone_two_iff, coneLe_iff,
    Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, lorentzTwoProdEquiv_fst,
    lorentzTwoProdEquiv_snd_fst, lorentzTwoProdEquiv_snd_snd, WithLp.sub_fst,
    WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub, WithLp.ofLp_neg,
    Pi.neg_apply, neg_sq]
  constructor
  · rintro ⟨⟨hs0, h1⟩, hs1, h2⟩
    refine ⟨⟨hs0, by linarith⟩, ?_⟩
    rcases le_total z.fst (1 - z.fst) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  · rintro ⟨⟨hs0, hs1⟩, hmin⟩
    refine ⟨⟨hs0, ?_⟩, by linarith, ?_⟩
    · exact hmin.trans (pow_le_pow_left₀ (le_min hs0 (by linarith)) (min_le_left _ _) 2)
    · exact hmin.trans (pow_le_pow_left₀ (le_min hs0 (by linarith)) (min_le_right _ _) 2)

private lemma lorentzTwo_unit_outer_integral {m : ℕ} (hm : 1 ≤ m) :
    ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))),
      (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)) =
      ∫ s in (0 : ℝ)..1,
        if s ≤ 1 / 2 then Real.pi / ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ) + 1) * s ^ (3 * m - 1)
        else Real.pi / ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ) + 1) *
          (s ^ (3 * m - 1) - (2 * s - 1) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ) + 1)) := by
  let e₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  set q : ℝ := (3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by positivity
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hq1 : q + 1 = (3 * (m : ℝ) - 1) / 2 := by dsimp only [q]; rw [hm_cast]; ring
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (min p.1 (1 - p.1)) ^ 2}
  let f : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ (p.1 ^ 2 - (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ q
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (f := fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 ^ 2 + p.2.2 ^ 2)
        (g := fun p : ℝ × (ℝ × ℝ) ↦ (min p.1 (1 - p.1)) ^ 2) (by fun_prop) (by fun_prop))
  have hS_compact : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)))
      hS_closed ?_
    rintro ⟨s, y₁, y₂⟩ ⟨⟨hs0, hs1⟩, hy⟩
    have hmin_le : min s (1 - s) ≤ 1 := (min_le_left s (1 - s)).trans hs1
    have hmin_nn : 0 ≤ min s (1 - s) := le_min hs0 (by linarith)
    have hsq : y₁ ^ 2 + y₂ ^ 2 ≤ 1 := hy.trans (by nlinarith)
    exact ⟨⟨hs0, hs1⟩, ⟨by nlinarith [sq_nonneg y₂], by nlinarith [sq_nonneg y₂]⟩,
      ⟨by nlinarith [sq_nonneg y₁], by nlinarith [sq_nonneg y₁]⟩⟩
  have hf_cont : Continuous f :=
    (Real.continuous_rpow_const hq).comp
      ((continuous_pow 2).comp continuous_fst |>.sub
        (((continuous_pow 2).comp (continuous_fst.comp continuous_snd)).add
          ((continuous_pow 2).comp (continuous_snd.comp continuous_snd))))
  have hint_S : MeasureTheory.Integrable (S.indicator f) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff hS_closed.measurableSet).mpr
      (hf_cont.continuousOn.integrableOn_compact hS_compact)
  have hcomp : ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) e₀,
      (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ q = ∫ p, S.indicator f p := by
    rw [show coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) e₀ =
        lorentzTwoProdEquiv ⁻¹' S from lorentzTwo_unit_interval_eq_preimage]
    have hfun : ∀ z, (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ q = f (lorentzTwoProdEquiv z) := fun z ↦ by
      simp only [f, lorentzTwo_norm_sq, lorentzTwoProdEquiv_fst, lorentzTwoProdEquiv_snd_fst,
        lorentzTwoProdEquiv_snd_snd]
    simp_rw [hfun]
    rw [measurePreserving_lorentzTwoProdEquiv.setIntegral_preimage_emb
        lorentzTwoProdEquiv.measurableEmbedding f S,
      MeasureTheory.integral_indicator hS_closed.measurableSet]
  rw [hcomp, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod (S.indicator f) (by rwa [← MeasureTheory.Measure.volume_eq_prod])]
  have hsupp : (∫ s : ℝ, ∫ y : ℝ × ℝ, S.indicator f (s, y)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ y : ℝ × ℝ, S.indicator f (s, y) := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hz : ∀ y : ℝ × ℝ, S.indicator f (s, y) = 0 := fun y ↦
        Set.indicator_of_notMem (show (s, y) ∉ S from fun h ↦ hs h.1) _
      simp [hz]
  rw [hsupp, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hR0 : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
  let Ds : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ (min s (1 - s)) ^ 2}
  have hind : (fun y : ℝ × ℝ ↦ S.indicator f (s, y)) =
      Ds.indicator (fun y ↦ (s ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) ^ q) := by
    ext y; by_cases hy : y ∈ Ds
    · rw [Set.indicator_of_mem (show (s, y) ∈ S from ⟨⟨hs.1.le, hs.2.le⟩, hy⟩),
        Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (show (s, y) ∉ S from fun h ↦ hy h.2),
        Set.indicator_of_notMem hy]
  rw [hind, lorentzTwo_disk_integral hR0 (min_le_left s (1 - s)) hq]
  have hs_pow : (s ^ 2) ^ (q + 1) = s ^ (3 * m - 1) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le, hq1]
    have hnat : ((3 * m - 1 : ℕ) : ℝ) = (2 : ℕ) * ((3 * (m : ℝ) - 1) / 2) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * m)]; push_cast; ring
    rw [← hnat, Real.rpow_natCast]
  by_cases hhalf : s ≤ 1 / 2
  · simp only [hhalf, ↓reduceIte]
    rw [min_eq_left (by linarith : s ≤ 1 - s), sub_self,
      Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero, hs_pow]; ring
  · simp only [hhalf, ↓reduceIte]
    rw [min_eq_right (by linarith : 1 - s ≤ s),
      show s ^ 2 - (1 - s) ^ 2 = 2 * s - 1 by ring, hs_pow]; ring

private lemma lorentzTwo_linear_rpow_integral {m : ℕ} (hm : 1 ≤ m) :
    ∫ s in (1 / 2 : ℝ)..1,
        (2 * s - 1) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ) + 1) =
      1 / (3 * (m : ℝ) + 1) := by
  set q : ℝ := (3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by positivity
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hq1 : q + 1 = (3 * (m : ℝ) - 1) / 2 := by dsimp only [q]; rw [hm_cast]; ring
  have hq2 : q + 2 = (3 * (m : ℝ) + 1) / 2 := by rw [show q + 2 = (q + 1) + 1 by ring, hq1]; ring
  have hI : IntervalIntegrable (fun s : ℝ ↦ (2 * s - 1) ^ (q + 1)) MeasureTheory.volume (1 / 2) 1 :=
    ((Real.continuous_rpow_const (by linarith)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable (1 / 2) 1
  let G : ℝ → ℝ := fun s ↦ (2 * s - 1) ^ (q + 2) / (2 * (q + 2))
  have hG_cont : ContinuousOn G (Set.Icc (1 / 2) 1) :=
    (((Real.continuous_rpow_const (by linarith)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).div_const _).continuousOn
  have hG_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt G ((2 * s - 1) ^ (q + 1)) s := by
    intro s hs
    have hpos : 0 < 2 * s - 1 := by linarith [hs.1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    have hrp : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) ^ (q + 2))
        ((q + 2) * (2 * s - 1) ^ ((q + 2) - 1) * 2) s := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := q + 2) (Or.inl hpos.ne')).comp s hlin
    convert hrp.div_const (2 * (q + 2)) using 1
    rw [show (q + 2) - 1 = q + 1 by ring]; field_simp [show q + 2 ≠ 0 by linarith]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hG_cont hG_deriv hI]
  simp only [G, hq2]; norm_num [Real.zero_rpow (by linarith : (3 * (m : ℝ) + 1) / 2 ≠ 0)]

private lemma lorentzTwo_unit_integral {m : ℕ} (hm : 1 ≤ m) :
    ∫ z in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))),
      (z.fst ^ 2 - ‖z.snd‖ ^ 2) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)) =
      2 * Real.pi / ((3 * (m : ℝ) - 1) * (3 * (m : ℝ)) * (3 * (m : ℝ) + 1)) := by
  set q : ℝ := (3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by positivity
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hq1 : q + 1 = (3 * (m : ℝ) - 1) / 2 := by dsimp only [q]; rw [hm_cast]; ring
  have h3m1 : (0 : ℝ) < 3 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have h3m : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have h3m_add : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
  rw [lorentzTwo_unit_outer_integral hm]
  have hint_left : IntervalIntegrable (fun s : ℝ ↦ Real.pi / (q + 1) * s ^ (3 * m - 1))
      MeasureTheory.volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_pow (3 * m - 1))).intervalIntegrable 0 (1 / 2)
  have hI : IntervalIntegrable (fun s : ℝ ↦ (2 * s - 1) ^ (q + 1)) MeasureTheory.volume (1 / 2) 1 :=
    ((Real.continuous_rpow_const (by linarith)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable (1 / 2) 1
  have hint_right : IntervalIntegrable
      (fun s : ℝ ↦ Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1)))
      MeasureTheory.volume (1 / 2) 1 :=
    (((continuous_pow (3 * m - 1)).intervalIntegrable (1 / 2) 1).sub hI).const_mul _
  have hsplit_left :
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
        (if s ≤ 1 / 2 then Real.pi / (q + 1) * s ^ (3 * m - 1)
         else Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1))) =
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.pi / (q + 1) * s ^ (3 * m - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; simp only [hs.2, ↓reduceIte]
  have hsplit_right :
      ∫ s in (1 / 2 : ℝ)..1,
        (if s ≤ 1 / 2 then Real.pi / (q + 1) * s ^ (3 * m - 1)
         else Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1))) =
      ∫ s in (1 / 2 : ℝ)..1,
        Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [not_le.mpr hs.1, ↓reduceIte]
  have hInt1 : IntervalIntegrable
      (fun s : ℝ ↦ if s ≤ 1 / 2 then Real.pi / (q + 1) * s ^ (3 * m - 1)
        else Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1)))
      MeasureTheory.volume 0 (1 / 2) :=
    hint_left.congr fun s hs ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; simp only [hs.2, ↓reduceIte]
  have hInt2 : IntervalIntegrable
      (fun s : ℝ ↦ if s ≤ 1 / 2 then Real.pi / (q + 1) * s ^ (3 * m - 1)
        else Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1)))
      MeasureTheory.volume (1 / 2) 1 :=
    hint_right.congr fun s hs ↦ by
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
      simp only [not_le.mpr hs.1, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hsplit_left, hsplit_right]
  have h_pow_int : ∫ s in (0 : ℝ)..1, s ^ (3 * m - 1) = 1 / (3 * (m : ℝ)) := by
    rw [integral_pow, Nat.sub_add_cancel (by omega : 1 ≤ 3 * m), one_pow,
      zero_pow (by omega : 3 * m ≠ 0), sub_zero, Nat.cast_sub (by omega : 1 ≤ 3 * m)]
    push_cast; ring
  have hsub_right :
      ∫ s in (1 / 2 : ℝ)..1,
        Real.pi / (q + 1) * (s ^ (3 * m - 1) - (2 * s - 1) ^ (q + 1)) =
      Real.pi / (q + 1) *
        ((∫ s in (1 / 2 : ℝ)..1, s ^ (3 * m - 1)) -
          ∫ s in (1 / 2 : ℝ)..1, (2 * s - 1) ^ (q + 1)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((continuous_pow (3 * m - 1)).intervalIntegrable (1 / 2) 1) hI]
  rw [hsub_right, intervalIntegral.integral_const_mul,
    show Real.pi / (q + 1) * (∫ s in (0 : ℝ)..(1 / 2 : ℝ), s ^ (3 * m - 1)) +
      Real.pi / (q + 1) * ((∫ s in (1 / 2 : ℝ)..1, s ^ (3 * m - 1)) -
        ∫ s in (1 / 2 : ℝ)..1, (2 * s - 1) ^ (q + 1)) =
      Real.pi / (q + 1) * (((∫ s in (0 : ℝ)..(1 / 2 : ℝ), s ^ (3 * m - 1)) +
        ∫ s in (1 / 2 : ℝ)..1, s ^ (3 * m - 1)) -
        ∫ s in (1 / 2 : ℝ)..1, (2 * s - 1) ^ (q + 1)) by ring,
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_pow (3 * m - 1)).intervalIntegrable 0 (1 / 2))
      ((continuous_pow (3 * m - 1)).intervalIntegrable (1 / 2) 1),
    h_pow_int, lorentzTwo_linear_rpow_integral hm, hq1]
  field_simp [h3m1.ne', h3m.ne', h3m_add.ne']; ring

private lemma lorentzTwo_boost_map_cone_eq
    {ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hξ : ξ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)))
    (hpos : 0 < ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) :
    let γ : ℝ := √(ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2)
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      Matrix.toLin' (lorentzBoostMat γ⁻¹ (ξ.fst / γ) (-(ξ.snd.ofLp 0 / γ)) (-(ξ.snd.ofLp 1 / γ)))
    let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun ρ ↦ lorentzTwoCoordEquiv.symm (L (lorentzTwoCoordEquiv ρ))
    let e₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
    Measurable Φ ∧
      MeasureTheory.Measure.map Φ MeasureTheory.volume =
        ENNReal.ofReal (γ ^ 3) • MeasureTheory.volume ∧
      (∀ ρ, Φ ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
        ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
      Φ ⁻¹' (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) e₀) =
        coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ ∧
      ∀ ρ, ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 = γ ^ 2 * ((Φ ρ).fst ^ 2 - ‖(Φ ρ).snd‖ ^ 2) := by
  intro γ L Φ e₀
  have hγ : 0 < γ := Real.sqrt_pos.mpr hpos
  have hγsq : γ ^ 2 = ξ.fst ^ 2 - (ξ.snd.ofLp 0 ^ 2 + ξ.snd.ofLp 1 ^ 2) := by
    rw [← lorentzTwo_norm_sq]; exact Real.sq_sqrt hpos.le
  set t₀ : ℝ := ξ.fst / γ; set v₀ : ℝ := ξ.snd.ofLp 0 / γ; set v₁ : ℝ := ξ.snd.ofLp 1 / γ
  have hξ_fst : 0 < ξ.fst := by
    have h0 : 0 ≤ ξ.fst := (norm_nonneg ξ.snd).trans (mem_secondOrderCone_iff.mp hξ)
    nlinarith [sq_nonneg ‖ξ.snd‖]
  have ht₀ : 0 < t₀ := div_pos hξ_fst hγ
  have ht1 : 1 + t₀ ≠ 0 := by linarith
  have hnorm : t₀ ^ 2 - v₀ ^ 2 - v₁ ^ 2 = 1 := by
    simp only [t₀, v₀, v₁]; field_simp [hγ.ne']; linarith [hγsq]
  have hnorm' : t₀ ^ 2 - (-v₀) ^ 2 - (-v₁) ^ 2 = 1 := by simpa only [neg_sq] using hnorm
  let B : Matrix (Fin 3) (Fin 3) ℝ := lorentzBoostMat γ t₀ v₀ v₁
  let Binv : Matrix (Fin 3) (Fin 3) ℝ := lorentzBoostMat γ⁻¹ t₀ (-v₀) (-v₁)
  have hBBinv : Binv * B = 1 := lorentzBoostMat_mul_inv hnorm ht1 hγ.ne'
  have hBinvB : B * Binv = 1 := by
    simpa [B, Binv, inv_inv, neg_neg] using
      lorentzBoostMat_mul_inv (γ := γ⁻¹) (t₀ := t₀) (v₀ := -v₀) (v₁ := -v₁)
        hnorm' ht1 (inv_ne_zero hγ.ne')
  have hL_det : LinearMap.det L = (γ ^ 3)⁻¹ := by
    change LinearMap.det (Matrix.toLin' Binv) = (γ ^ 3)⁻¹
    rw [LinearMap.det_toLin', lorentzBoostMat_det hnorm' ht1, inv_pow]
  have hL_meas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hΦ_meas : Measurable Φ :=
    lorentzTwoCoordEquiv.symm.measurable.comp (hL_meas.comp lorentzTwoCoordEquiv.measurable)
  have hΦ_map : MeasureTheory.Measure.map Φ MeasureTheory.volume =
      ENNReal.ofReal (γ ^ 3) • MeasureTheory.volume := by
    have hdet : LinearMap.det L ≠ 0 := by rw [hL_det]; positivity
    calc MeasureTheory.Measure.map Φ MeasureTheory.volume
        = MeasureTheory.Measure.map lorentzTwoCoordEquiv.symm (MeasureTheory.Measure.map L
            (MeasureTheory.Measure.map lorentzTwoCoordEquiv MeasureTheory.volume)) := by
            rw [MeasureTheory.Measure.map_map hL_meas lorentzTwoCoordEquiv.measurable,
              MeasureTheory.Measure.map_map lorentzTwoCoordEquiv.symm.measurable
                (hL_meas.comp lorentzTwoCoordEquiv.measurable)]; rfl
      _ = ENNReal.ofReal (γ ^ 3) • MeasureTheory.volume := by
            rw [measurePreserving_lorentzTwoCoordEquiv.map_eq,
              MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar MeasureTheory.volume hdet,
              hL_det, inv_inv, abs_of_pos (pow_pos hγ 3),
              MeasureTheory.Measure.map_smul _ lorentzTwoCoordEquiv.symm.measurable.aemeasurable,
              measurePreserving_lorentzTwoCoordEquiv.symm.map_eq]
  have hcoord_mem : ∀ ρ, ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ lorentzTwoCoordEquiv ρ 0 ∧
        lorentzTwoCoordEquiv ρ 1 ^ 2 + lorentzTwoCoordEquiv ρ 2 ^ 2 ≤
          lorentzTwoCoordEquiv ρ 0 ^ 2 := fun ρ ↦ by
    rw [mem_secondOrderCone_two_iff, lorentzTwoCoordEquiv_zero, lorentzTwoCoordEquiv_one,
      lorentzTwoCoordEquiv_two]
  have hΦ_mem : ∀ ρ, Φ ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
    intro ρ; rw [hcoord_mem (Φ ρ), hcoord_mem ρ]
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply]
    refine ⟨fun ⟨h0, hq⟩ ↦ ?_, fun ⟨h0, hq⟩ ↦
      lorentzBoostMat_preserves_cone (inv_pos.mpr hγ) ht₀ hnorm' h0 hq⟩
    have hback := lorentzBoostMat_preserves_cone hγ ht₀ hnorm h0 hq
    rwa [Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec] at hback
  have hΦ_ξ : Φ ξ = e₀ := by
    have hBe₀ : B.mulVec (lorentzTwoCoordEquiv e₀) = lorentzTwoCoordEquiv ξ := by
      ext i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          lorentzTwoCoordEquiv_zero, lorentzTwoCoordEquiv_one, lorentzTwoCoordEquiv_two] <;>
        dsimp [B, lorentzBoostMat, e₀] <;>
        simp [t₀, v₀, v₁, mul_div_cancel₀ _ hγ.ne'] <;> rfl
    apply lorentzTwoCoordEquiv.injective
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply, ← hBe₀]
    change Binv.mulVec (B.mulVec (lorentzTwoCoordEquiv e₀)) = lorentzTwoCoordEquiv e₀
    rw [Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec]
  have hΦ_sub : ∀ ρ, Φ (ξ - ρ) = e₀ - Φ ρ := fun ρ ↦ by
    have hlin : lorentzTwoCoordEquiv (ξ - ρ) = lorentzTwoCoordEquiv ξ - lorentzTwoCoordEquiv ρ := by
      ext i; fin_cases i <;> rfl
    have hsub : lorentzTwoCoordEquiv (e₀ - Φ ρ) =
        lorentzTwoCoordEquiv e₀ - lorentzTwoCoordEquiv (Φ ρ) := by
      ext i; fin_cases i <;> rfl
    apply lorentzTwoCoordEquiv.injective
    rw [hsub, ← hΦ_ξ]; simp only [Φ, MeasurableEquiv.apply_symm_apply, hlin, map_sub]
  refine ⟨hΦ_meas, hΦ_map, hΦ_mem, ?_, ?_⟩
  · ext ρ; simp only [Set.mem_preimage, mem_coneInterval_iff, coneLe_iff, hΦ_mem, ← hΦ_sub]
  · intro ρ
    have h1 := lorentzBoostMat_quad (γ := γ⁻¹) hnorm' ht1 (lorentzTwoCoordEquiv ρ)
    have hcoord_q : ∀ x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
        x.fst ^ 2 - ‖x.snd‖ ^ 2 = lorentzTwoCoordEquiv x 0 ^ 2 -
          lorentzTwoCoordEquiv x 1 ^ 2 - lorentzTwoCoordEquiv x 2 ^ 2 := fun x ↦ by
      rw [lorentzTwo_norm_sq, lorentzTwoCoordEquiv_zero, lorentzTwoCoordEquiv_one,
        lorentzTwoCoordEquiv_two]; ring
    rw [hcoord_q ρ, hcoord_q (Φ ρ)]
    simp only [Φ, MeasurableEquiv.apply_symm_apply, L, Matrix.toLin'_apply]
    change _ = γ ^ 2 * (Binv.mulVec (lorentzTwoCoordEquiv ρ) 0 ^ 2 -
      Binv.mulVec (lorentzTwoCoordEquiv ρ) 1 ^ 2 - Binv.mulVec (lorentzTwoCoordEquiv ρ) 2 ^ 2)
    rw [h1]; field_simp [hγ.ne']

private lemma lorentzTwo_interior_integral
    {ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hξ : ξ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)))
    (hpos : 0 < ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ρ in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ,
      (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)) =
      (√(ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2)) ^ (3 * m) *
        (2 * Real.pi / ((3 * (m : ℝ) - 1) * (3 * (m : ℝ)) * (3 * (m : ℝ) + 1))) := by
  let e₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  set γ : ℝ := √(ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2)
  have hγ : 0 < γ := Real.sqrt_pos.mpr hpos
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    Matrix.toLin' (lorentzBoostMat γ⁻¹ (ξ.fst / γ) (-(ξ.snd.ofLp 0 / γ)) (-(ξ.snd.ofLp 1 / γ)))
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun ρ ↦ lorentzTwoCoordEquiv.symm (L (lorentzTwoCoordEquiv ρ))
  obtain ⟨hΦ_meas, hΦ_map, hΦ_mem, hpre, hquad⟩ := lorentzTwo_boost_map_cone_eq hξ hpos
  set q : ℝ := (3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by positivity
  have hfun_on : Set.EqOn
      (fun ρ ↦ (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ q)
      (fun ρ ↦ (γ ^ 2) ^ q * ((Φ ρ).fst ^ 2 - ‖(Φ ρ).snd‖ ^ 2) ^ q)
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ) := fun ρ hρ ↦ by
    dsimp only
    have hnn : 0 ≤ (Φ ρ).fst ^ 2 - ‖(Φ ρ).snd‖ ^ 2 := by
      have h1 := (mem_secondOrderCone_two_iff.mp ((hΦ_mem ρ).mpr hρ.1)).2
      rw [lorentzTwo_norm_sq]; linarith
    rw [hquad ρ, Real.mul_rpow (sq_nonneg γ) hnn]
  have hcont : Continuous (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
      (y.fst ^ 2 - ‖y.snd‖ ^ 2) ^ q) :=
    (Real.continuous_rpow_const hq).comp (by fun_prop)
  rw [MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet hfun_on,
    MeasureTheory.integral_const_mul, ← hpre,
    ← MeasureTheory.setIntegral_map (isClosed_coneInterval _ _).measurableSet
      hcont.aestronglyMeasurable hΦ_meas.aemeasurable,
    hΦ_map, MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hγ.le 3), smul_eq_mul, lorentzTwo_unit_integral hm]
  have hpow : (γ ^ 2) ^ q * γ ^ 3 = γ ^ (3 * m) := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le, ← Real.rpow_natCast γ 3,
      ← Real.rpow_add hγ, ← Real.rpow_natCast γ (3 * m)]
    congr 1
    rw [show q = (3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ) from rfl, Nat.cast_sub hm]; push_cast; ring
  rw [← mul_assoc, hpow]

private lemma lorentzTwo_boundary_volume_zero
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hρ : ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)))
    (hbdry : ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 = 0) :
    MeasureTheory.volume.real
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ) = 0 := by
  have hfst_nn : 0 ≤ ρ.fst := (norm_nonneg ρ.snd).trans (mem_secondOrderCone_iff.mp hρ)
  have hnorm_eq : ‖ρ.snd‖ = ρ.fst := by nlinarith [norm_nonneg ρ.snd]
  have hsub : coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ ⊆
      (Submodule.span ℝ ({ρ} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) : Set _) := by
    intro z ⟨hz, hle⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    have hzfst_nn : 0 ≤ z.fst := (norm_nonneg z.snd).trans (mem_secondOrderCone_iff.mp hz)
    have hdiff_le : ‖ρ.snd - z.snd‖ ≤ ρ.fst - z.fst := coneLe_secondOrderCone_iff.mp hle
    rcases eq_or_lt_of_le hfst_nn with h0 | hpos
    · have hρ0 : ρ = 0 := (WithLp.equiv 2 _).injective
        (Prod.ext h0.symm (norm_eq_zero.mp (hnorm_eq.trans h0.symm)))
      have hz_fst : z.fst = 0 := by linarith [norm_nonneg (ρ.snd - z.snd)]
      have hz_snd : z.snd = 0 := norm_le_zero_iff.mp (by linarith [mem_secondOrderCone_iff.mp hz])
      have hz0 : z = 0 := (WithLp.equiv 2 _).injective (Prod.ext hz_fst hz_snd)
      exact ⟨0, by simp [hρ0, hz0]⟩
    · have hz_norm : ‖z.snd‖ = z.fst := by
        have htri : ‖ρ.snd‖ ≤ ‖z.snd‖ + ‖ρ.snd - z.snd‖ := by
          simpa using norm_add_le z.snd (ρ.snd - z.snd)
        linarith [mem_secondOrderCone_iff.mp hz]
      have hd_norm : ‖ρ.snd - z.snd‖ = ρ.fst - z.fst := by
        have htri : ‖ρ.snd‖ ≤ ‖z.snd‖ + ‖ρ.snd - z.snd‖ := by
          simpa using norm_add_le z.snd (ρ.snd - z.snd)
        linarith [mem_secondOrderCone_iff.mp hz]
      have hinner : inner ℝ z.snd ρ.snd = z.fst * ρ.fst := by
        have hsq : ‖ρ.snd - z.snd‖ ^ 2 = ‖ρ.snd‖ ^ 2 - 2 * inner ℝ ρ.snd z.snd + ‖z.snd‖ ^ 2 :=
          norm_sub_sq_real ρ.snd z.snd
        rw [hd_norm, hnorm_eq, hz_norm, real_inner_comm] at hsq; linarith
      have hcol : ρ.fst • z.snd - z.fst • ρ.snd = 0 := by
        refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hpos.le,
          Real.norm_of_nonneg hzfst_nn, inner_smul_left, inner_smul_right,
          conj_trivial, hinner, hnorm_eq, hz_norm]
        ring
      refine ⟨z.fst / ρ.fst, (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)⟩
      · change (z.fst / ρ.fst) * ρ.fst = z.fst; exact div_mul_cancel₀ z.fst hpos.ne'
      · change (z.fst / ρ.fst) • ρ.snd = z.snd
        have h1 : ρ.fst • z.snd = z.fst • ρ.snd := sub_eq_zero.mp hcol
        rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hpos.ne']
  have hne_top : Submodule.span ℝ ({ρ} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ≠ ⊤ := by
    intro htop
    rcases eq_or_ne ρ.fst 0 with h0 | hne
    · have hρ0 : ρ = 0 := (WithLp.equiv 2 _).injective
        (Prod.ext h0 (norm_eq_zero.mp (hnorm_eq.trans h0)))
      have hv : WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈
          Submodule.span ℝ ({ρ} : Set _) := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      have := congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ x.fst) hc
      simp [hρ0] at this
    · have hv : WithLp.toLp 2 ((0 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
          Submodule.span ℝ ({ρ} : Set _) := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      have hcfst : c * ρ.fst = 0 := by
        simpa using congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ x.fst) hc
      have hc0 : c = 0 := (mul_eq_zero.mp hcfst).resolve_right hne
      have hcsnd := congrArg (fun x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ x.snd.ofLp 0) hc
      simp [hc0] at hcsnd
  have hzero : MeasureTheory.volume
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ) = 0 :=
    MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne_top)
  rw [MeasureTheory.measureReal_def, hzero, ENNReal.toReal_zero]

private lemma lorentzUnitVolume_two_eq : lorentzUnitVolume 2 = Real.pi / 12 := by
  have h := lorentzTwo_unit_integral (m := 1) le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Nat.cast_one] at h
  rw [lorentzUnitVolume_def, lorentzUnitApex_def, h]
  ring

/-- Exact Lebesgue volume of the $(2+1)$ Lorentz light-cone order interval `[0, ρ]`:
`volume.real (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ) = lorentzVolume ρ`
for `ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem lorentzVolume_two_eq_volume_coneInterval
    {ρ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hρ : ρ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume.real
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ρ) =
        lorentzVolume ρ := by
  have hnn : 0 ≤ ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 := by
    have h := mem_secondOrderCone_iff.mp hρ; nlinarith [norm_nonneg ρ.snd]
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [lorentzTwo_boundary_volume_zero hρ h0.symm, lorentzVolume_apply, ← h0,
      Real.zero_rpow (by norm_num), mul_zero]
  · have hint := lorentzTwo_interior_integral hρ hpos (m := 1) le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Nat.cast_one] at hint
    rw [hint, lorentzVolume_apply, lorentzUnitVolume_two_eq,
      show (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num,
      show (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ ((3 : ℝ) / 2) = (√(ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2)) ^ 3 by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num]
    ring

/-- **Volume characteristic theorem for the $(2+1)$ Lorentz light cone $\Lambda_2^1$**:
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` with Lebesgue measure and
`lorentzVolume` has volume characteristic sequence
`volumeCharLorentz 2 m = 24 / ((3 * m - 1) * (3 * m) * (3 * m + 1))`. -/
theorem hasVolumeCharacteristic_secondOrderCone_two :
    HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin 2)))
      MeasureTheory.volume lorentzVolume (volumeCharLorentz 2) := by
  refine ⟨⟨lorentzUnitApex 2, lorentzUnitApex_mem_secondOrderCone 2, ?_⟩,
    fun _ hρ ↦ (lorentzVolume_two_eq_volume_coneInterval hρ).symm, ?_⟩
  · rw [lorentzVolume_apply, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]
    simp [lorentzUnitVolume_pos 2]
  intro ξ hξ hvol m hm
  have hnn : 0 ≤ ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2 := by
    have h := mem_secondOrderCone_iff.mp hξ; nlinarith [norm_nonneg ξ.snd]
  have hpos : 0 < ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2 := by
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [lorentzVolume_apply, ← h0, Real.zero_rpow (by norm_num), mul_zero] at hvol
    exact lt_irrefl 0 hvol
  set γ : ℝ := √(ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2)
  have hγ : 0 < γ := Real.sqrt_pos.mpr hpos
  have hvol_eq : lorentzVolume ξ = (Real.pi / 12) * γ ^ 3 := by
    rw [lorentzVolume_apply, lorentzUnitVolume_two_eq,
      show (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num,
      show (ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) ^ ((3 : ℝ) / 2) = γ ^ 3 by
        rw [show γ = √(ξ.fst ^ 2 - ‖ξ.snd‖ ^ 2) from rfl, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num]
  have hfun_on : Set.EqOn
      (fun ρ ↦ lorentzVolume ρ ^ (m - 1))
      (fun ρ ↦ (Real.pi / 12) ^ (m - 1) *
        (ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ ((3 : ℝ) / 2 * ((m - 1 : ℕ) : ℝ)))
      (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ) := fun ρ hρ ↦ by
    dsimp only
    have hρnn : 0 ≤ ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2 := by
      have h := mem_secondOrderCone_iff.mp hρ.1; nlinarith [norm_nonneg ρ.snd]
    rw [lorentzVolume_apply, lorentzUnitVolume_two_eq, mul_pow,
      show (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num,
      ← Real.rpow_natCast ((ρ.fst ^ 2 - ‖ρ.snd‖ ^ 2) ^ ((3 : ℝ) / 2)) (m - 1),
      ← Real.rpow_mul hρnn]
  rw [MeasureTheory.setIntegral_congr_fun (isClosed_coneInterval _ _).measurableSet hfun_on,
    MeasureTheory.integral_const_mul, lorentzTwo_interior_integral hξ hpos hm, hvol_eq, mul_pow,
    ← pow_mul, volumeCharLorentz_two_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpow_pi : ((Real.pi / 12) ^ m)⁻¹ * (Real.pi / 12) ^ (m - 1) = (Real.pi / 12)⁻¹ := by
    rw [show (Real.pi / 12) ^ m = (Real.pi / 12) ^ (m - 1) * (Real.pi / 12) by
      rw [← pow_succ, Nat.sub_add_cancel hm], mul_inv]
    field_simp [pow_ne_zero (m - 1) (div_ne_zero hpi (by norm_num : (12 : ℝ) ≠ 0)), hpi]
  have hγpow : γ ^ (3 * m) ≠ 0 := pow_ne_zero (3 * m) hγ.ne'
  rw [mul_inv, show ((Real.pi / 12) ^ m)⁻¹ * (γ ^ (3 * m))⁻¹ *
      ((Real.pi / 12) ^ (m - 1) * (γ ^ (3 * m) *
        (2 * Real.pi / ((3 * (m : ℝ) - 1) * (3 * (m : ℝ)) * (3 * (m : ℝ) + 1))))) =
      (((Real.pi / 12) ^ m)⁻¹ * (Real.pi / 12) ^ (m - 1)) *
        ((γ ^ (3 * m))⁻¹ * γ ^ (3 * m)) *
        (2 * Real.pi / ((3 * (m : ℝ) - 1) * (3 * (m : ℝ)) * (3 * (m : ℝ) + 1))) by ring,
    hpow_pi, inv_mul_cancel₀ hγpow, mul_one]
  field_simp [hpi]; ring

end LorentzTwo

/-! ### Linear cone isomorphism $\mathbb{S}_+^2 \cong \Lambda_2^1$ and volume characteristic -/

section PsdTwo

/-- Continuous linear isomorphism $\mathbb{S}^2 \simeq_L \mathbb{R} \oplus_2 \mathbb{R}^2$ sending
$\begin{pmatrix} a & c \\ c & b \end{pmatrix}$ to $\bigl(\frac{a + b}{2}; \frac{a - b}{2}, c\bigr)$
and identifying the $2 \times 2$ positive semidefinite cone $\mathbb{S}_+^2$ with $\Lambda_2^1$. -/
noncomputable def psdTwoLorentzEquiv :
    Matrix.SymmFrobenius (Fin 2) ≃L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ WithLp.toLp 2
        ((A.toMatrix 0 0 + A.toMatrix 1 1) / 2,
          !₂[(A.toMatrix 0 0 - A.toMatrix 1 1) / 2, A.toMatrix 0 1])
      invFun := fun z ↦ Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => z.fst + z.snd.ofLp 0
          | 0, 1 => z.snd.ofLp 1
          | 1, 0 => z.snd.ofLp 1
          | 1, 1 => z.fst - z.snd.ofLp 0)
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      map_add' := fun A B ↦ by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext (by simp; ring) ?_
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c A ↦ by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext (by simp; ring) ?_
        ext i; fin_cases i <;> simp; ring
      left_inv := fun A ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm, A.toMatrix_apply_comm 1 0] <;> ring
      right_inv := fun z ↦ by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext (by simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm]) ?_
        ext i; fin_cases i <;> simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm] }

lemma psdTwoLorentzEquiv_def (A : Matrix.SymmFrobenius (Fin 2)) :
    psdTwoLorentzEquiv A = WithLp.toLp 2
      ((A.toMatrix 0 0 + A.toMatrix 1 1) / 2,
        !₂[(A.toMatrix 0 0 - A.toMatrix 1 1) / 2, A.toMatrix 0 1]) := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_fst (A : Matrix.SymmFrobenius (Fin 2)) :
    (psdTwoLorentzEquiv A).fst = (A.toMatrix 0 0 + A.toMatrix 1 1) / 2 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_snd_zero (A : Matrix.SymmFrobenius (Fin 2)) :
    (psdTwoLorentzEquiv A).snd.ofLp 0 = (A.toMatrix 0 0 - A.toMatrix 1 1) / 2 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_snd_one (A : Matrix.SymmFrobenius (Fin 2)) :
    (psdTwoLorentzEquiv A).snd.ofLp 1 = A.toMatrix 0 1 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_symm_toMatrix_zero_zero
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (psdTwoLorentzEquiv.symm z).toMatrix 0 0 = z.fst + z.snd.ofLp 0 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_symm_toMatrix_zero_one
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (psdTwoLorentzEquiv.symm z).toMatrix 0 1 = z.snd.ofLp 1 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_symm_toMatrix_one_zero
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (psdTwoLorentzEquiv.symm z).toMatrix 1 0 = z.snd.ofLp 1 := rfl

@[simp, grind =] lemma psdTwoLorentzEquiv_symm_toMatrix_one_one
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (psdTwoLorentzEquiv.symm z).toMatrix 1 1 = z.fst - z.snd.ofLp 0 := rfl

/-- The determinant of `A : Matrix.SymmFrobenius (Fin 2)` equals the Lorentz quadratic form
`(psdTwoLorentzEquiv A).fst ^ 2 - ‖(psdTwoLorentzEquiv A).snd‖ ^ 2`. -/
theorem det_toMatrix_eq_lorentzQuad (A : Matrix.SymmFrobenius (Fin 2)) :
    A.toMatrix.det =
      (psdTwoLorentzEquiv A).fst ^ 2 - ‖(psdTwoLorentzEquiv A).snd‖ ^ 2 := by
  rw [Matrix.det_fin_two, lorentzTwo_norm_sq, A.toMatrix_apply_comm 1 0,
    psdTwoLorentzEquiv_fst, psdTwoLorentzEquiv_snd_zero, psdTwoLorentzEquiv_snd_one]
  ring

/-- `ProperCone.psdTwoLorentzEquiv` maps `ProperCone.psdCone (Fin 2)` onto
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem psdTwoLorentzEquiv_mem_secondOrderCone_iff {A : Matrix.SymmFrobenius (Fin 2)} :
    psdTwoLorentzEquiv A ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔ A ∈ psdCone (Fin 2) := by
  rw [mem_secondOrderCone_two_iff, psdTwoLorentzEquiv_fst, psdTwoLorentzEquiv_snd_zero,
    psdTwoLorentzEquiv_snd_one, mem_psdCone_iff]
  set a := A.toMatrix 0 0
  set b := A.toMatrix 1 1
  set c := A.toMatrix 0 1
  have hc : A.toMatrix 1 0 = c := A.toMatrix_apply_comm 1 0
  constructor
  · rintro ⟨htr, hq⟩
    have hdet : 0 ≤ a * b - c ^ 2 := by nlinarith
    have ha : 0 ≤ a := by nlinarith [sq_nonneg c]
    have hb : 0 ≤ b := by nlinarith [sq_nonneg c]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg A.isHermitian_toMatrix fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hc]
    change 0 ≤ x 0 * (a * x 0 + c * x 1) + x 1 * (c * x 0 + b * x 1)
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      rw [← ha0, hc0]; nlinarith [sq_nonneg (x 1)]
    · have hsq : 0 ≤ (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * x 1 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + c * x 1), sq_nonneg (x 1)]
      nlinarith
  · intro hA
    have ha : 0 ≤ a := by
      simpa [a, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hA.dotProduct_mulVec_nonneg ![1, 0]
    have hb : 0 ≤ b := by
      simpa [b, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hA.dotProduct_mulVec_nonneg ![0, 1]
    have hdet : 0 ≤ a * b - c ^ 2 := by
      simpa [Matrix.det_fin_two, a, b, c, hc, sq] using hA.det_nonneg
    exact ⟨by linarith, by nlinarith⟩

private noncomputable def symmTwoOrthonormalEquiv :
    Matrix.SymmFrobenius (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun A := !₂[A.toMatrix 0 0, A.toMatrix 1 1, √2 * A.toMatrix 0 1]
  invFun v := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v.ofLp 0
      | 0, 1 => v.ofLp 2 / √2
      | 1, 0 => v.ofLp 2 / √2
      | 1, 1 => v.ofLp 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  map_add' A B := by ext i; fin_cases i <;> simp; ring
  map_smul' c A := by ext i; fin_cases i <;> simp; ring
  left_inv A := by
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm, A.toMatrix_apply_comm 1 0,
        mul_div_cancel_left₀ _ h2]
  right_inv v := by
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    ext i
    fin_cases i
    · rfl
    · rfl
    · change √2 * (v.ofLp 2 / √2) = v.ofLp 2; exact mul_div_cancel₀ _ h2
  norm_map' A := by
    change ‖(!₂[A.toMatrix 0 0, A.toMatrix 1 1, √2 * A.toMatrix 0 1] :
      EuclideanSpace ℝ (Fin 3))‖ = ‖A‖
    have hsq : ‖(!₂[A.toMatrix 0 0, A.toMatrix 1 1, √2 * A.toMatrix 0 1] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, A.norm_sq_eq_sum_sq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, A.toMatrix_apply_comm 1 0]
      simp only [Real.norm_eq_abs, sq_abs]
      change A.toMatrix 0 0 ^ 2 + A.toMatrix 1 1 ^ 2 + (√2 * A.toMatrix 0 1) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    nlinarith [norm_nonneg A, norm_nonneg (!₂[A.toMatrix 0 0, A.toMatrix 1 1,
      √2 * A.toMatrix 0 1] : EuclideanSpace ℝ (Fin 3))]

private lemma map_psdTwoLorentzEquiv_volume :
    MeasureTheory.Measure.map psdTwoLorentzEquiv MeasureTheory.volume =
      ENNReal.ofReal (2 * √2) • MeasureTheory.volume := by
  let Lmat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2
      | 0, 1 => 1 / 2
      | 0, 2 => 0
      | 1, 0 => 1 / 2
      | 1, 1 => -(1 / 2)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => (√2)⁻¹
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' Lmat
  have hL_det : LinearMap.det L = -(1 / (2 * √2)) := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]; dsimp [Lmat]; ring
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; exact neg_ne_zero.mpr (by positivity)
  have hfactor : (psdTwoLorentzEquiv : Matrix.SymmFrobenius (Fin 2) → _) =
      fun A ↦ lorentzTwoCoordEquiv.symm
        (L (WithLp.ofLp (symmTwoOrthonormalEquiv A))) := by
    ext A
    apply lorentzTwoCoordEquiv.injective
    rw [MeasurableEquiv.apply_symm_apply]
    ext i
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    fin_cases i
    · change (psdTwoLorentzEquiv A).fst = L (WithLp.ofLp (symmTwoOrthonormalEquiv A)) 0
      simp only [psdTwoLorentzEquiv_fst, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      dsimp [Lmat, symmTwoOrthonormalEquiv]; ring
    · change (psdTwoLorentzEquiv A).snd.ofLp 0 = L (WithLp.ofLp (symmTwoOrthonormalEquiv A)) 1
      simp only [psdTwoLorentzEquiv_snd_zero, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      dsimp [Lmat, symmTwoOrthonormalEquiv]; ring
    · change (psdTwoLorentzEquiv A).snd.ofLp 1 = L (WithLp.ofLp (symmTwoOrthonormalEquiv A)) 2
      simp only [psdTwoLorentzEquiv_snd_one, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      dsimp [Lmat, symmTwoOrthonormalEquiv]; field_simp [h2]; ring
  have hL_meas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hiso_meas : Measurable (fun A : Matrix.SymmFrobenius (Fin 2) ↦
      WithLp.ofLp (symmTwoOrthonormalEquiv A)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp
      symmTwoOrthonormalEquiv.continuous.measurable
  have hiso_mp : MeasureTheory.MeasurePreserving
      (fun A : Matrix.SymmFrobenius (Fin 2) ↦ WithLp.ofLp (symmTwoOrthonormalEquiv A))
      MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp symmTwoOrthonormalEquiv.measurePreserving
  rw [hfactor]
  calc MeasureTheory.Measure.map
        (fun A ↦ lorentzTwoCoordEquiv.symm (L (WithLp.ofLp (symmTwoOrthonormalEquiv A))))
        MeasureTheory.volume
      = MeasureTheory.Measure.map lorentzTwoCoordEquiv.symm
          (MeasureTheory.Measure.map L
            (MeasureTheory.Measure.map
              (fun A ↦ WithLp.ofLp (symmTwoOrthonormalEquiv A)) MeasureTheory.volume)) := by
          rw [MeasureTheory.Measure.map_map hL_meas hiso_meas,
            MeasureTheory.Measure.map_map lorentzTwoCoordEquiv.symm.measurable
              (hL_meas.comp hiso_meas)]; rfl
    _ = ENNReal.ofReal (2 * √2) • MeasureTheory.volume := by
          rw [hiso_mp.map_eq,
            MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
              MeasureTheory.volume hdet_ne,
            hL_det, inv_neg, abs_neg, one_div, inv_inv,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * √2),
            MeasureTheory.Measure.map_smul _ lorentzTwoCoordEquiv.symm.measurable.aemeasurable,
            measurePreserving_lorentzTwoCoordEquiv.symm.map_eq]

private lemma psdTwoLorentzEquiv_coneInterval_preimage (ξ : Matrix.SymmFrobenius (Fin 2)) :
    psdTwoLorentzEquiv ⁻¹'
        (coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) (psdTwoLorentzEquiv ξ)) =
      coneInterval (psdCone (Fin 2)) ξ := by
  ext ρ
  simp only [Set.mem_preimage, mem_coneInterval_iff, coneLe_iff, ← map_sub,
    psdTwoLorentzEquiv_mem_secondOrderCone_iff]

private lemma psdTwoLorentzEquiv_psdUnitApex :
    psdTwoLorentzEquiv (psdUnitApex (Fin 2)) = lorentzUnitApex 2 := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext (by simp [psdUnitApex_toMatrix]) ?_
  ext i; fin_cases i <;> simp [psdUnitApex_toMatrix]

private lemma psdUnitVolume_two_eq : psdUnitVolume (Fin 2) = Real.sqrt 2 * Real.pi / 6 := by
  let S := coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) (lorentzUnitApex 2)
  have hpre : psdTwoLorentzEquiv ⁻¹' S =
      coneInterval (psdCone (Fin 2)) (psdUnitApex (Fin 2)) := by
    simpa [S, psdTwoLorentzEquiv_psdUnitApex] using
      psdTwoLorentzEquiv_coneInterval_preimage (psdUnitApex (Fin 2))
  have hmap : MeasureTheory.volume (psdTwoLorentzEquiv ⁻¹' S) =
      ENNReal.ofReal (2 * √2) * MeasureTheory.volume S := by
    rw [← MeasureTheory.Measure.map_apply psdTwoLorentzEquiv.continuous.measurable
      (isClosed_coneInterval _ _).measurableSet, map_psdTwoLorentzEquiv_volume]; rfl
  rw [psdUnitVolume_eq_volume_coneInterval (Fin 2), ← hpre, MeasureTheory.measureReal_def, hmap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * √2),
    ← MeasureTheory.measureReal_def,
    lorentzVolume_two_eq_volume_coneInterval (lorentzUnitApex_mem_secondOrderCone 2),
    lorentzVolume_apply, lorentzUnitVolume_two_eq, lorentzUnitApex_fst, lorentzUnitApex_snd,
    norm_zero]
  norm_num; ring

private lemma psdVolume_two_eq_scale_lorentzVolume (A : Matrix.SymmFrobenius (Fin 2)) :
    psdVolume A = (2 * Real.sqrt 2) * lorentzVolume (psdTwoLorentzEquiv A) := by
  rw [psdVolume_apply, psdUnitVolume_two_eq, lorentzVolume_apply, lorentzUnitVolume_two_eq,
    det_toMatrix_eq_lorentzQuad, Fintype.card_fin]
  ring

/-- Exact Frobenius Haar-Lebesgue volume of the $2 \times 2$ positive semidefinite order interval
`[0, ρ]`: `volume.real (coneInterval (psdCone (Fin 2)) ρ) = psdVolume ρ`
for `ρ ∈ psdCone (Fin 2)`. -/
theorem psdVolume_two_eq_volume_coneInterval {ρ : Matrix.SymmFrobenius (Fin 2)}
    (hρ : ρ ∈ psdCone (Fin 2)) :
    MeasureTheory.volume.real (coneInterval (psdCone (Fin 2)) ρ) = psdVolume ρ := by
  let S := coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) (psdTwoLorentzEquiv ρ)
  have hmap : MeasureTheory.volume (psdTwoLorentzEquiv ⁻¹' S) =
      ENNReal.ofReal (2 * √2) * MeasureTheory.volume S := by
    rw [← MeasureTheory.Measure.map_apply psdTwoLorentzEquiv.continuous.measurable
      (isClosed_coneInterval _ _).measurableSet, map_psdTwoLorentzEquiv_volume]; rfl
  rw [← psdTwoLorentzEquiv_coneInterval_preimage ρ, MeasureTheory.measureReal_def, hmap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * √2),
    ← MeasureTheory.measureReal_def,
    lorentzVolume_two_eq_volume_coneInterval (psdTwoLorentzEquiv_mem_secondOrderCone_iff.mpr hρ),
    psdVolume_two_eq_scale_lorentzVolume]

/-- **Volume characteristic theorem for the $2 \times 2$ positive semidefinite cone
$\mathbb{S}_+^2$**: `ProperCone.psdCone (Fin 2)` with Frobenius Haar-Lebesgue measure and
`psdVolume` has volume characteristic sequence `volumeCharPsd 2`. -/
theorem hasVolumeCharacteristic_psdCone_two :
    HasVolumeCharacteristic (psdCone (Fin 2)) MeasureTheory.volume
      psdVolume (volumeCharPsd 2) := by
  refine ⟨⟨psdUnitApex (Fin 2), psdUnitApex_mem_psdCone (Fin 2), ?_⟩,
    fun _ hρ ↦ (psdVolume_two_eq_volume_coneInterval hρ).symm, ?_⟩
  · rw [psdVolume_apply, psdUnitApex_toMatrix, Matrix.det_one]
    simp [psdUnitVolume_pos (Fin 2)]
  intro ξ hξ hvol m hm
  let ξ' := psdTwoLorentzEquiv ξ
  have hξ' : ξ' ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
    psdTwoLorentzEquiv_mem_secondOrderCone_iff.mpr hξ
  have hvol' : 0 < lorentzVolume ξ' := by
    rw [psdVolume_two_eq_scale_lorentzVolume] at hvol
    have hpos : (0 : ℝ) < 2 * √2 := by positivity
    nlinarith
  have hcont : Continuous (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
      lorentzVolume y ^ (m - 1)) := by
    simp only [lorentzVolume_apply]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
      (by fun_prop))).pow (m - 1)
  have hint_change :
      ∫ ρ in coneInterval (psdCone (Fin 2)) ξ,
        psdVolume ρ ^ (m - 1) =
        (2 * √2) ^ (m - 1) * ((2 * √2) *
          ∫ y in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ',
            lorentzVolume y ^ (m - 1)) := by
    simp_rw [psdVolume_two_eq_scale_lorentzVolume, mul_pow]
    rw [MeasureTheory.integral_const_mul, ← psdTwoLorentzEquiv_coneInterval_preimage ξ,
      ← MeasureTheory.setIntegral_map (isClosed_coneInterval _ _).measurableSet
        hcont.aestronglyMeasurable psdTwoLorentzEquiv.continuous.measurable.aemeasurable,
      map_psdTwoLorentzEquiv_volume, MeasureTheory.Measure.restrict_smul,
      MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * √2), smul_eq_mul]
  rw [hint_change, psdVolume_two_eq_scale_lorentzVolume, mul_pow, mul_inv]
  have hpow : ((2 * √2) ^ m)⁻¹ * ((2 * √2) ^ (m - 1) * (2 * √2)) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hm]; exact inv_mul_cancel₀ (by positivity)
  rw [show ((2 * √2) ^ m)⁻¹ * (lorentzVolume ξ' ^ m)⁻¹ *
      ((2 * √2) ^ (m - 1) * ((2 * √2) *
        ∫ y in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ',
          lorentzVolume y ^ (m - 1))) =
      (((2 * √2) ^ m)⁻¹ * ((2 * √2) ^ (m - 1) * (2 * √2))) *
        ((lorentzVolume ξ' ^ m)⁻¹ *
          ∫ y in coneInterval (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ξ',
            lorentzVolume y ^ (m - 1)) by ring,
    hpow, one_mul, hasVolumeCharacteristic_secondOrderCone_two.2.2 ξ' hξ' hvol' m hm,
    volumeCharPsd_two_eq hm]

end PsdTwo

/-! ### Non-vacuity and non-tautology witnesses on `Fin 2` -/

section SymmetricConeVolumeWitnesses

/-- Positive and negative witnesses for `HasVolumeCharacteristic` on $\Lambda_2^1$. -/
theorem hasVolumeCharacteristic_secondOrderCone_two_witnesses :
    HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin 2))) MeasureTheory.volume
        lorentzVolume (volumeCharLorentz 2) ∧
      ¬ HasVolumeCharacteristic (secondOrderCone (EuclideanSpace ℝ (Fin 2))) MeasureTheory.volume
        lorentzVolume (fun _ ↦ 0) := by
  refine ⟨hasVolumeCharacteristic_secondOrderCone_two, fun h ↦ ?_⟩
  let ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := lorentzUnitApex 2
  have hξ : ξ ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)) := lorentzUnitApex_mem_secondOrderCone 2
  have hvol : 0 < lorentzVolume ξ := by
    rw [lorentzVolume_apply, lorentzUnitVolume_two_eq]
    simp only [ξ, lorentzUnitApex_fst, lorentzUnitApex_snd, norm_zero]
    positivity
  have h0 := h.2.2 ξ hξ hvol 1 le_rfl
  rw [hasVolumeCharacteristic_secondOrderCone_two.2.2 ξ hξ hvol 1 le_rfl,
    volumeCharLorentz_two_eq] at h0
  norm_num at h0

/-- Positive and negative witnesses for `HasVolumeCharacteristic` on $\mathbb{S}_+^2$ and
`ProperCone.psdTwoLorentzEquiv`. -/
theorem hasVolumeCharacteristic_psdCone_two_witnesses :
    HasVolumeCharacteristic (psdCone (Fin 2)) MeasureTheory.volume
        psdVolume (volumeCharPsd 2) ∧
      ¬ HasVolumeCharacteristic (psdCone (Fin 2)) MeasureTheory.volume
        psdVolume (fun _ ↦ 0) := by
  refine ⟨hasVolumeCharacteristic_psdCone_two, fun h ↦ ?_⟩
  let ξ : Matrix.SymmFrobenius (Fin 2) := psdUnitApex (Fin 2)
  have hξ : ξ ∈ psdCone (Fin 2) := psdUnitApex_mem_psdCone (Fin 2)
  have hvol : 0 < psdVolume ξ := by
    rw [psdVolume_apply, psdUnitVolume_two_eq, psdUnitApex_toMatrix, Matrix.det_one]
    positivity
  have h0 := h.2.2 ξ hξ hvol 1 le_rfl
  rw [hasVolumeCharacteristic_psdCone_two.2.2 ξ hξ hvol 1 le_rfl,
    volumeCharPsd_two_eq le_rfl, volumeCharLorentz_two_eq] at h0
  norm_num at h0

end SymmetricConeVolumeWitnesses

end ProperCone

namespace PaperLib.Optimization.Conic

/-- Exact evaluation $\alpha_2 = \pi / 12$ of `lorentzUnitVolume 2`. -/
theorem lorentzUnitVolume_two : lorentzUnitVolume 2 = Real.pi / 12 :=
  ProperCone.lorentzUnitVolume_two_eq

/-- Exact evaluation $\beta_2 = \sqrt{2}\pi / 6$ of `psdUnitVolume (Fin 2)`. -/
theorem psdUnitVolume_two : psdUnitVolume (Fin 2) = Real.sqrt 2 * Real.pi / 6 :=
  ProperCone.psdUnitVolume_two_eq

end PaperLib.Optimization.Conic
