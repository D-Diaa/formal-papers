module

public import PaperLib.Analysis.SidonSet.SteinhausDiscretization

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Rider's De-randomization from Steinhaus Random Sidon to Sidon Sets

This module proves Rider's 1975 de-randomization theorem (in Pisier's 1978/1981 Drury–Riesz product
formulation) on arbitrary finite-dimensional unit tori `UnitAddTorus d = (ℝ / ℤ)^d`:

1. **Hahn–Banach weights and Steinhaus Riesz kernel**: imported from
   `PaperLib.Analysis.SidonSet.SteinhausDiscretization`.
2. **Finite Bessel estimate and Rider–Drury functional**: pairing two bounded weight families
   `μ₁, μ₂ : UnitAddTorus F → ↥D → ℂ` with `steinhausRieszKernel r` along the character
   homomorphism $\varphi_F \colon \mathbb{T}^d \to \mathbb{T}^F$ and bounding off-diagonal
   ternary frequencies via Bessel's and Cauchy–Schwarz's inequalities converts any Steinhaus random
   Sidon bound with constant $B$ into a deterministic Sidon bound with constant
   `UnitAddTorus.riderSidonConst B`.

## Main declarations

* `UnitAddTorus.riderSidonConst`, `UnitAddTorus.riderSidonConst_def`,
  `UnitAddTorus.riderSidonConst_pos`
* `UnitAddTorus.IsSteinhausRandomSidonWith.isSidonSetWith`
* `UnitAddTorus.IsSteinhausRandomSidon.isSidonSet`
-/

public section

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace UnitAddTorus

section PublicConst

/-- Explicit positive constant `32 * ((8 / 3 : ℝ) * max B 1) ^ 4` in Rider's de-randomization
theorem from Steinhaus random Sidon sets to Sidon sets. -/
@[expose] noncomputable def riderSidonConst (B : ℝ) : ℝ :=
  32 * ((8 / 3 : ℝ) * max B 1) ^ 4

/-- Definitional unfolding of `UnitAddTorus.riderSidonConst`. -/
theorem riderSidonConst_def (B : ℝ) :
    riderSidonConst B = 32 * ((8 / 3 : ℝ) * max B 1) ^ 4 := rfl

/-- `UnitAddTorus.riderSidonConst B` is strictly positive for all `B : ℝ`. -/
theorem riderSidonConst_pos (B : ℝ) : 0 < riderSidonConst B := by
  rw [riderSidonConst_def]
  have hB : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  positivity

end PublicConst

section FiniteBesselAndRider

private lemma isNegInvariant_haarMeasure (ι : Type*) [Fintype ι] :
    (haarMeasure ι).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def]
  have : IsProbabilityMeasure
      (Measure.map (fun t : UnitAddTorus ι ↦ -t) (haarMeasure ι)) := inferInstance
  have : Measure.IsAddHaarMeasure
      (Measure.map (fun t : UnitAddTorus ι ↦ -t) (haarMeasure ι)) :=
    (AddEquiv.neg (UnitAddTorus ι)).isAddHaarMeasure_map (haarMeasure ι)
      continuous_neg continuous_neg
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ (haarMeasure ι)

private lemma mFourier_apply_neg {d : Type*} [Fintype d] (ξ : d → ℤ) (x : UnitAddTorus d) :
    mFourier ξ (-x) = starRingEnd ℂ (mFourier ξ x) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg,
    AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, map_prod]

private lemma mFourier_apply_sub {d : Type*} [Fintype d] (ξ : d → ℤ) (x y : UnitAddTorus d) :
    mFourier ξ (x - y) = mFourier ξ x * starRingEnd ℂ (mFourier ξ y) := by
  rw [sub_eq_add_neg, mFourier_add_apply, mFourier_apply_neg]

private lemma finite_bessel_torus {d : Type*} (F : Finset (d → ℤ))
    (φ : UnitAddTorus F → ℂ) (hφ_meas : Measurable φ) {M : ℝ}
    (hφ_bd : ∀ t, ‖φ t‖ ≤ M) (T : Finset (F → ℤ)) :
    ∑ m ∈ T, ‖∫ t : UnitAddTorus F, mFourier m t * φ t ∂haarMeasure F‖ ^ 2 ≤ M ^ 2 := by
  classical
  let T' : Finset (F → ℤ) := T.image Neg.neg
  let b : (F → ℤ) → ℂ := fun m' ↦
    ∫ t : UnitAddTorus F, starRingEnd ℂ (mFourier m' t) * φ t ∂haarMeasure F
  have hb_eq (m : F → ℤ) :
      b (-m) = ∫ t : UnitAddTorus F, mFourier m t * φ t ∂haarMeasure F := by
    dsimp [b]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [mFourier_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hsum_eq : ∑ m ∈ T, ‖∫ t : UnitAddTorus F, mFourier m t * φ t ∂haarMeasure F‖ ^ 2 =
      ∑ m' ∈ T', ‖b m'‖ ^ 2 := by
    dsimp [T']
    rw [Finset.sum_image (fun x _ y _ hxy ↦ neg_inj.mp hxy)]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hb_eq m]
  rw [hsum_eq]
  let P : C(UnitAddTorus F, ℂ) := trigPolyMap T' b
  have hφ_int : Integrable φ (haarMeasure F) :=
    (integrable_const M).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ hφ_bd t)
  have hP_int : Integrable (fun t : UnitAddTorus F ↦ P t) (haarMeasure F) :=
    P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_int : Integrable (fun t : UnitAddTorus F ↦ ‖φ t - P t‖ ^ 2) (haarMeasure F) := by
    have hmeas : Measurable (fun t : UnitAddTorus F ↦ ‖φ t - P t‖ ^ 2) :=
      (hφ_meas.sub P.continuous.measurable).norm.pow_const 2
    refine (integrable_const ((M + ‖P‖) ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_sub_le _ _).trans (add_le_add (hφ_bd t) (P.norm_coe_le_norm t))
  have hφ2_int : Integrable (fun t : UnitAddTorus F ↦ ‖φ t‖ ^ 2) (haarMeasure F) :=
    (integrable_const (M ^ 2)).mono' (hφ_meas.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφ_bd t) 2)
  have hP2_int : Integrable (fun t : UnitAddTorus F ↦ ‖P t‖ ^ 2) (haarMeasure F) :=
    (P.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcross_int : Integrable (fun t : UnitAddTorus F ↦
      starRingEnd ℂ (P t) * φ t) (haarMeasure F) := by
    have hmeas : Measurable (fun t : UnitAddTorus F ↦ starRingEnd ℂ (P t) * φ t) :=
      (Complex.continuous_conj.comp P.continuous).measurable.mul hφ_meas
    refine (integrable_const (‖P‖ * M)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (P.norm_coe_le_norm t) (hφ_bd t) (norm_nonneg _) (norm_nonneg _)
  have hcross_re_int : Integrable (fun t : UnitAddTorus F ↦
      2 * (starRingEnd ℂ (P t) * φ t).re) (haarMeasure F) :=
    (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  have hexpand : (fun t : UnitAddTorus F ↦ ‖φ t - P t‖ ^ 2) =
      fun t ↦ (‖φ t‖ ^ 2 + ‖P t‖ ^ 2) - 2 * (starRingEnd ℂ (P t) * φ t).re := by
    ext t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← Complex.normSq_eq_norm_sq (φ t), Complex.normSq_apply,
      ← Complex.normSq_eq_norm_sq (P t), Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross_val : ∫ t : UnitAddTorus F, starRingEnd ℂ (P t) * φ t ∂haarMeasure F =
      ((∑ m' ∈ T', ‖b m'‖ ^ 2 : ℝ) : ℂ) := by
    have hfun : (fun t : UnitAddTorus F ↦ starRingEnd ℂ (P t) * φ t) =
        fun t ↦ ∑ m' ∈ T', starRingEnd ℂ (b m') * (starRingEnd ℂ (mFourier m' t) * φ t) := by
      ext t
      dsimp [P]
      rw [trigPolyMap_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [map_mul]; ring
    have hint_m' (m' : F → ℤ) (_ : m' ∈ T') :
        Integrable (fun t : UnitAddTorus F ↦
          starRingEnd ℂ (b m') * (starRingEnd ℂ (mFourier m' t) * φ t)) (haarMeasure F) := by
      have hmeas : Measurable (fun t : UnitAddTorus F ↦
          starRingEnd ℂ (b m') * (starRingEnd ℂ (mFourier m' t) * φ t)) :=
        measurable_const.mul
          ((Complex.continuous_conj.comp (mFourier m').continuous).measurable.mul hφ_meas)
      refine (integrable_const (‖b m'‖ * M)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj, norm_mFourier_apply, one_mul]
      exact mul_le_mul_of_nonneg_left (hφ_bd t) (norm_nonneg _)
    rw [hfun, integral_finsetSum T' hint_m']
    push_cast
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [integral_const_mul]
    have hb_def : ∫ t : UnitAddTorus F, starRingEnd ℂ (mFourier m' t) * φ t ∂haarMeasure F =
        b m' := rfl
    rw [hb_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcross_re_val : ∫ t : UnitAddTorus F, 2 * (starRingEnd ℂ (P t) * φ t).re ∂haarMeasure F =
      2 * ∑ m' ∈ T', ‖b m'‖ ^ 2 := by
    rw [integral_const_mul]
    have hre : ∫ t : UnitAddTorus F, (starRingEnd ℂ (P t) * φ t).re ∂haarMeasure F =
        (∫ t : UnitAddTorus F, starRingEnd ℂ (P t) * φ t ∂haarMeasure F).re := by
      change ∫ t, RCLike.re (starRingEnd ℂ (P t) * φ t) ∂haarMeasure F =
        RCLike.re (∫ t, starRingEnd ℂ (P t) * φ t ∂haarMeasure F)
      exact integral_re hcross_int
    rw [hre, hcross_val, Complex.ofReal_re]
  have hnonneg : 0 ≤ ∫ t : UnitAddTorus F, ‖φ t - P t‖ ^ 2 ∂haarMeasure F :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsub := integral_sub (hφ2_int.add hP2_int) hcross_re_int
  have hadd := integral_add hφ2_int hP2_int
  simp only [Pi.add_apply] at hsub
  rw [hexpand, hsub, hadd, integral_norm_sq_trigPolyMap T' b, hcross_re_val] at hnonneg
  have hφ2_le : ∫ t : UnitAddTorus F, ‖φ t‖ ^ 2 ∂haarMeasure F ≤ M ^ 2 := by
    calc ∫ t : UnitAddTorus F, ‖φ t‖ ^ 2 ∂haarMeasure F
        ≤ ∫ _t : UnitAddTorus F, M ^ 2 ∂haarMeasure F :=
          integral_mono hφ2_int (integrable_const _) fun t ↦
            pow_le_pow_left₀ (norm_nonneg _) (hφ_bd t) 2
      _ = M ^ 2 := by simp
  linarith

private lemma toCircle_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    ((AddCircle.toCircle (∑ i ∈ s, f i) : Circle) : ℂ) =
      ∏ i ∈ s, ((AddCircle.toCircle (f i) : Circle) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddCircle.toCircle_add, Circle.coe_mul, ih]

private lemma rider_term_integral {d : Type*} [Fintype d] (F : Finset (d → ℤ))
    (φ : UnitAddTorus d → UnitAddTorus F)
    (hφ_fourier : ∀ (m : F → ℤ) (y : UnitAddTorus d),
      mFourier m (φ y) = mFourier (∑ ξ : F, m ξ • ξ.1) y)
    (F₁ F₂ : UnitAddTorus F → ℂ)
    (η : F) (ε : F → Fin 3) :
    ∫ y : UnitAddTorus d, ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
        mFourier (steinhausRieszFreq ε) (u + φ y) * F₁ (-t) *
          starRingEnd ℂ (F₂ (-t - u)) * starRingEnd ℂ (mFourier η.1 y)
        ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d =
      (if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0) *
        (∫ t : UnitAddTorus F, mFourier (steinhausRieszFreq ε) t * F₁ t ∂haarMeasure F) *
        starRingEnd ℂ (∫ s : UnitAddTorus F,
          mFourier (steinhausRieszFreq ε) s * F₂ s ∂haarMeasure F) := by
  have := isNegInvariant_haarMeasure F
  have hinner_eq (y : UnitAddTorus d) (t u : UnitAddTorus F) :
      mFourier (steinhausRieszFreq ε) (u + φ y) * F₁ (-t) *
          starRingEnd ℂ (F₂ (-t - u)) * starRingEnd ℂ (mFourier η.1 y) =
        (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
          (mFourier (steinhausRieszFreq ε) u * F₁ (-t) * starRingEnd ℂ (F₂ (-t - u))) := by
    rw [mFourier_add_apply]; ring
  simp_rw [hinner_eq, integral_const_mul]
  have hy_factor :
      ∫ y : UnitAddTorus d,
          (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
            ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
              mFourier (steinhausRieszFreq ε) u * F₁ (-t) * starRingEnd ℂ (F₂ (-t - u))
              ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d =
        (∫ y : UnitAddTorus d,
            mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)
            ∂haarMeasure d) *
          ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
            mFourier (steinhausRieszFreq ε) u * F₁ (-t) * starRingEnd ℂ (F₂ (-t - u))
            ∂haarMeasure F ∂haarMeasure F :=
    integral_mul_const _ _
  rw [hy_factor]
  have hy_val :
      ∫ y : UnitAddTorus d,
          mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)
          ∂haarMeasure d =
        if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0 := by
    have hfun : (fun y : UnitAddTorus d ↦
        mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) =
        fun y ↦ starRingEnd ℂ (mFourier η.1 y) *
          mFourier (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) y := by
      ext y; rw [hφ_fourier, mul_comm]
    rw [hfun, integral_conj_mFourier_mul_mFourier]
    simp only [eq_comm]
  have htu_val :
      ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
          mFourier (steinhausRieszFreq ε) u * F₁ (-t) * starRingEnd ℂ (F₂ (-t - u))
          ∂haarMeasure F ∂haarMeasure F =
        (∫ t : UnitAddTorus F, mFourier (steinhausRieszFreq ε) t * F₁ t ∂haarMeasure F) *
          starRingEnd ℂ (∫ s : UnitAddTorus F,
            mFourier (steinhausRieszFreq ε) s * F₂ s ∂haarMeasure F) := by
    have hu_trans (t : UnitAddTorus F) :
        ∫ u : UnitAddTorus F,
            mFourier (steinhausRieszFreq ε) u * F₁ (-t) * starRingEnd ℂ (F₂ (-t - u))
            ∂haarMeasure F =
          (mFourier (steinhausRieszFreq ε) (-t) * F₁ (-t)) *
            starRingEnd ℂ (∫ s : UnitAddTorus F,
              mFourier (steinhausRieszFreq ε) s * F₂ s ∂haarMeasure F) := by
      rw [← integral_neg_eq_self _ (haarMeasure F)]
      rw [← integral_add_right_eq_self _ t]
      have hreord : (fun s : UnitAddTorus F ↦
          mFourier (steinhausRieszFreq ε) (-(s + t)) * F₁ (-t) *
            starRingEnd ℂ (F₂ (-t - -(s + t)))) =
          fun s ↦ (mFourier (steinhausRieszFreq ε) (-t) * F₁ (-t)) *
            starRingEnd ℂ (mFourier (steinhausRieszFreq ε) s * F₂ s) := by
        ext s
        have hsub : -t - -(s + t) = s := by abel
        have hneg : mFourier (steinhausRieszFreq ε) (-(s + t)) =
            mFourier (steinhausRieszFreq ε) (-t) *
              starRingEnd ℂ (mFourier (steinhausRieszFreq ε) s) := by
          rw [neg_add, add_comm (-s), mFourier_add_apply, mFourier_apply_neg, mFourier_apply_neg]
        rw [hsub, hneg, map_mul]; ring
      rw [hreord, integral_const_mul, integral_conj]
    simp_rw [hu_trans, integral_mul_const]
    rw [integral_neg_eq_self (fun t ↦ mFourier (steinhausRieszFreq ε) t * F₁ t) (haarMeasure F)]
  rw [hy_val, htu_val, mul_assoc]

/-- **Rider's de-randomization theorem (1975)**: every Steinhaus random Sidon set `S ⊆ (d → ℤ)`
with constant `B` is a Sidon set with constant `UnitAddTorus.riderSidonConst B`. -/
theorem IsSteinhausRandomSidonWith.isSidonSetWith {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    {B : ℝ} (hS : IsSteinhausRandomSidonWith S B) :
    IsSidonSetWith S (riderSidonConst B) := by
  classical
  intro F hF c
  by_cases hFe : F = ∅
  · subst hFe
    simp only [Finset.sum_empty]
    exact mul_nonneg (riderSidonConst_pos B).le (norm_nonneg _)
  let B₁ : ℝ := max B 1
  let K_B : ℝ := (8 / 3 : ℝ) * B₁
  have hK_B : 0 < K_B := by positivity
  let r : ℝ := (4 * K_B ^ 2)⁻¹
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [inv_le_one_iff₀]
    right
    have : 1 ≤ K_B := by dsimp [K_B, B₁]; nlinarith [le_max_right B 1]
    nlinarith
  obtain ⟨M, hM, hgrid⟩ := exists_torusGridFinset_norm_le F
  let X := ↥(torusGridFinset d M)
  let ω₁ : (d → ℤ) → ℂ := fun _ ↦ 1
  let ω₂ : (d → ℤ) → ℂ := fun ξ ↦ if c ξ = 0 then 1 else c ξ / (‖c ξ‖ : ℂ)
  have hω₁ : ∀ ξ ∈ F, ‖ω₁ ξ‖ ≤ 1 := fun _ _ ↦ by simp [ω₁]
  have hω₂ : ∀ ξ ∈ F, ‖ω₂ ξ‖ ≤ 1 := fun ξ _ ↦ by
    dsimp [ω₂]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  obtain ⟨μ₁, hμ₁_meas, hμ₁_sum, hm₁_approx⟩ :=
    exists_steinhaus_hahn_banach_weights hS hF (torusGridFinset_nonempty d hM) hgrid ω₁ hω₁
  obtain ⟨μ₂, hμ₂_meas, hμ₂_sum, hm₂_approx⟩ :=
    exists_steinhaus_hahn_banach_weights hS hF (torusGridFinset_nonempty d hM) hgrid ω₂ hω₂
  let φ : UnitAddTorus d → UnitAddTorus F := fun y ξ ↦ ∑ i : d, ξ.1 i • y i
  have hφ_cont : Continuous φ :=
    continuous_pi fun ξ ↦ continuous_finsetSum Finset.univ fun i _ ↦
      continuous_zsmul (ξ.1 i) |>.comp (continuous_apply i)
  have hφ_fourier (m : F → ℤ) (y : UnitAddTorus d) :
      mFourier m (φ y) = mFourier (∑ ξ : F, m ξ • ξ.1) y := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, φ]
    calc ∏ ξ : F, ((AddCircle.toCircle (m ξ • ∑ i : d, ξ.1 i • y i) : Circle) : ℂ)
        = ∏ ξ : F, ∏ i : d, ((AddCircle.toCircle ((m ξ * ξ.1 i) • y i) : Circle) : ℂ) := by
          refine Finset.prod_congr rfl fun ξ _ ↦ ?_
          rw [Finset.smul_sum, toCircle_finset_sum]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
      _ = ∏ i : d, ∏ ξ : F, ((AddCircle.toCircle ((m ξ * ξ.1 i) • y i) : Circle) : ℂ) :=
          Finset.prod_comm
      _ = ∏ i : d, ((AddCircle.toCircle ((∑ ξ : F, m ξ * ξ.1 i) • y i) : Circle) : ℂ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul, toCircle_finset_sum]
      _ = ∏ i : d, ((AddCircle.toCircle (((∑ ξ : F, m ξ • ξ.1) i) • y i) : Circle) : ℂ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let P : C(UnitAddTorus d, ℂ) := trigPolyMap F c
  let integrand : UnitAddTorus d → UnitAddTorus F → UnitAddTorus F → ℂ := fun y t u ↦
    steinhausRieszKernel r u *
      (∑ x₁ : X, ∑ x₂ : X,
        μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u + φ y) x₂) * P (x₁.1 - x₂.1 - y))
  let Λ : ℂ := ∫ y : UnitAddTorus d, ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
    integrand y t u ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d
  have hint_bd (y : UnitAddTorus d) (t u : UnitAddTorus F) :
      ‖integrand y t u‖ ≤ ‖steinhausRieszKernel r u‖ * K_B ^ 2 * ‖P‖ := by
    dsimp [integrand]
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ x₁ : X, ‖∑ x₂ : X, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u + φ y) x₂) *
            P (x₁.1 - x₂.1 - y)‖
        ≤ ∑ x₁ : X, ∑ x₂ : X, ‖μ₁ (-t) x₁‖ * ‖μ₂ (-t - u + φ y) x₂‖ * ‖P‖ := by
          refine Finset.sum_le_sum fun x₁ _ ↦ (norm_sum_le Finset.univ _).trans ?_
          refine Finset.sum_le_sum fun x₂ _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (P.norm_coe_le_norm _) (by positivity)
      _ = (∑ x₁ : X, ‖μ₁ (-t) x₁‖) * (∑ x₂ : X, ‖μ₂ (-t - u + φ y) x₂‖) * ‖P‖ := by
          calc ∑ x₁ : X, ∑ x₂ : X, ‖μ₁ (-t) x₁‖ * ‖μ₂ (-t - u + φ y) x₂‖ * ‖P‖
              = ∑ x₁ : X, (∑ x₂ : X, ‖μ₁ (-t) x₁‖ * ‖μ₂ (-t - u + φ y) x₂‖) * ‖P‖ :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            _ = (∑ x₁ : X, ∑ x₂ : X, ‖μ₁ (-t) x₁‖ * ‖μ₂ (-t - u + φ y) x₂‖) * ‖P‖ :=
                (Finset.sum_mul _ _ _).symm
            _ = (∑ x₁ : X, ‖μ₁ (-t) x₁‖ * ∑ x₂ : X, ‖μ₂ (-t - u + φ y) x₂‖) * ‖P‖ := by
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
            _ = (∑ x₁ : X, ‖μ₁ (-t) x₁‖) * (∑ x₂ : X, ‖μ₂ (-t - u + φ y) x₂‖) * ‖P‖ := by
                rw [← Finset.sum_mul]
      _ ≤ K_B * K_B * ‖P‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hμ₁_sum (-t)) (hμ₂_sum _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              hK_B.le) (norm_nonneg _)
      _ = K_B ^ 2 * ‖P‖ := by ring
  have hupper : ‖Λ‖ ≤ 16 * K_B ^ 4 * ‖P‖ := by
    have hRK_norm_int : Integrable (fun u : UnitAddTorus F ↦ ‖steinhausRieszKernel r u‖)
        (haarMeasure F) :=
      (continuous_steinhausRieszKernel r).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnorm_meas (y : UnitAddTorus d) (t : UnitAddTorus F) :
        Measurable (fun u : UnitAddTorus F ↦ integrand y t u) := by
      refine (continuous_steinhausRieszKernel r).measurable.mul ?_
      refine Finset.measurable_sum Finset.univ fun x₁ _ ↦
        Finset.measurable_sum Finset.univ fun x₂ _ ↦ ?_
      have harg2 : Continuous (fun u : UnitAddTorus F ↦ -t - u + φ y) :=
        (continuous_const.sub continuous_id).add continuous_const
      have hPcont : Continuous (fun _u : UnitAddTorus F ↦ P (x₁.1 - x₂.1 - y)) := continuous_const
      exact (measurable_const.mul (Complex.continuous_conj.measurable.comp
        ((hμ₂_meas x₂).comp harg2.measurable))).mul hPcont.measurable
    have hu_int (y : UnitAddTorus d) (t : UnitAddTorus F) :
        Integrable (fun u : UnitAddTorus F ↦ integrand y t u) (haarMeasure F) :=
      (hRK_norm_int.mul_const (K_B ^ 2 * ‖P‖)).mono' (hnorm_meas y t).aestronglyMeasurable
        (ae_of_all _ fun u ↦ (hint_bd y t u).trans_eq (by ring))
    have hinner_bd (y : UnitAddTorus d) (t : UnitAddTorus F) :
        ‖∫ u : UnitAddTorus F, integrand y t u ∂haarMeasure F‖ ≤ (4 / r) * K_B ^ 2 * ‖P‖ := by
      calc ‖∫ u : UnitAddTorus F, integrand y t u ∂haarMeasure F‖
          ≤ ∫ u : UnitAddTorus F, ‖integrand y t u‖ ∂haarMeasure F :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : UnitAddTorus F, ‖steinhausRieszKernel r u‖ * (K_B ^ 2 * ‖P‖)
              ∂haarMeasure F := by
            refine integral_mono (hu_int y t).norm (hRK_norm_int.mul_const _) fun u ↦ ?_
            exact (hint_bd y t u).trans_eq (by ring)
        _ = (∫ u : UnitAddTorus F, ‖steinhausRieszKernel r u‖ ∂haarMeasure F) *
              (K_B ^ 2 * ‖P‖) :=
            integral_mul_const _ _
        _ ≤ (4 / r) * (K_B ^ 2 * ‖P‖) :=
            mul_le_mul_of_nonneg_right (integral_norm_steinhausRieszKernel_le hr0 hr1)
              (by positivity)
        _ = (4 / r) * K_B ^ 2 * ‖P‖ := by ring
    have hty_norm : ∀ y : UnitAddTorus d,
        ‖∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, integrand y t u
          ∂haarMeasure F ∂haarMeasure F‖ ≤ (4 / r) * K_B ^ 2 * ‖P‖ := fun y ↦ by
      calc ‖∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, integrand y t u
              ∂haarMeasure F ∂haarMeasure F‖
          ≤ ∫ t : UnitAddTorus F,
              ‖∫ u : UnitAddTorus F, integrand y t u ∂haarMeasure F‖ ∂haarMeasure F :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t : UnitAddTorus F, (4 / r) * K_B ^ 2 * ‖P‖ ∂haarMeasure F := by
            by_cases htm : Integrable (fun t : UnitAddTorus F ↦
                ‖∫ u : UnitAddTorus F, integrand y t u ∂haarMeasure F‖) (haarMeasure F)
            · exact integral_mono htm (integrable_const _) (hinner_bd y)
            · rw [integral_undef htm]
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; positivity
        _ = (4 / r) * K_B ^ 2 * ‖P‖ := by simp
    have hΛ_le : ‖Λ‖ ≤ (4 / r) * K_B ^ 2 * ‖P‖ := by
      calc ‖Λ‖ ≤ ∫ y : UnitAddTorus d,
            ‖∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, integrand y t u
              ∂haarMeasure F ∂haarMeasure F‖ ∂haarMeasure d :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y : UnitAddTorus d, (4 / r) * K_B ^ 2 * ‖P‖ ∂haarMeasure d := by
            by_cases hym : Integrable (fun y : UnitAddTorus d ↦
                ‖∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, integrand y t u
                  ∂haarMeasure F ∂haarMeasure F‖) (haarMeasure d)
            · exact integral_mono hym (integrable_const _) hty_norm
            · rw [integral_undef hym]
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; positivity
        _ = (4 / r) * K_B ^ 2 * ‖P‖ := by simp
    have hr_eq : (4 / r) * K_B ^ 2 = 16 * K_B ^ 4 := by
      dsimp [r]; field_simp [hK_B.ne']; ring
    exact hΛ_le.trans_eq (by rw [hr_eq])
  let F₁ : F → UnitAddTorus F → ℂ := fun η t ↦ ∑ x : X, μ₁ t x * mFourier η.1 x.1
  let F₂ : F → UnitAddTorus F → ℂ := fun η s ↦ ∑ x : X, μ₂ s x * mFourier η.1 x.1
  have hF₁_meas (η : F) : Measurable (F₁ η) :=
    Finset.measurable_sum Finset.univ fun x _ ↦ (hμ₁_meas x).mul measurable_const
  have hF₂_meas (η : F) : Measurable (F₂ η) :=
    Finset.measurable_sum Finset.univ fun x _ ↦ (hμ₂_meas x).mul measurable_const
  have hF₁_bd (η : F) (t : UnitAddTorus F) : ‖F₁ η t‖ ≤ K_B := by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ x : X, ‖μ₁ t x * mFourier η.1 x.1‖
        = ∑ x : X, ‖μ₁ t x‖ := Finset.sum_congr rfl fun x _ ↦ by
            rw [norm_mul, norm_mFourier_apply, mul_one]
      _ ≤ K_B := hμ₁_sum t
  have hF₂_bd (η : F) (s : UnitAddTorus F) : ‖F₂ η s‖ ≤ K_B := by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ x : X, ‖μ₂ s x * mFourier η.1 x.1‖
        = ∑ x : X, ‖μ₂ s x‖ := Finset.sum_congr rfl fun x _ ↦ by
            rw [norm_mul, norm_mFourier_apply, mul_one]
      _ ≤ K_B := hμ₂_sum s
  let g₁ : F → (F → ℤ) → ℂ := fun η m ↦
    ∫ t : UnitAddTorus F, mFourier m t * F₁ η t ∂haarMeasure F
  let g₂ : F → (F → ℤ) → ℂ := fun η m ↦
    ∫ s : UnitAddTorus F, mFourier m s * F₂ η s ∂haarMeasure F
  let I_val : F → ℂ := fun η ↦
    ∑ ε : F → Fin 3,
      (if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0) *
        steinhausRieszCoeff r ε * g₁ η (steinhausRieszFreq ε) *
        starRingEnd ℂ (g₂ η (steinhausRieszFreq ε))
  have hΛ_eval : Λ = ∑ η : F, c η.1 * I_val η := by
    let term : F → (F → Fin 3) → UnitAddTorus d → UnitAddTorus F → UnitAddTorus F → ℂ :=
      fun η ε y t u ↦
        mFourier (steinhausRieszFreq ε) (u + φ y) * F₁ η (-t) *
          starRingEnd ℂ (F₂ η (-t - u)) * starRingEnd ℂ (mFourier η.1 y)
    have hterm_bd (η : F) (ε : F → Fin 3) (y : UnitAddTorus d) (t u : UnitAddTorus F) :
        ‖term η ε y t u‖ ≤ K_B ^ 2 := by
      dsimp [term]
      rw [norm_mul, norm_mul, norm_mul, norm_mFourier_apply, one_mul,
        Complex.norm_conj, Complex.norm_conj, norm_mFourier_apply, mul_one]
      exact (mul_le_mul (hF₁_bd η _) (hF₂_bd η _) (norm_nonneg _) hK_B.le).trans_eq (sq K_B).symm
    have hterm_u_int (η : F) (ε : F → Fin 3) (y : UnitAddTorus d) (t : UnitAddTorus F) :
        Integrable (fun u : UnitAddTorus F ↦ term η ε y t u) (haarMeasure F) := by
      have hmeas : Measurable (fun u : UnitAddTorus F ↦ term η ε y t u) := by
        refine ((((mFourier (steinhausRieszFreq ε)).continuous.comp
          (continuous_id.add continuous_const)).measurable.mul measurable_const).mul ?_).mul
          measurable_const
        exact Complex.continuous_conj.measurable.comp
          ((hF₂_meas η).comp (continuous_const.sub continuous_id).measurable)
      exact (integrable_const (K_B ^ 2)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ hterm_bd η ε y t u)
    have hterm_t_int (η : F) (ε : F → Fin 3) (y : UnitAddTorus d) :
        Integrable (fun t : UnitAddTorus F ↦
          ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F) (haarMeasure F) := by
      have hmeas : Measurable (fun t : UnitAddTorus F ↦
          ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F) := by
        have hf : (fun t : UnitAddTorus F ↦
            ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F) =
            fun t ↦ (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
              ((mFourier (steinhausRieszFreq ε) (-t) * F₁ η (-t)) *
                starRingEnd ℂ (∫ s : UnitAddTorus F,
                  mFourier (steinhausRieszFreq ε) s * F₂ η s ∂haarMeasure F)) := by
          ext t
          have := isNegInvariant_haarMeasure F
          have heq : (fun u : UnitAddTorus F ↦ term η ε y t u) =
              fun u ↦ (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
                (mFourier (steinhausRieszFreq ε) u * F₁ η (-t) *
                  starRingEnd ℂ (F₂ η (-t - u))) := by
            ext u; dsimp [term]; rw [mFourier_add_apply]; ring
          rw [heq, integral_const_mul, ← integral_neg_eq_self _ (haarMeasure F),
            ← integral_add_right_eq_self _ t]
          have hreord : (fun s : UnitAddTorus F ↦
              mFourier (steinhausRieszFreq ε) (-(s + t)) * F₁ η (-t) *
                starRingEnd ℂ (F₂ η (-t - -(s + t)))) =
              fun s ↦ (mFourier (steinhausRieszFreq ε) (-t) * F₁ η (-t)) *
                starRingEnd ℂ (mFourier (steinhausRieszFreq ε) s * F₂ η s) := by
            ext s
            have hsub : -t - -(s + t) = s := by abel
            have hneg : mFourier (steinhausRieszFreq ε) (-(s + t)) =
                mFourier (steinhausRieszFreq ε) (-t) *
                  starRingEnd ℂ (mFourier (steinhausRieszFreq ε) s) := by
              rw [neg_add, add_comm (-s), mFourier_add_apply, mFourier_apply_neg,
                mFourier_apply_neg]
            rw [hsub, hneg, map_mul]; ring
          rw [hreord, integral_const_mul, integral_conj]
        rw [hf]
        exact measurable_const.mul
          ((((mFourier (steinhausRieszFreq ε)).continuous.comp continuous_neg).measurable.mul
            ((hF₁_meas η).comp measurable_neg)).mul measurable_const)
      refine (integrable_const (K_B ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      calc ‖∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F‖
          ≤ ∫ u : UnitAddTorus F, ‖term η ε y t u‖ ∂haarMeasure F :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _u : UnitAddTorus F, K_B ^ 2 ∂haarMeasure F :=
            integral_mono (hterm_u_int η ε y t).norm (integrable_const _) (hterm_bd η ε y t)
        _ = K_B ^ 2 := by simp
    have hterm_y_int (η : F) (ε : F → Fin 3) :
        Integrable (fun y : UnitAddTorus d ↦
          ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, term η ε y t u
            ∂haarMeasure F ∂haarMeasure F) (haarMeasure d) := by
      have hmeas : Measurable (fun y : UnitAddTorus d ↦
          ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, term η ε y t u
            ∂haarMeasure F ∂haarMeasure F) := by
        have hf : (fun y : UnitAddTorus d ↦
            ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, term η ε y t u
              ∂haarMeasure F ∂haarMeasure F) =
            fun y ↦ (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
              ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
                mFourier (steinhausRieszFreq ε) u * F₁ η (-t) * starRingEnd ℂ (F₂ η (-t - u))
                ∂haarMeasure F ∂haarMeasure F := by
          ext y
          have heq (t u : UnitAddTorus F) : term η ε y t u =
              (mFourier (steinhausRieszFreq ε) (φ y) * starRingEnd ℂ (mFourier η.1 y)) *
                (mFourier (steinhausRieszFreq ε) u * F₁ η (-t) *
                  starRingEnd ℂ (F₂ η (-t - u))) := by
            dsimp [term]; rw [mFourier_add_apply]; ring
          simp_rw [heq, integral_const_mul]
        rw [hf]
        exact (((mFourier (steinhausRieszFreq ε)).continuous.comp hφ_cont).mul
          (Complex.continuous_conj.comp
            (mFourier η.1).continuous)).measurable.mul measurable_const
      refine (integrable_const (K_B ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      calc ‖∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F, term η ε y t u
              ∂haarMeasure F ∂haarMeasure F‖
          ≤ ∫ t : UnitAddTorus F,
              ‖∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F‖ ∂haarMeasure F :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t : UnitAddTorus F, K_B ^ 2 ∂haarMeasure F := by
            refine integral_mono (hterm_t_int η ε y).norm (integrable_const _) fun t ↦ ?_
            calc ‖∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F‖
                ≤ ∫ u : UnitAddTorus F, ‖term η ε y t u‖ ∂haarMeasure F :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _u : UnitAddTorus F, K_B ^ 2 ∂haarMeasure F :=
                  integral_mono (hterm_u_int η ε y t).norm (integrable_const _) (hterm_bd η ε y t)
              _ = K_B ^ 2 := by simp
        _ = K_B ^ 2 := by simp
    have hshift (y : UnitAddTorus d) (t : UnitAddTorus F) :
        ∫ u : UnitAddTorus F, integrand y t u ∂haarMeasure F =
          ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
            ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F := by
      rw [← integral_add_right_eq_self _ (φ y)]
      have hexp : (fun u : UnitAddTorus F ↦ integrand y t (u + φ y)) =
          fun u ↦ ∑ η : F, c η.1 * ∑ ε : F → Fin 3,
            steinhausRieszCoeff r ε * term η ε y t u := by
        ext u
        dsimp [integrand, P, term, F₁, F₂]
        have hsub : -t - (u + φ y) + φ y = -t - u := by abel
        rw [hsub, steinhausRieszKernel_eq_sum]
        simp_rw [trigPolyMap_apply, ← Finset.sum_coe_sort F, mFourier_apply_sub]
        have h1 : ∑ x₁ : X, ∑ x₂ : X, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u) x₂) *
            ∑ η : F, c η.1 * (mFourier η.1 x₁.1 * starRingEnd ℂ (mFourier η.1 x₂.1) *
              starRingEnd ℂ (mFourier η.1 y)) =
            ∑ η : F, c η.1 * ((∑ x₁ : X, μ₁ (-t) x₁ * mFourier η.1 x₁.1) *
              starRingEnd ℂ (∑ x₂ : X, μ₂ (-t - u) x₂ * mFourier η.1 x₂.1) *
                starRingEnd ℂ (mFourier η.1 y)) := by
          calc ∑ x₁ : X, ∑ x₂ : X, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u) x₂) *
                ∑ η : F, c η.1 * (mFourier η.1 x₁.1 * starRingEnd ℂ (mFourier η.1 x₂.1) *
                  starRingEnd ℂ (mFourier η.1 y))
              = ∑ x₁ : X, ∑ x₂ : X, ∑ η : F, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u) x₂) *
                  (c η.1 * (mFourier η.1 x₁.1 * starRingEnd ℂ (mFourier η.1 x₂.1) *
                    starRingEnd ℂ (mFourier η.1 y))) := by
                refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
                exact Finset.mul_sum _ _ _
            _ = ∑ x₁ : X, ∑ η : F, ∑ x₂ : X, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u) x₂) *
                  (c η.1 * (mFourier η.1 x₁.1 * starRingEnd ℂ (mFourier η.1 x₂.1) *
                    starRingEnd ℂ (mFourier η.1 y))) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ η : F, ∑ x₁ : X, ∑ x₂ : X, μ₁ (-t) x₁ * starRingEnd ℂ (μ₂ (-t - u) x₂) *
                  (c η.1 * (mFourier η.1 x₁.1 * starRingEnd ℂ (mFourier η.1 x₂.1) *
                    starRingEnd ℂ (mFourier η.1 y))) := Finset.sum_comm
            _ = ∑ η : F, c η.1 * ((∑ x₁ : X, μ₁ (-t) x₁ * mFourier η.1 x₁.1) *
                  starRingEnd ℂ (∑ x₂ : X, μ₂ (-t - u) x₂ * mFourier η.1 x₂.1) *
                    starRingEnd ℂ (mFourier η.1 y)) := by
                refine Finset.sum_congr rfl fun η _ ↦ ?_
                rw [map_sum]
                simp_rw [map_mul]
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
                ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        ring
      rw [hexp, integral_finsetSum Finset.univ fun η _ ↦ Integrable.const_mul
        (integrable_finsetSum Finset.univ fun ε _ ↦ (hterm_u_int η ε y t).const_mul _) _]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦
        (hterm_u_int η ε y t).const_mul _]
      refine congrArg _ (Finset.sum_congr rfl fun ε _ ↦ integral_const_mul _ _)
    calc Λ = ∫ y : UnitAddTorus d, ∫ t : UnitAddTorus F,
          ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
            ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d :=
          integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun t ↦ hshift y t))
      _ = ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
            ∫ y : UnitAddTorus d, ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
              term η ε y t u ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d := by
          have hswap_t (y : UnitAddTorus d) :
              ∫ t : UnitAddTorus F, ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
                ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F ∂haarMeasure F =
              ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
                ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
                  term η ε y t u ∂haarMeasure F ∂haarMeasure F := by
            rw [integral_finsetSum Finset.univ fun η _ ↦ Integrable.const_mul
              (integrable_finsetSum Finset.univ fun ε _ ↦ (hterm_t_int η ε y).const_mul _) _]
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦
              (hterm_t_int η ε y).const_mul _]
            refine congrArg _ (Finset.sum_congr rfl fun ε _ ↦ integral_const_mul _ _)
          rw [show (fun y : UnitAddTorus d ↦ ∫ t : UnitAddTorus F,
              ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
                ∫ u : UnitAddTorus F, term η ε y t u ∂haarMeasure F ∂haarMeasure F) =
              fun y ↦ ∑ η : F, c η.1 * ∑ ε : F → Fin 3, steinhausRieszCoeff r ε *
                ∫ t : UnitAddTorus F, ∫ u : UnitAddTorus F,
                  term η ε y t u ∂haarMeasure F ∂haarMeasure F from funext hswap_t]
          rw [integral_finsetSum Finset.univ fun η _ ↦ Integrable.const_mul
            (integrable_finsetSum Finset.univ fun ε _ ↦ (hterm_y_int η ε).const_mul _) _]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦
            (hterm_y_int η ε).const_mul _]
          refine congrArg _ (Finset.sum_congr rfl fun ε _ ↦ integral_const_mul _ _)
      _ = ∑ η : F, c η.1 * I_val η := by
          refine Finset.sum_congr rfl fun η _ ↦ congrArg _ ?_
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          have ht := rider_term_integral F φ hφ_fourier (F₁ η) (F₂ η) η ε
          change steinhausRieszCoeff r ε * ∫ y, ∫ t, ∫ u, term η ε y t u
            ∂haarMeasure F ∂haarMeasure F ∂haarMeasure d = _
          rw [ht]
          ring
  have hI_close (η : F) : ‖I_val η - starRingEnd ℂ (ω₂ η.1)‖ ≤ 1 / 2 := by
    let ε₀ : F → Fin 3 := Function.update (fun _ ↦ 1) η 2
    let offDiag : Finset (F → Fin 3) :=
      Finset.univ.filter fun ε : F → Fin 3 ↦ 2 ≤ steinhausRieszSupportCard ε
    let term_ε (ε : F → Fin 3) : ℂ :=
      (if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0) *
        steinhausRieszCoeff r ε * g₁ η (steinhausRieszFreq ε) *
        starRingEnd ℂ (g₂ η (steinhausRieszFreq ε))
    have hsplit : I_val η = term_ε ε₀ + ∑ ε ∈ offDiag, term_ε ε := by
      dsimp [I_val]
      have hpart : ∀ ε : F → Fin 3, ε ∉ insert ε₀ offDiag → term_ε ε = 0 := fun ε hmem ↦ by
        rw [Finset.mem_insert, Finset.mem_filter, not_or] at hmem
        have hne₀ : ε ≠ ε₀ := hmem.1
        have hcard1 : steinhausRieszSupportCard ε ≤ 1 := by
          have := hmem.2
          simp only [Finset.mem_univ, true_and, not_le] at this
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
        · dsimp [term_ε]
          rw [steinhausRieszCoeff_of_supportCard_zero r h0, mul_zero, zero_mul, zero_mul]
        · obtain ⟨ξ₀, hξ₀⟩ := Finset.card_eq_one.mp h1
          have hmem_ξ₀ : ξ₀ ∈ Finset.univ.filter (fun ξ : F ↦ ε ξ ≠ 1) := by
            rw [hξ₀]; exact Finset.mem_singleton_self ξ₀
          have hξ₀_ne : ε ξ₀ ≠ 1 := (Finset.mem_filter.mp hmem_ξ₀).2
          have hε_upd : ε = Function.update (fun _ ↦ 1) ξ₀ (ε ξ₀) := by
            ext ξ
            by_cases hξ : ξ = ξ₀
            · subst hξ; simp
            · have hnot : ξ ∉ Finset.univ.filter (fun z : F ↦ ε z ≠ 1) := by
                rw [hξ₀, Finset.mem_singleton]; exact hξ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              simp [hξ, hnot]
          have hfin3 : ε ξ₀ = 0 ∨ ε ξ₀ = 2 := by
            have hlt := (ε ξ₀).isLt
            have hne1 : (ε ξ₀).1 ≠ 1 := fun h ↦ hξ₀_ne (Fin.ext h)
            rcases (by omega : (ε ξ₀).1 = 0 ∨ (ε ξ₀).1 = 2) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hfin3 with h0 | h2
          · rw [hε_upd, h0]
            dsimp [term_ε]
            rw [steinhausRieszCoeff_single_zero r ξ₀, mul_zero, zero_mul, zero_mul]
          · have hsum_ξ : (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = ξ₀.1 := by
              rw [Finset.sum_eq_single ξ₀]
              · simp [steinhausRieszFreq_apply_two ε h2]
              · intro ξ _ hξ
                have : ε ξ = 1 := by rw [hε_upd, Function.update_of_ne hξ]
                simp [steinhausRieszFreq_apply_one ε this]
              · intro h; exact absurd (Finset.mem_univ ξ₀) h
            have hne_ξ : ξ₀.1 ≠ η.1 := fun heq ↦ hne₀ (by
              have heq' : ξ₀ = η := Subtype.ext heq
              rw [hε_upd, h2, heq'])
            change (if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0) *
                steinhausRieszCoeff r ε * g₁ η (steinhausRieszFreq ε) *
                starRingEnd ℂ (g₂ η (steinhausRieszFreq ε)) = 0
            rw [ite_eq_right (hsum_ξ ▸ hne_ξ), zero_mul, zero_mul, zero_mul]
      have hnot : ε₀ ∉ offDiag := by
        simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        have hsub : (Finset.univ.filter fun ξ : F ↦ ε₀ ξ ≠ 1) ⊆ {η} := fun ξ hξ ↦ by
          rw [Finset.mem_singleton]
          by_contra hne
          have := (Finset.mem_filter.mp hξ).2
          simp [ε₀, hne] at this
        exact (Finset.card_le_card hsub).trans_lt (by norm_num)
      calc ∑ ε : F → Fin 3, term_ε ε
          = ∑ ε ∈ insert ε₀ offDiag, term_ε ε :=
            (Finset.sum_subset (Finset.subset_univ _) fun ε _ hmem ↦ hpart ε hmem).symm
        _ = term_ε ε₀ + ∑ ε ∈ offDiag, term_ε ε := Finset.sum_insert hnot
    have hdiag_val : term_ε ε₀ =
        g₁ η (steinhausRieszFreq ε₀) * starRingEnd ℂ (g₂ η (steinhausRieszFreq ε₀)) := by
      have hsum_η : (∑ ξ : F, steinhausRieszFreq ε₀ ξ • ξ.1) = η.1 := by
        rw [Finset.sum_eq_single η]
        · simp [ε₀]
        · intro ξ _ hξ; simp [ε₀, hξ]
        · intro h; exact absurd (Finset.mem_univ η) h
      change (if (∑ ξ : F, steinhausRieszFreq ε₀ ξ • ξ.1) = η.1 then (1 : ℂ) else 0) *
          steinhausRieszCoeff r ε₀ * g₁ η (steinhausRieszFreq ε₀) *
          starRingEnd ℂ (g₂ η (steinhausRieszFreq ε₀)) = _
      rw [hsum_η]
      simp only [↓reduceIte, one_mul]
      rw [steinhausRieszCoeff_single_two hr0.ne' η, one_mul]
    have hα₀_fourier (t : UnitAddTorus F) :
        mFourier (steinhausRieszFreq ε₀) t = steinhausCoord F t η.1 := by
      have hα_single : steinhausRieszFreq ε₀ = Pi.single η (1 : ℤ) := by
        ext ξ
        by_cases hξ : ξ = η
        · subst hξ; simp [ε₀]
        · simp [ε₀, hξ]
      rw [hα_single, mFourier_single, fourier_one, steinhausCoord_of_mem t η.2]
    have hg₁_close : ‖g₁ η (steinhausRieszFreq ε₀) - 1‖ ≤ 1 / 16 := by
      have heq : g₁ η (steinhausRieszFreq ε₀) = ∫ t : UnitAddTorus F,
          steinhausCoord F t η.1 * ∑ x : X, μ₁ t x * mFourier η.1 x.1
          ∂haarMeasure F := by
        dsimp [g₁, F₁]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [hα₀_fourier t]
      rw [heq]; exact hm₁_approx η
    have hg₂_close : ‖g₂ η (steinhausRieszFreq ε₀) - ω₂ η.1‖ ≤ 1 / 16 := by
      have heq : g₂ η (steinhausRieszFreq ε₀) = ∫ t : UnitAddTorus F,
          steinhausCoord F t η.1 * ∑ x : X, μ₂ t x * mFourier η.1 x.1
          ∂haarMeasure F := by
        dsimp [g₂, F₂]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [hα₀_fourier t]
      rw [heq]; exact hm₂_approx η
    have hg₂_bd : ‖g₂ η (steinhausRieszFreq ε₀)‖ ≤ 17 / 16 := by
      calc ‖g₂ η (steinhausRieszFreq ε₀)‖
          ≤ ‖ω₂ η.1‖ + ‖g₂ η (steinhausRieszFreq ε₀) - ω₂ η.1‖ := by
            conv_lhs => rw [← sub_add_cancel (g₂ η (steinhausRieszFreq ε₀)) (ω₂ η.1)]
            exact (norm_add_le _ _).trans_eq (add_comm _ _)
        _ ≤ 1 + 1 / 16 := add_le_add (hω₂ η.1 η.2) hg₂_close
        _ = 17 / 16 := by norm_num
    have hdiag_err : ‖term_ε ε₀ - starRingEnd ℂ (ω₂ η.1)‖ ≤ 33 / 256 := by
      rw [hdiag_val, show g₁ η (steinhausRieszFreq ε₀) *
            starRingEnd ℂ (g₂ η (steinhausRieszFreq ε₀)) - starRingEnd ℂ (ω₂ η.1) =
          (g₁ η (steinhausRieszFreq ε₀) - 1) * starRingEnd ℂ (g₂ η (steinhausRieszFreq ε₀)) +
            starRingEnd ℂ (g₂ η (steinhausRieszFreq ε₀) - ω₂ η.1) by rw [map_sub]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
      have hmul : ‖g₁ η (steinhausRieszFreq ε₀) - 1‖ * ‖g₂ η (steinhausRieszFreq ε₀)‖ ≤
          (1 / 16 : ℝ) * (17 / 16) :=
        mul_le_mul hg₁_close hg₂_bd (norm_nonneg _) (by norm_num)
      linarith
    have hoff_err : ‖∑ ε ∈ offDiag, term_ε ε‖ ≤ 1 / 8 := by
      have hterm_le : ‖∑ ε ∈ offDiag, term_ε ε‖ ≤
          (r / 2) * ∑ ε ∈ offDiag,
            ‖g₁ η (steinhausRieszFreq ε)‖ * ‖g₂ η (steinhausRieszFreq ε)‖ := by
        refine (norm_sum_le offDiag _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ε hε ↦ ?_
        have h2 : 2 ≤ steinhausRieszSupportCard ε := (Finset.mem_filter.mp hε).2
        dsimp [term_ε]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
        have hind1 : ‖if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0‖ ≤
            1 := by
          split_ifs <;> norm_num
        calc ‖if (∑ ξ : F, steinhausRieszFreq ε ξ • ξ.1) = η.1 then (1 : ℂ) else 0‖ *
              ‖steinhausRieszCoeff r ε‖ * ‖g₁ η (steinhausRieszFreq ε)‖ *
              ‖g₂ η (steinhausRieszFreq ε)‖
            ≤ 1 * (r / 2) * ‖g₁ η (steinhausRieszFreq ε)‖ *
                ‖g₂ η (steinhausRieszFreq ε)‖ := by
              gcongr; exact norm_steinhausRieszCoeff_of_two_le_supportCard hr0 hr1 h2
          _ = r / 2 * (‖g₁ η (steinhausRieszFreq ε)‖ * ‖g₂ η (steinhausRieszFreq ε)‖) := by ring
      have hbessel1 : ∑ ε ∈ offDiag, ‖g₁ η (steinhausRieszFreq ε)‖ ^ 2 ≤ K_B ^ 2 := by
        have hinj : ∀ ε₁ ∈ offDiag, ∀ ε₂ ∈ offDiag,
            steinhausRieszFreq ε₁ = steinhausRieszFreq ε₂ → ε₁ = ε₂ :=
          fun _ _ _ _ h ↦ steinhausRieszFreq_injective h
        rw [← Finset.sum_image (f := fun m ↦ ‖g₁ η m‖ ^ 2) hinj]
        exact finite_bessel_torus F (F₁ η) (hF₁_meas η) (hF₁_bd η) _
      have hbessel2 : ∑ ε ∈ offDiag, ‖g₂ η (steinhausRieszFreq ε)‖ ^ 2 ≤ K_B ^ 2 := by
        have hinj : ∀ ε₁ ∈ offDiag, ∀ ε₂ ∈ offDiag,
            steinhausRieszFreq ε₁ = steinhausRieszFreq ε₂ → ε₁ = ε₂ :=
          fun _ _ _ _ h ↦ steinhausRieszFreq_injective h
        rw [← Finset.sum_image (f := fun m ↦ ‖g₂ η m‖ ^ 2) hinj]
        exact finite_bessel_torus F (F₂ η) (hF₂_meas η) (hF₂_bd η) _
      have hcs : ∑ ε ∈ offDiag,
          ‖g₁ η (steinhausRieszFreq ε)‖ * ‖g₂ η (steinhausRieszFreq ε)‖ ≤ K_B ^ 2 := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq offDiag
          (fun ε ↦ ‖g₁ η (steinhausRieszFreq ε)‖) (fun ε ↦ ‖g₂ η (steinhausRieszFreq ε)‖)
        have hprod : (∑ ε ∈ offDiag,
            ‖g₁ η (steinhausRieszFreq ε)‖ * ‖g₂ η (steinhausRieszFreq ε)‖) ^ 2 ≤
            (K_B ^ 2) ^ 2 := by
          calc (∑ ε ∈ offDiag,
                ‖g₁ η (steinhausRieszFreq ε)‖ * ‖g₂ η (steinhausRieszFreq ε)‖) ^ 2
              ≤ (∑ ε ∈ offDiag, ‖g₁ η (steinhausRieszFreq ε)‖ ^ 2) *
                  (∑ ε ∈ offDiag, ‖g₂ η (steinhausRieszFreq ε)‖ ^ 2) := hsq
            _ ≤ K_B ^ 2 * K_B ^ 2 := mul_le_mul hbessel1 hbessel2
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
            _ = (K_B ^ 2) ^ 2 := by ring
        nlinarith [Finset.sum_nonneg fun ε (_ : ε ∈ offDiag) ↦
          mul_nonneg (norm_nonneg (g₁ η (steinhausRieszFreq ε)))
            (norm_nonneg (g₂ η (steinhausRieszFreq ε))), sq_nonneg K_B]
      have hrK : (r / 2) * K_B ^ 2 = 1 / 8 := by
        dsimp [r]; field_simp [hK_B.ne']; norm_num
      exact hterm_le.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq hrK)
    rw [hsplit, show term_ε ε₀ + (∑ ε ∈ offDiag, term_ε ε) - starRingEnd ℂ (ω₂ η.1) =
        (term_ε ε₀ - starRingEnd ℂ (ω₂ η.1)) + ∑ ε ∈ offDiag, term_ε ε by ring]
    exact (norm_add_le _ _).trans (by linarith [hdiag_err, hoff_err])
  have hre_ge (η : F) : (1 / 2 : ℝ) * ‖c η.1‖ ≤ (c η.1 * I_val η).re := by
    by_cases hc : c η.1 = 0
    · simp [hc]
    · have hcw : c η.1 * starRingEnd ℂ (ω₂ η.1) = (‖c η.1‖ : ℂ) := by
        dsimp [ω₂]
        rw [ite_eq_right hc, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
      have hdiff : |(c η.1 * I_val η).re - ‖c η.1‖| ≤ (1 / 2 : ℝ) * ‖c η.1‖ := by
        have h1 : (c η.1 * I_val η).re - ‖c η.1‖ =
            (c η.1 * (I_val η - starRingEnd ℂ (ω₂ η.1))).re := by
          rw [mul_sub, hcw, Complex.sub_re, Complex.ofReal_re]
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans
          (by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (hI_close η) (norm_nonneg _)).trans_eq
              (mul_comm _ _))
      linarith [(abs_le.mp hdiff).1]
  have hlower : (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ≤ ‖Λ‖ := by
    calc (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ = ∑ η : F, (1 / 2 : ℝ) * ‖c η.1‖ := by
          rw [← Finset.sum_coe_sort F, Finset.mul_sum]
      _ ≤ ∑ η : F, (c η.1 * I_val η).re := Finset.sum_le_sum fun η _ ↦ hre_ge η
      _ = Λ.re := by rw [hΛ_eval, Complex.re_sum]
      _ ≤ ‖Λ‖ := Complex.re_le_norm Λ
  have hcomb := hlower.trans hupper
  calc ∑ ξ ∈ F, ‖c ξ‖ = 2 * ((1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖) := by ring
    _ ≤ 2 * (16 * K_B ^ 4 * ‖P‖) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
    _ = riderSidonConst B * ‖trigPolyMap F c‖ := by dsimp [riderSidonConst, K_B, B₁, P]; ring

/-- Existential form of Rider's de-randomization theorem: every Steinhaus random Sidon set in
`d → ℤ` is a Sidon set. -/
theorem IsSteinhausRandomSidon.isSidonSet {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    (hS : IsSteinhausRandomSidon S) : IsSidonSet S :=
  let ⟨B, _, hSB⟩ := hS
  ⟨riderSidonConst B, (riderSidonConst_pos B).le, hSB.isSidonSetWith⟩

end FiniteBesselAndRider

end UnitAddTorus
