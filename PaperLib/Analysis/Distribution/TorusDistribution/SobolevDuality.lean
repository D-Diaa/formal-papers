module

public import PaperLib.Analysis.Distribution.TorusDistribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sobolev Scale Inclusions, Compactness, Convolution, Duality, and $L^2$ Identification

This module develops scale inclusions `inclusion : H^s(𝕋^d) →L[ℂ] H^r(𝕋^d)` ($r \le s$),
Rellich--Kondrachov compactness for $r < s$, bounded distributional convolution
`conv : H^s(𝕋^d) → H^t(𝕋^d) → H^{s + t}(𝕋^d)`, isometric duality
`dualIso d s : H^{-s}(𝕋^d) ≃ₗᵢ[ℂ] StrongDual ℂ H^s(𝕋^d)`, weak-$*$ continuity of the inclusion
into `TorusDistribution d`, and the unitary identification
`l2Iso d : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] H^0(𝕋^d)`.

## Main declarations

* `PaperLib.UnitAddTorus.TorusRealSobolev.inclusion`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.dense_range_inclusion`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.isCompactOperator_inclusion`: continuous scale embeddings
  and Rellich--Kondrachov compactness on $\mathbb{T}^d$.
* `PaperLib.UnitAddTorus.TorusRealSobolev.conv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_conv_le`: bounded Sobolev convolution
  $H^s(\mathbb{T}^d) \times H^t(\mathbb{T}^d) \to H^{s + t}(\mathbb{T}^d)$.
* `PaperLib.UnitAddTorus.TorusRealSobolev.dualIso`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.dualPairing`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.dualPairing_ofSmooth`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_apply_le_mul_norm_ofSmooth`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.tendstoDist_of_tendsto`: isometric Sobolev duality and
  weak-$*$ continuity into periodic distributions.
* `PaperLib.UnitAddTorus.TorusRealSobolev.l2Iso`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.val_l2Iso`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_l2Iso`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.inner_l2Iso`: unitary identification
  $L^2(\mathbb{T}^d) \cong H^0(\mathbb{T}^d)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus TauCeti.UnitAddTorus

namespace TorusRealSobolev

section ScaleAndConvolution

variable {d : Type*} [Fintype d] {s : ℝ}

private theorem norm_inclusion_le {r s : ℝ} (hrs : r ≤ s) (u : TorusRealSobolev d s) :
    ‖(⟨u.val, u.mem.of_le hrs⟩ : TorusRealSobolev d r)‖ ≤ ‖u‖ := by
  let u' : TorusRealSobolev d r := ⟨u.val, u.mem.of_le hrs⟩
  have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq u') (hasSum_norm_sq u)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_torusJapaneseBracket k) (by linarith))
      (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq

/-- Continuous complex-linear **Sobolev scale inclusion**
`inclusion hrs : H^s(𝕋^d) →L[ℂ] H^r(𝕋^d)` for `r ≤ s`. -/
def inclusion {r s : ℝ} (hrs : r ≤ s) : TorusRealSobolev d s →L[ℂ] TorusRealSobolev d r :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.of_le hrs⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact norm_inclusion_le hrs u)

@[simp, grind =]
theorem val_inclusion {r s : ℝ} (hrs : r ≤ s) (u : TorusRealSobolev d s) :
    (inclusion hrs u).val = u.val := by
  dsimp [inclusion, LinearMap.mkContinuous]

theorem inclusion_injective {r s : ℝ} (hrs : r ≤ s) :
    Function.Injective (inclusion (d := d) hrs) :=
  fun _ _ h ↦ TorusRealSobolev.ext (by simpa [val_inclusion] using congr_arg val h)

theorem norm_inclusion {r s : ℝ} (hrs : r ≤ s) (u : TorusRealSobolev d s) :
    ‖inclusion hrs u‖ ≤ ‖u‖ :=
  norm_inclusion_le hrs u

@[simp]
theorem inclusion_refl (u : TorusRealSobolev d s) : inclusion le_rfl u = u := by
  ext; simp

@[simp]
theorem inclusion_inclusion {r t s : ℝ} (hrt : r ≤ t) (hts : t ≤ s) (u : TorusRealSobolev d s) :
    inclusion hrt (inclusion hts u) = inclusion (hrt.trans hts) u := by
  ext; simp

/-- `inclusion hrs : H^s(𝕋^d) →L[ℂ] H^r(𝕋^d)` has dense range whenever `r ≤ s`. -/
theorem dense_range_inclusion {r s : ℝ} (hrs : r ≤ s) :
    DenseRange (inclusion (d := d) hrs) := by
  refine (dense_range_ofSmooth (d := d) r).mono ?_
  rintro _ ⟨φ, rfl⟩
  refine ⟨ofSmooth s φ, ?_⟩
  ext; simp

private lemma norm_sq_le_sum_sq' (k : d → ℤ) : ‖k‖ ^ 2 ≤ ∑ i : d, (k i : ℝ) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty d with hd | hd
  · have hk0 : k = 0 := Subsingleton.elim k 0
    simp [hk0]
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i : d ↦ ‖k i‖₊
    have hnorm : ‖k‖ = |(k i₀ : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hi₀, coe_nnNorm, Int.norm_eq_abs]
    rw [hnorm, sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀)

/-- **Rellich--Kondrachov compactness on $\mathbb{T}^d$.** Whenever `r < s`, the Sobolev inclusion
`inclusion hrs.le : H^s(𝕋^d) →L[ℂ] H^r(𝕋^d)` is a compact operator. -/
theorem isCompactOperator_inclusion {r s : ℝ} (hrs : r < s) :
    IsCompactOperator (inclusion (d := d) hrs.le) := by
  classical
  let box : ℕ → Finset (d → ℤ) :=
    fun M ↦ Fintype.piFinset fun _ : d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let coeffFunctional (k : d → ℤ) : TorusRealSobolev d s →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ u.val.fourierCoeff k
        map_add' := fun _ _ ↦ by simp [val_add, TorusDistribution.fourierCoeff_add]
        map_smul' := fun _ _ ↦ by simp [val_smul, TorusDistribution.fourierCoeff_smul] }
      (torusJapaneseBracket k ^ (-s))
      (fun u ↦ by
        have hpos : 0 < torusJapaneseBracket k ^ s :=
          Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) s
        rw [Real.rpow_neg (torusJapaneseBracket_nonneg k), le_inv_mul_iff₀ hpos]
        exact mul_norm_fourierCoeff_le_norm u k)
  let P (M : ℕ) : TorusRealSobolev d s →L[ℂ] TorusRealSobolev d r :=
    ∑ k ∈ box M, (coeffFunctional k).smulRight (monomial r k)
  have hP_compact (M : ℕ) : IsCompactOperator (P M) := by
    have hsingle (k : d → ℤ) :
        IsCompactOperator ((coeffFunctional k).smulRight (monomial r k)) := by
      have : ProperSpace ℂ := FiniteDimensional.proper_real ℂ
      have hsmul : ((coeffFunctional k).smulRight (monomial r k) :
          TorusRealSobolev d s → TorusRealSobolev d r) =
          (ContinuousLinearMap.id ℂ ℂ |>.smulRight (monomial r k)) ∘ coeffFunctional k := rfl
      rw [hsmul]
      exact (isCompactOperator_of_locallyCompactSpace_dom (coeffFunctional k)).clm_comp _
    have hsum : ∀ t : Finset (d → ℤ),
        IsCompactOperator (∑ k ∈ t, (coeffFunctional k).smulRight (monomial r k)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact (hsingle a).add ih
    dsimp only [P]
    have hcoe : (⇑(∑ k ∈ box M, (coeffFunctional k).smulRight (monomial r k))) =
        ∑ k ∈ box M, ⇑((coeffFunctional k).smulRight (monomial r k)) := by ext x; simp
    rw [hcoe]
    exact hsum (box M)
  have hP_tendsto : Tendsto P atTop (𝓝 (inclusion (d := d) hrs.le)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound (M : ℕ) :
        ‖P M - inclusion (d := d) hrs.le‖ ≤ ((M + 1 : ℕ) : ℝ) ^ (r - s) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have hsq : ‖(P M - inclusion (d := d) hrs.le) u‖ ^ 2 ≤
          (((M + 1 : ℕ) : ℝ) ^ (r - s) * ‖u‖) ^ 2 := by
        rw [norm_sq_eq_tsum, mul_pow, ← Real.rpow_natCast (((M + 1 : ℕ) : ℝ) ^ (r - s)) 2,
          ← Real.rpow_mul (by positivity), show (r - s) * (2 : ℕ) = 2 * (r - s) by push_cast; ring]
        have hts := (hasSum_norm_sq u).summable.mul_left (((M + 1 : ℕ) : ℝ) ^ (2 * (r - s)))
        have hrhs : ((M + 1 : ℕ) : ℝ) ^ (2 * (r - s)) * ‖u‖ ^ 2 =
            ∑' k : d → ℤ, ((M + 1 : ℕ) : ℝ) ^ (2 * (r - s)) *
              (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
          rw [tsum_mul_left, norm_sq_eq_tsum]
        rw [hrhs]
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (memTorusRealSobolev_iff.1 ((P M - inclusion (d := d) hrs.le) u).mem) hts
        have hP_coeff : ((P M u).val).fourierCoeff k =
            if k ∈ box M then u.val.fourierCoeff k else 0 := by
          have hP_eval : P M u = ∑ m ∈ box M, u.val.fourierCoeff m • monomial r m := by
            simp [P, coeffFunctional]
          rw [hP_eval, val_sum, TorusDistribution.fourierCoeff_sum]
          simp only [val_smul, TorusDistribution.fourierCoeff_smul, fourierCoeff_monomial,
            mul_boole]
          by_cases hk : k ∈ box M
          · rw [Finset.sum_eq_single k
              (fun m _ hm ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hm)
              (fun h ↦ absurd hk h)]
            simp [hk]
          · rw [Finset.sum_eq_zero fun m hm ↦
              ite_eq_right_iff.2 fun (hkm : k = m) ↦ absurd (hkm ▸ hm) hk]
            simp [hk]
        rw [sub_apply, val_sub, TorusDistribution.fourierCoeff_sub,
          hP_coeff, val_inclusion]
        by_cases hk : k ∈ box M
        · rw [ite_eq_left hk, sub_self, norm_zero, sq, mul_zero, mul_zero]
          exact mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
        · rw [ite_eq_right hk, zero_sub, norm_neg]
          have hmem_iff : k ∈ box M ↔ ‖k‖ ≤ M := by
            rw [Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)]
            refine forall_congr' fun i ↦ ?_
            rw [Finset.mem_Icc, Int.norm_eq_abs]
            norm_cast
            exact abs_le.symm
          have hnorm_gt : (M : ℝ) < ‖k‖ := lt_of_not_ge (mt hmem_iff.2 hk)
          have hnorm_ge : ((M + 1 : ℕ) : ℝ) ≤ ‖k‖ := by
            obtain ⟨i₀, -, hi₀⟩ :=
              Finset.exists_mem_eq_sup Finset.univ
                (by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
                  have hk0 : k = 0 := Subsingleton.elim k 0
                  simp only [hk0, norm_zero] at hnorm_gt
                  linarith [Nat.cast_nonneg (α := ℝ) M])
                fun i : d ↦ (k i).natAbs
            have hk_int : ‖k‖ = ((k i₀).natAbs : ℝ) := by
              apply le_antisymm
              · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun j ↦ ?_
                have hj : (k j).natAbs ≤ (k i₀).natAbs := by
                  rw [← hi₀]; exact Finset.le_sup (f := fun i ↦ (k i).natAbs) (Finset.mem_univ j)
                simpa [Int.norm_eq_abs, Nat.cast_natAbs] using
                  (Nat.cast_le.2 hj : ((k j).natAbs : ℝ) ≤ _)
              · simpa [Int.norm_eq_abs, Nat.cast_natAbs] using norm_le_pi_norm k i₀
            rw [hk_int] at hnorm_gt ⊢
            have hlt_nat : M < (k i₀).natAbs := by exact_mod_cast hnorm_gt
            exact_mod_cast hlt_nat
          have hjb_ge : ((M + 1 : ℕ) : ℝ) ≤ torusJapaneseBracket k := by
            refine hnorm_ge.trans ?_
            have hsq' : ‖k‖ ^ 2 ≤ torusJapaneseBracket k ^ 2 := by
              rw [torusJapaneseBracket_sq]; linarith [norm_sq_le_sum_sq' k]
            exact le_of_pow_le_pow_left₀ two_ne_zero (torusJapaneseBracket_nonneg k) hsq'
          have h2rs : 2 * (r - s) ≤ 0 := by linarith
          have hrpow_le : torusJapaneseBracket k ^ (2 * (r - s)) ≤
              ((M + 1 : ℕ) : ℝ) ^ (2 * (r - s)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hjb_ge h2rs
          calc
            torusJapaneseBracket k ^ (2 * r) * ‖u.val.fourierCoeff k‖ ^ 2
                = torusJapaneseBracket k ^ (2 * (r - s)) *
                    (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
              rw [← mul_assoc, ← Real.rpow_add (torusJapaneseBracket_pos k)]
              congr 2; ring
            _ ≤ ((M + 1 : ℕ) : ℝ) ^ (2 * (r - s)) *
                  (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hrpow_le
                (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hlim0 : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) ^ (r - s)) atTop (𝓝 0) := by
      have hneg : r - s < 0 := sub_neg.2 hrs
      have h1 : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop (neg_pos.2 hneg)).comp h1 |>.congr fun M ↦ by simp
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
  exact isCompactOperator_of_tendsto hP_tendsto (Eventually.of_forall hP_compact)

/-- **Sobolev convolution bound** $H^s(\mathbb{T}^d) \times H^t(\mathbb{T}^d) \to
H^{s + t}(\mathbb{T}^d)$. -/
def conv {s t : ℝ} (u : TorusRealSobolev d s) (v : TorusRealSobolev d t) :
    TorusRealSobolev d (s + t) where
  val := u.val.conv v.val
  mem := by
    rw [memTorusRealSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
      (fun k ↦ ?_) ((memTorusRealSobolev_iff.1 u.mem).mul_left (‖v‖ ^ 2))
    rw [TorusDistribution.fourierCoeff_conv, norm_mul, mul_pow]
    have hv_mode : torusJapaneseBracket k ^ (2 * t) * ‖v.val.fourierCoeff k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (norm_nonneg _))
        (mul_norm_fourierCoeff_le_norm v k) 2
      simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ t) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show t * (2 : ℕ) = 2 * t by push_cast; ring] using h1
    calc
      torusJapaneseBracket k ^ (2 * (s + t)) *
          (‖u.val.fourierCoeff k‖ ^ 2 * ‖v.val.fourierCoeff k‖ ^ 2)
          = (torusJapaneseBracket k ^ (2 * t) * ‖v.val.fourierCoeff k‖ ^ 2) *
              (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        rw [show 2 * (s + t) = 2 * s + 2 * t by ring,
          Real.rpow_add (torusJapaneseBracket_pos k)]
        ring
      _ ≤ ‖v‖ ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hv_mode
          (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))

@[simp, grind =]
theorem val_conv {s t : ℝ} (u : TorusRealSobolev d s) (v : TorusRealSobolev d t) :
    (u.conv v).val = u.val.conv v.val := by
  dsimp [conv]

/-- Norm submultiplicativity `‖u.conv v‖ ≤ ‖u‖ * ‖v‖` for `u ∈ H^s`, `v ∈ H^t`. -/
theorem norm_conv_le {s t : ℝ} (u : TorusRealSobolev d s) (v : TorusRealSobolev d t) :
    ‖u.conv v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖u.conv v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, mul_comm (‖u‖ ^ 2), norm_sq_eq_tsum u, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (memTorusRealSobolev_iff.1 (u.conv v).mem)
      ((memTorusRealSobolev_iff.1 u.mem).mul_left (‖v‖ ^ 2))
    rw [val_conv, TorusDistribution.fourierCoeff_conv, norm_mul, mul_pow]
    have hv_mode : torusJapaneseBracket k ^ (2 * t) * ‖v.val.fourierCoeff k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (norm_nonneg _))
        (mul_norm_fourierCoeff_le_norm v k) 2
      simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ t) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show t * (2 : ℕ) = 2 * t by push_cast; ring] using h1
    calc
      torusJapaneseBracket k ^ (2 * (s + t)) *
          (‖u.val.fourierCoeff k‖ ^ 2 * ‖v.val.fourierCoeff k‖ ^ 2)
          = (torusJapaneseBracket k ^ (2 * t) * ‖v.val.fourierCoeff k‖ ^ 2) *
              (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        rw [show 2 * (s + t) = 2 * s + 2 * t by ring,
          Real.rpow_add (torusJapaneseBracket_pos k)]
        ring
      _ ≤ ‖v‖ ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hv_mode
          (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end ScaleAndConvolution

section Duality

private def dualPartnerIso (d : Type*) [Fintype d] (s : ℝ) :
    TorusRealSobolev d (-s) ≃ₗᵢ⋆[ℂ] TorusRealSobolev d s where
  toFun u :=
    ofFourierCoeffs
      (fun k ↦ ((torusJapaneseBracket k ^ (-2 * s) : ℝ) : ℂ) * conj (u.val.fourierCoeff (-k)))
      (by
        have hu := (Equiv.neg (d → ℤ)).summable_iff.2 (memTorusRealSobolev_iff.1 u.mem)
        refine hu.congr fun k ↦ ?_
        have hnn : 0 ≤ torusJapaneseBracket k ^ (-2 * s) :=
          Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _
        simp only [Function.comp_apply, Equiv.neg_apply, torusJapaneseBracket_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hnn, RCLike.norm_conj, mul_pow,
          ← Real.rpow_natCast (torusJapaneseBracket k ^ (-2 * s)) 2,
          ← Real.rpow_mul (torusJapaneseBracket_nonneg k), ← mul_assoc,
          ← Real.rpow_add (torusJapaneseBracket_pos k)]
        congr 2; push_cast; ring)
  map_add' u v := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    simp [fourierCoeff_ofFourierCoeffs, mul_add]
  map_smul' c u := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    simp [fourierCoeff_ofFourierCoeffs, mul_left_comm]
  invFun w :=
    ofFourierCoeffs
      (fun k ↦ ((torusJapaneseBracket k ^ (2 * s) : ℝ) : ℂ) * conj (w.val.fourierCoeff (-k)))
      (by
        have hw := (Equiv.neg (d → ℤ)).summable_iff.2 (memTorusRealSobolev_iff.1 w.mem)
        refine hw.congr fun k ↦ ?_
        have hnn : 0 ≤ torusJapaneseBracket k ^ (2 * s) :=
          Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _
        simp only [Function.comp_apply, Equiv.neg_apply, torusJapaneseBracket_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hnn, RCLike.norm_conj, mul_pow,
          ← Real.rpow_natCast (torusJapaneseBracket k ^ (2 * s)) 2,
          ← Real.rpow_mul (torusJapaneseBracket_nonneg k), ← mul_assoc,
          ← Real.rpow_add (torusJapaneseBracket_pos k)]
        congr 2; push_cast; ring)
  left_inv u := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    simp only [fourierCoeff_ofFourierCoeffs, neg_neg, map_mul, conj_ofReal, conj_conj,
      torusJapaneseBracket_neg, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (torusJapaneseBracket_pos k)]
    have hexp : 2 * s + -2 * s = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv w := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    simp only [fourierCoeff_ofFourierCoeffs, neg_neg, map_mul, conj_ofReal, conj_conj,
      torusJapaneseBracket_neg, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (torusJapaneseBracket_pos k)]
    have hexp : -2 * s + 2 * s = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  norm_map' u := by
    change ‖ofFourierCoeffs (s := s) _ _‖ = ‖u‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum u, ← Equiv.tsum_eq (Equiv.neg (d → ℤ))]
    refine tsum_congr fun k ↦ ?_
    simp only [fourierCoeff_ofFourierCoeffs, Equiv.neg_apply, neg_neg, torusJapaneseBracket_neg,
      norm_mul, Complex.norm_real, RCLike.norm_conj, mul_pow, ← mul_assoc]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _),
      ← Real.rpow_natCast (torusJapaneseBracket k ^ (-2 * s)) 2,
      ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
      ← Real.rpow_add (torusJapaneseBracket_pos k)]
    congr 2; push_cast; ring

/-- **Complex-linear isometric duality**
`dualIso d s : H^{-s}(𝕋^d) ≃ₗᵢ[ℂ] StrongDual ℂ H^s(𝕋^d)`. -/
def dualIso (d : Type*) [Fintype d] (s : ℝ) :
    TorusRealSobolev d (-s) ≃ₗᵢ[ℂ] StrongDual ℂ (TorusRealSobolev d s) :=
  (dualPartnerIso d s).trans (InnerProductSpace.toDual ℂ (TorusRealSobolev d s))

section

variable {d : Type*} [Fintype d]

/-- **Bilinear Sobolev duality pairing** $\langle u, v \rangle_{H^{-s}, H^s} =
\sum_k \widehat{u}(k)\,\widehat{v}(-k)$. -/
def dualPairing {s : ℝ} (u : TorusRealSobolev d (-s)) (v : TorusRealSobolev d s) : ℂ :=
  dualIso d s u v

/-- Series expansion of `dualPairing u v` as
`∑ k, u.val.fourierCoeff k * v.val.fourierCoeff (-k)`. -/
theorem hasSum_dualPairing {s : ℝ} (u : TorusRealSobolev d (-s)) (v : TorusRealSobolev d s) :
    HasSum (fun k : d → ℤ ↦ u.val.fourierCoeff k * v.val.fourierCoeff (-k))
      (dualPairing u v) := by
  have hdual : dualPairing u v = ⟪dualPartnerIso d s u, v⟫_ℂ := by
    simp [dualPairing, dualIso]
  rw [hdual]
  have h := (Equiv.neg (d → ℤ)).hasSum_iff.2 (hasSum_inner (dualPartnerIso d s u) v)
  refine h.congr_fun fun k ↦ ?_
  symm
  simp only [Function.comp_apply, Equiv.neg_apply]
  have hcoeff : (dualPartnerIso d s u).val.fourierCoeff (-k) =
      ((torusJapaneseBracket (-k) ^ (-2 * s) : ℝ) : ℂ) * conj (u.val.fourierCoeff k) := by
    dsimp [dualPartnerIso]
    rw [fourierCoeff_ofFourierCoeffs, neg_neg]
  rw [hcoeff, RCLike.inner_apply, map_mul, conj_ofReal, conj_conj]
  have hcancel : (torusJapaneseBracket (-k) ^ (2 * s) : ℝ) *
      (torusJapaneseBracket (-k) ^ (-2 * s) : ℝ) = 1 := by
    rw [← Real.rpow_add (torusJapaneseBracket_pos (-k)),
      show 2 * s + -2 * s = 0 by ring, Real.rpow_zero]
  calc
    ((torusJapaneseBracket (-k) ^ (2 * s) : ℝ) : ℂ) *
        (v.val.fourierCoeff (-k) *
          (((torusJapaneseBracket (-k) ^ (-2 * s) : ℝ) : ℂ) * u.val.fourierCoeff k))
        = (((torusJapaneseBracket (-k) ^ (2 * s) : ℝ) *
            (torusJapaneseBracket (-k) ^ (-2 * s) : ℝ) : ℝ) : ℂ) *
            (u.val.fourierCoeff k * v.val.fourierCoeff (-k)) := by
      push_cast; ring
    _ = u.val.fourierCoeff k * v.val.fourierCoeff (-k) := by
      rw [hcancel, Complex.ofReal_one, one_mul]

/-- `dualPairing` extends distributional evaluation on smooth test functions:
`dualPairing u (ofSmooth s φ) = u.val φ`. -/
@[simp]
theorem dualPairing_ofSmooth {s : ℝ} (u : TorusRealSobolev d (-s)) (φ : smoothFunctions d) :
    dualPairing u (ofSmooth s φ) = u.val φ := by
  rw [(hasSum_dualPairing u (ofSmooth s φ)).tsum_eq.symm, u.val.apply_eq_tsum_neg φ]
  simp [val_ofSmooth, TorusDistribution.fourierCoeff_ofSmooth]

/-- Cauchy--Schwarz bound `‖u.val φ‖ ≤ ‖u‖_{H^s} * ‖ofSmooth (-s) φ‖_{H^{-s}}`. -/
theorem norm_apply_le_mul_norm_ofSmooth {s : ℝ} (u : TorusRealSobolev d s) (φ : smoothFunctions d) :
    ‖u.val φ‖ ≤ ‖u‖ * ‖ofSmooth (-s) φ‖ := by
  let u' : TorusRealSobolev d (-(-s)) := ⟨u.val, by simpa using u.mem⟩
  have heq : u.val φ = dualPairing u' (ofSmooth (-s) φ) := (dualPairing_ofSmooth u' φ).symm
  have hnorm : ‖u'‖ = ‖u‖ := by
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]; simp [u']
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq
  rw [heq, ← hnorm]
  calc
    ‖dualIso d (-s) u' (ofSmooth (-s) φ)‖
        ≤ ‖dualIso d (-s) u'‖ * ‖ofSmooth (-s) φ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖u'‖ * ‖ofSmooth (-s) φ‖ := by rw [(dualIso d (-s)).norm_map]

/-- Convergence in `H^s(𝕋^d)` implies weak-$*$ convergence in `TorusDistribution d`. -/
theorem tendstoDist_of_tendsto {s : ℝ} {u : ℕ → TorusRealSobolev d s} {v : TorusRealSobolev d s}
    (h : Tendsto u atTop (𝓝 v)) : TorusDistribution.TendstoDist (fun n ↦ (u n).val) v.val := by
  rw [TorusDistribution.tendstoDist_iff]
  intro φ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) : ‖(u n).val φ - v.val φ‖ ≤ ‖u n - v‖ * ‖ofSmooth (-s) φ‖ := by
    rw [← TorusDistribution.sub_apply]
    exact norm_apply_le_mul_norm_ofSmooth (u n - v) φ
  have h0 : Tendsto (fun n ↦ ‖u n - v‖ * ‖ofSmooth (-s) φ‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).mul_const ‖ofSmooth (-s) φ‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle h0

end

end Duality

section L2Identification

private def lpCastMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) k = mFourierCoeff f k := by
  subst h; rfl

private def mFourierReprVol (d : Type*) [Fintype d] :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))).trans
    mFourierBasis.repr

private theorem mFourierReprVol_apply {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierReprVol d f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastMeasure _ f k)

/-- **Unitary identification $L^2(\mathbb{T}^d) \simeqₗᵢ[ℂ] H^0(\mathbb{T}^d)$.** -/
def l2Iso (d : Type*) [Fintype d] :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] TorusRealSobolev d 0 :=
  (mFourierReprVol d).trans (weightedFourierIso d 0).symm

@[simp, grind =]
theorem val_l2Iso {d : Type*} [Fintype d] (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (l2Iso d f).val = TorusDistribution.ofL2 f := by
  refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
  rw [l2Iso, LinearIsometryEquiv.trans_apply, fourierCoeff_weightedFourierIso_symm,
    mFourierReprVol_apply, TorusDistribution.fourierCoeff_ofL2]
  simp

@[grind =]
theorem fourierCoeff_l2Iso {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    (l2Iso d f).val.fourierCoeff k = mFourierCoeff f k := by
  rw [val_l2Iso, TorusDistribution.fourierCoeff_ofL2]

theorem inner_l2Iso {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ⟪l2Iso d f, l2Iso d g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (l2Iso d).inner_map_map f g

end L2Identification

end TorusRealSobolev

end PaperLib.UnitAddTorus
