/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.OperatorTheory.OperatorTransform.MeanTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.PositiveOperator.Basic
import PaperLib.Analysis.PositiveOperator.Cordes
import PaperLib.Analysis.PositiveOperator.LogConvexity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Weighted Aluthge Transform and Yamazaki's Norm Bounds

Weighted Aluthge transform `Δ_t(T) = |T|^{1-t} V |T|^t` on bounded operators over a complete
complex Hilbert space, endpoint and midpoint specializations (`duggalTransform`, `id`,
`aluthgeTransform`), scalar homogeneity, operator-norm contractivity, quasinormal invariance,
Yamazaki's Aluthge norm and numerical-radius inequalities, Kittaneh's refinement, and a
two-dimensional strict-separation witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `PaperLib.ContinuousLinearMap.weightedAluthgeTransform`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_def`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_zero_right`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_one_right`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_one_half`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_zero`,
  `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_one`.
- `PaperLib.ContinuousLinearMap.weightedAluthgeTransform_smul`,
  `PaperLib.ContinuousLinearMap.norm_weightedAluthgeTransform_le`,
  `PaperLib.ContinuousLinearMap.IsQuasinormal.weightedAluthgeTransform_eq`,
  `PaperLib.IsStarNormal.weightedAluthgeTransform_eq`.
- `PaperLib.ContinuousLinearMap.aluthgeTransform_eq_rpow_modulus_comp_adjoint_comp_polarFactor`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeTransform_le_norm_rpow_modulus_comp`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeTransform_le_sqrt_norm_sq`,
  `PaperLib.ContinuousLinearMap.numericalRadius_aluthgeTransform_le_sqrt_norm_sq`,
  `PaperLib.ContinuousLinearMap.numericalRadius_le_half_norm_add_numericalRadius_aluthgeTransform`,
  `PaperLib.ContinuousLinearMap.numericalRadius_le_half_norm_add_sqrt_norm_sq`.
- `PaperLib.ContinuousLinearMap.exists_norm_aluthgeTransform_lt_sqrt_norm_sq_finTwo`.

## References

- A. Abu Omar and F. Kittaneh, *A numerical radius inequality involving the generalized Aluthge
  transform*, Studia Math. **216** (2013), no. 1, 69–75, `doi:10.4064/sm216-1-5`.
- J. Antezana, P. Massey, and D. Stojanoff, *$\lambda$-Aluthge transforms and Schatten ideals*,
  Linear Algebra Appl. **405** (2005), 177–199, `doi:10.1016/j.laa.2005.03.016`.
- D. Wang, *Heinz and McIntosh inequalities, Aluthge transformation and the spectral radius*,
  Math. Inequal. Appl. **6** (2003), no. 1, 121–124, `doi:10.7153/mia-06-11`.
- T. Yamazaki, *An expression of spectral radius via Aluthge transformation*, Proc. Amer. Math.
  Soc. **130** (2002), no. 4, 1131–1137, `doi:10.1090/s0002-9939-01-06283-9`.
-/

public section

open scoped InnerProduct InnerProductSpace NNReal

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section WeightedAluthgeDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **weighted Aluthge transform** `|T|^{1 - t} V |T|^t` of a bounded complex Hilbert-space
operator `T = V |T|` at parameter `t : ℝ`, defined via `CFC.rpow`. -/
@[expose] noncomputable def weightedAluthgeTransform (T : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (T.modulus ^ (1 - t)) ∘L T.polarFactor ∘L (T.modulus ^ t)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.weightedAluthgeTransform`. -/
theorem weightedAluthgeTransform_def (T : H →L[ℂ] H) (t : ℝ) :
    weightedAluthgeTransform T t = (T.modulus ^ (1 - t)) ∘L T.polarFactor ∘L (T.modulus ^ t) :=
  rfl

/-- At `t = 0`, the weighted Aluthge transform specializes to the Duggal transform. -/
@[simp, grind =] theorem weightedAluthgeTransform_zero_right (T : H →L[ℂ] H) :
    weightedAluthgeTransform T 0 = duggalTransform T := by
  rw [weightedAluthgeTransform_def, sub_zero, CFC.rpow_one T.modulus T.modulus_nonneg,
    CFC.rpow_zero T.modulus T.modulus_nonneg, one_def, comp_id, duggalTransform_def, mul_def]

/-- At `t = 1`, the weighted Aluthge transform recovers the operator `T`. -/
@[simp, grind =] theorem weightedAluthgeTransform_one_right (T : H →L[ℂ] H) :
    weightedAluthgeTransform T 1 = T := by
  rw [weightedAluthgeTransform_def, sub_self, CFC.rpow_zero T.modulus T.modulus_nonneg,
    CFC.rpow_one T.modulus T.modulus_nonneg, one_def, id_comp, T.polarFactor_comp_modulus]

/-- At `t = 1 / 2`, the weighted Aluthge transform specializes to the Aluthge transform. -/
theorem weightedAluthgeTransform_one_half (T : H →L[ℂ] H) :
    weightedAluthgeTransform T (1 / 2) = aluthgeTransform T := by
  rw [weightedAluthgeTransform_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← CFC.sqrt_eq_rpow (a := T.modulus), aluthgeTransform_def, mul_def, mul_def, comp_assoc]

/-- The weighted Aluthge transform of the zero operator vanishes for all parameters `t : ℝ`. -/
@[simp, grind =] theorem weightedAluthgeTransform_zero (t : ℝ) :
    weightedAluthgeTransform (0 : H →L[ℂ] H) t = 0 := by
  rw [weightedAluthgeTransform_def, polarFactor_zero, zero_comp, comp_zero]

/-- The weighted Aluthge transform of the identity operator is the identity for all `t : ℝ`. -/
@[simp, grind =] theorem weightedAluthgeTransform_one (t : ℝ) :
    weightedAluthgeTransform (1 : H →L[ℂ] H) t = 1 := by
  rw [weightedAluthgeTransform_def, modulus_one, polarFactor_one, CFC.one_rpow, CFC.one_rpow,
    one_def, id_comp, comp_id]

private lemma norm_rpow_le_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    ‖A ^ t‖ ≤ ‖A‖ ^ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [CFC.rpow_zero A hA, Real.rpow_zero]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  · exact (CFC.norm_rpow A hpos hA).le

private lemma polarFactor_comp_rpow_modulus_of_nonneg (T : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) :
    T.polarFactor ∘L (T.modulus ^ t) = ((T†).modulus ^ t) ∘L T.polarFactor := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [CFC.rpow_zero T.modulus T.modulus_nonneg, CFC.rpow_zero (T†).modulus (T†).modulus_nonneg,
      one_def, comp_id, id_comp]
  have hcont_r : Continuous (fun r : ℝ ↦ r ^ t) := Real.continuous_rpow_const hpos.le
  have hcont_c : Continuous (fun w : ℂ ↦ ((w.re ^ t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hcont_r.comp Complex.continuous_re)
  have hinter : T.polarFactor ∘L T.modulus = (T†).modulus ∘L T.polarFactor := by
    rw [T.polarFactor_comp_modulus, T.modulus_adjoint_comp_polarFactor]
  have hstar : T.polarFactor ∘L star T.modulus = star (T†).modulus ∘L T.polarFactor := by
    rwa [T.isSelfAdjoint_modulus.star_eq, (T†).isSelfAdjoint_modulus.star_eq]
  have hcfc := _root_.ContinuousLinearMap.comp_cfc_eq_cfc_comp T.polarFactor hinter hstar
    (fun w : ℂ ↦ ((w.re ^ t : ℝ) : ℂ)) hcont_c.continuousOn hcont_c.continuousOn
    T.isSelfAdjoint_modulus.isStarNormal (T†).isSelfAdjoint_modulus.isStarNormal
  rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, CFC.rpow_eq_cfc_real (T†).modulus_nonneg,
    cfc_real_eq_complex (fun r : ℝ ↦ r ^ t) T.isSelfAdjoint_modulus,
    cfc_real_eq_complex (fun r : ℝ ↦ r ^ t) (T†).isSelfAdjoint_modulus]
  exact hcfc

private lemma rpow_smul_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : 0 ≤ s) : (r • A) ^ s = (r ^ s) • (A ^ s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [CFC.rpow_zero A hA, CFC.rpow_zero (r • A) (smul_nonneg hr hA)]
  rcases eq_or_lt_of_le hr with rfl | _hr_pos
  · rw [zero_smul, ← CFC.rpow_eq_pow, CFC.zero_rpow hs_pos.ne', Real.zero_rpow hs_pos.ne',
      zero_smul]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ s) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun x hx ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
      · exact Or.inr hs
      · exact Or.inl hpos.ne'
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := fun _ hx ↦ spectrum_nonneg_of_nonneg hA hx
  have hspec_mul : (r * ·) '' spectrum ℝ A ⊆ Set.Ici 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_nonneg hr (hspec hx)
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hr hA), CFC.rpow_eq_cfc_real hA,
    ← cfc_comp_const_mul r (fun x : ℝ ↦ x ^ s) A (hcont.mono hspec_mul) hA.isSelfAdjoint,
    ← cfc_smul (R := ℝ) (r ^ s) (fun x : ℝ ↦ x ^ s) A (hcont.mono hspec)]
  exact cfc_congr fun x hx ↦ by
    simpa [smul_eq_mul] using Real.mul_rpow hr (hspec hx)

/-- Scalar homogeneity of the weighted Aluthge transform for `t ∈ [0, 1]`. -/
theorem weightedAluthgeTransform_smul (c : ℂ) (T : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    weightedAluthgeTransform (c • T) t = c • weightedAluthgeTransform T t := by
  by_cases hc : c = 0
  · subst hc; simp
  have hnc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hmod : (c • T).modulus = ‖c‖ • T.modulus :=
    (modulus_smul c T).trans (RCLike.real_smul_eq_coe_smul _ _).symm
  rw [weightedAluthgeTransform_def, weightedAluthgeTransform_def, hmod, polarFactor_smul c T,
    rpow_smul_of_nonneg T.modulus_nonneg hnc_pos.le h1t,
    rpow_smul_of_nonneg T.modulus_nonneg hnc_pos.le ht.1,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (‖c‖ ^ (1 - t)),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (‖c‖ ^ t)]
  refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
  simp only [smul_apply, comp_apply, map_smul, smul_smul]
  congr 1
  have hpow : (((‖c‖ ^ (1 - t) : ℝ) : ℂ) * ((‖c‖ ^ t : ℝ) : ℂ)) = (‖c‖ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hnc_pos, sub_add_cancel, Real.rpow_one]
  calc ((‖c‖ ^ t : ℝ) : ℂ) * (c / (‖c‖ : ℂ)) * ((‖c‖ ^ (1 - t) : ℝ) : ℂ)
      = (((‖c‖ ^ (1 - t) : ℝ) : ℂ) * ((‖c‖ ^ t : ℝ) : ℂ)) * (c / (‖c‖ : ℂ)) := by ring
    _ = (‖c‖ : ℂ) * (c / (‖c‖ : ℂ)) := by rw [hpow]
    _ = c := mul_div_cancel₀ c (by exact_mod_cast hnc_pos.ne')

/-- The weighted Aluthge transform is norm-contractive for `t ∈ [0, 1]`. -/
theorem norm_weightedAluthgeTransform_le (T : H →L[ℂ] H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖weightedAluthgeTransform T t‖ ≤ ‖T‖ := by
  by_cases hT : T = 0
  · subst hT; simp
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc ‖weightedAluthgeTransform T t‖
      = ‖(T.modulus ^ (1 - t)) ∘L T.polarFactor ∘L (T.modulus ^ t)‖ := rfl
    _ ≤ ‖T.modulus ^ (1 - t)‖ * ‖T.polarFactor ∘L (T.modulus ^ t)‖ := opNorm_comp_le _ _
    _ ≤ ‖T.modulus ^ (1 - t)‖ * (‖T.polarFactor‖ * ‖T.modulus ^ t‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖T.modulus‖ ^ (1 - t) * (1 * ‖T.modulus‖ ^ t) :=
        mul_le_mul (norm_rpow_le_of_nonneg T.modulus_nonneg h1t)
          (mul_le_mul (norm_polarFactor_le_one T) (norm_rpow_le_of_nonneg T.modulus_nonneg ht.1)
            (norm_nonneg _) zero_le_one)
          (by positivity) (by positivity)
    _ = ‖T‖ ^ (1 - t) * ‖T‖ ^ t := by rw [one_mul, T.norm_modulus]
    _ = ‖T‖ := by rw [← Real.rpow_add hT_pos, sub_add_cancel, Real.rpow_one]

/-- Every quasinormal operator is fixed by the weighted Aluthge transform for `t ∈ [0, 1]`. -/
theorem IsQuasinormal.weightedAluthgeTransform_eq {T : H →L[ℂ] H} (hT : IsQuasinormal T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : weightedAluthgeTransform T t = T := by
  have hc : Commute T.polarFactor T.modulus :=
    (commute_polarFactor_modulus_iff_isQuasinormal T).mpr hT
  have hct : Commute T.polarFactor (T.modulus ^ t) := by
    rw [CFC.rpow_def]
    exact (hc.symm.cfc_nnreal _).symm
  calc weightedAluthgeTransform T t
      = (T.modulus ^ (1 - t)) ∘L (T.polarFactor ∘L (T.modulus ^ t)) := rfl
    _ = (T.modulus ^ (1 - t)) ∘L ((T.modulus ^ t) ∘L T.polarFactor) := by
        rw [← mul_def (T.polarFactor), hct.eq, mul_def]
    _ = ((T.modulus ^ (1 - t)) * (T.modulus ^ t)) ∘L T.polarFactor := by
        rw [mul_def]
        exact (comp_assoc _ _ _).symm
    _ = (T.modulus ^ ((1 - t) + t)) ∘L T.polarFactor := by
        rw [← CStarAlgebra.rpow_add_of_nonneg T.modulus_nonneg (sub_nonneg.mpr ht.2) ht.1]
    _ = T.modulus ∘L T.polarFactor := by
        rw [sub_add_cancel, CFC.rpow_one T.modulus T.modulus_nonneg]
    _ = duggalTransform T := rfl
    _ = T := PaperLib.ContinuousLinearMap.IsQuasinormal.duggalTransform_eq hT

end WeightedAluthgeDef

end PaperLib.ContinuousLinearMap

namespace PaperLib.IsStarNormal

/-- Every normal bounded operator on a complex Hilbert space is fixed by the weighted Aluthge
transform for `t ∈ [0, 1]`. -/
theorem weightedAluthgeTransform_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : PaperLib.ContinuousLinearMap.weightedAluthgeTransform T t = T :=
  PaperLib.ContinuousLinearMap.IsQuasinormal.weightedAluthgeTransform_eq hT.isQuasinormal ht

end PaperLib.IsStarNormal

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section YamazakiBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Polar-power intertwining form of the Aluthge transform:
`aluthgeTransform T = (T.modulus ^ (1 / 2)) ∘L ((T†).modulus ^ (1 / 2)) ∘L T.polarFactor`. -/
theorem aluthgeTransform_eq_rpow_modulus_comp_adjoint_comp_polarFactor (T : H →L[ℂ] H) :
    aluthgeTransform T =
      (T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ)) ∘L T.polarFactor := by
  rw [← weightedAluthgeTransform_one_half, weightedAluthgeTransform_def,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    polarFactor_comp_rpow_modulus_of_nonneg T (by norm_num)]

/-- Intermediate operator-norm bound for the Aluthge transform via polar-power intertwining:
`‖aluthgeTransform T‖ ≤ ‖(T.modulus ^ (1 / 2)) ∘L ((T†).modulus ^ (1 / 2))‖`. -/
theorem norm_aluthgeTransform_le_norm_rpow_modulus_comp (T : H →L[ℂ] H) :
    ‖aluthgeTransform T‖ ≤ ‖(T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ := by
  rw [aluthgeTransform_eq_rpow_modulus_comp_adjoint_comp_polarFactor, ← comp_assoc]
  calc ‖((T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))) ∘L T.polarFactor‖
      ≤ ‖(T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ * ‖T.polarFactor‖ :=
        opNorm_comp_le _ _
    _ ≤ ‖(T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_polarFactor_le_one T) (norm_nonneg _)
    _ = ‖(T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ := mul_one _

/-- **Yamazaki's Aluthge norm bound**: `‖aluthgeTransform T‖ ≤ √‖T ^ 2‖`. -/
theorem norm_aluthgeTransform_le_sqrt_norm_sq (T : H →L[ℂ] H) :
    ‖aluthgeTransform T‖ ≤ √‖T ^ 2‖ := by
  have hcord : ‖(T.modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ ≤
      ‖T.modulus ∘L (T†).modulus‖ ^ (1 / 2 : ℝ) :=
    norm_rpow_comp_rpow_le T.modulus_nonneg (T†).modulus_nonneg (p := (1 / 2 : ℝ)) (by norm_num)
  rw [norm_modulus_comp_adjoint_modulus, ← Real.sqrt_eq_rpow] at hcord
  exact (norm_aluthgeTransform_le_norm_rpow_modulus_comp T).trans hcord

/-- Numerical-radius consequence of Yamazaki's Aluthge norm bound:
`numericalRadius (aluthgeTransform T) ≤ √‖T ^ 2‖`. -/
theorem numericalRadius_aluthgeTransform_le_sqrt_norm_sq (T : H →L[ℂ] H) :
    numericalRadius (aluthgeTransform T) ≤ √‖T ^ 2‖ :=
  (numericalRadius_le_opNorm (aluthgeTransform T)).trans (norm_aluthgeTransform_le_sqrt_norm_sq T)

/-- **Yamazaki's numerical radius inequality**:
`numericalRadius T ≤ (1 / 2) * (‖T‖ + numericalRadius (aluthgeTransform T))`. -/
theorem numericalRadius_le_half_norm_add_numericalRadius_aluthgeTransform (T : H →L[ℂ] H) :
    numericalRadius T ≤ (1 / 2) * (‖T‖ + numericalRadius (aluthgeTransform T)) := by
  rw [numericalRadius_le_iff
    (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg T) (numericalRadius_nonneg _)))]
  intro x hx
  obtain ⟨c, hc_norm, hc_mul⟩ := RCLike.exists_norm_eq_mul_self ⟪x, T x⟫_ℂ
  set R : H →L[ℂ] H := CFC.sqrt T.modulus
  have hR_sa : IsSelfAdjoint R := (CFC.sqrt_nonneg T.modulus).isSelfAdjoint
  have hR_sq : R ∘L R = T.modulus := CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
  have hinner_val : ‖⟪x, T x⟫_ℂ‖ = RCLike.re ⟪R ((T.polarFactor†) x), c • (R x)⟫_ℂ := by
    have hre : ‖⟪x, T x⟫_ℂ‖ = RCLike.re (c * ⟪x, T x⟫_ℂ) := by
      rw [← hc_mul, RCLike.ofReal_re]
    rw [hre]
    congr 1
    calc c * ⟪x, T x⟫_ℂ
        = c * ⟪x, T.polarFactor (R (R x))⟫_ℂ := by
          conv_lhs => rw [← T.polarFactor_comp_modulus, ← hR_sq, comp_apply, comp_apply]
      _ = c * ⟪(T.polarFactor†) x, R (R x)⟫_ℂ := by rw [adjoint_inner_left]
      _ = c * ⟪R ((T.polarFactor†) x), R x⟫_ℂ := by rw [hR_sa.isSymmetric.apply_clm]
      _ = ⟪R ((T.polarFactor†) x), c • (R x)⟫_ℂ := by rw [inner_smul_right]
  set Z : H →L[ℂ] H := R ∘L T.polarFactor† + c • R
  have hpol : 4 * RCLike.re ⟪R ((T.polarFactor†) x), c • (R x)⟫_ℂ ≤ ‖Z x‖ ^ 2 := by
    have hsub : 4 * RCLike.re ⟪R ((T.polarFactor†) x), c • (R x)⟫_ℂ =
        ‖R ((T.polarFactor†) x) + c • (R x)‖ ^ 2 -
          ‖R ((T.polarFactor†) x) - c • (R x)‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]; ring
    have hZx : R ((T.polarFactor†) x) + c • (R x) = Z x := rfl
    rw [hZx] at hsub
    linarith [sq_nonneg ‖R ((T.polarFactor†) x) - c • (R x)‖]
  have hZx_le : ‖Z x‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    have hle : ‖Z x‖ ≤ ‖Z‖ := by simpa [hx] using Z.le_opNorm x
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hZ_norm_sq : ‖Z‖ ^ 2 = ‖Z ∘L Z†‖ := by
    rw [sq, ← mul_def, ← star_eq_adjoint, CStarRing.norm_self_mul_star]
  have hZZ_eq : Z ∘L Z† = (T.polarFactor ∘L R)† ∘L (T.polarFactor ∘L R) + T.modulus +
      (c • aluthgeTransform T + (c • aluthgeTransform T)†) := by
    have hc_star : star c * c = 1 := by
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj, hc_norm, RCLike.ofReal_one, one_pow]
    have hZ_adj : Z† = T.polarFactor ∘L R + (star c) • R := by
      rw [map_add, adjoint_comp, adjoint_adjoint, hR_sa.adjoint_eq, adjoint.map_smulₛₗ,
        hR_sa.adjoint_eq]
      rfl
    have hA_eq : aluthgeTransform T = R ∘L T.polarFactor ∘L R := by
      rw [aluthgeTransform_def, mul_def, mul_def, comp_assoc]
    have hA_adj : (c • aluthgeTransform T)† = (star c) • (R ∘L T.polarFactor† ∘L R) := by
      rw [adjoint.map_smulₛₗ, hA_eq, adjoint_comp, adjoint_comp, hR_sa.adjoint_eq]
      rfl
    have hfirst : (T.polarFactor ∘L R)† ∘L (T.polarFactor ∘L R) =
        R ∘L T.polarFactor† ∘L T.polarFactor ∘L R := by
      rw [adjoint_comp, hR_sa.adjoint_eq]; simp only [comp_assoc]
    rw [hZ_adj, hfirst, hA_adj, hA_eq]
    simp only [Z, add_comp, comp_add, comp_smul, smul_comp, smul_add, smul_smul, hc_star, one_smul,
      comp_assoc, hR_sq]
    abel
  have hterm1 : ‖(T.polarFactor ∘L R)† ∘L (T.polarFactor ∘L R)‖ ≤ ‖T‖ := by
    rw [← mul_def, ← star_eq_adjoint, CStarRing.norm_star_mul_self]
    have hVR : ‖T.polarFactor ∘L R‖ ≤ ‖R‖ :=
      (opNorm_comp_le _ _).trans <|
        (mul_le_mul_of_nonneg_right (norm_polarFactor_le_one T) (norm_nonneg R)).trans_eq
          (one_mul _)
    calc ‖T.polarFactor ∘L R‖ * ‖T.polarFactor ∘L R‖
        ≤ ‖R‖ * ‖R‖ := mul_le_mul hVR hVR (norm_nonneg _) (norm_nonneg _)
      _ = ‖R† ∘L R‖ := by rw [← mul_def, ← star_eq_adjoint, CStarRing.norm_star_mul_self]
      _ = ‖T.modulus‖ := by rw [hR_sa.adjoint_eq, hR_sq]
      _ = ‖T‖ := T.norm_modulus
  have hterm2 : ‖T.modulus‖ = ‖T‖ := T.norm_modulus
  have hterm3 : ‖c • aluthgeTransform T + (c • aluthgeTransform T)†‖ ≤
      2 * numericalRadius (aluthgeTransform T) := by
    set S : H →L[ℂ] H := (2 : ℂ)⁻¹ • (c • aluthgeTransform T + (c • aluthgeTransform T)†)
    have hS_sa : IsSelfAdjoint S := by
      rw [isSelfAdjoint_iff, star_eq_adjoint]
      simp only [S, map_add, adjoint.map_smulₛₗ, map_inv₀, map_ofNat, adjoint_adjoint,
        Complex.conj_conj, smul_add]
      rw [add_comm]
    have hS_norm : ‖S‖ ≤ numericalRadius (aluthgeTransform T) := by
      rw [← hS_sa.numericalRadius_eq_opNorm, numericalRadius_smul, norm_inv, Complex.norm_ofNat]
      have hadd : numericalRadius (c • aluthgeTransform T + (c • aluthgeTransform T)†) ≤
          2 * numericalRadius (aluthgeTransform T) := by
        refine (numericalRadius_add_le _ _).trans ?_
        rw [numericalRadius_adjoint, numericalRadius_smul, hc_norm, one_mul, two_mul]
      linarith
    have hcross : c • aluthgeTransform T + (c • aluthgeTransform T)† = (2 : ℂ) • S := by
      simp only [S, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℂ)), one_smul]
    rw [hcross, norm_smul, Complex.norm_ofNat]
    linarith
  have hZZ_le : ‖Z ∘L Z†‖ ≤ 2 * ‖T‖ + 2 * numericalRadius (aluthgeTransform T) := by
    rw [hZZ_eq]
    have htri1 := norm_add_le
      ((T.polarFactor ∘L R)† ∘L (T.polarFactor ∘L R) + T.modulus)
      (c • aluthgeTransform T + (c • aluthgeTransform T)†)
    have htri2 := norm_add_le ((T.polarFactor ∘L R)† ∘L (T.polarFactor ∘L R)) T.modulus
    linarith
  linarith

/-- **Kittaneh's numerical radius inequality**:
`numericalRadius T ≤ (1 / 2) * (‖T‖ + √‖T ^ 2‖)`. -/
theorem numericalRadius_le_half_norm_add_sqrt_norm_sq (T : H →L[ℂ] H) :
    numericalRadius T ≤ (1 / 2) * (‖T‖ + √‖T ^ 2‖) :=
  (numericalRadius_le_half_norm_add_numericalRadius_aluthgeTransform T).trans <| by
    have h := numericalRadius_aluthgeTransform_le_sqrt_norm_sq T
    linarith

end YamazakiBounds

section Witness

/-- Strict-separation witness on `EuclideanSpace ℂ (Fin 2)`: the rank-one operator
`e₀ ⊗ (e₀ + e₁)` satisfies `‖Δ(T)‖ < √‖T^2‖` and
`(1 / 2) * (‖T‖ + w(Δ(T))) < (1 / 2) * (‖T‖ + √‖T^2‖)`. -/
theorem exists_norm_aluthgeTransform_lt_sqrt_norm_sq_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖aluthgeTransform T‖ < √‖T ^ 2‖ ∧
        (1 / 2) * (‖T‖ + numericalRadius (aluthgeTransform T)) < (1 / 2) * (‖T‖ + √‖T ^ 2‖) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let y : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ y
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖e₀‖ = 1 := horth.1 0
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hye0 : ⟪y, e₀⟫_ℂ = 1 := by
    rw [show y = e₀ + e₁ from rfl, inner_add_left, he00, he10, add_zero]
  have hyy : ⟪y, y⟫_ℂ = 2 := by
    rw [show y = e₀ + e₁ from rfl, inner_add_left, inner_add_right, inner_add_right,
      he00, he01, he10, he11]
    norm_num
  have hy_norm_sq : ‖y‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) y, hyy]; norm_num
  have hy_norm : ‖y‖ = √2 := by rw [← hy_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  have h2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hT_norm : ‖T‖ = √2 := by
    rw [show T = InnerProductSpace.rankOne ℂ e₀ y from rfl, InnerProductSpace.norm_rankOne,
      he0_norm, hy_norm, one_mul]
  have hT_sq : T ^ 2 = T := by
    rw [sq, mul_def, show T = InnerProductSpace.rankOne ℂ e₀ y from rfl,
      InnerProductSpace.rankOne_comp_rankOne, hye0, one_smul]
  have hsqrt_Tsq : √‖T ^ 2‖ = √(√2) := by rw [hT_sq, hT_norm]
  let f : EuclideanSpace ℂ (Fin 2) := (((√2 : ℝ)⁻¹ : ℝ) : ℂ) • y
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ f f
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hy_norm,
      inv_mul_cancel₀ h2_pos.ne']
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hf_norm, RCLike.ofReal_one, one_pow]
  have hfe0 : ⟪f, e₀⟫_ℂ = (((√2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [show f = (((√2 : ℝ)⁻¹ : ℝ) : ℂ) • y from rfl, inner_smul_left, Complex.conj_ofReal, hye0,
      mul_one]
  have hP_sq : P ∘L P = P := by
    rw [show P = InnerProductSpace.rankOne ℂ f f from rfl,
      InnerProductSpace.rankOne_comp_rankOne, hff, one_smul]
  have hT_mod : T.modulus = ((√2 : ℝ) : ℂ) • P := by
    rw [show T = InnerProductSpace.rankOne ℂ e₀ y from rfl, modulus_rankOne, he0_norm, hy_norm]
    have hP_eq : P = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ y y := by
      refine _root_.ContinuousLinearMap.ext fun z ↦ ?_
      rw [smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        show f = (((√2 : ℝ)⁻¹ : ℝ) : ℂ) • y from rfl, inner_smul_left, Complex.conj_ofReal,
        smul_smul, show (((√2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪y, z⟫_ℂ * (((√2 : ℝ)⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪y, z⟫_ℂ by
            rw [mul_right_comm, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)],
        ← smul_smul]
    have hrr : InnerProductSpace.rankOne ℂ y y = ((2 : ℝ) : ℂ) • P := by
      rw [hP_eq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by norm_num), Complex.ofReal_one,
        one_smul]
    have h12 : (((1 / √2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = ((√2 : ℝ) : ℂ) := by
      have hr : (1 / √2 : ℝ) * 2 = √2 := by
        rw [one_div, inv_mul_eq_div, div_eq_iff h2_pos.ne', Real.mul_self_sqrt (by norm_num)]
      rw [show ((1 / √2 : ℝ) : ℂ) = Complex.ofReal (1 / √2) from rfl,
        show ((2 : ℝ) : ℂ) = Complex.ofReal 2 from rfl, ← Complex.ofReal_mul, hr]
    rw [hrr, smul_smul]
    exact congrArg (· • P) h12
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ((√(√2) : ℝ) : ℂ) • P
  have hS_nonneg : 0 ≤ S :=
    nonneg_iff_isPositive.mpr <|
      (InnerProductSpace.isPositive_rankOne_self f).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _))
  have hS_sq : S * S = T.modulus := by
    rw [mul_def, show S = ((√(√2) : ℝ) : ℂ) • P from rfl, smul_comp, comp_smul, hP_sq, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt h2_pos.le, hT_mod]
  have hsqrt_mod : CFC.sqrt T.modulus = S := CFC.sqrt_unique hS_sq hS_nonneg
  have hT_pol : T.polarFactor = InnerProductSpace.rankOne ℂ e₀ f := by
    rw [show T = InnerProductSpace.rankOne ℂ e₀ y from rfl, polarFactor_rankOne, he0_norm, hy_norm,
      one_mul]
    refine _root_.ContinuousLinearMap.ext fun z ↦ ?_
    rw [smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      show f = (((√2 : ℝ)⁻¹ : ℝ) : ℂ) • y from rfl, inner_smul_left, Complex.conj_ofReal,
      smul_smul]
    rfl
  have hT_alu : aluthgeTransform T = P := by
    rw [aluthgeTransform_def, hsqrt_mod, hT_pol, mul_def, mul_def]
    simp only [S, smul_comp, comp_smul, smul_smul]
    rw [show P = InnerProductSpace.rankOne ℂ f f from rfl,
      InnerProductSpace.rankOne_comp_rankOne, hfe0, smul_comp, hP_sq, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt h2_pos.le,
      ← Complex.ofReal_mul, mul_inv_cancel₀ h2_pos.ne', Complex.ofReal_one, one_smul]
  have hP_norm : ‖P‖ = 1 := by
    rw [show P = InnerProductSpace.rankOne ℂ f f from rfl, InnerProductSpace.norm_rankOne,
      hf_norm, one_mul]
  have hP_numRad : numericalRadius P = 1 := by
    rw [show P = InnerProductSpace.rankOne ℂ f f from rfl, numericalRadius_rankOne, hf_norm, hff,
      norm_one]
    norm_num
  have hlt : (1 : ℝ) < √(√2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_pow]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨T, ?_, ?_⟩
  · rw [hT_alu, hP_norm, hsqrt_Tsq]; exact hlt
  · rw [hT_alu, hP_numRad, hsqrt_Tsq]; linarith

end Witness

end PaperLib.ContinuousLinearMap
