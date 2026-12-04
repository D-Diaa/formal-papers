/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiStar
public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry

import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bogovskii Gluing on Bounded Connected Lipschitz Domains, Nečas Inequality, and De Rham Theorem

This module glues the star-shaped Bogovskii right inverse (`exists_bogovskii_starShaped`) to every
bounded connected Lipschitz domain in $\mathbb{R}^3$ and derives the Nečas inequality and De Rham
pressure reconstruction theorem:

1. **Zero extension of $H_0^1(\Omega; \mathbb{R}^3)$**: `sobolevH10VecExtendByZeroL` extends vector
   fields by zero to larger open sets while commuting with `sobolevDivH10L`
   (`sobolevDivH10L_extendByZeroL`).
2. **Zero-cutoff two-domain gluing**: `exists_bogovskii_union` glues Bogovskii operators on bounded
   open sets `A` and `B` with nonempty intersection `A ∩ B` by transferring excess mass across
   `A ∩ B` without cutoffs or derivatives.
3. **Finite-graph leaf peeling**: `exists_bogovskii_isBoundedLipschitzDomain` peels non-cut vertices
   (endpoints of maximum-length simple chains) from the nerve of the finite star-shaped cover
   provided by `exists_starShaped_cover_of_isBoundedLipschitzDomain`.
4. **Nečas inequality and De Rham pressure reconstruction**: real and complex versions
   (`necas_inequality_of_bogovskii`, `necas_inequality_complex_of_bogovskii`,
   `deRham_pressure_of_bogovskii`, `deRham_pressure_complex_of_bogovskii`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Part 1: Extension by Zero of `SobolevH10Vec` and Divergence Commutation -/

section ExtendZeroVec

private def piLpMap3L {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

/-- Extension by zero `H¹₀(Ω; ℝ³) →L[ℝ] H¹₀(Ω'; ℝ³)` for `Ω ≤ Ω'`, applied componentwise. -/
def sobolevH10VecExtendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} (hsub : Ω ≤ Ω') :
    SobolevH10Vec Ω →L[ℝ] SobolevH10Vec Ω' :=
  piLpMap3L (W1p0.extendByZeroL hsub)

@[simp]
theorem sobolevH10VecExtendByZeroL_apply {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} (hsub : Ω ≤ Ω')
    (u : SobolevH10Vec Ω) (i : Fin 3) :
    sobolevH10VecExtendByZeroL hsub u i = W1p0.extendByZeroL hsub (u i) := by rfl

/-- Extension by zero of `H¹₀(Ω; ℝ³)` is an isometry. -/
theorem norm_sobolevH10VecExtendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} (hsub : Ω ≤ Ω')
    (u : SobolevH10Vec Ω) :
    ‖sobolevH10VecExtendByZeroL hsub u‖ = ‖u‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sobolevH10VecExtendByZeroL_apply, W1p0.norm_extendByZeroL]

private lemma w1pPartialDerivL_extendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))}
    (hsub : Ω ≤ Ω') (i : Fin 3) (v : W1p0 volume Ω 2) :
    w1pPartialDerivL i ((W1p0.extendByZeroL hsub v : W1p0 volume Ω' 2) : W1p volume Ω' 2) =
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (w1pPartialDerivL i (v : W1p volume Ω 2)) := by
  apply Lp.ext
  have hcomp := coeFn_extendByZeroLpₗᵢ_comp ℝ (p := 2) (q := 2)
    Ω.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, EuclideanSpace.single i (1 : ℝ)⟫)
    (inner_zero_left _) (w1pPartialDerivL_apply_ae i (v : W1p volume Ω 2))
  filter_upwards [w1pPartialDerivL_apply_ae i ((W1p0.extendByZeroL hsub v : W1p0 volume Ω' 2) :
      W1p volume Ω' 2), hcomp] with x h1 h2
  rw [h1, W1p0.gradient_extendByZeroL, h2]

private lemma sobolevDivH10L_eq_sum {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (u : SobolevH10Vec Ω) :
    sobolevDivH10L (Ω := Ω) u =
      ∑ i : Fin 3, w1pPartialDerivL i ((u i : W1p0 volume Ω 2) : W1p volume Ω 2) :=
  (sobolevDivH10L_apply (Ω := Ω) u).trans
    ((sobolevDivL_apply (Ω := Ω) (sobolevH10VecInclL (Ω := Ω) u)).trans
      (Finset.sum_congr rfl fun i _ ↦
        congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply (Ω := Ω) u i)))

/-- Weak divergence commutes with extension by zero on `H¹₀`. -/
theorem sobolevDivH10L_extendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} (hsub : Ω ≤ Ω')
    (u : SobolevH10Vec Ω) :
    sobolevDivH10L (Ω := Ω') (sobolevH10VecExtendByZeroL hsub u) =
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (sobolevDivH10L (Ω := Ω) u) := by
  have hL : sobolevDivH10L (Ω := Ω') (sobolevH10VecExtendByZeroL hsub u) =
      ∑ i : Fin 3, w1pPartialDerivL i ((W1p0.extendByZeroL hsub (u i) : W1p0 volume Ω' 2) :
        W1p volume Ω' 2) :=
    (sobolevDivH10L_eq_sum (sobolevH10VecExtendByZeroL hsub u)).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (w1pPartialDerivL i)
        (congrArg Subtype.val (sobolevH10VecExtendByZeroL_apply hsub u i)))
  exact hL.trans
    ((Finset.sum_congr rfl fun i _ ↦ w1pPartialDerivL_extendByZeroL hsub i (u i)).trans
      ((map_sum (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)) _ _).symm.trans
        (congrArg (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)) (sobolevDivH10L_eq_sum u).symm)))

private lemma clm_map_add {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (a b : X) :
    T (a + b) = T a + T b := map_add T a b

private lemma sobolevDivH10L_add_extend {A B U : Opens (EuclideanSpace ℝ (Fin 3))}
    (hA : A ≤ U) (hB : B ≤ U) (uA : SobolevH10Vec A) (uB : SobolevH10Vec B) :
    sobolevDivH10L (Ω := U)
      (sobolevH10VecExtendByZeroL hA uA + sobolevH10VecExtendByZeroL hB uB) =
      extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hA) (sobolevDivH10L (Ω := A) uA) +
      extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hB) (sobolevDivH10L (Ω := B) uB) :=
  (clm_map_add (X := SobolevH10Vec U) (sobolevDivH10L (Ω := U))
      (sobolevH10VecExtendByZeroL hA uA) (sobolevH10VecExtendByZeroL hB uB)).trans
    (congrArg₂ (· + ·) (sobolevDivH10L_extendByZeroL hA uA) (sobolevDivH10L_extendByZeroL hB uB))

end ExtendZeroVec

/-! ### Part 2: Zero-Cutoff Two-Domain Bogovskii Gluing -/

section UnionGluing

private lemma memLp_indicator_restrict {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ 2 (volume.restrict T)) :
    MemLp (M.indicator (f : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 (volume.restrict S) := by
  rw [memLp_indicator_iff_restrict hM.nullMeasurableSet, Measure.restrict_restrict_of_subset hMS]
  exact (Lp.memLp f).mono_measure (Measure.restrict_mono hMT le_rfl)

private lemma indicatorRestrict_add {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f g : Lp ℝ 2 (volume.restrict T)) :
    (memLp_indicator_restrict hM hMS hMT (f + g)).toLp _ =
      (memLp_indicator_restrict hM hMS hMT f).toLp _ +
        (memLp_indicator_restrict hM hMS hMT g).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_restrict hM hMS hMT (f + g)).coeFn_toLp,
    Lp.coeFn_add ((memLp_indicator_restrict hM hMS hMT f).toLp _)
      ((memLp_indicator_restrict hM hMS hMT g).toLp _),
    (memLp_indicator_restrict hM hMS hMT f).coeFn_toLp,
    (memLp_indicator_restrict hM hMS hMT g).coeFn_toLp,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hM).mp
      ((Lp.coeFn_add f g).filter_mono (ae_mono (Measure.restrict_mono hMT le_rfl))))]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]
  by_cases hx : x ∈ M <;> simp [hx]

private lemma indicatorRestrict_smul {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T)
    (c : ℝ) (f : Lp ℝ 2 (volume.restrict T)) :
    (memLp_indicator_restrict hM hMS hMT (c • f)).toLp _ =
      c • (memLp_indicator_restrict hM hMS hMT f).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_restrict hM hMS hMT (c • f)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_indicator_restrict hM hMS hMT f).toLp _),
    (memLp_indicator_restrict hM hMS hMT f).coeFn_toLp,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hM).mp
      ((Lp.coeFn_smul c f).filter_mono (ae_mono (Measure.restrict_mono hMT le_rfl))))]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]
  by_cases hx : x ∈ M <;> simp [hx]

private lemma norm_indicatorRestrict_le {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ 2 (volume.restrict T)) :
    ‖(memLp_indicator_restrict hM hMS hMT f).toLp
      (M.indicator (f : EuclideanSpace ℝ (Fin 3) → ℝ))‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hM.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hMS, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hMT le_rfl))

private def indicatorRestrictLin {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) :
    Lp ℝ 2 (volume.restrict T) →ₗ[ℝ] Lp ℝ 2 (volume.restrict S) where
  toFun f := (memLp_indicator_restrict hM hMS hMT f).toLp
    (M.indicator (f : EuclideanSpace ℝ (Fin 3) → ℝ))
  map_add' := indicatorRestrict_add hM hMS hMT
  map_smul' := indicatorRestrict_smul hM hMS hMT

private def indicatorRestrictL {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) :
    Lp ℝ 2 (volume.restrict T) →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  (indicatorRestrictLin hM hMS hMT).mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact norm_indicatorRestrict_le hM hMS hMT f

private lemma coeFn_indicatorRestrictL {S T M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ 2 (volume.restrict T)) :
    (indicatorRestrictL hM hMS hMT f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict S]
      M.indicator (f : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  (memLp_indicator_restrict hM hMS hMT f).coeFn_toLp

private lemma restrict_measure_ne_top_of_subset {S M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hM_fin : volume M < ⊤) :
    (volume.restrict S) M ≠ ∞ := by
  rw [Measure.restrict_apply hM, inter_eq_left.mpr hMS]
  exact hM_fin.ne

private lemma setIntegral_indicatorConstLp_one {S M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hM_fin : volume M < ⊤) :
    ∫ x in S,
      (indicatorConstLp 2 hM (restrict_measure_ne_top_of_subset hM hMS hM_fin) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x = volume.real M := by
  rw [integral_congr_ae (indicatorConstLp_coeFn), integral_indicator hM,
    Measure.restrict_restrict_of_subset hMS, setIntegral_const, smul_eq_mul, mul_one]

private lemma exists_bogovskii_of_eq {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Ω₁ = Ω₂)
    (h : ∃ B : l2ZeroMeanSubmodule Ω₁ →L[ℝ] SobolevH10Vec Ω₁,
      ∀ f : l2ZeroMeanSubmodule Ω₁, sobolevDivH10L (Ω := Ω₁) (B f) =
        (f : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ B : l2ZeroMeanSubmodule Ω₂ →L[ℝ] SobolevH10Vec Ω₂,
      ∀ f : l2ZeroMeanSubmodule Ω₂, sobolevDivH10L (Ω := Ω₂) (B f) =
        (f : Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) := by
  subst hΩ
  exact h

/-- Transport existence of a Bogovskii right inverse across equal carrier sets. -/
theorem exists_bogovskii_of_opens_eq {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))}
    (heq : (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) = (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (h : ∃ B : l2ZeroMeanSubmodule Ω₁ →L[ℝ] SobolevH10Vec Ω₁,
      ∀ f : l2ZeroMeanSubmodule Ω₁, sobolevDivH10L (Ω := Ω₁) (B f) =
        (f : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ B : l2ZeroMeanSubmodule Ω₂ →L[ℝ] SobolevH10Vec Ω₂,
      ∀ f : l2ZeroMeanSubmodule Ω₂, sobolevDivH10L (Ω := Ω₂) (B f) =
        (f : Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) :=
  exists_bogovskii_of_eq (Opens.ext heq) h

private lemma union_zeroMean_split_sum {A B : Opens (EuclideanSpace ℝ (Fin 3))}
    (g : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))))
    (sA : Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))))
    (sB : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3))))) (α : ℝ)
    (hsA : (sA : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (A : Set _)]
      fun x ↦ ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)).indicator
          (g : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        α * ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)) x)
    (hsB : (sB : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      fun x ↦ (B : Set (EuclideanSpace ℝ (Fin 3))).indicator
          (g : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        α * ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)) x) :
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) sA +
    extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) sB = g := by
  let eA := extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) sA
  let eB := extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) sB
  apply Lp.ext
  filter_upwards [Lp.coeFn_add eA eB,
    coeFn_extendByZeroLpₗᵢ ℝ A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_sup_left) sA,
    coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_sup_right) sB,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq A.isOpen.measurableSet).mp hsA),
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).mp hsB),
    ae_restrict_mem (A ⊔ B).isOpen.measurableSet] with x hadd heA heB hiA hiB hxU
  rw [hadd, Pi.add_apply, heA, heB, hiA, hiB]
  rcases hxU with hxA | hxB
  · by_cases hxB : x ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) <;> simp [hxA, hxB]
  · by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin 3))) <;> simp [hxA, hxB]

private lemma union_zeroMean_split_aux {A B : Opens (EuclideanSpace ℝ (Fin 3))}
    (hA_fin : volume (A : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (hB_fin : volume (B : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (hU_fin : volume ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (T_A' : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))))
    (T_B : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))
    (intA' : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ] ℝ)
    (χ_V_A : Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))))
    (χ_V_B : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3))))) (c : ℝ)
    (splitA_raw : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ]
      Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))))
    (splitB_raw : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ]
      Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))
    (hsplitA_eq : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      splitA_raw f = T_A' f.1 - (c * intA' f.1) • χ_V_A)
    (hsplitB_eq : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      splitB_raw f = T_B f.1 + (c * intA' f.1) • χ_V_B)
    (hTA : ∀ g, (T_A' g : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (A : Set _)]
      ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)).indicator
        (g : EuclideanSpace ℝ (Fin 3) → ℝ))
    (hTB : ∀ g, (T_B g : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator (g : EuclideanSpace ℝ (Fin 3) → ℝ))
    (hintA' : ∀ g, intA' g =
      ∫ x in (A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _),
        (g : EuclideanSpace ℝ (Fin 3) → ℝ) x)
    (hχA : (χ_V_A : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (A : Set _)]
      ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)))
    (hχB : (χ_V_B : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)))
    (hintχA : ∫ x in (A : Set (EuclideanSpace ℝ (Fin 3))),
      (χ_V_A : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      volume.real ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)))
    (hintχB : ∫ x in (B : Set (EuclideanSpace ℝ (Fin 3))),
      (χ_V_B : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      volume.real ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)))
    (hcV : c * volume.real ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)) = 1) :
    ∃ (splitA : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ] l2ZeroMeanSubmodule A)
      (splitB : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ] l2ZeroMeanSubmodule B),
      ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
        extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) (splitA f).1 +
        extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) (splitB f).1 = f.1 := by
  have hfinA : IsFiniteMeasure (volume.restrict (A : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hA_fin⟩
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hB_fin⟩
  have hfinU : IsFiniteMeasure (volume.restrict ((A ⊔ B : Opens _) : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hU_fin⟩
  have hA'_meas : MeasurableSet ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)) :=
    A.isOpen.measurableSet.diff B.isOpen.measurableSet
  have hsplitA_ae : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      (splitA_raw f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (A : Set _)]
        fun x ↦ (T_A' f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
          (c * intA' f.1) * (χ_V_A : EuclideanSpace ℝ (Fin 3) → ℝ) x := fun f ↦ by
    filter_upwards [Lp.coeFn_sub (T_A' f.1) ((c * intA' f.1) • χ_V_A),
      Lp.coeFn_smul (c * intA' f.1) χ_V_A] with x h1 h2
    exact (congrArg (fun g : Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))) ↦
        (g : EuclideanSpace ℝ (Fin 3) → ℝ) x) (hsplitA_eq f)).trans
      (h1.trans (congrArg ((T_A' f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x - ·) h2))
  have hsplitB_ae : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      (splitB_raw f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)]
        fun x ↦ (T_B f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (c * intA' f.1) * (χ_V_B : EuclideanSpace ℝ (Fin 3) → ℝ) x := fun f ↦ by
    filter_upwards [Lp.coeFn_add (T_B f.1) ((c * intA' f.1) • χ_V_B),
      Lp.coeFn_smul (c * intA' f.1) χ_V_B] with x h1 h2
    exact (congrArg (fun g : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))) ↦
        (g : EuclideanSpace ℝ (Fin 3) → ℝ) x) (hsplitB_eq f)).trans
      (h1.trans (congrArg ((T_B f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x + ·) h2))
  have hsplitA_mem : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      splitA_raw f ∈ l2ZeroMeanSubmodule A := fun f ↦ by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hA_fin, integral_congr_ae (hsplitA_ae f),
      integral_sub ((Lp.memLp (T_A' f.1)).integrable one_le_two)
        (((Lp.memLp χ_V_A).integrable one_le_two).const_mul _),
      integral_const_mul, hintχA, integral_congr_ae (hTA f.1), integral_indicator hA'_meas,
      Measure.restrict_restrict_of_subset sdiff_subset, ← hintA' f.1]
    linear_combination -intA' f.1 * hcV
  have hsplitB_mem : ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
      splitB_raw f ∈ l2ZeroMeanSubmodule B := fun f ↦ by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hB_fin]
    have hf_intU : Integrable (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ)
        (volume.restrict ((A ⊔ B : Opens (EuclideanSpace ℝ (Fin 3))) : Set _)) :=
      (Lp.memLp f.1).integrable one_le_two
    have hf_union : ∫ x in ((A ⊔ B : Opens (EuclideanSpace ℝ (Fin 3))) : Set _),
        (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (∫ x in (A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _),
          (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          ∫ x in (B : Set (EuclideanSpace ℝ (Fin 3))),
            (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
      have hunion : ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)) ∪ (B : Set _) =
          ((A ⊔ B : Opens (EuclideanSpace ℝ (Fin 3))) : Set _) := by simp
      have h1 := setIntegral_union (f := (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ))
        disjoint_sdiff_self_left B.isOpen.measurableSet
        (hf_intU.mono_measure (Measure.restrict_mono (sdiff_subset.trans subset_union_left) le_rfl))
        (hf_intU.mono_measure (Measure.restrict_mono subset_union_right le_rfl))
      rwa [hunion] at h1
    have hB_eq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin 3))),
        (f.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x = -intA' f.1 := by
      rw [hintA' f.1]; linarith [(mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hU_fin f.1).mp f.2]
    rw [integral_congr_ae (hsplitB_ae f), integral_add ((Lp.memLp (T_B f.1)).integrable one_le_two)
      (((Lp.memLp χ_V_B).integrable one_le_two).const_mul _),
      integral_const_mul, hintχB, integral_congr_ae (hTB f.1),
      integral_indicator B.isOpen.measurableSet, Measure.restrict_restrict_of_subset Subset.rfl,
      hB_eq]
    linear_combination intA' f.1 * hcV
  refine ⟨splitA_raw.codRestrict (l2ZeroMeanSubmodule A) hsplitA_mem,
    splitB_raw.codRestrict (l2ZeroMeanSubmodule B) hsplitB_mem, fun f ↦
      union_zeroMean_split_sum f.1 (splitA_raw f) (splitB_raw f) (c * intA' f.1) ?_ ?_⟩
  · filter_upwards [hsplitA_ae f, hTA f.1, hχA] with x h1 h2 h3
    exact h1.trans (congrArg₂ Sub.sub h2 (congrArg ((c * intA' f.1) * ·) h3))
  · filter_upwards [hsplitB_ae f, hTB f.1, hχB] with x h1 h2 h3
    exact h1.trans (congrArg₂ HAdd.hAdd h2 (congrArg ((c * intA' f.1) * ·) h3))

private lemma exists_union_zeroMean_split {A B : Opens (EuclideanSpace ℝ (Fin 3))}
    (hA_bdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 3))))
    (hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))))
    (hAB : ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    ∃ (splitA : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ] l2ZeroMeanSubmodule A)
      (splitB : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ] l2ZeroMeanSubmodule B),
      ∀ f : l2ZeroMeanSubmodule (A ⊔ B),
        extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) (splitA f).1 +
        extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) (splitB f).1 = f.1 := by
  have hV_open : IsOpen ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)) :=
    A.isOpen.inter B.isOpen
  have hV_meas := hV_open.measurableSet
  have hA'_meas : MeasurableSet ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)) :=
    A.isOpen.measurableSet.diff B.isOpen.measurableSet
  have hA_fin : volume (A : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hA_bdd.measure_lt_top
  have hB_fin : volume (B : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hB_bdd.measure_lt_top
  have hU_fin : volume ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ :=
    (hA_bdd.union hB_bdd).measure_lt_top
  have hV_fin : volume ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)) < ⊤ :=
    (hA_bdd.subset inter_subset_left).measure_lt_top
  have hA'_fin : volume ((A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _)) < ⊤ :=
    (hA_bdd.subset sdiff_subset).measure_lt_top
  have hV_pos : 0 < volume.real ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hV_open.measure_pos volume hAB, hV_fin⟩
  have hA'_sub_U : (A : Set (EuclideanSpace ℝ (Fin 3))) \ (B : Set _) ⊆
      ((A ⊔ B : Opens _) : Set _) :=
    sdiff_subset.trans (subset_union_left (s := (A : Set (EuclideanSpace ℝ (Fin 3)))))
  have hB_sub_U : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ((A ⊔ B : Opens _) : Set _) :=
    subset_union_right
  let T_A' := indicatorRestrictL hA'_meas sdiff_subset hA'_sub_U
  let T_B := indicatorRestrictL B.isOpen.measurableSet Subset.rfl hB_sub_U
  let χ_A' : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))) :=
    indicatorConstLp 2 hA'_meas (restrict_measure_ne_top_of_subset hA'_meas hA'_sub_U hA'_fin) 1
  let χ_V_A : Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3)))) :=
    indicatorConstLp 2 hV_meas
      (restrict_measure_ne_top_of_subset hV_meas inter_subset_left hV_fin) 1
  let χ_V_B : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))) :=
    indicatorConstLp 2 hV_meas
      (restrict_measure_ne_top_of_subset hV_meas inter_subset_right hV_fin) 1
  let intA' : Lp ℝ 2 (volume.restrict ((A ⊔ B : Opens _) : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ]
      ℝ := innerSL ℝ χ_A'
  let c : ℝ := (volume.real ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set _)))⁻¹
  refine union_zeroMean_split_aux hA_fin hB_fin hU_fin T_A' T_B intA' χ_V_A χ_V_B c
    ((T_A' - (c • intA').smulRight χ_V_A).comp (l2ZeroMeanSubmodule (A ⊔ B)).subtypeL)
    ((T_B + (c • intA').smulRight χ_V_B).comp (l2ZeroMeanSubmodule (A ⊔ B)).subtypeL)
    (fun f ↦ by simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Submodule.coe_subtypeL, Submodule.coe_subtype])
    (fun f ↦ by simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Submodule.coe_subtypeL, Submodule.coe_subtype])
    (fun g ↦ coeFn_indicatorRestrictL hA'_meas sdiff_subset hA'_sub_U g)
    (fun g ↦ coeFn_indicatorRestrictL B.isOpen.measurableSet Subset.rfl hB_sub_U g)
    (fun g ↦ by
      change ⟪χ_A', g⟫ = _; rw [L2.inner_def]
      have hae : (fun x ↦ inner ℝ (χ_A' x) (g x)) =ᵐ[volume.restrict ((A ⊔ B : Opens _) : Set _)]
          ((A : Set _) \ (B : Set _)).indicator (g : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA'_meas)
          (hμs := restrict_measure_ne_top_of_subset hA'_meas hA'_sub_U hA'_fin) (c := (1 : ℝ))]
          with x hx
        rw [hx]; by_cases hxm : x ∈ (A : Set _) \ (B : Set _) <;> simp [hxm, RCLike.inner_apply]
      rw [integral_congr_ae hae, integral_indicator hA'_meas,
        Measure.restrict_restrict_of_subset hA'_sub_U])
    indicatorConstLp_coeFn indicatorConstLp_coeFn
    (setIntegral_indicatorConstLp_one hV_meas inter_subset_left hV_fin)
    (setIntegral_indicatorConstLp_one hV_meas inter_subset_right hV_fin)
    (inv_mul_cancel₀ hV_pos.ne')

private lemma glue_right_inverse {X Y₁ Y₂ Z₁ Z₂ Z W W₁ W₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Add W]
    (E₁ : Z₁ →L[ℝ] Z) (E₂ : Z₂ →L[ℝ] Z) (D₁ : Z₁ → W₁) (D₂ : Z₂ → W₂) (D : Z → W)
    (ι₁ : W₁ → W) (ι₂ : W₂ → W) (proj₁ : Y₁ → W₁) (proj₂ : Y₂ → W₂) (proj : X → W)
    (hD : ∀ u₁ u₂, D (E₁ u₁ + E₂ u₂) = ι₁ (D₁ u₁) + ι₂ (D₂ u₂))
    (h1 : ∃ B₁ : Y₁ →L[ℝ] Z₁, ∀ y, D₁ (B₁ y) = proj₁ y)
    (h2 : ∃ B₂ : Y₂ →L[ℝ] Z₂, ∀ y, D₂ (B₂ y) = proj₂ y)
    (hsplit : ∃ (s₁ : X →L[ℝ] Y₁) (s₂ : X →L[ℝ] Y₂),
      ∀ x, ι₁ (proj₁ (s₁ x)) + ι₂ (proj₂ (s₂ x)) = proj x) :
    ∃ B : X →L[ℝ] Z, ∀ x, D (B x) = proj x := by
  obtain ⟨B₁, hB₁⟩ := h1; obtain ⟨B₂, hB₂⟩ := h2; obtain ⟨s₁, s₂, hsp⟩ := hsplit
  refine ⟨E₁.comp (B₁.comp s₁) + E₂.comp (B₂.comp s₂), fun x ↦ ?_⟩
  change D (E₁ (B₁ (s₁ x)) + E₂ (B₂ (s₂ x))) = proj x; rw [hD, hB₁, hB₂, hsp]

/-- **Zero-cutoff two-domain Bogovskii gluing**: if bounded open sets `A, B ⊆ ℝ³` have nonempty
intersection and each admits a bounded linear right inverse of `sobolevDivH10L`, then so does
`A ⊔ B`. -/
theorem exists_bogovskii_union {A B : Opens (EuclideanSpace ℝ (Fin 3))}
    (hA_bdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 3))))
    (hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))))
    (hAB : ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hA : ∃ BA : l2ZeroMeanSubmodule A →L[ℝ] SobolevH10Vec A,
      ∀ f : l2ZeroMeanSubmodule A, sobolevDivH10L (Ω := A) (BA f) =
        (f : Lp ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3))))))
    (hB : ∃ BB : l2ZeroMeanSubmodule B →L[ℝ] SobolevH10Vec B,
      ∀ f : l2ZeroMeanSubmodule B, sobolevDivH10L (Ω := B) (BB f) =
        (f : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ BU : l2ZeroMeanSubmodule (A ⊔ B) →L[ℝ] SobolevH10Vec (A ⊔ B),
      ∀ f : l2ZeroMeanSubmodule (A ⊔ B), sobolevDivH10L (Ω := A ⊔ B) (BU f) =
        (f : Lp ℝ 2 (volume.restrict
          ((A ⊔ B : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))) :=
  glue_right_inverse
    (X := l2ZeroMeanSubmodule (A ⊔ B)) (Y₁ := l2ZeroMeanSubmodule A) (Y₂ := l2ZeroMeanSubmodule B)
    (Z₁ := SobolevH10Vec A) (Z₂ := SobolevH10Vec B) (Z := SobolevH10Vec (A ⊔ B))
    (sobolevH10VecExtendByZeroL (le_sup_left : A ≤ A ⊔ B))
    (sobolevH10VecExtendByZeroL (le_sup_right : B ≤ A ⊔ B))
    (sobolevDivH10L (Ω := A)) (sobolevDivH10L (Ω := B)) (sobolevDivH10L (Ω := A ⊔ B))
    (extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)))
    (extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)))
    Subtype.val Subtype.val Subtype.val
    (sobolevDivH10L_add_extend (le_sup_left : A ≤ A ⊔ B) (le_sup_right : B ≤ A ⊔ B))
    hA hB (exists_union_zeroMean_split hA_bdd hB_bdd hAB)

end UnionGluing

/-! ### Part 3: Finite-Graph Leaf Peeling and Bounded Connected Lipschitz Bogovskii -/

section LipschitzBogovskii

private def IsGraphWalk {ι : Type*} (Adj : ι → ι → Prop) (s : Finset ι)
    (u v : ι) (L : List ι) : Prop :=
  L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ (∀ x ∈ L, x ∈ s) ∧ L.IsChain Adj

private def GraphConnected {ι : Type*} (Adj : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ∃ L : List ι, IsGraphWalk Adj s u v L

private lemma isGraphWalk_reverse {ι : Type*} {Adj : ι → ι → Prop}
    (hsym : ∀ a b, Adj a b → Adj b a) {s : Finset ι} {u v : ι} {L : List ι}
    (hL : IsGraphWalk Adj s u v L) : IsGraphWalk Adj s v u L.reverse := by
  obtain ⟨hne, hhead, hlast, hsub, hchain⟩ := hL
  refine ⟨List.reverse_ne_nil_iff.mpr hne, ?_, ?_, fun x hx ↦ hsub x (List.mem_reverse.mp hx), ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]
  · rw [List.isChain_reverse]
    exact hchain.imp fun {a b} hab ↦ hsym a b hab

private lemma isGraphWalk_trans {ι : Type*} {Adj : ι → ι → Prop} {s : Finset ι}
    {u w v : ι} {L₁ L₂ : List ι}
    (h1 : IsGraphWalk Adj s u w L₁) (h2 : IsGraphWalk Adj s w v L₂) :
    ∃ L : List ι, IsGraphWalk Adj s u v L := by
  obtain ⟨hne1, hh1, hl1, hs1, hc1⟩ := h1
  obtain ⟨hne2, hh2, hl2, hs2, hc2⟩ := h2
  cases L₂ with
  | nil => exact absurd rfl hne2
  | cons x rest =>
    have hxw : x = w := Option.some.inj (by simpa using hh2)
    rcases hxw with rfl
    cases rest with
    | nil =>
      have hvw : x = v := Option.some.inj (by simpa using hl2)
      rcases hvw with rfl
      exact ⟨L₁, hne1, hh1, hl1, hs1, hc1⟩
    | cons y rest' =>
      refine ⟨L₁ ++ y :: rest', by simp [hne1], ?_, ?_, ?_, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne1]
      · simpa [List.getLast?_append_of_ne_nil] using hl2
      · intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hs1 z hz1
        · exact hs2 z (List.mem_cons_of_mem _ hz2)
      · rw [List.isChain_append]
        refine ⟨hc1, (List.isChain_cons_cons.mp hc2).2, fun a ha b hb ↦ ?_⟩
        have haw : a = x := Option.some.inj (ha.symm.trans hl1)
        have hby : b = y := (Option.some.inj (by simpa using hb)).symm
        rw [haw, hby]
        exact (List.isChain_cons_cons.mp hc2).1

private lemma isGraphWalk_split_first {ι : Type*} [DecidableEq ι] {Adj : ι → ι → Prop}
    {s : Finset ι} {a : ι} :
    ∀ {L : List ι} {u v : ι}, IsGraphWalk Adj s u v L → a ∈ L → u ≠ a →
      ∃ w ∈ s.erase a, Adj w a ∧ ∃ M : List ι, IsGraphWalk Adj (s.erase a) u w M := by
  intro L
  induction L with
  | nil => intro u v hL; exact absurd rfl hL.1
  | cons x rest ih =>
    intro u v hL ha hua
    obtain ⟨_, hh, hl, hsub, hchain⟩ := hL
    have hxu : x = u := Option.some.inj (by simpa using hh)
    rcases hxu with rfl
    cases rest with
    | nil =>
      rcases List.mem_singleton.mp ha with rfl
      exact absurd rfl hua
    | cons y rest' =>
      have hxy : Adj x y := (List.isChain_cons_cons.mp hchain).1
      have hrest : IsGraphWalk Adj s y v (y :: rest') :=
        ⟨List.cons_ne_nil _ _, rfl, by simpa using hl,
          fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz), (List.isChain_cons_cons.mp hchain).2⟩
      by_cases hya : y = a
      · subst hya
        have hx_er : x ∈ s.erase y := Finset.mem_erase.mpr ⟨hua, hsub x (List.mem_cons_self ..)⟩
        exact ⟨x, hx_er, hxy, [x], List.cons_ne_nil _ _, rfl, rfl,
          fun z hz ↦ by rcases List.mem_singleton.mp hz with rfl; exact hx_er,
          List.isChain_singleton _⟩
      · have ha_rest : a ∈ y :: rest' := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact absurd rfl hua
          · exact hmem
        obtain ⟨w, hw_er, hwa, M, hM⟩ := ih hrest ha_rest hya
        have hx_er : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hua, hsub x (List.mem_cons_self ..)⟩
        refine ⟨w, hw_er, hwa, x :: M, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
        · rw [List.getLast?_cons, hM.2.2.1]; rfl
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzm
          · exact hx_er
          · exact hM.2.2.2.1 z hzm
        · rw [List.isChain_cons]
          refine ⟨fun z hz ↦ ?_, hM.2.2.2.2⟩
          have hzy : z = y := Option.some.inj (hz.symm.trans hM.2.1)
          rwa [hzy]

private lemma isGraphWalk_prefix_of_mem {ι : Type*} {Adj : ι → ι → Prop} {t : Finset ι} :
    ∀ {L : List ι} {r v w : ι}, IsGraphWalk Adj t r v L → w ∈ L →
      ∃ M : List ι, IsGraphWalk Adj t r w M := by
  intro L
  induction L with
  | nil => intro r v w hL; exact absurd rfl hL.1
  | cons x rest ih =>
    intro r v w hL hw
    obtain ⟨_, hh, hl, hsub, hchain⟩ := hL
    have hxr : x = r := Option.some.inj (by simpa using hh)
    rcases List.mem_cons.mp hw with hwx | hw_rest
    · exact ⟨[x], List.cons_ne_nil _ _, by simp [hxr], by simp [hwx],
        fun z hz ↦ by
          rw [List.mem_singleton.mp hz]
          exact hsub x (List.mem_cons_self ..),
        List.isChain_singleton _⟩
    · cases rest with
      | nil => exact absurd hw_rest (List.not_mem_nil)
      | cons y rest' =>
        have hxy : Adj x y := (List.isChain_cons_cons.mp hchain).1
        have hrest : IsGraphWalk Adj t y v (y :: rest') :=
          ⟨List.cons_ne_nil _ _, rfl, by simpa using hl,
            fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz), (List.isChain_cons_cons.mp hchain).2⟩
        obtain ⟨M, hM⟩ := ih hrest hw_rest
        refine ⟨x :: M, List.cons_ne_nil _ _, by simp [hxr], ?_, ?_, ?_⟩
        · rw [List.getLast?_cons, hM.2.2.1]; rfl
        · intro z hz
          rcases List.mem_cons.mp hz with hzx | hzm
          · rw [hzx]; exact hsub x (List.mem_cons_self ..)
          · exact hM.2.2.2.1 z hzm
        · rw [List.isChain_cons]
          refine ⟨fun z hz ↦ ?_, hM.2.2.2.2⟩
          have hzy : z = y := Option.some.inj (hz.symm.trans hM.2.1)
          rwa [hzy]

private lemma exists_nonCutVertex_of_graphConnected {ι : Type*} [DecidableEq ι]
    {Adj : ι → ι → Prop} (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
    {s : Finset ι} (hconn : GraphConnected Adj s) (hcard : 2 ≤ s.card) :
    ∃ a ∈ s, (∃ b ∈ s.erase a, Adj a b) ∧ GraphConnected Adj (s.erase a) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ L : List ι, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ s) ∧ L.IsChain Adj
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨[x₀], rfl, List.nodup_singleton _, fun x hx ↦ by
      rcases List.mem_singleton.mp hx with rfl; exact hx₀, List.isChain_singleton _⟩
  let m : ℕ := Nat.findGreatest P s.card
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (by omega) hP1
  have hm_P : P m := Nat.findGreatest_spec (m := 1) (by omega) hP1
  have hm_max : ∀ k, m < k → ¬ P k := fun k hk hPk ↦ by
    obtain ⟨M, hMlen, hMnodup, hMsub, hMchain⟩ := hPk
    have hk_le : k ≤ s.card := by
      rw [← hMlen, ← List.toFinset_card_of_nodup hMnodup]
      exact Finset.card_le_card fun x hx ↦ hMsub x (List.mem_toFinset.mp hx)
    exact Nat.findGreatest_is_greatest hk hk_le ⟨M, hMlen, hMnodup, hMsub, hMchain⟩
  obtain ⟨L, hL_len, hL_nodup, hL_sub, hL_chain⟩ := hm_P
  have hL_ne : L ≠ [] := by intro h; rw [h, List.length_nil] at hL_len; omega
  let a : ι := L.getLast hL_ne
  have ha_mem : a ∈ L := List.getLast_mem hL_ne
  have ha_s : a ∈ s := hL_sub a ha_mem
  have hnbr_in_L : ∀ w ∈ s, Adj a w → w ∈ L := fun w hw haw ↦ by
    by_contra hwL
    have hPsucc : P (m + 1) := by
      refine ⟨L ++ [w], by simp [hL_len], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hL_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rcases List.mem_singleton.mp hy with rfl
        exact hwL (hxy ▸ hx)
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxw
        · exact hL_sub x hxL
        · rcases List.mem_singleton.mp hxw with rfl; exact hw
      · rw [List.isChain_append]
        refine ⟨hL_chain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        have hxa : x = a :=
          (Option.some.inj ((List.getLast?_eq_some_getLast hL_ne).symm.trans hx)).symm
        have hyw : y = w := (Option.some.inj (by simpa using hy)).symm
        rwa [hxa, hyw]
    exact hm_max (m + 1) (Nat.lt_succ_self m) hPsucc
  have hL_split : L = L.dropLast ++ [a] := (List.dropLast_append_getLast hL_ne).symm
  have ha_notMem_drop : a ∉ L.dropLast := by
    have hnd := hL_nodup
    rw [hL_split, List.nodup_append] at hnd
    intro ha_d
    exact hnd.2.2 a ha_d a (List.mem_singleton_self a) rfl
  have hnbr_in_drop : ∀ w ∈ s, Adj a w → w ∈ L.dropLast := fun w hw haw ↦ by
    have hwL := hnbr_in_L w hw haw
    rw [hL_split, List.mem_append, List.mem_singleton] at hwL
    rcases hwL with hwd | rfl
    · exact hwd
    · exact absurd haw (hirr a)
  have hdeg : ∃ b ∈ s.erase a, Adj a b := by
    obtain ⟨v, hv_s, hva⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) a
    obtain ⟨M, hMne, hMh, hMl, hMsub, hMc⟩ := hconn a ha_s v hv_s
    cases M with
    | nil => exact absurd rfl hMne
    | cons x rest =>
      have hxa : x = a := Option.some.inj (by simpa using hMh)
      subst hxa
      cases rest with
      | nil =>
        have hav : a = v := Option.some.inj (by simpa using hMl)
        exact absurd hav.symm hva
      | cons b rest' =>
        have hab : Adj a b := (List.isChain_cons_cons.mp hMc).1
        have hba : b ≠ a := fun h ↦ hirr a (h ▸ hab)
        have hb_mem : b ∈ s := hMsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨b, Finset.mem_erase.mpr ⟨hba, hb_mem⟩, hab⟩
  obtain ⟨b₀, hb₀_er, hab₀⟩ := hdeg
  have hdrop_ne : L.dropLast ≠ [] := by
    intro hemp
    have hb₀_d := hnbr_in_drop b₀ (Finset.mem_of_mem_erase hb₀_er) hab₀
    rw [hemp] at hb₀_d
    exact List.not_mem_nil hb₀_d
  let r : ι := L.dropLast.head hdrop_ne
  let r' : ι := L.dropLast.getLast hdrop_ne
  have hdrop_walk : IsGraphWalk Adj (s.erase a) r r' L.dropLast := by
    refine ⟨hdrop_ne, List.head?_eq_some_head hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne,
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxa ↦ ha_notMem_drop (hxa ▸ hx),
        hL_sub x (List.dropLast_subset L hx)⟩, ?_⟩
    have hc := hL_chain
    rw [hL_split, List.isChain_append] at hc
    exact hc.1
  have hr_er : r ∈ s.erase a := hdrop_walk.2.2.2.1 r (List.head_mem hdrop_ne)
  have hr_s : r ∈ s := Finset.mem_of_mem_erase hr_er
  have hreach_r : ∀ u ∈ s.erase a, ∃ M : List ι, IsGraphWalk Adj (s.erase a) u r M := by
    intro u hu_er
    obtain ⟨hua, hu_s⟩ := Finset.mem_erase.mp hu_er
    obtain ⟨M, hM⟩ := hconn u hu_s r hr_s
    by_cases haM : a ∈ M
    · obtain ⟨w, hw_er, hwa, M₁, hM₁⟩ := isGraphWalk_split_first hM haM hua
      have hw_drop : w ∈ L.dropLast :=
        hnbr_in_drop w (Finset.mem_of_mem_erase hw_er) (hsym w a hwa)
      obtain ⟨M₂, hM₂⟩ := isGraphWalk_prefix_of_mem hdrop_walk hw_drop
      exact isGraphWalk_trans hM₁ (isGraphWalk_reverse hsym hM₂)
    · refine ⟨M, hM.1, hM.2.1, hM.2.2.1, fun x hx ↦ Finset.mem_erase.mpr ?_, hM.2.2.2.2⟩
      exact ⟨fun hxa ↦ haM (hxa ▸ hx), hM.2.2.2.1 x hx⟩
  refine ⟨a, ha_s, ⟨b₀, hb₀_er, hab₀⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hreach_r u hu
  obtain ⟨M₂, hM₂⟩ := hreach_r v hv
  exact isGraphWalk_trans hM₁ (isGraphWalk_reverse hsym hM₂)

private lemma graphConnected_cover_of_isConnected {N : ℕ} {D : Set Euclid3}
    {U : Fin N → Set Euclid3} (hU_open : ∀ i, IsOpen (U i))
    (hU_ne : ∀ i, (U i).Nonempty) (hU_union : (⋃ i, U i) = D) (hconn : IsConnected D) :
    GraphConnected (fun i j : Fin N ↦ i ≠ j ∧ (U i ∩ U j).Nonempty) Finset.univ := by
  classical
  let Adj : Fin N → Fin N → Prop := fun i j ↦ i ≠ j ∧ (U i ∩ U j).Nonempty
  intro u _ v _
  let C : Finset (Fin N) :=
    Finset.univ.filter fun w ↦ ∃ L : List (Fin N), IsGraphWalk Adj Finset.univ u w L
  have huC : u ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
      List.isChain_singleton _⟩
  let O₁ : Set Euclid3 := ⋃ i ∈ C, U i
  let O₂ : Set Euclid3 := ⋃ i ∈ Finset.univ \ C, U i
  have hO₁_open : IsOpen O₁ := isOpen_biUnion fun i _ ↦ hU_open i
  have hO₂_open : IsOpen O₂ := isOpen_biUnion fun i _ ↦ hU_open i
  have hD_sub : D ⊆ O₁ ∪ O₂ := by
    intro x hx
    rw [← hU_union] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hiC : i ∈ C
    · exact Or.inl (mem_biUnion hiC hi)
    · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩) hi)
  have hdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hx1
    obtain ⟨j, hjC, hxj⟩ := mem_iUnion₂.mp hx2
    have hj_not : j ∉ C := (Finset.mem_sdiff.mp hjC).2
    have hij : i ≠ j := fun h ↦ hj_not (h ▸ hiC)
    have hadj : Adj i j := ⟨hij, ⟨x, hxi, hxj⟩⟩
    obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hiC).2
    have hwalk_ij : IsGraphWalk Adj Finset.univ i j [i, j] :=
      ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
        List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩
    obtain ⟨L', hL'⟩ := isGraphWalk_trans hL hwalk_ij
    exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, L', hL'⟩)
  have hO₁_ne : (D ∩ O₁).Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne u
    exact ⟨x, hU_union ▸ mem_iUnion.mpr ⟨u, hx⟩, mem_biUnion huC hx⟩
  have hD_O₁ : D ⊆ O₁ := by
    have hnot : ¬ (D ∩ O₂).Nonempty := by
      intro hO₂_ne
      have hinter := hconn.isPreconnected O₁ O₂ hO₁_open hO₂_open hD_sub hO₁_ne hO₂_ne
      obtain ⟨x, _, hx1, hx2⟩ := hinter
      exact Set.disjoint_left.mp hdisj hx1 hx2
    intro x hx
    rcases hD_sub hx with hx1 | hx2
    · exact hx1
    · exact absurd ⟨x, hx, hx2⟩ hnot
  obtain ⟨x, hxv⟩ := hU_ne v
  have hxO₁ : x ∈ O₁ := hD_O₁ (hU_union ▸ mem_iUnion.mpr ⟨v, hxv⟩)
  obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hxO₁
  obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hiC).2
  by_cases hiv : i = v
  · subst hiv; exact ⟨L, hL⟩
  · have hwalk_iv : IsGraphWalk Adj Finset.univ i v [i, v] :=
      ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
        List.isChain_cons_cons.mpr ⟨⟨hiv, ⟨x, hxi, hxv⟩⟩, List.isChain_singleton _⟩⟩
    exact isGraphWalk_trans hL hwalk_iv

private def HasBogovskiiOn (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (hU : IsOpen U),
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨U, hU⟩
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) =
        (f : Lp ℝ 2 (volume.restrict U))

private lemma hasBogovskiiOn_of_starShaped {U : Set (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ} (hU : IsStarShapedBall U x₀ r₀ R₁) :
    HasBogovskiiOn U :=
  ⟨(isStarShapedBall_iff.mp hU).1, exists_bogovskii_starShaped hU⟩

private lemma hasBogovskiiOn_union {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hAB : (A ∩ B).Nonempty) (hA : HasBogovskiiOn A) (hB : HasBogovskiiOn B) :
    HasBogovskiiOn (A ∪ B) := by
  obtain ⟨hAo, hBA⟩ := hA
  obtain ⟨hBo, hBB⟩ := hB
  let ΩA : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨A, hAo⟩
  let ΩB : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨B, hBo⟩
  refine ⟨hAo.union hBo, exists_bogovskii_of_opens_eq (Ω₁ := ΩA ⊔ ΩB) rfl
    (exists_bogovskii_union (A := ΩA) (B := ΩB) hA_bdd hB_bdd hAB hBA hBB)⟩

private lemma exists_bogovskii_finset_iUnion {N : ℕ} {U : Fin N → Set (EuclideanSpace ℝ (Fin 3))}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : Fin N → ℝ}
    (hstar : ∀ i, IsStarShapedBall (U i) (x₀ i) (r₀ i) (R₁ i)) :
    ∀ (n : ℕ) (s : Finset (Fin N)),
      s.card = n + 1 →
      GraphConnected (fun i j : Fin N ↦ i ≠ j ∧ (U i ∩ U j).Nonempty) s →
      HasBogovskiiOn (⋃ i ∈ s, U i) := by
  classical
  let Adj : Fin N → Fin N → Prop := fun i j ↦ i ≠ j ∧ (U i ∩ U j).Nonempty
  have hsym : ∀ a b, Adj a b → Adj b a := fun a b ⟨hne, hne'⟩ ↦
    ⟨hne.symm, by rwa [inter_comm]⟩
  have hirr : ∀ a, ¬ Adj a a := fun a ⟨hne, _⟩ ↦ hne rfl
  have hU_bdd : ∀ i, Bornology.IsBounded (U i) := fun i ↦
    isBounded_ball.subset (isStarShapedBall_iff.mp (hstar i)).2.2.2.2.1
  intro n
  induction n with
  | zero =>
    intro s hcard _
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using
      hasBogovskiiOn_of_starShaped (hstar i)
  | succ n ih =>
    intro s hcard hconn
    obtain ⟨a, ha_s, ⟨b, hb_er, hab⟩, hconn_er⟩ :=
      exists_nonCutVertex_of_graphConnected hsym hirr hconn (by omega)
    have hcard_er : (s.erase a).card = n + 1 := by
      rw [Finset.card_erase_of_mem ha_s, hcard]; omega
    have hB_bdd : Bornology.IsBounded (⋃ i ∈ s.erase a, U i) :=
      (Bornology.isBounded_biUnion_finset (s.erase a)).mpr fun i _ ↦ hU_bdd i
    have hAB : (U a ∩ ⋃ i ∈ s.erase a, U i).Nonempty := by
      obtain ⟨x, hxa, hxb⟩ := hab.2
      exact ⟨x, hxa, mem_biUnion hb_er hxb⟩
    have hunion_eq : U a ∪ (⋃ i ∈ s.erase a, U i) = ⋃ i ∈ s, U i := by
      ext x
      simp only [mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (hxa | ⟨i, hi_er, hxi⟩)
        · exact ⟨a, ha_s, hxa⟩
        · exact ⟨i, Finset.mem_of_mem_erase hi_er, hxi⟩
      · rintro ⟨i, hi_s, hxi⟩
        by_cases hia : i = a
        · exact Or.inl (hia ▸ hxi)
        · exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hia, hi_s⟩, hxi⟩
    rw [← hunion_eq]
    exact hasBogovskiiOn_union (hU_bdd a) hB_bdd hAB
      (hasBogovskiiOn_of_starShaped (hstar a)) (ih (s.erase a) hcard_er hconn_er)

/-- **Bogovskii right inverse on every bounded connected Lipschitz domain**
$D \subset \mathbb{R}^3$: there exists a bounded linear operator `B : L²₀(D) →L[ℝ] H¹₀(D; ℝ³)`
satisfying `div (B f) = f` for every `f ∈ L²₀(D)`. -/
theorem exists_bogovskii_isBoundedLipschitzDomain {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨D, hD.isOpen⟩
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) =
        (f : Lp ℝ 2 (volume.restrict D)) := by
  intro Ω
  obtain ⟨N, V, x₀, r₀, R₁, _, _, hV_cov, hstar, _, _⟩ :=
    exists_starShaped_cover_of_isBoundedLipschitzDomain hD
  let U : Fin N → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ D ∩ V i
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (isStarShapedBall_iff.mp (hstar i)).1
  have hU_ne : ∀ i, (U i).Nonempty := fun i ↦ by
    obtain ⟨_, hr₀, _, hin, _, _⟩ := isStarShapedBall_iff.mp (hstar i)
    exact ⟨x₀ i, hin (mem_ball_self hr₀)⟩
  have hU_union : (⋃ i, U i) = D := by
    ext x
    simp only [U, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, hxD, _⟩; exact hxD
    · intro hxD
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hV_cov (subset_closure hxD))
      exact ⟨i, hxD, hxi⟩
  have hN_pos : 0 < N := by
    obtain ⟨x, hxD⟩ := hconn.nonempty
    obtain ⟨i, _⟩ := mem_iUnion.mp (hU_union ▸ hxD)
    exact Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  have hcard : (Finset.univ : Finset (Fin N)).card = (N - 1) + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hgc := graphConnected_cover_of_isConnected hU_open hU_ne hU_union hconn
  have hRes := exists_bogovskii_finset_iUnion hstar (N - 1) Finset.univ hcard hgc
  have hbi : (⋃ i ∈ (Finset.univ : Finset (Fin N)), U i) = D := by
    simpa only [Finset.mem_univ, iUnion_true] using hU_union
  rw [hbi] at hRes
  obtain ⟨_, B, hB⟩ := hRes
  exact ⟨B, hB⟩

end LipschitzBogovskii

/-! ### Part 4: Real & Complex Nečas Inequality and De Rham Pressure Reconstruction -/

section NecasDeRham

private lemma inner_lp_eq_setIntegral {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (p q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪p, q⟫ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (p : EuclideanSpace ℝ (Fin 3) → ℝ) x * (q : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- **Real zero-mean Nečas inequality** from any Bogovskii right inverse `B`. -/
theorem necas_inequality_zeroMean_of_bogovskii {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hB : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (q : l2ZeroMeanSubmodule Ω) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : SobolevH10Vec Ω,
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (sobolevDivH10L u : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ M * ‖u‖) :
    ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ≤ ‖B‖ * M := by
  have hsq : ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ^ 2 ≤
      (‖B‖ * M) * ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ := by
    have hinner : ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (sobolevDivH10L (B q) : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
      rw [hB q, ← inner_lp_eq_setIntegral q.1 q.1, real_inner_self_eq_norm_sq]
    calc ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ^ 2
        ≤ |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
              (sobolevDivH10L (B q) : EuclideanSpace ℝ (Fin 3) → ℝ) x| :=
          hinner.le.trans (le_abs_self _)
      _ ≤ M * ‖B q‖ := hbound (B q)
      _ ≤ M * (‖B‖ * ‖q‖) := mul_le_mul_of_nonneg_left (B.le_opNorm q) hM
      _ = (‖B‖ * M) * ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ := by
          change M * (‖B‖ * ‖(q : Lp ℝ 2 (volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖) = _
          ring
  by_cases hq0 : ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ = 0
  · rw [hq0]; exact mul_nonneg (norm_nonneg B) hM
  · have hpos : 0 < ‖(q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
    nlinarith

private lemma exists_sub_avg_l2ZeroMean {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ q₀ : l2ZeroMeanSubmodule Ω,
      lpNorm (fun x ↦ (q : EuclideanSpace ℝ (Fin 3) → ℝ) x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) =
        ‖(q₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ∧
      ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))),
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (g : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (q₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (q : EuclideanSpace ℝ (Fin 3) → ℝ) x * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by simpa using hfin⟩
  set c : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q : EuclideanSpace ℝ (Fin 3) → ℝ) y
  let cLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c
  have hsub_ae : ((q - cLp : Lp ℝ 2 (volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin 3))))) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
        fun x ↦ (q : EuclideanSpace ℝ (Fin 3) → ℝ) x - c := by
    filter_upwards [Lp.coeFn_sub q cLp,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  have hq0_mem : q - cLp ∈ l2ZeroMeanSubmodule Ω := by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin, integral_congr_ae hsub_ae,
      integral_sub ((Lp.memLp q).integrable one_le_two) (integrable_const c),
      setIntegral_const, smul_eq_mul]
    by_cases hvol : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) = 0
    · have hzero : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
        rw [Measure.restrict_eq_zero]; exact hvol
      simp [hzero, Measure.real, hvol]
    · have hvr : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 3))) ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hvol, hfin.ne⟩
      simp only [c, setAverage_eq, smul_eq_mul, Measure.real]
      have hmul : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 3))) *
          ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin 3))))⁻¹ *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        rw [← mul_assoc, mul_inv_cancel₀ hvr, one_mul]
      simpa only [Measure.real] using sub_eq_zero.mpr hmul.symm
  refine ⟨⟨q - cLp, hq0_mem⟩, ?_, fun g hg0 ↦ ?_⟩
  · rw [lpNorm, Lp.norm_def, eLpNorm_congr_ae hsub_ae.symm]
  · change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ((q - cLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x = _
    rw [← inner_lp_eq_setIntegral, inner_sub_left, inner_lp_eq_setIntegral,
      inner_lp_eq_setIntegral]
    have hae : (fun x ↦ (cLp : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (g : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
          fun x ↦ c * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c]
        with x hx
      rw [hx]; rfl
    rw [integral_congr_ae hae, integral_const_mul, hg0, mul_zero, sub_zero]

/-- **Real Nečas inequality (subtracting the domain average)** from any Bogovskii right inverse
`B` on a bounded open set `Ω ⊆ ℝ³`. -/
theorem necas_inequality_of_bogovskii {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hB : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (Ω := Ω) (B f) =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : SobolevH10Vec Ω,
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ M * ‖u‖) :
    lpNorm (fun x ↦ (q : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤ ‖B‖ * M := by
  obtain ⟨q₀, hnorm, hint⟩ := exists_sub_avg_l2ZeroMean hΩ_bdd q
  rw [hnorm]
  refine necas_inequality_zeroMean_of_bogovskii hB q₀ hM fun u ↦ ?_
  rw [hint (sobolevDivH10L (Ω := Ω) u) (integral_sobolevDivH10L_eq_zero hΩ_bdd u)]
  exact hbound u

private lemma lpNorm_two_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm, ← Lp.norm_toLp f hf, ← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ congrArg (fun y ↦ ‖y‖ ^ 2) hx)

private lemma complex_mul_real_integral_re_im {S : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3) → ℂ} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hq : MemLp q 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S)) :
    (∫ x in S, q x * (g x : ℂ)).re = ∫ x in S, (q x).re * g x ∧
    (∫ x in S, q x * (g x : ℂ)).im = ∫ x in S, (q x).im * g x := by
  have hint : Integrable (fun x ↦ q x * (g x : ℂ)) (volume.restrict S) :=
    hq.integrable_mul (Complex.ofRealCLM.comp_memLp' hg)
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero])
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add])

private lemma complex_sub_avg_lpNorm_le_of_re_im {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_bdd : Bornology.IsBounded S) {q : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hq : MemLp q 2 (volume.restrict S)) {K : ℝ} (hK : 0 ≤ K)
    (hRe : lpNorm (fun x ↦ (q x).re - ⨍ y in S, (q y).re) 2 (volume.restrict S) ≤ K)
    (hIm : lpNorm (fun x ↦ (q x).im - ⨍ y in S, (q y).im) 2 (volume.restrict S) ≤ K) :
    lpNorm (fun x ↦ q x - ⨍ y in S, q y) 2 (volume.restrict S) ≤ Real.sqrt 2 * K := by
  let μ := volume.restrict S
  have hfm : IsFiniteMeasure μ := ⟨by simpa [μ] using hS_bdd.measure_lt_top⟩
  let c : ℂ := ⨍ y in S, q y
  have hq_int : Integrable q μ := hq.integrable one_le_two
  have hcRe : c.re = ⨍ y in S, (q y).re := by
    have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM hq_int
    rw [show c = (volume.real S)⁻¹ • ∫ y in S, q y from setAverage_eq .., ← Complex.reCLM_apply,
      map_smul, ← h1, smul_eq_mul, setAverage_eq, smul_eq_mul]; rfl
  have hcIm : c.im = ⨍ y in S, (q y).im := by
    have h1 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hq_int
    rw [show c = (volume.real S)⁻¹ • ∫ y in S, q y from setAverage_eq .., ← Complex.imCLM_apply,
      map_smul, ← h1, smul_eq_mul, setAverage_eq, smul_eq_mul]; rfl
  have hqc_mem : MemLp (fun x ↦ q x - c) 2 μ := hq.sub (memLp_const c)
  have hRe_mem : MemLp (fun x ↦ (q x).re - c.re) 2 μ :=
    (Complex.reCLM.comp_memLp' hq).sub (memLp_const c.re)
  have hIm_mem : MemLp (fun x ↦ (q x).im - c.im) 2 μ :=
    (Complex.imCLM.comp_memLp' hq).sub (memLp_const c.im)
  have hsq_eq : lpNorm (fun x ↦ q x - c) 2 μ ^ 2 =
      lpNorm (fun x ↦ (q x).re - c.re) 2 μ ^ 2 + lpNorm (fun x ↦ (q x).im - c.im) 2 μ ^ 2 := by
    have hpt : (fun x ↦ ‖q x - c‖ ^ 2) = fun x ↦ ‖(q x).re - c.re‖ ^ 2 + ‖(q x).im - c.im‖ ^ 2 := by
      ext x
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp [sq]
    rw [lpNorm_two_sq_eq_integral hqc_mem, lpNorm_two_sq_eq_integral hRe_mem,
      lpNorm_two_sq_eq_integral hIm_mem, hpt,
      integral_add hRe_mem.norm.integrable_sq hIm_mem.norm.integrable_sq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hsq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [pow_le_pow_left₀ lpNorm_nonneg (hcRe.symm ▸ hRe) 2,
    pow_le_pow_left₀ lpNorm_nonneg (hcIm.symm ▸ hIm) 2]

private lemma abs_re_im_integral_le_of_complex {S : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3) → ℂ} (hq : MemLp q 2 (volume.restrict S))
    (qRe qIm : Lp ℝ 2 (volume.restrict S))
    (hqRe_ae : (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict S] fun x ↦ (q x).re)
    (hqIm_ae : (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict S] fun x ↦ (q x).im)
    (g : Lp ℝ 2 (volume.restrict S)) :
    |∫ x in S, (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) x * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤
      ‖∫ x in S, q x * ((g : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)‖ ∧
    |∫ x in S, (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) x * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤
      ‖∫ x in S, q x * ((g : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)‖ := by
  have hsplit := complex_mul_real_integral_re_im hq (Lp.memLp g)
  have hre : (fun x ↦ (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      (g : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[volume.restrict S]
      fun x ↦ (q x).re * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
    hqRe_ae.mono fun _ hx ↦ congrArg (· * _) hx
  have him : (fun x ↦ (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      (g : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[volume.restrict S]
      fun x ↦ (q x).im * (g : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
    hqIm_ae.mono fun _ hx ↦ congrArg (· * _) hx
  exact ⟨by rw [integral_congr_ae hre, ← hsplit.1]; exact Complex.abs_re_le_norm _,
    by rw [integral_congr_ae him, ← hsplit.2]; exact Complex.abs_im_le_norm _⟩

/-- **Complex Nečas inequality** from any Bogovskii right inverse `B` on a bounded open set
`Ω ⊆ ℝ³`: for `q ∈ L²(Ω; ℂ)`, bounding `‖∫_Ω q · div u‖ ≤ M · ‖u‖_{H¹₀}` controls the $L^2$-norm
of `q - ⨍_Ω q` by `√2 · ‖B‖ · M`. -/
theorem necas_inequality_complex_of_bogovskii {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hB : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (Ω := Ω) (B f) =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    {q : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : SobolevH10Vec Ω,
      ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        q x * ((sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)‖ ≤ M * ‖u‖) :
    lpNorm (fun x ↦ q x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), q y) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤ Real.sqrt 2 * ‖B‖ * M := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let qRe : Lp ℝ 2 μ := (Complex.reCLM.comp_memLp' hq).toLp _
  let qIm : Lp ℝ 2 μ := (Complex.imCLM.comp_memLp' hq).toLp _
  have hqRe_ae : (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ] fun x ↦ (q x).re :=
    (Complex.reCLM.comp_memLp' hq).coeFn_toLp
  have hqIm_ae : (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ] fun x ↦ (q x).im :=
    (Complex.imCLM.comp_memLp' hq).coeFn_toLp
  have hRe_bd : lpNorm (fun x ↦ (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) x -
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2 μ ≤
      ‖B‖ * M :=
    necas_inequality_of_bogovskii hΩ_bdd hB qRe hM fun u ↦
      (abs_re_im_integral_le_of_complex hq qRe qIm hqRe_ae hqIm_ae
        (sobolevDivH10L (Ω := Ω) u)).1.trans (hbound u)
  have hIm_bd : lpNorm (fun x ↦ (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) x -
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2 μ ≤
      ‖B‖ * M :=
    necas_inequality_of_bogovskii hΩ_bdd hB qIm hM fun u ↦
      (abs_re_im_integral_le_of_complex hq qRe qIm hqRe_ae hqIm_ae
        (sobolevDivH10L (Ω := Ω) u)).2.trans (hbound u)
  have havgRe : ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) y =
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q y).re :=
    average_congr hqRe_ae
  have havgIm : ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) y =
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q y).im :=
    average_congr hqIm_ae
  have hRe_eq : lpNorm (fun x ↦ (q x).re -
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q y).re) 2 μ =
      lpNorm (fun x ↦ (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (qRe : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2 μ := by
    rw [lpNorm, lpNorm, havgRe]
    congr 1
    exact eLpNorm_congr_ae (hqRe_ae.symm.mono fun x hx ↦ congrArg (· - _) hx)
  have hIm_eq : lpNorm (fun x ↦ (q x).im -
      ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (q y).im) 2 μ =
      lpNorm (fun x ↦ (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (qIm : EuclideanSpace ℝ (Fin 3) → ℝ) y) 2 μ := by
    rw [lpNorm, lpNorm, havgIm]
    congr 1
    exact eLpNorm_congr_ae (hqIm_ae.symm.mono fun x hx ↦ congrArg (· - _) hx)
  rw [mul_assoc]
  exact complex_sub_avg_lpNorm_le_of_re_im hΩ_bdd hq (mul_nonneg (norm_nonneg B) hM)
    (hRe_eq.le.trans hRe_bd) (hIm_eq.le.trans hIm_bd)

private lemma exists_unique_of_right_inverse_hilbert
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) (hDB : ∀ q, D (B q) = q)
    (F : StrongDual ℝ H₂) (hF_ker : ∀ u, D u = 0 → F u = 0) :
    ∃! p : H₁, (∀ u, ⟪p, D u⟫ = F u) ∧ ‖p‖ ≤ ‖B‖ * ‖F‖ := by
  let b : H₁ →L[ℝ] StrongDual ℝ H₂ :=
    LinearMap.mkContinuous
      { toFun := fun q ↦ (innerSL ℝ q).comp D
        map_add' := fun q₁ q₂ ↦ ContinuousLinearMap.ext fun u ↦ inner_add_left q₁ q₂ (D u)
        map_smul' := fun c q ↦ ContinuousLinearMap.ext fun u ↦ by
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply,
            real_inner_smul_left, smul_eq_mul, RingHom.id_apply] }
      ‖D‖ fun q ↦
        ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun u ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply]
          calc ‖⟪q, D u⟫‖ ≤ ‖q‖ * ‖D u‖ := norm_inner_le_norm _ _
            _ ≤ ‖q‖ * (‖D‖ * ‖u‖) := mul_le_mul_of_nonneg_left (D.le_opNorm u) (norm_nonneg _)
            _ = ‖D‖ * ‖q‖ * ‖u‖ := by ring
  let S : H₁ →L[ℝ] H₂ :=
    (InnerProductSpace.toDual ℝ H₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b
  have hS_inner : ∀ q u, ⟪S q, u⟫ = ⟪q, D u⟫ := fun q u ↦ by
    change ⟪(InnerProductSpace.toDual ℝ H₂).symm (b q), u⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hnecas : ∀ (q : H₁) {M : ℝ}, 0 ≤ M → (∀ u, |⟪q, D u⟫| ≤ M * ‖u‖) → ‖q‖ ≤ ‖B‖ * M := by
    intro q M hM hbd
    have hsq : ‖q‖ ^ 2 ≤ (‖B‖ * M) * ‖q‖ := calc
      ‖q‖ ^ 2 = ⟪q, D (B q)⟫ := by rw [hDB q, real_inner_self_eq_norm_sq]
      _ ≤ |⟪q, D (B q)⟫| := le_abs_self _
      _ ≤ M * ‖B q‖ := hbd (B q)
      _ ≤ M * (‖B‖ * ‖q‖) := mul_le_mul_of_nonneg_left (B.le_opNorm q) hM
      _ = (‖B‖ * M) * ‖q‖ := by ring
    by_cases hq0 : ‖q‖ = 0
    · rw [hq0]; exact mul_nonneg (norm_nonneg B) hM
    · have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
      nlinarith
  have hS_bound : ∀ q : H₁, ‖q‖ ≤ (‖B‖ + 1) * ‖S q‖ := fun q ↦
    (hnecas q (norm_nonneg _) fun u ↦ by
      rw [← hS_inner]; exact abs_real_inner_le_norm (S q) u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hanti : AntilipschitzWith (‖B‖ + 1).toNNReal S :=
    S.antilipschitz_of_bound fun q ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact hS_bound q
  have hclosed : IsClosed (S.range : Set H₂) := hanti.isClosed_range S.uniformContinuous
  have : CompleteSpace S.range := hclosed.completeSpace_coe
  let rF : H₂ := (InnerProductSpace.toDual ℝ H₂).symm F
  have hr_orth : rF ∈ S.rangeᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hD0 : D u = 0 := by
      have h0 : ⟪S (D u), u⟫ = 0 := (Submodule.mem_orthogonal S.range u).mp hu (S (D u)) ⟨D u, rfl⟩
      rw [hS_inner, real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hF_ker u hD0
  have hr_mem : rF ∈ S.range := by rwa [S.range.orthogonal_orthogonal] at hr_orth
  obtain ⟨p, hp⟩ := hr_mem
  have hp_eq : ∀ u, ⟪p, D u⟫ = F u := fun u ↦ by
    rw [← hS_inner, show S p = rF from hp]
    exact InnerProductSpace.toDual_symm_apply
  have hp_norm : ‖p‖ ≤ ‖B‖ * ‖F‖ :=
    hnecas p (norm_nonneg F) fun u ↦ by rw [hp_eq u]; exact F.le_opNorm u
  refine ⟨p, ⟨hp_eq, hp_norm⟩, fun p' ⟨hp'_eq, _⟩ ↦ ?_⟩
  have hdiff : ‖p' - p‖ ≤ ‖B‖ * 0 :=
    hnecas (p' - p) le_rfl fun u ↦ by
      rw [inner_sub_left, hp'_eq u, hp_eq u, sub_self, abs_zero, zero_mul]
  rw [mul_zero] at hdiff
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)

private lemma exists_unique_of_right_inverse_hilbert_pair
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) (hDB : ∀ q, D (B q) = q)
    (pair : H₁ → H₂ → ℝ) (hpair : ∀ q u, pair q u = ⟪q, D u⟫)
    (F : StrongDual ℝ H₂) (hF_ker : ∀ u, D u = 0 → F u = 0) :
    ∃! p : H₁, (∀ u, pair p u = F u) ∧ ‖p‖ ≤ ‖B‖ * ‖F‖ := by
  obtain ⟨p, ⟨hp_eq, hp_n⟩, hp_uniq⟩ := exists_unique_of_right_inverse_hilbert D B hDB F hF_ker
  exact ⟨p, ⟨fun u ↦ (hpair p u).trans (hp_eq u), hp_n⟩, fun p' ⟨h1, h2⟩ ↦
    hp_uniq p' ⟨fun u ↦ (hpair p' u).symm.trans (h1 u), h2⟩⟩

private lemma inner_zeroMean_div_eq_setIntegral {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (q : l2ZeroMeanSubmodule Ω) (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      ⟪q, sobolevDivH10ZeroMeanL hΩ_bdd u⟫ := by
  change _ = ⟪q.1, (sobolevDivH10ZeroMeanL hΩ_bdd u).1⟫
  rw [coe_sobolevDivH10ZeroMeanL_apply, inner_lp_eq_setIntegral]

/-- **Real De Rham pressure reconstruction**: if `Ω ⊆ ℝ³` is bounded and admits a Bogovskii right
inverse `B`, every `F ∈ (H¹₀(Ω; ℝ³))'` vanishing on `ker (sobolevDivH10L)` is represented by a
unique zero-mean pressure `p ∈ L²₀(Ω)` with `‖p‖ ≤ ‖B‖ * ‖F‖`. -/
theorem deRham_pressure_of_bogovskii {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hB : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (Ω := Ω) (B f) =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (F : StrongDual ℝ (SobolevH10Vec Ω))
    (hF_ker : ∀ u : SobolevH10Vec Ω, sobolevDivH10L (Ω := Ω) u = 0 → F u = 0) :
    ∃! p : l2ZeroMeanSubmodule Ω,
      (∀ u : SobolevH10Vec Ω,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (p : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x = F u) ∧
      ‖(p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ≤ ‖B‖ * ‖F‖ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hΩ_bdd.measure_lt_top
  have : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
  have hDB : ∀ q : l2ZeroMeanSubmodule Ω, sobolevDivH10ZeroMeanL hΩ_bdd (B q) = q := fun q ↦ by
    apply Subtype.ext
    rw [coe_sobolevDivH10ZeroMeanL_apply, hB q]
  have hker : ∀ u : SobolevH10Vec Ω, sobolevDivH10ZeroMeanL hΩ_bdd u = 0 → F u = 0 := fun u hu ↦ by
    refine hF_ker u ?_
    rw [← coe_sobolevDivH10ZeroMeanL_apply hΩ_bdd u, hu]
    rfl
  exact exists_unique_of_right_inverse_hilbert_pair
    (H₁ := l2ZeroMeanSubmodule Ω) (H₂ := SobolevH10Vec Ω)
    (sobolevDivH10ZeroMeanL hΩ_bdd) B hDB
    (fun q u ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (q : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x)
    (inner_zeroMean_div_eq_setIntegral hΩ_bdd) F hker

private lemma complex_pressure_from_re_im {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_bdd : Bornology.IsBounded S) (pRe pIm : Lp ℝ 2 (volume.restrict S))
    (hre0 : ∫ x in S, (pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0)
    (him0 : ∫ x in S, (pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0) :
    let p : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
      ⟨(pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x, (pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x⟩
    MemLp p 2 (volume.restrict S) ∧ IsZeroMeanOn S p ∧
      lpNorm p 2 (volume.restrict S) ^ 2 = ‖pRe‖ ^ 2 + ‖pIm‖ ^ 2 := by
  intro p
  let μ := volume.restrict S
  have hfm : IsFiniteMeasure μ := ⟨by simpa [μ] using hS_bdd.measure_lt_top⟩
  have hp_mem : MemLp p 2 μ := by
    have h1 : MemLp (fun x ↦ ((pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)) 2 μ :=
      Complex.ofRealCLM.comp_memLp' (Lp.memLp pRe)
    have h2 : MemLp (fun x ↦ Complex.I * ((pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)) 2 μ :=
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp pIm)).const_mul Complex.I
    have heq : p = fun x ↦ ((pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ) +
        Complex.I * ((pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ) := by
      funext x
      apply Complex.ext <;> simp [p]
    rw [heq]; exact h1.add h2
  have hp_zero : IsZeroMeanOn S p := by
    have hp_int : Integrable p μ := hp_mem.integrable one_le_two
    refine ⟨hp_int, Complex.ext ?_ ?_⟩
    · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hp_int]
      simpa only [μ, Function.comp_apply, Complex.reCLM_apply, Complex.zero_re, p] using hre0
    · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hp_int]
      simpa only [μ, Function.comp_apply, Complex.imCLM_apply, Complex.zero_im, p] using him0
  have hsq : lpNorm p 2 μ ^ 2 = ‖pRe‖ ^ 2 + ‖pIm‖ ^ 2 := by
    have hpt : (fun x ↦ ‖p x‖ ^ 2) = fun x ↦ ‖(pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 +
        ‖(pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 := by
      ext x
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp [p, sq]
    rw [lpNorm_two_sq_eq_integral hp_mem, hpt,
      integral_add (Lp.memLp pRe).norm.integrable_sq (Lp.memLp pIm).norm.integrable_sq,
      Lp.integral_norm_sq_eq_norm_sq pRe, Lp.integral_norm_sq_eq_norm_sq pIm]
  exact ⟨hp_mem, hp_zero, hsq⟩

private lemma exists_complex_pair_of_right_inverse_hilbert
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₂ →L[ℝ] l2ZeroMeanSubmodule Ω) (B : l2ZeroMeanSubmodule Ω →L[ℝ] H₂)
    (hDB : ∀ q, D (B q) = q)
    (D0 : H₂ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    (hD0 : ∀ u, (D u).1 = D0 u)
    (F : H₂ →L[ℝ] ℂ) (hF_ker : ∀ u, D u = 0 → F u = 0) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → ℂ,
      MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      IsZeroMeanOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) p ∧
      (∀ u : H₂,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          p x * ((D0 u : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ) = F u) ∧
      lpNorm p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤
        Real.sqrt 2 * ‖B‖ * ‖F‖ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hΩ_bdd.measure_lt_top
  have : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
  obtain ⟨pRe, ⟨hpRe_eq, hpRe_norm⟩, _⟩ := exists_unique_of_right_inverse_hilbert D B hDB
    (Complex.reCLM.comp F) fun u hu ↦ by
      rw [ContinuousLinearMap.comp_apply, hF_ker u hu, map_zero]
  obtain ⟨pIm, ⟨hpIm_eq, hpIm_norm⟩, _⟩ := exists_unique_of_right_inverse_hilbert D B hDB
    (Complex.imCLM.comp F) fun u hu ↦ by
      rw [ContinuousLinearMap.comp_apply, hF_ker u hu, map_zero]
  have hre0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin pRe.1).mp pRe.2
  have him0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin pIm.1).mp pIm.2
  obtain ⟨hp_mem, hp_zero, hsq⟩ := complex_pressure_from_re_im hΩ_bdd pRe.1 pIm.1 hre0 him0
  let p : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
    ⟨(pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x, (pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x⟩
  have hp_eq : ∀ u : H₂,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        p x * ((D0 u : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ) = F u := fun u ↦ by
    rw [← hD0 u]
    have hsplit := complex_mul_real_integral_re_im hp_mem (Lp.memLp (D u).1)
    have hre : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (pRe : EuclideanSpace ℝ (Fin 3) → ℝ) x * ((D u).1 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (F u).re := by
      rw [← inner_lp_eq_setIntegral]; exact hpRe_eq u
    have him : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (pIm : EuclideanSpace ℝ (Fin 3) → ℝ) x * ((D u).1 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (F u).im := by
      rw [← inner_lp_eq_setIntegral]; exact hpIm_eq u
    exact Complex.ext (hsplit.1.trans hre) (hsplit.2.trans him)
  have hp_norm : lpNorm p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤
      Real.sqrt 2 * ‖B‖ * ‖F‖ := by
    have hre_op : ‖Complex.reCLM.comp F‖ ≤ ‖F‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun u ↦ by
        rw [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (F u)).trans (F.le_opNorm u)
    have him_op : ‖Complex.imCLM.comp F‖ ≤ ‖F‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun u ↦ by
        rw [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm (F u)).trans (F.le_opNorm u)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq, mul_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Submodule.norm_coe, Submodule.norm_coe]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _)
        (hpRe_norm.trans (mul_le_mul_of_nonneg_left hre_op (norm_nonneg B))) 2,
      pow_le_pow_left₀ (norm_nonneg _)
        (hpIm_norm.trans (mul_le_mul_of_nonneg_left him_op (norm_nonneg B))) 2]
  exact ⟨p, hp_mem, hp_zero, hp_eq, hp_norm⟩

/-- **Complex De Rham pressure reconstruction**: if `Ω ⊆ ℝ³` is bounded and admits a Bogovskii
right inverse `B`, every `ℝ`-linear bounded functional `F : H¹₀(Ω; ℝ³) →L[ℝ] ℂ` vanishing on
`ker (sobolevDivH10L)` is represented by a zero-mean `L²(Ω; ℂ)` pressure `p` with
`lpNorm p 2 ≤ √2 · ‖B‖ · ‖F‖`. -/
theorem deRham_pressure_complex_of_bogovskii {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hB : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (Ω := Ω) (B f) =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (F : SobolevH10Vec Ω →L[ℝ] ℂ)
    (hF_ker : ∀ u : SobolevH10Vec Ω, sobolevDivH10L (Ω := Ω) u = 0 → F u = 0) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → ℂ,
      MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      IsZeroMeanOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) p ∧
      (∀ u : SobolevH10Vec Ω,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          p x * ((sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ) = F u) ∧
      lpNorm p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤
        Real.sqrt 2 * ‖B‖ * ‖F‖ := by
  have hDB : ∀ q : l2ZeroMeanSubmodule Ω, sobolevDivH10ZeroMeanL hΩ_bdd (B q) = q := fun q ↦ by
    apply Subtype.ext
    rw [coe_sobolevDivH10ZeroMeanL_apply, hB q]
  have hker : ∀ u : SobolevH10Vec Ω, sobolevDivH10ZeroMeanL hΩ_bdd u = 0 → F u = 0 := fun u hu ↦ by
    refine hF_ker u ?_
    rw [← coe_sobolevDivH10ZeroMeanL_apply hΩ_bdd u, hu]
    rfl
  exact exists_complex_pair_of_right_inverse_hilbert hΩ_bdd (H₂ := SobolevH10Vec Ω)
    (sobolevDivH10ZeroMeanL hΩ_bdd) B hDB (sobolevDivH10L (Ω := Ω))
    (coe_sobolevDivH10ZeroMeanL_apply hΩ_bdd) F hker

/-- **Existence of a Nečas constant on every bounded connected Lipschitz domain** $D \subset
\mathbb{R}^3$ (for complex $L^2$ pressures). -/
theorem exists_necas_const_of_isBoundedLipschitzDomain {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨D, hD.isOpen⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (q : EuclideanSpace ℝ (Fin 3) → ℂ) (M : ℝ),
      MemLp q 2 (volume.restrict D) → 0 ≤ M →
      (∀ u : SobolevH10Vec Ω,
        ‖∫ x in D, q x * ((sobolevDivH10L (Ω := Ω) u : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)‖ ≤
          M * ‖u‖) →
      lpNorm (fun x ↦ q x - ⨍ y in D, q y) 2 (volume.restrict D) ≤ C * M := by
  intro Ω
  obtain ⟨B, hB⟩ := exists_bogovskii_isBoundedLipschitzDomain hD hconn
  refine ⟨Real.sqrt 2 * ‖B‖ + 1, by positivity, fun q M hq hM hbd ↦ ?_⟩
  have h1 : lpNorm (fun x ↦ q x - ⨍ y in D, q y) 2 (volume.restrict D) ≤ Real.sqrt 2 * ‖B‖ * M :=
    necas_inequality_complex_of_bogovskii (isBoundedLipschitzDomain_iff.mp hD).1 hB hq hM hbd
  nlinarith

end NecasDeRham

end TauCeti.PDE
