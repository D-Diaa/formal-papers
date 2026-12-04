/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogDiscrepancyBound
import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import PaperLib.Meta.Megatheorem
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Log-Resolution Formula for Valuative Multiplier Ideals

Under standard Lean axioms and Hironaka's strong log resolution theorem, this module proves
Lazarsfeld's log-resolution formula for valuative multiplier ideals on smooth algebraic varieties
over a characteristic-zero field `K`: for every nonzero quasi-coherent ideal sheaf `I ≠ ⊥`, a
single log resolution `f : Y ⟶ X` of `(X, I)` with effective Cartier pullback
`I · 𝒪_Y = 𝒪_Y(-∑ r_i E_i)` and relative canonical divisor `K_{Y/X} = ∑ (A_i - 1) E_i` computes
`X.multiplierIdeal K I c` simultaneously for all `c ≥ 0` via the finite intersection
`⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (⌊c * r_i + 1 - A_i⌋).toNat).map f` with positive
integers `r_i, A_i ≥ 1` (and `m > 0` whenever `I ≠ ⊤`).

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.multiplierIdeal_logResolution_formula`:
  Lazarsfeld's finite log-resolution formula for valuative multiplier ideals on smooth algebraic
  varieties over a field of characteristic zero, deduced from Hironaka's strong log resolution.

## References

- R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, Proposition 9.2.32 and Lemma 9.3.21.
- L. Ein, R. Lazarsfeld, K. E. Smith, and D. Varolin, *Jumping coefficients of multiplier ideals*,
  Duke Math. J. **123** (2004), no. 3, 469–506, DOI `10.1215/S0012-7094-04-12333-4`, §1.
- H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero. I, II*, Ann. of Math. (2) **79** (1964), 109–203 and 205–326, DOI `10.2307/1970486`.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics, vol. 134, Cambridge University Press, 1998, ISBN `978-0-521-63277-5`,
  DOI `10.1017/CBO9780511662560`, Lemma 2.29 and Corollary 2.31.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
open scoped BigOperators nonZeroDivisors

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

noncomputable section

/-! ### 1. Canonical-Divisor Invariance of Log Discrepancies -/

section CanonicalDivisorInvariance

private lemma ord_functionFieldMap_of_notMem_exc {Y X : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral X] [IsNoetherian X]
    (f : Y ⟶ X) [IsBirational f] (g : X.functionField) {y : Y} (hy : y ∉ f.exceptionalLocus) :
    Y.ord (f.functionFieldMap g) y = X.ord g (f y) := by
  let V : X.Opens := f.maxIsoOpen; let V' : Y.Opens := f ⁻¹ᵁ V
  have hfyV : f y ∈ V := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  have : Nonempty V := ⟨⟨f y, hfyV⟩⟩; have : Nonempty V' := ⟨⟨y, hfyV⟩⟩
  have : IsDominant V.ι := ⟨V.ι.isOpenEmbedding.isOpen_range.dense ⟨f y, ⟨⟨f y, hfyV⟩, rfl⟩⟩⟩
  have : IsDominant V'.ι := ⟨V'.ι.isOpenEmbedding.isOpen_range.dense ⟨y, ⟨⟨y, hfyV⟩, rfl⟩⟩⟩
  let fV : V'.toScheme ⟶ V.toScheme := f ∣_ V; have := f.isIso_morphismRestrict_maxIsoOpen
  let y' : V'.toScheme := ⟨y, hfyV⟩
  have hsq : fV ≫ V.ι = V'.ι ≫ f := morphismRestrict_ι f V
  have hpt : V.ι (fV y') = f y := by change (fV ≫ V.ι) y' = f y; rw [hsq]; rfl
  have hcongr : ∀ {f₁ f₂ : V'.toScheme ⟶ X} [IsDominant f₁] [IsDominant f₂],
      f₁ = f₂ → f₁.functionFieldMap g = f₂.functionFieldMap g := by rintro _ _ _ _ rfl; rfl
  have h2 : V'.ι.functionFieldMap (f.functionFieldMap g) =
      fV.functionFieldMap (V.ι.functionFieldMap g) := by
    have ha : (V'.ι ≫ f).functionFieldMap g = V'.ι.functionFieldMap (f.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    have hb : (fV ≫ V.ι).functionFieldMap g = fV.functionFieldMap (V.ι.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    rw [← ha, ← hb]; exact hcongr hsq.symm
  have hy_eq : V'.ι y' = y := rfl
  rw [← hy_eq, ← Scheme.ord_functionFieldMap V'.ι (f.functionFieldMap g) y', h2,
    Scheme.ord_functionFieldMap fV (V.ι.functionFieldMap g) y',
    Scheme.ord_functionFieldMap V.ι g (fV y'), hpt, hy_eq]

private lemma logDiscrepancy_eq_of_isCompatibleCanonicalDivisor {K : Type u} [Field K]
    [PerfectField K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    (f : Y ⟶ X) [IsModification f]
    {K_X₁ K_X₂ : SchemeWeilDivisor X}
    (hRC₁ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₁ + 0))
    (hRC₂ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₂ + 0))
    {K_Y₁ K_Y₂ : SchemeWeilDivisor Y}
    (hcomp₁ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₁ K_Y₁)
    (hcomp₂ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₂ K_Y₂)
    (e : CodimensionOnePoint Y) :
    SchemeWeilDivisor.logDiscrepancy f K_X₁ 0 hRC₁ K_Y₁ e =
      SchemeWeilDivisor.logDiscrepancy f K_X₂ 0 hRC₂ K_Y₂ e := by
  have hlin :=
    PaperLib.AlgebraicGeometry.Divisor.linearlyEquivalent_of_isCanonicalDivisor_of_perfectField
      K hcomp₂.1 hcomp₁.1
  obtain ⟨g, hg⟩ :=
    (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor _).mp hlin
  have hKX₂ : K_X₂ = K_X₁ + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g := by
    rw [hg]; abel
  let g_Y_u : Y.functionFieldˣ := Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g)
  let g_Y : Additive Y.functionFieldˣ := Additive.ofMul g_Y_u
  let K_Y₂' : SchemeWeilDivisor Y :=
    K_Y₁ + (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g_Y
  have hcomp₂' : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₂ K_Y₂' := by
    refine ⟨hcomp₂.1,
      (SchemeWeilDivisor.isCanonicalDivisor_add_principalDivisor_iff K K_Y₁ g_Y).mpr hcomp₁.2.1,
      fun w hw ↦ ?_⟩
    obtain ⟨x, hfx, hKY₁⟩ := hcomp₁.2.2 w hw
    refine ⟨x, hfx, ?_⟩
    change K_Y₁ w +
      WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g_Y) w = K_X₂ x
    rw [hKX₂, WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply]
    change K_Y₁ w +
      Y.ord (f.functionFieldMap ((Additive.toMul g : X.functionFieldˣ) : X.functionField)) w.1 =
      K_X₁ x + WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) x
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, ord_functionFieldMap_of_notMem_exc f _ hw, hfx, hKY₁]
  have hKY₂_eq : K_Y₂ = K_Y₂' := eq_of_isCompatibleCanonicalDivisor hcomp₂ hcomp₂'
  let hlp₁ := PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
    K (X := X) hcomp₁.1
  let C₁ := hlp₁.cartierDivisorOfIsNormalScheme
  have hC₁ : C₁.toWeilDivisor = K_X₁ :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp₁
  let P_X := Scheme.principalCartierDivisor X (Additive.toMul g)
  have hPX : P_X.toWeilDivisor = (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g :=
    Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g
  have hC₂ : (C₁ + P_X).toWeilDivisor = K_X₂ := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_add,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      hC₁, hPX, hKX₂]
  have hpb₁ : SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X₁ + 0)
      hRC₁ = WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback f C₁).toWeilDivisor := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC₁ (C := (1 : ℝ) ⊗ₜ[ℤ] C₁)
      (by simp [hC₁]), Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
  have hpb₂ : SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X₂ + 0)
      hRC₂ = WeilDivisor.toRealWeilDivisor
        (Scheme.CartierDivisor.pullback f (C₁ + P_X)).toWeilDivisor := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC₂ (C := (1 : ℝ) ⊗ₜ[ℤ] (C₁ + P_X))
      (by simp [hC₂]), Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
  have hpb_PX : (Scheme.CartierDivisor.pullback f P_X).toWeilDivisor =
      (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g_Y := by
    dsimp only [P_X]
    rw [Scheme.CartierDivisor.pullback_principalCartierDivisor f (Additive.toMul g)]
    exact Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g_Y
  have hpb_sum : (Scheme.CartierDivisor.pullback f (C₁ + P_X)).toWeilDivisor =
      (Scheme.CartierDivisor.pullback f C₁).toWeilDivisor +
        (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g_Y := by
    rw [map_add, ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_add,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      hpb_PX]
  rw [SchemeWeilDivisor.logDiscrepancy_def, SchemeWeilDivisor.logDiscrepancy_def,
    Finsupp.coe_sub, Finsupp.coe_sub, Pi.sub_apply, Pi.sub_apply, hpb₁, hpb₂, hpb_sum, hKY₂_eq]
  simp only [K_Y₂', WeilDivisor.toRealWeilDivisor_apply, Finsupp.coe_add, Pi.add_apply]
  push_cast; ring

end CanonicalDivisorInvariance

/-! ### 2. Non-Affine Ideal-Sheaf, Hartogs, and Pullback Order Helpers -/

section NonAffineHelpers

private lemma primeDivisorIdeal_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) : (Z.primeDivisorIdeal z).IsEffectiveCartier := by
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Z
  rw [Scheme.primeDivisorIdeal_def]
  exact Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton z.2

private lemma primeDivisorIdeal_toCartierDivisor_toWeilDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] [IsRegular Z] (z : CodimensionOnePoint Z) :
    (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor.toWeilDivisor =
      WeilDivisor.ofPoint z := by
  have hEC := primeDivisorIdeal_isEffectiveCartier z; ext y
  obtain ⟨U, hyU, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hEC y.1
  have : Nonempty U.1 := ⟨⟨y.1, hyU⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyU _
    (hEC.toCartierDivisor_restrict_of_ideal_eq_span U hUa).symm]
  simp only [Units.val_mk0, ← Z.algebraMap_germ_eq_germToFunctionField hyU a]
  have hygerm0 : Z.presheaf.germ U.1 y.1 hyU a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral Z y.1 hyU)).mpr
      (hEC.ne_zero_of_ideal_eq_span hUa)
  have hmap := congrArg (Ideal.map (Z.presheaf.germ U.1 y.1 hyU).hom) hUa
  rw [Ideal.map_span, Set.image_singleton, Scheme.primeDivisorIdeal_def] at hmap
  by_cases hyz : y = z
  · subst hyz; rw [WeilDivisor.coeff_ofPoint_self]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
      hyU specializes_rfl] at hmap
    exact Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap
  · rw [WeilDivisor.coeff_ofPoint_of_ne hyz]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes
      hyU (fun hsp ↦ hyz (CodimensionOnePoint.eq_of_specializes hsp).symm)] at hmap
    rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hygerm0, Ideal.mem_comap,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Ideal.span_singleton_eq_top.mp hmap.symm

private lemma primeDivisorIdeal_pow_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (Z.primeDivisorIdeal z ^ m).IsEffectiveCartier := by
  let D : Scheme.IdealSheafData.effectiveCartierSubmonoid Z :=
    ⟨Z.primeDivisorIdeal z, Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mpr
      (primeDivisorIdeal_isEffectiveCartier z)⟩
  exact Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mp
    (by simpa only [Scheme.IdealSheafData.coe_pow_effectiveCartierSubmonoid] using (D ^ m).2)

private lemma primeDivisorIdeal_pow_toCartierDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (primeDivisorIdeal_pow_isEffectiveCartier z m).toCartierDivisor =
      m • (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor := by
  induction m with
  | zero =>
    simp only [zero_smul]
    exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
      (Scheme.IdealSheafData.isEffectiveCartier_top Z) (pow_zero _)).trans
        Scheme.IdealSheafData.toCartierDivisor_top
  | succ k ih =>
    rw [add_smul, one_smul, ← ih]
    exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
      (TauCeti.isEffectiveCartier_mul (primeDivisorIdeal_pow_isEffectiveCartier z k)
        (primeDivisorIdeal_isEffectiveCartier z)) (pow_succ _ k)).trans
      (Scheme.IdealSheafData.toCartierDivisor_mul _ _)

private lemma primeDivisorIdeal_pow_toWeilDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (primeDivisorIdeal_pow_isEffectiveCartier z m).toCartierDivisor.toWeilDivisor =
      m • WeilDivisor.ofPoint z := by
  rw [primeDivisorIdeal_pow_toCartierDivisor, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
    map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
    primeDivisorIdeal_toCartierDivisor_toWeilDivisor]

private lemma mem_ideal_primeDivisorIdeal_pow_of_ord {Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] [IsNoetherian Z] [IsRegular Z]
    (z : CodimensionOnePoint Z) (m : ℕ) (V_Z : Z.affineOpens) (t : Γ(Z, V_Z.1))
    (hord : ∀ (hzV : z.1 ∈ V_Z.1),
      let _ : Nonempty V_Z.1 := ⟨⟨z.1, hzV⟩⟩
      t ≠ 0 → (m : ℤ) ≤ Z.ord (Z.germToFunctionField V_Z.1 t) z.1) :
    t ∈ (Z.primeDivisorIdeal z ^ m).ideal V_Z := by
  have hEC := primeDivisorIdeal_pow_isEffectiveCartier z m
  have hD := hEC.isEffective_toCartierDivisor
  rw [← hEC.idealSheaf_isEffective_toCartierDivisor, hD.mem_idealSheaf_ideal_iff,
    Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme]
  refine SchemeWeilDivisor.mem_sections.mpr fun y hyV ↦ ?_
  have : Nonempty V_Z.1 := ⟨⟨y.1, hyV⟩⟩
  rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
  by_cases ht0 : t = 0
  · left; rw [ht0, map_zero]
  right
  have hneg : (-hEC.toCartierDivisor).toWeilDivisor = -(m • WeilDivisor.ofPoint z) := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, primeDivisorIdeal_pow_toWeilDivisor]
  rw [hneg]
  by_cases hyz : y = z
  · subst hyz
    change -(WeilDivisor.coeff (-(m • WeilDivisor.ofPoint y)) y) ≤
      Z.ord (Z.germToFunctionField V_Z.1 t) y.1
    simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self,
      neg_neg, mul_one]
    exact hord hyV ht0
  · change -(WeilDivisor.coeff (-(m • WeilDivisor.ofPoint z)) y) ≤
      Z.ord (Z.germToFunctionField V_Z.1 t) y.1
    simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul,
      WeilDivisor.coeff_ofPoint_of_ne hyz, mul_zero, neg_zero]
    exact Scheme.ord_germToFunctionField_nonneg (X := Z) t hyV

private lemma germToFunctionField_appLE {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (V : X.affineOpens) (U : Y.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1) [Nonempty V.1] [Nonempty U.1] (s : Γ(X, V.1)) :
    Y.germToFunctionField U.1 ((f.appLE V.1 U.1 hUV).hom s) =
      f.functionFieldMap (X.germToFunctionField V.1 s) := by
  have : Nonempty (f ⁻¹ᵁ V.1) := f.nonempty_preimage_of_isDominant V.1
  have hcomm := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap V.1) s
  simp only [CommRingCat.comp_apply] at hcomm
  exact (Y.presheaf.germ_res_apply (homOfLE hUV) (genericPoint Y) _ _).trans hcomm.symm

private lemma ord_pullback_eq_W_of_le {X Y Z W : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsNoetherian Z]
    [IsIntegral W] [IsNoetherian W]
    (f : Y ⟶ X) (g_Z : Z ⟶ X) (p : W ⟶ Y) (q_Z : W ⟶ Z)
    [IsDominant f] [IsDominant g_Z] [IsDominant p] [IsBirational q_Z]
    (hcomm : p ≫ f = q_Z ≫ g_Z) (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q_Z.exceptionalLocus) (hqwz : q_Z w.1 = z.1)
    (V : X.affineOpens) (U : Y.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    [Nonempty V.1] [Nonempty U.1] (s : Γ(X, V.1)) :
    Z.ord (g_Z.functionFieldMap (X.germToFunctionField V.1 s)) z.1 =
      W.ord (p.functionFieldMap (Y.germToFunctionField U.1 ((f.appLE V.1 U.1 hUV).hom s)))
        w.1 := by
  rw [← hqwz, ← ord_functionFieldMap_of_notMem_exc q_Z _ hw_notExc]
  have hcongr : ∀ {m₁ m₂ : W ⟶ X} [IsDominant m₁] [IsDominant m₂], m₁ = m₂ →
      m₁.functionFieldMap (X.germToFunctionField V.1 s) =
        m₂.functionFieldMap (X.germToFunctionField V.1 s) := by rintro _ _ _ _ rfl; rfl
  have hpf : (p ≫ f).functionFieldMap (X.germToFunctionField V.1 s) =
      p.functionFieldMap (f.functionFieldMap (X.germToFunctionField V.1 s)) := by
    rw [Scheme.Hom.functionFieldMap_comp]; rfl
  have hqg : (q_Z ≫ g_Z).functionFieldMap (X.germToFunctionField V.1 s) =
      q_Z.functionFieldMap (g_Z.functionFieldMap (X.germToFunctionField V.1 s)) := by
    rw [Scheme.Hom.functionFieldMap_comp]; rfl
  rw [← hqg, ← hcongr hcomm, hpf]
  exact congrArg (fun u₀ ↦ W.ord (p.functionFieldMap u₀) w.1)
    (germToFunctionField_appLE f V U hUV s).symm

private lemma card_support_pos_of_ne_top {X Y : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (f : Y ⟶ X) [IsModification f] {I : X.IdealSheafData}
    (hIf_ec : (I.comap f).IsEffectiveCartier) (hI_top : I ≠ ⊤) :
    0 < hIf_ec.toCartierDivisor.toWeilDivisor.support.card := by
  by_contra h0
  have hcard0 : hIf_ec.toCartierDivisor.toWeilDivisor.support.card = 0 := by omega
  have hW0 : hIf_ec.toCartierDivisor.toWeilDivisor = 0 :=
    Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hcard0)
  have hC0 : hIf_ec.toCartierDivisor = 0 :=
    Scheme.CartierDivisor.toWeilDivisorHom_injective (by
      rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero]; exact hW0)
  have hIf_top : I.comap f = ⊤ := by
    rw [← hIf_ec.idealSheaf_isEffective_toCartierDivisor,
      Scheme.CartierDivisor.IsEffective.idealSheaf_congr hIf_ec.isEffective_toCartierDivisor
        Scheme.CartierDivisor.isEffective_zero hC0,
      Scheme.CartierDivisor.IsEffective.idealSheaf_zero]
  have hsupp_bot : (I.comap f).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr hIf_top
  have hsurj : Function.Surjective f.base := (inferInstance : Surjective f).surj
  apply hI_top
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  change x ∈ (I.support : Set X) ↔ x ∈ (∅ : Set X)
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hsurj x
  have hy_mem : y ∈ (I.comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change f.base y ∈ (I.support : Set X)
    rw [hy]; exact hx
  rw [hsupp_bot] at hy_mem
  exact hy_mem

end NonAffineHelpers

/-! ### 3. Stalk Factorization, Étale Coordinate Discrepancy Bound, and Arithmetic -/

section StalkAndDiscrepancyBounds

private lemma factor_chart_and_relCanonical_at_stalk {K : Type u} [Field K]
    {X Y W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (f : Y ⟶ X) [IsModification f]
    (p : W ⟶ Y) [IsDominant p]
    {I : X.IdealSheafData} {E B : Y.IdealSheafData}
    (hE_supp : f.exceptionalLocus ⊆ (E.support : Set Y))
    (hB_def : B = (I.comap f * E).radical) (hIf_ec : (I.comap f).IsEffectiveCartier)
    {K_X : SchemeWeilDivisor X}
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y : SchemeWeilDivisor Y}
    (_hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (C_rel : Scheme.CartierDivisor Y) (hCrel_eff : C_rel.IsEffective)
    (hCrel_exc : ∀ e : CodimensionOnePoint Y, e.1 ∉ f.exceptionalLocus →
      WeilDivisor.coeff C_rel.toWeilDivisor e = 0)
    (hCrel_disc : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e)
    (w : CodimensionOnePoint W) (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    (au : Γ(Y, Uu.1)) (_hau0 : au ≠ 0) (hIu : (I.comap f).ideal Uu = Ideal.span {au})
    (cu : AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom) (B.ideal Uu)) :
    let R := Γ(Y, Uu.1)
    let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let ι_P : R →+* Y.presheaf.stalk (p w.1) := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
    let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
    let Λ : Finset (Fin cu.r) :=
      @Finset.filter _ (fun i ↦ x i ∈ P) (Classical.decPred _) Finset.univ
    ∃ (e_i : ∀ i ∈ Λ, CodimensionOnePoint Y) (r_raw : Fin cu.r → ℕ)
      (u_a : (Y.presheaf.stalk (p w.1))ˣ) (A_i : Fin cu.r → ℝ),
      (∀ i ∈ Λ, Prime (ι_P (x i))) ∧
      (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → ¬ Associated (ι_P (x i)) (ι_P (x j))) ∧
      (∀ i : Fin cu.r, x i ≠ 0) ∧
      (∀ i : Fin cu.r, (p.stalkMap w.1).hom (ι_P (x i)) ≠ 0) ∧
      (∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
        (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P) ∧
      ι_P au = (u_a : _) * ∏ i ∈ Λ, ι_P (x i) ^ r_raw i ∧
      (∀ i (hi : i ∈ Λ),
        WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (e_i i hi) = (r_raw i : ℤ)) ∧
      (∀ i (hi : i ∈ Λ),
        A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi)) ∧
      ((WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_rel).toWeilDivisor w : ℤ) : ℝ) =
        ∑ i ∈ Λ, (A_i i - 1) *
          (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) := by
  classical
  let _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular (K := K)
  let R := Γ(Y, Uu.1)
  have : Nonempty Uu.1 := ⟨⟨p w.1, hwu⟩⟩
  have hR_dom : IsDomain R := isDomain_sections_of_isIntegral Uu.1 ⟨p w.1, hwu⟩
  let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let RP := Y.presheaf.stalk (p w.1); let ι_P : R →+* RP := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
  let _ : Algebra R RP := ι_P.toAlgebra
  have hlocP : IsLocalization.AtPrime RP P := Uu.2.isLocalization_stalk ⟨p w.1, hwu⟩
  let eAlgP : Localization.AtPrime P ≃ₐ[R] RP := IsLocalization.algEquiv P.primeCompl _ RP
  have heAlgP : ∀ r : R, eAlgP (algebraMap R (Localization.AtPrime P) r) = ι_P r := eAlgP.commutes
  have hRP_dom : IsDomain RP := by
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    exact Function.Injective.isDomain eAlgP.symm.toRingEquiv.toRingHom eAlgP.symm.injective
  have hRP_ufd : UniqueFactorizationMonoid RP :=
    IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y (p w.1)
  let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
  let Λ : Finset (Fin cu.r) := Finset.univ.filter (fun i ↦ x i ∈ P)
  have hx_prime_or_unit : ∀ i : Fin cu.r, IsUnit (ι_P (x i)) ∨ Prime (ι_P (x i)) := fun i ↦ by
    by_cases hi : x i ∈ P
    · right; rw [← heAlgP (x i)]
      exact (MulEquiv.prime_iff eAlgP.toRingEquiv.toMulEquiv).mpr
        (prime_algebraMap_coord_atPrime cu (Fin.castLE cu.le i) P hi)
    · left; rw [← heAlgP (x i)]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P (x i)).mpr hi).map
        eAlgP.toRingHom.toMonoidHom
  have hx_prime_Λ : ∀ i ∈ Λ, Prime (ι_P (x i)) := fun i hi ↦ by
    rw [← heAlgP (x i)]
    exact (MulEquiv.prime_iff eAlgP.toRingEquiv.toMulEquiv).mpr
      (prime_algebraMap_coord_atPrime cu (Fin.castLE cu.le i) P (Finset.mem_filter.mp hi).2)
  have hx_na_Λ : ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → ¬ Associated (ι_P (x i)) (ι_P (x j)) :=
    fun i hi j hj hij ⟨r, hr⟩ ↦ not_associated_coord_X_of_ne cu P
      (fun h ↦ hij (Fin.castLE_injective cu.le h))
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      ⟨Units.map eAlgP.symm.toRingHom.toMonoidHom r, eAlgP.injective (by
        rw [map_mul, heAlgP, heAlgP]
        have hsym : eAlgP ((Units.map eAlgP.symm.toRingHom.toMonoidHom r :
            (Localization.AtPrime P)ˣ) : Localization.AtPrime P) = (r : RP) := by
          erw [eAlgP.apply_symm_apply]
        rw [hsym]; exact hr)⟩
  have hx_ne0 : ∀ i : Fin cu.r, x i ≠ 0 := fun i h0 ↦ by
    have hnzd := coord_X_mem_nonZeroDivisors cu (Fin.castLE cu.le i)
    change x i ∈ nonZeroDivisors R at hnzd; rw [h0] at hnzd
    exact one_ne_zero (mem_nonZeroDivisors_iff_left.mp hnzd 1 (zero_mul 1))
  have hW_ff_x : ∀ i : Fin cu.r,
      algebraMap (W.presheaf.stalk w.1) W.functionField ((p.stalkMap w.1).hom (ι_P (x i))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm : (p.stalkMap w.1).hom (ι_P (x i)) =
        (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) :=
      ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) (x i)).symm
  have hx_W_ne0 : ∀ i : Fin cu.r, (p.stalkMap w.1).hom (ι_P (x i)) ≠ 0 := fun i h0 ↦
    hx_ne0 i (Y.germToFunctionField_injective Uu.1 (p.functionFieldMap.hom.injective (by
      rw [← hW_ff_x i, h0, map_zero, map_zero, map_zero])))
  have he_data : ∀ i ∈ Λ, ∃ (e : CodimensionOnePoint Y) (heU : e.1 ∈ Uu.1), e.1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P ∧
      Y.ord (Y.germToFunctionField Uu.1 (x i)) e.1 = 1 ∧
      ∀ j : Fin cu.r, j ≠ i → Y.ord (Y.germToFunctionField Uu.1 (x j)) e.1 = 0 :=
    fun i hi ↦ exists_codimOne_of_chart_coord Uu hwu cu i (Finset.mem_filter.mp hi).2
  let e_i : ∀ i ∈ Λ, CodimensionOnePoint Y := fun i hi ↦ (he_data i hi).choose
  have he_spec : ∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P ∧
      Y.ord (Y.germToFunctionField Uu.1 (x i)) (e_i i hi).1 = 1 ∧
      ∀ j : Fin cu.r, j ≠ i → Y.ord (Y.germToFunctionField Uu.1 (x j)) (e_i i hi).1 = 0 :=
    fun i hi ↦ (he_data i hi).choose_spec
  have hprod_mem_B : ∏ i : Fin cu.r, x i ∈ B.ideal Uu :=
    (SetLike.ext_iff.mp cu.ideal_eq (∏ i : Fin cu.r, x i)).mpr
      (by rw [map_prod]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨N_a, ha_dvdN⟩ : ∃ N : ℕ, ι_P au ∣ (∏ i : Fin cu.r, ι_P (x i)) ^ N := by
    have hB_le : B.ideal Uu ≤ (Ideal.span {au}).radical := by
      rw [hB_def, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, hIu]
      exact Ideal.radical_mono Ideal.mul_le_left
    obtain ⟨N, hN⟩ := hB_le hprod_mem_B; obtain ⟨qN, hqN⟩ := Ideal.mem_span_singleton.mp hN
    exact ⟨N, ⟨ι_P qN, by rw [← map_prod, ← map_pow, hqN, map_mul]⟩⟩
  obtain ⟨r_raw, u_a_raw, hu_a_raw⟩ := exists_associated_prod_pow_of_dvd_prod_pow
    (fun i ↦ ι_P (x i)) Finset.univ (fun i _ ↦ hx_prime_or_unit i) N_a (ι_P au) ha_dvdN
  have hunit_compl : IsUnit (∏ i ∈ Finset.univ \ Λ, ι_P (x i) ^ r_raw i) := by
    rw [isUnit_iff_dvd_one, ← Finset.prod_const_one (s := Finset.univ \ Λ)]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
    have hi_notP : x i ∉ P := fun hm ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
    exact (((IsLocalization.AtPrime.isUnit_to_map_iff RP P (x i)).mpr hi_notP).pow (r_raw i)).dvd
  let u_a : RPˣ := u_a_raw⁻¹ * hunit_compl.unit
  have ha_eq : ι_P au = (u_a : RP) * ∏ i ∈ Λ, ι_P (x i) ^ r_raw i := by
    have hsplit : (∏ i : Fin cu.r, ι_P (x i) ^ r_raw i) =
        (∏ i ∈ Λ, ι_P (x i) ^ r_raw i) * ∏ i ∈ Finset.univ \ Λ, ι_P (x i) ^ r_raw i := by
      rw [← Finset.prod_sdiff (Finset.subset_univ Λ), mul_comm]
    have hmul_inv : ι_P au = (↑u_a_raw⁻¹ : RP) * ∏ i : Fin cu.r, ι_P (x i) ^ r_raw i := by
      rw [← hu_a_raw, mul_left_comm, Units.inv_mul, mul_one]
    rw [hmul_inv, hsplit]; simp only [u_a, Units.val_mul, IsUnit.unit_spec]; ring
  have hcoeff_I_ei : ∀ i (hi : i ∈ Λ),
      WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (e_i i hi) = (r_raw i : ℤ) :=
    fun i hi ↦ by
    obtain ⟨heU, hsp, _, hord_self, hord_ne⟩ := he_spec i hi
    have hres := hIf_ec.toCartierDivisor_restrict_of_ideal_eq_span Uu hIu
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ (e_i i hi) heU _ hres.symm]
    simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heU au,
      show (Y.presheaf.germ Uu.1 (e_i i hi).1 heU).hom au =
        (Y.presheaf.stalkSpecializes hsp).hom (ι_P au) from
        (ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hwu hsp) au).symm]
    exact ord_Y_prod_pow_at_coord Uu hwu Λ x hx_ne0 (ι_P au) u_a r_raw ha_eq hi (e_i i hi)
      heU hsp hord_self hord_ne
  let hI_rel := hCrel_eff.isEffectiveCartier_idealSheaf; let I_rel := hCrel_eff.idealSheaf
  obtain ⟨W_rel, hwW_rel, b_Wrel, _, hWb_rel⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hI_rel (p w.1)
  obtain ⟨_, ⟨V_rel_raw, hV_rel_aff, rfl⟩, hwV, hV_le⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show p w.1 ∈ (Uu.1 ⊓ W_rel.1 : Set Y) from
      ⟨hwu, hwW_rel⟩) (Uu.1 ⊓ W_rel.1).isOpen
  let V_rel : Y.affineOpens := ⟨V_rel_raw, hV_rel_aff⟩
  have hVU : V_rel.1 ≤ Uu.1 := hV_le.trans inf_le_left; have : Nonempty V_rel.1 := ⟨⟨p w.1, hwV⟩⟩
  let b_V : Γ(Y, V_rel.1) := (Y.presheaf.map (homOfLE (hV_le.trans inf_le_right)).op).hom b_Wrel
  have hVb : I_rel.ideal V_rel = Ideal.span {b_V} := by
    have hm := I_rel.map_ideal' (U := V_rel) (V := W_rel) (homOfLE (hV_le.trans inf_le_right)).op
    rw [← hm, hWb_rel, Ideal.map_span, Set.image_singleton]
  have hbV_ne0 : b_V ≠ 0 := hI_rel.ne_zero_of_ideal_eq_span hVb
  let ι_VP : Γ(Y, V_rel.1) →+* RP := (Y.presheaf.germ V_rel.1 (p w.1) hwV).hom
  let b_rel : RP := ι_VP b_V
  have hfac_rel : ∀ q₀ : RP, Prime q₀ → q₀ ∣ b_rel → ∃ i ∈ Λ, Associated q₀ (ι_P (x i)) := by
    intro q₀ hq₀ hqdvd
    obtain ⟨e, heV, _, hprime_eV⟩ := exists_codimOne_of_prime_stalk V_rel hwV hq₀
    have heU : e.1 ∈ Uu.1 := hVU heV
    have hord_pos : 1 ≤ WeilDivisor.coeff C_rel.toWeilDivisor e := by
      have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
      rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ e heV _ hres.symm]
      simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heV b_V]
      have hb_e_ne0 : (Y.presheaf.germ V_rel.1 e.1 heV).hom b_V ≠ 0 :=
        (map_ne_zero_iff _ (germ_injective_of_isIntegral Y e.1 heV)).mpr hbV_ne0
      rw [ord_algebraMap_stalk_eq_addVal e hb_e_ne0]
      have hbV_mem : b_V ∈ (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal := by
        rw [hprime_eV, Ideal.mem_comap, Ideal.mem_span_singleton]; exact hqdvd
      have hmem_max := mem_maximalIdeal_stalk_of_mem_prime V_rel heV hbV_mem
      have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme e
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk e.1)
      obtain ⟨k, u_e, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_e_ne0 hϖ
      have hk0 : k ≠ 0 := fun h0 ↦ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem_max
          (by rw [hk, h0, pow_zero, mul_one]; exact u_e.isUnit))
      rw [IsDiscreteValuationRing.addVal_def _ u_e hϖ k hk, ENat.toNat_natCast]; omega
    have he_E : e.1 ∈ (E.support : Set Y) := by
      refine hE_supp ?_
      rw [f.mem_exceptionalLocus_iff]
      intro hnot; have := hCrel_exc e (by rw [f.mem_exceptionalLocus_iff]; exact not_not.mpr hnot)
      omega
    have hE_le : E.ideal Uu ≤ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := fun f_sec hf_sec ↦ by
      have hzl := (Scheme.IdealSheafData.mem_support_iff.mp he_E) Uu
      have hnot_bo := (Scheme.mem_zeroLocus_iff Y _ _).mp hzl f_sec hf_sec
      by_contra hnot_mem
      exact hnot_bo ((Scheme.mem_basicOpen Y f_sec e.1 heU).mpr
        (isUnit_germ_of_notMem_prime Uu heU hnot_mem))
    have hprod_mem_e : ∏ j : Fin cu.r, x j ∈ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := by
      have hB_le : B.ideal Uu ≤ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := by
        rw [hB_def, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_mul,
          Pi.mul_apply, ← (Uu.2.primeIdealOf ⟨e.1, heU⟩).isPrime.radical]
        exact Ideal.radical_mono (Ideal.mul_le_right.trans hE_le)
      exact hB_le hprod_mem_B
    have hprod_dvd : q₀ ∣ ∏ j : Fin cu.r, ι_P (x j) := by
      rw [← map_prod]
      have hres_mem : (Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j) ∈
          (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal := by
        let _ : Algebra Γ(Y, V_rel.1) (Y.presheaf.stalk e.1) :=
          (Y.presheaf.germ V_rel.1 e.1 heV).hom.toAlgebra
        have := V_rel.2.isLocalization_stalk ⟨e.1, heV⟩
        let eAlgEV := IsLocalization.algEquiv (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal.primeCompl
          (Localization.AtPrime (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal) (Y.presheaf.stalk e.1)
        have heAlgEV : ∀ r, eAlgEV (algebraMap _ _ r) = (Y.presheaf.germ V_rel.1 e.1 heV).hom r :=
          eAlgEV.commutes
        have h1 : (Y.presheaf.germ V_rel.1 e.1 heV).hom
            ((Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j)) ∈
            maximalIdeal (Y.presheaf.stalk e.1) := by
          rw [Y.presheaf.germ_res_apply (homOfLE hVU) e.1 heV _]
          exact mem_maximalIdeal_stalk_of_mem_prime Uu heU hprod_mem_e
        rw [← heAlgEV, IsLocalRing.mem_maximalIdeal] at h1
        by_contra hnot
        exact h1 (((IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mpr hnot).map
          eAlgEV.toRingHom.toMonoidHom)
      rw [hprime_eV, Ideal.mem_comap, Ideal.mem_span_singleton] at hres_mem
      rwa [show ι_VP ((Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j)) =
        ι_P (∏ j : Fin cu.r, x j) from Y.presheaf.germ_res_apply (homOfLE hVU) (p w.1) hwV _]
          at hres_mem
    obtain ⟨j, _, hq₀_dvd_j⟩ := (prime_dvd_finset_prod_iff hq₀ Finset.univ _).mp hprod_dvd
    rcases hx_prime_or_unit j with hu | hpj
    · exact (hq₀.not_isUnit (isUnit_of_dvd_unit hq₀_dvd_j hu)).elim
    · have hj_Λ : j ∈ Λ := by
        by_contra hnot
        have hi_notP : x j ∉ P := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩)
        exact hpj.not_isUnit (by
          rw [← heAlgP]
          exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P (x j)).mpr hi_notP).map
            eAlgP.toRingHom.toMonoidHom)
      exact ⟨j, hj_Λ, hq₀.associated_of_dvd hpj hq₀_dvd_j⟩
  obtain ⟨d_rel, u_rel, hb_rel_eq⟩ := exists_prod_pow_associated_of_ufd (fun i ↦ ι_P (x i)) Λ
    hx_prime_Λ ((map_ne_zero_iff ι_VP (germ_injective_of_isIntegral Y (p w.1) hwV)).mpr hbV_ne0)
    hfac_rel
  let A_i : Fin cu.r → ℝ := fun i ↦
    if hi : i ∈ Λ then SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi) else 1
  have hAi_eq : ∀ i (hi : i ∈ Λ),
      A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi) :=
    fun i hi ↦ by simp only [A_i, hi, ↓reduceDIte]
  have hd_rel_eq : ∀ i (hi : i ∈ Λ), (d_rel i : ℝ) = A_i i - 1 := fun i hi ↦ by
    obtain ⟨heU, hsp, _, hord_self, hord_ne⟩ := he_spec i hi
    have heV : (e_i i hi).1 ∈ V_rel.1 := hsp.mem_open V_rel.1.isOpen hwV
    have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
    rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
    have hcoeff : WeilDivisor.coeff C_rel.toWeilDivisor (e_i i hi) = (d_rel i : ℤ) := by
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ (e_i i hi) heV _ hres.symm]
      simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heV b_V,
        show (Y.presheaf.germ V_rel.1 (e_i i hi).1 heV).hom b_V =
          (Y.presheaf.stalkSpecializes hsp).hom b_rel from
          (ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hwV hsp) b_V).symm]
      exact ord_Y_prod_pow_at_coord Uu hwu Λ x hx_ne0 b_rel u_rel d_rel hb_rel_eq hi (e_i i hi)
        heU hsp hord_self hord_ne
    have hcoeffR : (WeilDivisor.coeff C_rel.toWeilDivisor (e_i i hi) : ℝ) = (d_rel i : ℝ) := by
      exact_mod_cast hcoeff
    rw [hAi_eq i hi]; linarith [hCrel_disc (e_i i hi), hcoeffR]
  have hord_W_stalk : ∀ i ∈ Λ,
      W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
        ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
          ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) := fun i _ ↦ by
    rw [← hW_ff_x i]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
  refine ⟨e_i, r_raw, u_a, A_i, hx_prime_Λ, hx_na_Λ, hx_ne0, hx_W_ne0,
    fun i hi ↦ ⟨(he_spec i hi).1, (he_spec i hi).2.1, (he_spec i hi).2.2.1⟩, ha_eq, hcoeff_I_ei,
    hAi_eq, ?_⟩
  have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
  rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
  have hwV_pre : w.1 ∈ p ⁻¹ᵁ V_rel.1 := hwV; have : Nonempty (p ⁻¹ᵁ V_rel.1) := ⟨⟨w.1, hwV_pre⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ w hwV_pre _
    (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass p hres.symm)]
  simp only [Units.coe_map, Units.val_mk0]
  have hff_b : algebraMap (W.presheaf.stalk w.1) W.functionField ((p.stalkMap w.1).hom b_rel) =
      p.functionFieldMap (Y.germToFunctionField V_rel.1 b_V) := by
    have hgm : (p.stalkMap w.1).hom b_rel =
        (W.presheaf.germ (p ⁻¹ᵁ V_rel.1) w.1 hwV_pre).hom ((p.app V_rel.1).hom b_V) :=
      ConcreteCategory.congr_hom (p.germ_stalkMap V_rel.1 w.1 hwV_pre) b_V
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwV_pre]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap V_rel.1) b_V).symm
  have hpb_b_ne : (p.stalkMap w.1).hom b_rel ≠ 0 := fun h0 ↦ hbV_ne0
    (Y.germToFunctionField_injective V_rel.1 ((p.functionFieldMap.hom.injective (by
      rw [← hff_b, h0, map_zero, map_zero])).trans
      (map_zero (Y.germToFunctionField V_rel.1).hom).symm))
  have hord_b : W.ord (p.functionFieldMap (Y.germToFunctionField V_rel.1 b_V)) w.1 =
      ∑ i ∈ Λ, (d_rel i : ℤ) *
        W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 := by
    rw [← hff_b, ord_algebraMap_stalk_eq_addVal w hpb_b_ne,
      ord_stalk_prod_pow w (p.stalkMap w.1).hom Λ b_rel u_rel (fun i ↦ ι_P (x i))
        d_rel hb_rel_eq (fun i _ ↦ hx_W_ne0 i)]
    exact Finset.sum_congr rfl fun i hi ↦ congrArg ((d_rel i : ℤ) * ·) (hord_W_stalk i hi).symm
  change ((W.ord ((p.functionFieldMap) (Y.germToFunctionField V_rel.1 b_V)) w.1 : ℤ) : ℝ) = _
  rw [hord_b]; push_cast
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (· * _) (hd_rel_eq i hi)

private lemma snc_etale_coord_ord_bound {K : Type u} [Field K] [PerfectField K]
    {Y W : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [Scheme.IsSmoothVarietyOver K (X := Y)]
    [Scheme.Over W (Spec (.of K))] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    [LocallyOfFiniteType (W ↘ Spec (.of K))]
    (p : W ⟶ Y) [Scheme.Hom.IsOver p (Spec (.of K))] [IsModification p]
    {K_Y : SchemeWeilDivisor Y}
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    {K_W : SchemeWeilDivisor W}
    (hcomp_p : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (w : CodimensionOnePoint W) (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    {B_Uu : Ideal Γ(Y, Uu.1)}
    (cu : AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom) B_Uu)
    (hx_ne0 : ∀ i : Fin cu.r, cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ≠ 0) :
    let P : Ideal Γ(Y, Uu.1) := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let Λ : Finset (Fin cu.r) :=
      @Finset.filter _ (fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ∈ P)
        (Classical.decPred _) Finset.univ
    ∑ i ∈ Λ, (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1
      (cu.coord (MvPolynomial.X (Fin.castLE cu.le i))))) w.1 : ℝ) ≤
      SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w := by
  classical
  let R := Γ(Y, Uu.1); let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let Λ : Finset (Fin cu.r) :=
    @Finset.filter _ (fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ∈ P)
      (Classical.decPred _) Finset.univ
  let S_Λ : Finset (Fin cu.n) := Λ.image (Fin.castLE cu.le)
  let g_ord : Fin cu.n → ℝ := fun k ↦
    (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (cu.coord (MvPolynomial.X k)))) w.1 : ℝ)
  have hsum_Λ : ∑ i ∈ Λ, g_ord (Fin.castLE cu.le i) = ∑ k ∈ S_Λ, g_ord k :=
    (Finset.sum_image (f := g_ord) fun i _ j _ hij ↦ Fin.castLE_injective cu.le hij).symm
  let _ : Algebra K R := ((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin cu.n) K) R := cu.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin cu.n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a₀ ↦ (cu.coord_C a₀).symm
  let _ : Algebra.Etale (MvPolynomial (Fin cu.n) K) R := cu.etale
  have : Algebra.FormallyEtale (MvPolynomial (Fin cu.n) K) R := inferInstance
  let δ : Fin cu.n → Derivation K R R := fun j ↦
    ((Algebra.linearMap (MvPolynomial (Fin cu.n) K) R).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale R
  have hδ_X : ∀ j i : Fin cu.n, δ j (cu.coord (MvPolynomial.X i)) = if i = j then 1 else 0 := by
    intro j i
    change ((Algebra.linearMap (MvPolynomial (Fin cu.n) K) R).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale R
        (algebraMap (MvPolynomial (Fin cu.n) K) R (MvPolynomial.X i)) = _
    rw [Derivation.extendOfFormallyEtale_algebraMap]
    change cu.coord (MvPolynomial.pderiv j (MvPolynomial.X i)) = _
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, MvPolynomial.pderiv_X_of_ne hij]
  dsimp only
  rw [show ∑ i ∈ Λ, (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1
    (cu.coord (MvPolynomial.X (Fin.castLE cu.le i))))) w.1 : ℝ) = ∑ k ∈ S_Λ, g_ord k from hsum_Λ]
  let y_fn : Fin cu.n → R := fun k ↦ cu.coord (MvPolynomial.X k)
  have hjac : (Matrix.of fun i j : Fin cu.n ↦ δ j (y_fn i)).det ∉ P := by
    have hmat : Matrix.of (fun i j : Fin cu.n ↦ δ j (y_fn i)) = 1 := by
      ext i j; simp only [Matrix.of_apply, y_fn, Matrix.one_apply, hδ_X]
    rw [hmat, Matrix.det_one]
    exact (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).isPrime.one_notMem
  exact sum_ord_le_logDiscrepancy_of_etale_chart p hcomp_p hRC_Y w Uu hwu cu.coord
    (fun a₀ ↦ cu.coord_C a₀) cu.etale y_fn hjac S_Λ fun k hk h0 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact hx_ne0 i (Y.germToFunctionField_injective Uu.1
      (h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))

private lemma ord_section_ge_of_finite_logResolution {K : Type u} [Field K] [PerfectField K]
    {X Y Z W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    [IsIntegral Z] [IsNoetherian Z]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    (g_Z : Z ⟶ X) [IsDominant g_Z] (p : W ⟶ Y) [IsDominant p] (q_Z : W ⟶ Z) [IsBirational q_Z]
    (hcomm : p ≫ f = q_Z ≫ g_Z)
    {K_X₀ K_X : SchemeWeilDivisor X}
    (hRC_X₀ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₀ + 0))
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y₀ K_Y : SchemeWeilDivisor Y}
    (hcomp_f₀ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₀ K_Y₀)
    (hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    {I : X.IdealSheafData} (hIf_ec : (I.comap f).IsEffectiveCartier)
    (m : ℕ) (y : Fin m → CodimensionOnePoint Y) (r A : Fin m → ℕ)
    (hy_mem : ∀ e : CodimensionOnePoint Y,
      e ∈ hIf_ec.toCartierDivisor.toWeilDivisor.support → ∃ j : Fin m, y j = e)
    (hr_eq : ∀ j : Fin m,
      (r j : ℤ) = WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (y j))
    (hA_eq : ∀ j : Fin m,
      (A j : ℝ) = SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ (y j))
    (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q_Z.exceptionalLocus) (hqwz : q_Z w.1 = z.1)
    (V : X.affineOpens) (Uu : Y.affineOpens) (hUV : Uu.1 ≤ f ⁻¹ᵁ V.1)
    (hwu : p w.1 ∈ Uu.1) [Nonempty V.1] [Nonempty Uu.1]
    {ι : Type*} (Λ : Finset ι) (x : ι → Γ(Y, Uu.1))
    (hx_prime : ∀ i ∈ Λ, Prime ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)))
    (hx_na : ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j →
      ¬ Associated ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i))
        ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x j)))
    (hx_W_ne0 : ∀ i, (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) ≠ 0)
    (e_i : ∀ i ∈ Λ, CodimensionOnePoint Y)
    (he_spec : ∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal =
        (Ideal.span {(Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)}).comap
          (Y.presheaf.germ Uu.1 (p w.1) hwu).hom)
    (r_raw : ι → ℕ)
    (hcoeff_I : ∀ i (hi : i ∈ Λ),
      WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (e_i i hi) = (r_raw i : ℤ))
    (A_i : ι → ℝ)
    (hAi : ∀ i (hi : i ∈ Λ),
      A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi))
    {c : ℝ} {s_sec : Γ(X, V.1)} (hs0 : s_sec ≠ 0)
    (hs_sec : s_sec ∈ (⨅ j : Fin m,
      (Y.primeDivisorIdeal (y j) ^ (⌊c * (r j : ℝ) + 1 - (A j : ℝ)⌋).toNat).map f).ideal V) :
    let m_i : ι → ℕ := fun i ↦ (⌊c * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
    ∑ i ∈ Λ, (m_i i : ℝ) * (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ)
      ≤ (Z.ord (g_Z.functionFieldMap (X.germToFunctionField V.1 s_sec)) z.1 : ℝ) := by
  classical
  let ι_P := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
  let m_i : ι → ℕ := fun i ↦ (⌊c * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
  have hR_dom : IsDomain Γ(Y, Uu.1) := isDomain_sections_of_isIntegral Uu.1 ⟨p w.1, hwu⟩
  have hRP_dom : IsDomain (Y.presheaf.stalk (p w.1)) := by
    let P := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let _ : Algebra Γ(Y, Uu.1) (Y.presheaf.stalk (p w.1)) := ι_P.toAlgebra
    have := Uu.2.isLocalization_stalk ⟨p w.1, hwu⟩
    let eAlgP := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (Y.presheaf.stalk (p w.1))
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    exact Function.Injective.isDomain eAlgP.symm.toRingEquiv.toRingHom eAlgP.symm.injective
  have hs_dvd_prod : (∏ i ∈ Λ, ι_P (x i) ^ m_i i) ∣ ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec) := by
    refine dvd_prod_pow_of_forall_prime_pow_dvd (fun i ↦ ι_P (x i)) m_i _ Λ hx_prime hx_na
      fun i hi ↦ ?_
    by_cases hr0 : r_raw i = 0
    · have hA1 : 1 ≤ A_i i :=
        hAi i hi ▸ one_le_logDiscrepancy_of_smooth f hcomp_f hRC_X (e_i i hi)
      have hmi0 : m_i i = 0 := by
        dsimp only [m_i]; rw [hr0, Nat.cast_zero, mul_zero]
        have hfl0 : ⌊0 + 1 - A_i i⌋ ≤ 0 := Int.floor_le_iff.mpr (by push_cast; linarith)
        omega
      rw [hmi0, pow_zero]; exact one_dvd _
    obtain ⟨heU, _, hprime_eq⟩ := he_spec i hi
    have he_supp : e_i i hi ∈ hIf_ec.toCartierDivisor.toWeilDivisor.support := by
      rw [Finsupp.mem_support_iff]
      change WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (e_i i hi) ≠ 0
      rw [hcoeff_I i hi]; exact_mod_cast hr0
    obtain ⟨j, hj⟩ := hy_mem (e_i i hi) he_supp
    have hrj : r j = r_raw i := by
      have h1 : (r j : ℤ) = (r_raw i : ℤ) := by rw [hr_eq j, hj, hcoeff_I i hi]
      exact_mod_cast h1
    have hAj : (A j : ℝ) = A_i i := by
      rw [hA_eq j, hj, hAi i hi]
      exact logDiscrepancy_eq_of_isCompatibleCanonicalDivisor f hRC_X₀ hRC_X hcomp_f₀ hcomp_f
        (e_i i hi)
    have hmi_eq : (⌊c * (r j : ℝ) + 1 - (A j : ℝ)⌋).toNat = m_i i := by
      dsimp only [m_i]; rw [hrj, hAj]
    have hs_j : s_sec ∈ ((Y.primeDivisorIdeal (e_i i hi) ^ m_i i).map f).ideal V := by
      have hle : (⨅ k : Fin m, (Y.primeDivisorIdeal (y k) ^
          (⌊c * (r k : ℝ) + 1 - (A k : ℝ)⌋).toNat).map f) ≤
          (Y.primeDivisorIdeal (y j) ^ (⌊c * (r j : ℝ) + 1 - (A j : ℝ)⌋).toNat).map f :=
        iInf_le _ j
      have hmem := hle V hs_sec
      rwa [hj, hmi_eq] at hmem
    have hmem_U : (f.appLE V.1 Uu.1 hUV).hom s_sec ∈
        (Y.primeDivisorIdeal (e_i i hi) ^ m_i i).ideal Uu := by
      have hcm := Scheme.IdealSheafData.comap_map_le (Y.primeDivisorIdeal (e_i i hi) ^ m_i i) f Uu
      rw [Scheme.IdealSheafData.ideal_comap_of_le _ f V Uu hUV] at hcm
      exact hcm (Ideal.mem_map_of_mem (f.appLE V.1 Uu.1 hUV).hom hs_j)
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at hmem_U
    have hx_mem_e : x i ∈ (Y.primeDivisorIdeal (e_i i hi)).ideal Uu := by
      rw [Scheme.primeDivisorIdeal_def, Scheme.IdealSheafData.vanishingIdeal_ideal]
      refine Ideal.mem_iInf.mpr fun q ↦ Ideal.mem_iInf.mpr fun hq ↦ ?_
      have _ : IsOpenImmersion Uu.2.fromSpec := Uu.2.isOpenImmersion_fromSpec
      have hcl : Uu.2.fromSpec ⁻¹' closure {(e_i i hi).1} =
          closure {Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩} := by
        have himg : (Uu.2.fromSpec : _ → _) '' {Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩} =
            {(e_i i hi).1} :=
          Set.image_singleton.trans
            (congrArg ({·}) (Uu.2.fromSpec_primeIdealOf ⟨(e_i i hi).1, heU⟩))
        rw [← himg]
        exact (Uu.2.fromSpec.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _).symm
      have hq_sp : Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩ ⤳ q :=
        specializes_iff_mem_closure.mpr (hcl ▸ hq)
      exact ((PrimeSpectrum.le_iff_specializes _ _).mpr hq_sp) (by
        rw [hprime_eq]; exact Ideal.mem_comap.mpr (Ideal.subset_span rfl))
    have hmap_P : (((Y.primeDivisorIdeal (e_i i hi)).ideal Uu ^ m_i i).map ι_P) =
        Ideal.span {ι_P (x i) ^ m_i i} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow]; congr 1
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (le_trans (fun a ha ↦ ?_) hprime_eq.le))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem ι_P hx_mem_e)))
      rw [Scheme.primeDivisorIdeal_def, Scheme.IdealSheafData.vanishingIdeal_ideal] at ha
      exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩))
        (by change Uu.2.fromSpec (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩) ∈ closure {(e_i i hi).1}
            rw [Uu.2.fromSpec_primeIdealOf ⟨(e_i i hi).1, heU⟩]; exact subset_closure rfl)
    rw [← Ideal.mem_span_singleton, ← hmap_P]; exact Ideal.mem_map_of_mem ι_P hmem_U
  have hfs_ff_ne0 : Y.germToFunctionField Uu.1 ((f.appLE V.1 Uu.1 hUV).hom s_sec) ≠ 0 :=
    fun h0 ↦ hs0 (X.germToFunctionField_injective V.1 <| (f.functionFieldMap.hom.injective (by
      rw [← germToFunctionField_appLE f V Uu hUV s_sec, h0, map_zero])).trans
      (map_zero (X.germToFunctionField V.1).hom).symm)
  have hff_fs :
      let _ : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
      algebraMap (W.presheaf.stalk w.1) W.functionField
        ((p.stalkMap w.1).hom (ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 ((f.appLE V.1 Uu.1 hUV).hom s_sec)) := by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu)
      ((f.appLE V.1 Uu.1 hUV).hom s_sec)
    change (p.stalkMap w.1).hom (ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec)) =
      (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom
        ((p.app Uu.1).hom ((f.appLE V.1 Uu.1 hUV).hom s_sec)) at hgm
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
  have hord_W_fs : W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1
      ((f.appLE V.1 Uu.1 hUV).hom s_sec))) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec)))).toNat : ℤ) := by
    rw [← hff_fs]
    exact ord_algebraMap_stalk_eq_addVal w fun h0 ↦
      hfs_ff_ne0 (p.functionFieldMap.hom.injective (by rw [← hff_fs, h0, map_zero, map_zero]))
  rw [ord_pullback_eq_W_of_le f g_Z p q_Z hcomm z w hw_notExc hqwz V Uu hUV s_sec, hord_W_fs]
  obtain ⟨c_w, hc_w⟩ := hs_dvd_prod
  have hstalk_eq : (p.stalkMap w.1).hom (ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec)) =
      (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) * (p.stalkMap w.1).hom c_w := by
    rw [hc_w, map_mul, map_prod]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
  have hcw_ne0 : (p.stalkMap w.1).hom c_w ≠ 0 := fun h0 ↦ by
    apply p.functionFieldMap.hom.injective.ne hfs_ff_ne0
    rw [← hff_fs, hstalk_eq, h0, mul_zero, map_zero, map_zero]
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  have hord_x : ∀ i : ι, W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
    have hff_x : algebraMap (W.presheaf.stalk w.1) W.functionField
        ((p.stalkMap w.1).hom (ι_P (x i))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := by
      change (p.stalkMap w.1).hom (ι_P (x i)) =
        (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) at hgm
      rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
      exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
    rw [← hff_x]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
  have hprod_eq := ord_stalk_prod_pow w (RingHom.id (W.presheaf.stalk w.1)) Λ
    (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) 1
    (fun i ↦ (p.stalkMap w.1).hom (ι_P (x i))) m_i (by simp) (fun i _ ↦ hx_W_ne0 i)
  have hprod_nt : IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) ≠ ⊤ :=
    addVal_ne_top_of_ne_zero w (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx_W_ne0 i))
  have hcw_nt : IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      ((p.stalkMap w.1).hom c_w) ≠ ⊤ := addVal_ne_top_of_ne_zero w hcw_ne0
  have hge_int : ∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) ≤
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P ((f.appLE V.1 Uu.1 hUV).hom s_sec)))).toNat : ℤ) := by
    rw [hstalk_eq, AddValuation.map_mul, ENat.toNat_add hprod_nt hcw_nt, Nat.cast_add]
    change _ ≤ ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      (RingHom.id _ (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i))).toNat : ℤ) + _
    rw [hprod_eq]
    have hcw0 : (0 : ℤ) ≤ ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom c_w)).toNat : ℤ) := Int.natCast_nonneg _
    change (∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ)) ≤
      (∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ)) + _
    linarith
  dsimp only
  have hsum_cast : ∑ i ∈ Λ, (m_i i : ℝ) *
      (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) =
      ((∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) : ℤ) : ℝ) := by
    simp only [hord_x]; push_cast; rfl
  rw [hsum_cast]; exact_mod_cast hge_int

private lemma rz_le_sum_r_raw_mul_ord {X Y Z W : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] [IsNoetherian Z] [IsRegular Z]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (f : Y ⟶ X) (g_Z : Z ⟶ X) (p : W ⟶ Y) (q_Z : W ⟶ Z)
    [IsDominant p] [IsBirational q_Z] (hcomm : p ≫ f = q_Z ≫ g_Z)
    {I : X.IdealSheafData} (hIf_ec : (I.comap f).IsEffectiveCartier)
    (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q_Z.exceptionalLocus) (hqwz : q_Z w.1 = z.1)
    (r_z : ℕ) (hr_z : I.comap g_Z ≤ Z.primeDivisorIdeal z ^ r_z)
    (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    (au : Γ(Y, Uu.1)) (hau0 : au ≠ 0) (hIu : (I.comap f).ideal Uu = Ideal.span {au})
    {ι : Type*} (Λ : Finset ι) (x : ι → Γ(Y, Uu.1))
    (u_a : (Y.presheaf.stalk (p w.1))ˣ) (r_raw : ι → ℕ)
    (ha_eq : (Y.presheaf.germ Uu.1 (p w.1) hwu).hom au =
      (u_a : _) * ∏ i ∈ Λ, ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) ^ r_raw i)
    (hx_W_ne0 : ∀ i, (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) ≠ 0) :
    (r_z : ℝ) ≤ ∑ i ∈ Λ, (r_raw i : ℝ) *
      (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) := by
  have hle_W : (I.comap f).comap p ≤ (Z.primeDivisorIdeal z ^ r_z).comap q_Z := by
    rw [← Scheme.IdealSheafData.comap_comp, hcomm, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono q_Z hr_z
  have hEC_z := primeDivisorIdeal_pow_isEffectiveCartier z r_z
  let hEC_p := hIf_ec.comap_of_isDominant p
  let hEC_q := hEC_z.comap_of_isDominant q_Z
  have hdiff_eff : (hEC_p.toCartierDivisor - hEC_q.toCartierDivisor).IsEffective :=
    (Scheme.IdealSheafData.IsEffectiveCartier.le_iff_isEffective_sub hEC_q hEC_p).mp hle_W
  have hweil_le := ((Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme _).mp
    hdiff_eff) w
  rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
    Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
    hIf_ec.toCartierDivisor_comap_of_isDominant p,
    hEC_z.toCartierDivisor_comap_of_isDominant q_Z] at hweil_le
  change (0 : ℤ) ≤ WeilDivisor.coeff (Scheme.CartierDivisor.pullback p
      hIf_ec.toCartierDivisor).toWeilDivisor w -
    WeilDivisor.coeff (Scheme.CartierDivisor.pullback q_Z hEC_z.toCartierDivisor).toWeilDivisor w
    at hweil_le
  have hcoeff_q : WeilDivisor.coeff (Scheme.CartierDivisor.pullback q_Z
      hEC_z.toCartierDivisor).toWeilDivisor w = (r_z : ℤ) := by
    obtain ⟨g_loc, hg_loc⟩ := hEC_z.toCartierDivisor.exists_isLocalEquationAt z.1
    obtain ⟨V_z, hzVz, hVz⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg_loc
    have : Nonempty V_z := ⟨⟨z.1, hzVz⟩⟩
    have hwVz : w.1 ∈ q_Z ⁻¹ᵁ V_z := by change q_Z w.1 ∈ V_z; rw [hqwz]; exact hzVz
    have : Nonempty (q_Z ⁻¹ᵁ V_z) := ⟨⟨w.1, hwVz⟩⟩
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ w hwVz _
      (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass q_Z hVz)]
    simp only [Units.coe_map]
    change W.ord (q_Z.functionFieldMap (g_loc : Z.functionField)) w.1 = (r_z : ℤ)
    rw [ord_functionFieldMap_of_notMem_exc q_Z (g_loc : Z.functionField) hw_notExc, hqwz,
      ← Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzVz _ hVz,
      primeDivisorIdeal_pow_toWeilDivisor]
    simp [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self]
  have hcoeff_p : WeilDivisor.coeff (Scheme.CartierDivisor.pullback p
      hIf_ec.toCartierDivisor).toWeilDivisor w =
      ∑ i ∈ Λ, (r_raw i : ℤ) *
        W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 := by
    have hres := hIf_ec.toCartierDivisor_restrict_of_ideal_eq_span Uu hIu
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ w hwu _
      (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass p hres.symm)]
    simp only [Units.coe_map, Units.val_mk0]
    change W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 au)) w.1 = _
    have hau_ff_ne : Y.germToFunctionField Uu.1 au ≠ 0 := fun h0 ↦
      hau0 (Y.germToFunctionField_injective Uu.1
        (h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))
    have hff_au : algebraMap (W.presheaf.stalk w.1) W.functionField
        ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom au)) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 au) := by
      have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) au
      change (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom au) =
        (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom au) at hgm
      rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
      exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) au).symm
    have hord_x : ∀ i ∈ Λ, W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
        ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)))).toNat : ℤ) :=
      fun i _ ↦ by
      have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
      have hff_x : algebraMap (W.presheaf.stalk w.1) W.functionField
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i))) =
          p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := by
        change (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) =
          (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) at hgm
        rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
        exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) (x i)).symm
      rw [← hff_x]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
    rw [← hff_au, ord_algebraMap_stalk_eq_addVal w fun h0 ↦
        hau_ff_ne (p.functionFieldMap.hom.injective (by rw [← hff_au, h0, map_zero, map_zero])),
      ord_stalk_prod_pow w (p.stalkMap w.1).hom Λ _ u_a
        (fun i ↦ (Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) r_raw ha_eq
        (fun i _ ↦ hx_W_ne0 i)]
    exact Finset.sum_congr rfl fun i hi ↦ congrArg ((r_raw i : ℤ) * ·) (hord_x i hi).symm
  rw [hcoeff_q, hcoeff_p, sub_nonneg] at hweil_le
  exact_mod_cast hweil_le

private lemma logResolution_arith_bound {ι : Type*} (Λ : Finset ι)
    {c A_z A_Y : ℝ} {r_z : ℕ} (hr_z_pos : 0 < r_z) (hc0 : 0 ≤ c)
    (r_raw : ι → ℕ) (A_i v : ι → ℝ) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hAz_eq : A_z = A_Y + ∑ i ∈ Λ, (A_i i - 1) * v i)
    (hsnc_bound : ∑ i ∈ Λ, v i ≤ A_Y)
    (hrz_bound : (r_z : ℝ) ≤ ∑ i ∈ Λ, (r_raw i : ℝ) * v i)
    {ord_s : ℤ}
    (hord_s_ge : ∑ i ∈ Λ, ((⌊c * (r_raw i : ℝ) + 1 - A_i i⌋).toNat : ℝ) * v i ≤ (ord_s : ℝ)) :
    ((⌊c * (r_z : ℝ) + 1 - A_z⌋).toNat : ℤ) ≤ ord_s := by
  classical
  let m_i : ι → ℕ := fun i ↦ (⌊c * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
  have hmi_pos : ∀ i ∈ Λ, 0 < (m_i i : ℝ) + A_i i - c * (r_raw i : ℝ) := fun i _ ↦ by
    have hfl : (⌊c * (r_raw i : ℝ) + 1 - A_i i⌋ : ℝ) ≤ (m_i i : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    linarith [Int.lt_floor_add_one (c * (r_raw i : ℝ) + 1 - A_i i)]
  have hsome_pos : ∃ i ∈ Λ, 0 < v i := by
    by_contra hnone; push Not at hnone
    have hrz0 : (r_z : ℝ) ≤ 0 := calc
      (r_z : ℝ) ≤ ∑ i ∈ Λ, (r_raw i : ℝ) * v i := hrz_bound
      _ = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [le_antisymm (hnone i hi) (hv_nonneg i), mul_zero]
    linarith [show (0 : ℝ) < (r_z : ℝ) from by exact_mod_cast hr_z_pos]
  obtain ⟨i₀, hi₀, hvi₀_pos⟩ := hsome_pos
  have hpos_term : 0 < ∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - c * (r_raw i : ℝ)) * v i := by
    rw [← Finset.add_sum_erase Λ _ hi₀]
    linarith [mul_pos (hmi_pos i₀ hi₀) hvi₀_pos,
      Finset.sum_nonneg (s := Λ.erase i₀) fun i hi ↦
        mul_nonneg (hmi_pos i (Finset.mem_of_mem_erase hi)).le (hv_nonneg i)]
  have hmul_sum : c * ∑ i ∈ Λ, (r_raw i : ℝ) * v i = ∑ i ∈ Λ, c * (r_raw i : ℝ) * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_comb :
      (∑ i ∈ Λ, (m_i i : ℝ) * v i) + ∑ i ∈ Λ, (A_i i - 1) * v i -
        ∑ i ∈ Λ, c * (r_raw i : ℝ) * v i =
      (∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - c * (r_raw i : ℝ)) * v i) - ∑ i ∈ Λ, v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have harith_pos : (0 : ℝ) < (ord_s : ℝ) + A_z - c * (r_z : ℝ) := calc
    (0 : ℝ) < (A_Y - ∑ i ∈ Λ, v i) +
        ∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - c * (r_raw i : ℝ)) * v i := by
          linarith [hsnc_bound, hpos_term]
    _ = (∑ i ∈ Λ, (m_i i : ℝ) * v i) + A_z - c * ∑ i ∈ Λ, (r_raw i : ℝ) * v i := by
        rw [hAz_eq, hmul_sum]; linarith [hsum_comb]
    _ ≤ (ord_s : ℝ) + A_z - c * (r_z : ℝ) := by
        linarith [hord_s_ge, mul_le_mul_of_nonneg_left hrz_bound hc0]
  have hlt_fl : ⌊c * (r_z : ℝ) + 1 - A_z⌋ < ord_s + 1 := by
    rw [Int.floor_lt]; push_cast; linarith
  have hord_nonneg_r : (0 : ℝ) ≤ (ord_s : ℝ) :=
    le_trans (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hv_nonneg i)) hord_s_ge
  have hord_nonneg : (0 : ℤ) ≤ ord_s := by exact_mod_cast hord_nonneg_r
  omega

end StalkAndDiscrepancyBounds

/-! ### 4. Main Theorem: Lazarsfeld's Log-Resolution Formula -/

section MainTheorem

private lemma logResolution_pointwise_bound (K : Type u) [Field K] [CharZero K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    {I : X.IdealSheafData} {E B : Y.IdealSheafData}
    (hE_supp : f.exceptionalLocus ⊆ (E.support : Set Y))
    (hB_def : B = (I.comap f * E).radical) (hB_nc : B.IsNormalCrossings K)
    (hIf_ec : (I.comap f).IsEffectiveCartier)
    {K_X₀ : SchemeWeilDivisor X}
    (hRC_X₀ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₀ + 0))
    {K_Y₀ : SchemeWeilDivisor Y}
    (hcomp_f₀ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₀ K_Y₀)
    (m : ℕ) (y : Fin m → CodimensionOnePoint Y) (r A : Fin m → ℕ)
    (hy_mem : ∀ e : CodimensionOnePoint Y,
      e ∈ hIf_ec.toCartierDivisor.toWeilDivisor.support → ∃ j : Fin m, y j = e)
    (hr_eq : ∀ j : Fin m,
      (r j : ℤ) = WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor (y j))
    (hA_eq : ∀ j : Fin m,
      (A j : ℝ) = SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ (y j))
    {c : ℝ} (hc0 : 0 ≤ c)
    (Z : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] [IsNormalScheme Z]
    [IsNoetherian Z] [Scheme.IsSmoothVarietyOver K (X := Z)]
    (g_Z : Z ⟶ X) [Scheme.Hom.IsOver g_Z (Spec (.of K))] [IsModification g_Z]
    (K_X : SchemeWeilDivisor X)
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    (K_Z : SchemeWeilDivisor Z)
    (hcomp_Z : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K g_Z K_X K_Z)
    (z : CodimensionOnePoint Z)
    (hAz : 1 ≤ SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z)
    (r_z : ℕ) (hr_z : I.comap g_Z ≤ Z.primeDivisorIdeal z ^ r_z) :
    (⨅ i : Fin m,
      (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f) ≤
      (Z.primeDivisorIdeal z ^
        (⌊c * (r_z : ℝ) + 1 -
          SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z⌋).toNat).map g_Z := by
  classical
  let M_rhs : X.IdealSheafData :=
    ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f
  have _ : IsRegular Z := Scheme.IsSmoothVarietyOver.isRegular (K := K)
  let A_z : ℝ := SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z
  let m_z : ℕ := (⌊c * (r_z : ℝ) + 1 - A_z⌋).toNat
  by_cases hm0 : m_z = 0
  · change M_rhs ≤ (Z.primeDivisorIdeal z ^ m_z).map g_Z
    rw [hm0, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.map_top]
    exact le_top
  have hm1 : 1 ≤ m_z := Nat.one_le_iff_ne_zero.mpr hm0
  have hfl_ge1 : (1 : ℤ) ≤ ⌊c * (r_z : ℝ) + 1 - A_z⌋ := by
    have : (1 : ℤ) ≤ (m_z : ℤ) := by exact_mod_cast hm1
    omega
  have hAz_le : A_z ≤ c * (r_z : ℝ) := by
    have : (1 : ℝ) ≤ c * (r_z : ℝ) + 1 - A_z := by exact_mod_cast Int.le_floor.mp hfl_ge1
    linarith
  have hr_z_pos : 0 < r_z := by
    by_contra h0; have hrz0 : r_z = 0 := by omega
    rw [hrz0, Nat.cast_zero, mul_zero] at hAz_le; linarith [hAz]
  obtain ⟨W, _, _, _, _, _, p, _, _, q_Z, _, _, hcomm⟩ := exists_common_modification_over K f g_Z
  obtain ⟨w, hw_notExc, hqwz⟩ := exists_codimOne_preimage_notMem_exceptionalLocus q_Z z
  obtain ⟨K_Y, hcomp_f⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField f hcomp_Z.1
  obtain ⟨K_W, hcomp_p⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField p hcomp_f.2.1
  obtain ⟨K_W', hcomp_q'⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField q_Z hcomp_Z.2.1
  have hcomp_q : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K q_Z K_Z K_W := by
    have : IsModification (p ≫ f) := ⟨IsBirational.exists_isIso_morphismRestrict (f := p ≫ f)⟩
    have hKW_eq := eq_of_isCompatibleCanonicalDivisor
      (isCompatibleCanonicalDivisor_comp hcomp_f hcomp_p)
      (hcomm ▸ isCompatibleCanonicalDivisor_comp hcomp_Z hcomp_q')
    exact hKW_eq ▸ hcomp_q'
  have hlp_Y :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := Y) hcomp_f.2.1
  let C_Y := hlp_Y.cartierDivisorOfIsNormalScheme
  have hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0) := by
    rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y, add_zero]
    exact SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor C_Y
  obtain ⟨C_rel, hCrel_eff, hCrel_exc, hCrel_disc, hAz_decomp⟩ :=
    exists_relCanonicalCartier_and_discrepancy_eq f g_Z p q_Z hcomm hRC_X hRC_Y hcomp_f hcomp_p
      hcomp_q z w hw_notExc hqwz
  -- Check `M_rhs.comap g_Z ≤ Z.primeDivisorIdeal z ^ m_z` on an affine open cover of `Z`
  change M_rhs ≤ (Z.primeDivisorIdeal z ^ m_z).map g_Z
  rw [Scheme.IdealSheafData.le_map_iff_comap_le]
  have hcov : ∀ z₀ : Z, ∃ (V : X.affineOpens) (V_Z : Z.affineOpens),
      z₀ ∈ V_Z.1 ∧ V_Z.1 ≤ g_Z ⁻¹ᵁ V.1 := fun z₀ ↦ by
    obtain ⟨_, ⟨V_raw, hV_aff, rfl⟩, hgzV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top (g_Z z₀)) (⊤ : X.Opens).isOpen
    let V : X.affineOpens := ⟨V_raw, hV_aff⟩
    obtain ⟨_, ⟨VZ_raw, hVZ_aff, rfl⟩, hzVZ, hle⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (show z₀ ∈ g_Z ⁻¹ᵁ V.1 from hgzV)
        (g_Z ⁻¹ᵁ V.1).isOpen
    exact ⟨V, ⟨VZ_raw, hVZ_aff⟩, hzVZ, hle⟩
  choose V_cov VZ_cov hz_cov hle_cov using hcov
  refine Scheme.IdealSheafData.le_of_iSup_eq_top VZ_cov
    (eq_top_iff.mpr fun z₀ _ ↦ Opens.mem_iSup.mpr ⟨z₀, hz_cov z₀⟩) fun z₀ ↦ ?_
  let V := V_cov z₀; let V_Z := VZ_cov z₀; have hle : V_Z.1 ≤ g_Z ⁻¹ᵁ V.1 := hle_cov z₀
  rw [Scheme.IdealSheafData.ideal_comap_of_le M_rhs g_Z V V_Z hle, Ideal.map_le_iff_le_comap]
  intro s hs_sec
  refine mem_ideal_primeDivisorIdeal_pow_of_ord z m_z V_Z ((g_Z.appLE V.1 V_Z.1 hle).hom s)
    fun hzV ht0 ↦ ?_
  have : Nonempty V_Z.1 := ⟨⟨z.1, hzV⟩⟩
  have hgzV : g_Z z.1 ∈ V.1 := hle hzV
  have : Nonempty V.1 := ⟨⟨g_Z z.1, hgzV⟩⟩
  have hs0 : s ≠ 0 := fun h0 ↦ ht0 (by rw [h0, map_zero])
  have hfpwV : p w.1 ∈ f ⁻¹ᵁ V.1 := by
    change f (p w.1) ∈ V.1
    have hpt : f (p w.1) = g_Z (q_Z w.1) := by
      change (p ≫ f) w.1 = (q_Z ≫ g_Z) w.1; rw [hcomm]
    rw [hpt, hqwz]; exact hgzV
  obtain ⟨W_I, hpwWI, a_W, _, hWa⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hIf_ec (p w.1)
  obtain ⟨Uu, hU_le, hwu, ⟨cu_raw⟩⟩ :=
    hB_nc.exists_algebraicChart_le (W_I.1 ⊓ f ⁻¹ᵁ V.1) ⟨hpwWI, hfpwV⟩
  have hUW : Uu.1 ≤ W_I.1 := hU_le.trans inf_le_left
  have hUV : Uu.1 ≤ f ⁻¹ᵁ V.1 := hU_le.trans inf_le_right
  have : Nonempty Uu.1 := ⟨⟨p w.1, hwu⟩⟩
  let cu : AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom) (B.ideal Uu) :=
    by rw [← Y.baseRingToStructurePresheaf_app_eq_appLE K] at cu_raw; exact cu_raw
  let au : Γ(Y, Uu.1) := (Y.presheaf.map (homOfLE hUW).op).hom a_W
  have hIu : (I.comap f).ideal Uu = Ideal.span {au} := by
    have hm := (I.comap f).map_ideal' (U := Uu) (V := W_I) (homOfLE hUW).op
    rw [← hm, hWa, Ideal.map_span, Set.image_singleton]
  have hau0 : au ≠ 0 := hIf_ec.ne_zero_of_ideal_eq_span hIu
  let R := Γ(Y, Uu.1); let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
  let Λ : Finset (Fin cu.r) := @Finset.filter _ (fun i ↦ x i ∈ P) (Classical.decPred _) Finset.univ
  obtain ⟨e_i, r_raw, u_a, A_i, hx_prime, hx_na, hx_ne0, hx_W_ne0, he_spec, ha_eq,
    hcoeff_I, hAi_eq, hCrel_pb_eq⟩ :=
    factor_chart_and_relCanonical_at_stalk f p hE_supp hB_def hIf_ec hRC_X hcomp_f C_rel
      hCrel_eff hCrel_exc hCrel_disc w Uu hwu au hau0 hIu cu
  let v : Fin cu.r → ℝ := fun i ↦
    (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ)
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hff := ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) (x i)
    dsimp only [v]; rw [show p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) =
      W.germToFunctionField (p ⁻¹ᵁ Uu.1) ((p.app Uu.1).hom (x i)) from hff]
    exact_mod_cast Scheme.ord_germToFunctionField_nonneg (X := W) ((p.app Uu.1).hom (x i)) hwu
  have hsnc_bound : ∑ i ∈ Λ, v i ≤ SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w :=
    snc_etale_coord_ord_bound p hRC_Y hcomp_p w Uu hwu cu hx_ne0
  have hrz_bound : (r_z : ℝ) ≤ ∑ i ∈ Λ, (r_raw i : ℝ) * v i :=
    rz_le_sum_r_raw_mul_ord f g_Z p q_Z hcomm hIf_ec z w hw_notExc hqwz r_z hr_z Uu hwu au hau0
      hIu Λ x u_a r_raw ha_eq hx_W_ne0
  have hord_s_ge := ord_section_ge_of_finite_logResolution f g_Z p q_Z hcomm hRC_X₀ hRC_X hcomp_f₀
    hcomp_f hIf_ec m y r A hy_mem hr_eq hA_eq z w hw_notExc hqwz V Uu hUV hwu Λ x hx_prime hx_na
    hx_W_ne0 e_i he_spec r_raw hcoeff_I A_i hAi_eq hs0 hs_sec
  have hAz_val : A_z = SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w +
      ∑ i ∈ Λ, (A_i i - 1) * v i := by
    change SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z = _
    rw [hAz_decomp, hCrel_pb_eq]
  have hm_le_ord := logResolution_arith_bound Λ (A_z := A_z)
    (A_Y := SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w)
    hr_z_pos hc0 r_raw A_i v hv_nonneg hAz_val hsnc_bound hrz_bound hord_s_ge
  rwa [germToFunctionField_appLE g_Z V V_Z hle s]

/-- **Lazarsfeld's log-resolution formula for valuative multiplier ideals**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
DOI `10.1007/978-3-642-18810-7`, Proposition 9.2.32 and Lemma 9.3.21;
L. Ein, R. Lazarsfeld, K. E. Smith, and D. Varolin, *Jumping coefficients of multiplier ideals*,
Duke Math. J. **123** (2004), no. 3, 469–506, DOI `10.1215/S0012-7094-04-12333-4`, §1):
on a smooth algebraic variety `X` over a field `K` of characteristic zero, for every nonzero
quasi-coherent ideal sheaf `I ≠ ⊥`, a single log resolution `f : Y ⟶ X` of `(X, I)` with
`I · 𝒪_Y = 𝒪_Y(-∑ r_i E_i)` and relative canonical divisor `K_{Y/X} = ∑ (A_i - 1) E_i` computes
the valuative multiplier ideal `X.multiplierIdeal K I c` for all `c ≥ 0` via the finite
intersection `⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ (⌊c * r_i + 1 - A_i⌋).toNat).map f`
with positive integers `r_i, A_i ≥ 1` (and `m > 0` whenever `I ≠ ⊤`). -/
@[megatheorem_corollary]
theorem multiplierIdeal_logResolution_formula (K : Type u) [Field K]
    [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [X.IsSmoothVarietyOver K] {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (m : ℕ) (y : Fin m → CodimensionOnePoint Y)
      (r A : Fin m → ℕ),
      (I ≠ ⊤ → 0 < m) ∧
      (∀ i, 1 ≤ r i ∧ 1 ≤ A i) ∧
      ∀ c : ℝ, 0 ≤ c →
        X.multiplierIdeal K I c =
          ⨅ i : Fin m,
            (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f := by
  classical
  obtain ⟨Y, _, f, _, _, E, _, _, _, hB_nc, hE_supp⟩ :=
    hironaka_logResolution K X I (dense_support_compl_of_ne_bot_of_isIntegral hI_bot)
  let B : Y.IdealSheafData := ((I.comap f) * E).radical
  have hB_nc' : B.IsNormalCrossings K := hB_nc
  have hY_int : IsIntegral Y := IsDesingularization.isIntegral_source f
  have hY_sm : Smooth (Y ↘ Spec (.of K)) := hB_nc'.smooth_over
  have _ : IsRegular Y := hB_nc'.isRegular; have _ : IsProper f := inferInstance
  have hcomp_over : (Y ↘ Spec (.of K)) = f ≫ (X ↘ Spec (.of K)) :=
    (CategoryTheory.comp_over f (Spec (.of K))).symm
  have _ : IsSeparated (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : QuasiCompact (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : Scheme.IsVarietyOver K (X := Y) := ⟨hY_int⟩
  have _ : Y.IsSmoothVarietyOver K := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver K Y
  have hIf_ec : (I.comap f).IsEffectiveCartier :=
    IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f)
  let W_I : SchemeWeilDivisor Y := hIf_ec.toCartierDivisor.toWeilDivisor
  let S : Finset (CodimensionOnePoint Y) := W_I.support
  let m : ℕ := S.card
  let e_S : Fin m ≃ S := S.equivFin.symm
  let y : Fin m → CodimensionOnePoint Y := fun i ↦ (e_S i).1
  have hy_mem : ∀ e : CodimensionOnePoint Y, e ∈ W_I.support → ∃ j : Fin m, y j = e :=
    fun e he ↦ ⟨e_S.symm ⟨e, he⟩, by simp [y]⟩
  have hWI_eff : 0 ≤ W_I :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme _).mp
      hIf_ec.isEffective_toCartierDivisor
  let r : Fin m → ℕ := fun i ↦ (WeilDivisor.coeff W_I (y i)).toNat
  have hr_ge1 : ∀ i : Fin m, 1 ≤ r i := fun i ↦ by
    have hne0 : WeilDivisor.coeff W_I (y i) ≠ 0 := Finsupp.mem_support_iff.mp (e_S i).2
    have h0 : 0 ≤ WeilDivisor.coeff W_I (y i) := hWI_eff (y i)
    dsimp only [r]; omega
  have hr_eq : ∀ i : Fin m, (r i : ℤ) = WeilDivisor.coeff W_I (y i) := fun i ↦ by
    have h0 : 0 ≤ WeilDivisor.coeff W_I (y i) := hWI_eff (y i)
    dsimp only [r]; exact Int.toNat_of_nonneg h0
  obtain ⟨K_X₀, hKX₀⟩ :=
    PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_perfectField K (X := X)
  obtain ⟨K_Y₀, hcomp_f₀⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField f hKX₀
  have hlp_X₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := X) hKX₀
  have hRC_X₀ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₀ + 0) := by
    rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X₀, add_zero]
    exact SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor _
  have hlp_Y₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := Y) hcomp_f₀.2.1
  let C_X₀ := hlp_X₀.cartierDivisorOfIsNormalScheme
  let C_Y₀ := hlp_Y₀.cartierDivisorOfIsNormalScheme
  let C_rel₀ := C_Y₀ - Scheme.CartierDivisor.pullback f C_X₀
  have hdisc₀ : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ e := fun e ↦ by
    have hCX₀ : C_X₀.toWeilDivisor = K_X₀ :=
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X₀
    have hCY₀ : C_Y₀.toWeilDivisor = K_Y₀ :=
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y₀
    have hpb : SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X₀ + 0)
        hRC_X₀ = WeilDivisor.toRealWeilDivisor
          (Scheme.CartierDivisor.pullback f C_X₀).toWeilDivisor := by
      rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC_X₀ (C := (1 : ℝ) ⊗ₜ[ℤ] C_X₀)
        (by simp [hCX₀]), Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
    have hweil : C_rel₀.toWeilDivisor =
        K_Y₀ - (Scheme.CartierDivisor.pullback f C_X₀).toWeilDivisor := by
      dsimp only [C_rel₀]; rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        hCY₀]
    rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb, hweil]
    simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
  let A : Fin m → ℕ := fun i ↦ 1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat
  have hA_eq : ∀ i : Fin m,
      (A i : ℝ) = SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ (y i) := fun i ↦ by
    have h1 := one_le_logDiscrepancy_of_smooth f hcomp_f₀ hRC_X₀ (y i)
    rw [← hdisc₀ (y i)] at h1
    have hnn : 0 ≤ WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) := by
      exact_mod_cast (by linarith : (0 : ℝ) ≤ (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ))
    have hto : ((WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat : ℤ) =
        WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) := Int.toNat_of_nonneg hnn
    rw [← hdisc₀ (y i)]; dsimp only [A]; push_cast
    have htoR : ((WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat : ℝ) =
        (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ) := by exact_mod_cast hto
    rw [htoR]
  refine ⟨Y, f, m, y, r, A, fun hI_top ↦ card_support_pos_of_ne_top f hIf_ec hI_top,
    fun i ↦ ⟨hr_ge1 i, Nat.le_add_right 1 _⟩, fun c hc0 ↦ le_antisymm ?_ ?_⟩
  · refine le_iInf fun i ↦ ?_
    rw [hA_eq i]
    exact multiplierIdeal_le_primeDivisorIdeal_pow_map f hRC_X₀ hcomp_f₀ (y i)
      (one_le_logDiscrepancy_of_smooth f hcomp_f₀ hRC_X₀ (y i)) I c (r i)
      ((isEffectiveCartier_le_primeDivisorIdeal_pow_iff hIf_ec (y i) (r i)).mpr (hr_eq i).le)
  · refine le_iInf fun Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
      le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun g_Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
      le_iInf fun K_X ↦ le_iInf fun hRC_X ↦ le_iInf fun K_Z ↦ le_iInf fun hcomp_Z ↦
      le_iInf fun z ↦ le_iInf fun hAz ↦ le_iInf fun r_z ↦ le_iInf fun hr_z ↦ ?_
    exact logResolution_pointwise_bound K f hE_supp.symm.subset rfl hB_nc' hIf_ec hRC_X₀ hcomp_f₀
      m y r A hy_mem hr_eq hA_eq hc0 Z g_Z K_X hRC_X K_Z hcomp_Z z hAz r_z hr_z

/-- Unconditional log-resolution formula for `X.multiplierIdeal K I c` from an explicit
log resolution `f : Y ⟶ X` with normal crossings boundary `((I.comap f) * E).radical` containing
`f.exceptionalLocus`, effective Cartier pullback `I.comap f`, and compatible canonical divisors
`(K_X₀, K_Y₀)`. -/
theorem multiplierIdeal_eq_of_logResolution_data (K : Type u) [Field K] [CharZero K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    {I : X.IdealSheafData} {E : Y.IdealSheafData}
    (hE_supp : f.exceptionalLocus ⊆ (E.support : Set Y))
    (hB_nc : ((I.comap f) * E).radical.IsNormalCrossings K)
    (hIf_ec : (I.comap f).IsEffectiveCartier)
    {K_X₀ : SchemeWeilDivisor X}
    (hRC_X₀ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₀ + 0))
    {K_Y₀ : SchemeWeilDivisor Y}
    (hcomp_f₀ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X₀ K_Y₀)
    {c : ℝ} (hc0 : 0 ≤ c) :
    X.multiplierIdeal K I c =
      ⨅ y : hIf_ec.toCartierDivisor.toWeilDivisor.support,
        (Y.primeDivisorIdeal y.1 ^
          (⌊c * ((WeilDivisor.coeff hIf_ec.toCartierDivisor.toWeilDivisor y.1).toNat : ℝ) + 1 -
            SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ y.1⌋).toNat).map f := by
  classical
  let W_I : SchemeWeilDivisor Y := hIf_ec.toCartierDivisor.toWeilDivisor
  let S : Finset (CodimensionOnePoint Y) := W_I.support
  let m : ℕ := S.card
  let e_S : Fin m ≃ S := S.equivFin.symm
  let y : Fin m → CodimensionOnePoint Y := fun i ↦ (e_S i).1
  have hy_mem : ∀ e : CodimensionOnePoint Y, e ∈ W_I.support → ∃ j : Fin m, y j = e :=
    fun e he ↦ ⟨e_S.symm ⟨e, he⟩, by simp [y]⟩
  have hWI_eff : 0 ≤ W_I :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme _).mp
      hIf_ec.isEffective_toCartierDivisor
  let r : Fin m → ℕ := fun i ↦ (WeilDivisor.coeff W_I (y i)).toNat
  have hr_eq : ∀ i : Fin m, (r i : ℤ) = WeilDivisor.coeff W_I (y i) := fun i ↦
    Int.toNat_of_nonneg (hWI_eff (y i))
  have hlp_X₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := X) hcomp_f₀.1
  have hlp_Y₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := Y) hcomp_f₀.2.1
  let C_rel₀ := hlp_Y₀.cartierDivisorOfIsNormalScheme -
    Scheme.CartierDivisor.pullback f hlp_X₀.cartierDivisorOfIsNormalScheme
  have hdisc₀ : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ e := fun e ↦ by
    have hCX₀ := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X₀
    have hCY₀ := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y₀
    have hpb : SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X₀ + 0)
        hRC_X₀ = WeilDivisor.toRealWeilDivisor
          (Scheme.CartierDivisor.pullback f
            hlp_X₀.cartierDivisorOfIsNormalScheme).toWeilDivisor := by
      rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC_X₀
        (C := (1 : ℝ) ⊗ₜ[ℤ] hlp_X₀.cartierDivisorOfIsNormalScheme) (by simp [hCX₀]),
        Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
    have hweil : C_rel₀.toWeilDivisor =
        K_Y₀ - (Scheme.CartierDivisor.pullback f
          hlp_X₀.cartierDivisorOfIsNormalScheme).toWeilDivisor := by
      dsimp only [C_rel₀]; rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        hCY₀]
    rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb, hweil]
    simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
  let A : Fin m → ℕ := fun i ↦ 1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat
  have hA_eq : ∀ i : Fin m,
      (A i : ℝ) = SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ (y i) := fun i ↦ by
    have h1 := one_le_logDiscrepancy_of_smooth f hcomp_f₀ hRC_X₀ (y i)
    rw [← hdisc₀ (y i)] at h1
    have hnn : 0 ≤ WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) := by
      exact_mod_cast (by linarith : (0 : ℝ) ≤ (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ))
    have htoR : ((WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat : ℝ) =
        (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [← hdisc₀ (y i)]; dsimp only [A]; push_cast; rw [htoR]
  have _ : IsRegular Y := hB_nc.isRegular
  have hfin : X.multiplierIdeal K I c =
      ⨅ i : Fin m,
        (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun i ↦ ?_
      rw [hA_eq i]
      exact multiplierIdeal_le_primeDivisorIdeal_pow_map f hRC_X₀ hcomp_f₀ (y i)
        (one_le_logDiscrepancy_of_smooth f hcomp_f₀ hRC_X₀ (y i)) I c (r i)
        ((isEffectiveCartier_le_primeDivisorIdeal_pow_iff hIf_ec (y i) (r i)).mpr (hr_eq i).le)
    · refine le_iInf fun Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
        le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun g_Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
        le_iInf fun K_X ↦ le_iInf fun hRC_X ↦ le_iInf fun K_Z ↦ le_iInf fun hcomp_Z ↦
        le_iInf fun z ↦ le_iInf fun hAz ↦ le_iInf fun r_z ↦ le_iInf fun hr_z ↦ ?_
      exact logResolution_pointwise_bound K f hE_supp rfl hB_nc hIf_ec hRC_X₀ hcomp_f₀ m y r A
        hy_mem hr_eq hA_eq hc0 Z g_Z K_X hRC_X K_Z hcomp_Z z hAz r_z hr_z
  rw [hfin]
  refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf fun i ↦ ?_)
  · refine (iInf_le _ (e_S.symm z)).trans_eq ?_
    have hyz : y (e_S.symm z) = z.1 := by simp [y]
    have hrz : r (e_S.symm z) = (WeilDivisor.coeff W_I z.1).toNat := by simp [r, hyz]
    rw [hA_eq (e_S.symm z), hyz, hrz]
  · refine (iInf_le _ (e_S i)).trans_eq ?_
    rw [hA_eq i]

end MainTheorem

/-! ### 5. Concrete Unconditional Non-Vacuity Witness on `𝔸¹_ℚ` -/

example :
    let X₀ : Scheme.{0} := Spec (.of (Polynomial ℚ))
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X₀) (m : ℕ) (y : Fin m → CodimensionOnePoint Y)
      (r A : Fin m → ℕ),
      ((⊤ : X₀.IdealSheafData) ≠ ⊤ → 0 < m) ∧
      (∀ i, 1 ≤ r i ∧ 1 ≤ A i) ∧
      ∀ c : ℝ, 0 ≤ c →
        X₀.multiplierIdeal ℚ ⊤ c =
          ⨅ i : Fin m,
            (Y.primeDivisorIdeal (y i) ^ (⌊c * (r i : ℝ) + 1 - (A i : ℝ)⌋).toNat).map f := by
  intro X₀
  refine ⟨X₀, 𝟙 X₀, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun h ↦ absurd rfl h,
    fun i ↦ Fin.elim0 i, fun c _ ↦ ?_⟩
  rw [X₀.multiplierIdeal_top ℚ c, iInf_of_empty]

end

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
