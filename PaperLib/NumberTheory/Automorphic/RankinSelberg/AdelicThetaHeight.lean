/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSchwartzPoisson
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.MellinContinuation

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Adelic Punctured Vector Theta Series, Matrix Height, and Rapid Norm Decay

For a number field `F`, `n : ℕ`, and `Φ : AdelicFactorizedVec F n`, this module builds
`ideleClassHaar`, the punctured theta series `vecTheta`, the global matrix height `adelicGLNorm`
and quotient height `automorphicQuotientHeight`, and uniform rapid norm decay of `vecTheta`:

1. **Idele-class Haar measure and punctured vector theta series**: `posRealOfIoi`,
   `ideleClassSplitHomeo`, `ideleClassSplitEquiv`, `ideleClassHaar`, translation and inversion
   invariance, nullity of `{‖c‖ = 1}`, `vecThetaIdele`, `vecTheta`, mirabolic unfolding,
   `(GL_n(F), Z_n(𝔸_F))`-equivariance, and `vecTheta_functional_eq`.
2. **Canonical adelic matrix height and uniform rapid theta decay**: `archGLNorm`,
   `localFinGLNorm`, `finGLNorm`, `adelicGLNorm`, `automorphicQuotientHeight`, height symmetries,
   `exists_norm_vecTheta_le_adelicGLNorm_pow`, and `continuous_vecTheta`.
-/

public noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module NumberField
  NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
  PaperLib.GodementJacquet.MellinContinuation
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise Real SchwartzMap
  nonZeroDivisors NumberField.AdeleRing NumberField.AdelicTheta.Global

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealATH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexATH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Idele-Class Haar Measure and Punctured Vector Theta Series -/

section IdeleClassHaarAndVecTheta

/-- Conversion from `x : Set.Ioi (0 : ℝ)` to a positive real unit `ℝ≥0ˣ`. -/
def posRealOfIoi (x : Set.Ioi (0 : ℝ)) : ℝ≥0ˣ where
  val := ⟨x.1, x.2.le⟩
  inv := ⟨x.1⁻¹, inv_nonneg.mpr x.2.le⟩
  val_inv := NNReal.eq (mul_inv_cancel₀ x.2.ne')
  inv_val := NNReal.eq (inv_mul_cancel₀ x.2.ne')

/-- Coercion of `posRealOfIoi x` back to `ℝ` recovers `x.1`. -/
@[simp]
theorem coe_posRealOfIoi (x : Set.Ioi (0 : ℝ)) : ((posRealOfIoi x : ℝ≥0) : ℝ) = x.1 := by
  unfold posRealOfIoi
  rfl

private lemma posRealOfIoi_eq_of_coe {x : Set.Ioi (0 : ℝ)} {u : ℝ≥0ˣ}
    (h : x.1 = ((u : ℝ≥0) : ℝ)) : posRealOfIoi x = u := by
  unfold posRealOfIoi
  exact Units.ext (NNReal.eq h)

private lemma continuous_posRealOfIoi : Continuous posRealOfIoi :=
  Units.continuous_iff.mpr
    ⟨continuous_subtype_val.subtype_mk _,
      (continuous_subtype_val.inv₀ fun x ↦ x.2.ne').subtype_mk _⟩

/-- Homeomorphism `C_F¹ × ℝ_{>0} ≃ₜ C_F` induced by `radialIdeleClassSection F`. -/
def ideleClassSplitHomeo (F : Type*) [Field F] [NumberField F] :
    IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ) ≃ₜ IdeleClassGroup (𝓞 F) F where
  toFun p := p.1.1 * radialIdeleClassSection F (posRealOfIoi p.2)
  invFun c := (ideleClassNormOneProj F c,
    ⟨((ideleClassNorm c : ℝ≥0) : ℝ), Set.mem_Ioi.mpr (coe_ideleClassNorm_pos c)⟩)
  left_inv p := by
    rcases p with ⟨h, x⟩
    have hnorm : ideleClassNorm (h.1 * radialIdeleClassSection F (posRealOfIoi x)) =
        posRealOfIoi x := by
      rw [map_mul, IdeleClassGroup.mem_normOne_iff.mp h.2, one_mul,
        ideleClassNorm_radialIdeleClassSection]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · apply Subtype.ext
      dsimp only
      rw [map_mul, Subgroup.coe_mul, coe_ideleClassNormOneProj,
        ModulatedLCAGroup.coe_kerProdEquiv_fst, ideleClassModulated_norm,
        IdeleClassGroup.mem_normOne_iff.mp h.2, map_one, inv_one,
        mul_one (M := IdeleClassGroup (𝓞 F) F),
        coe_ideleClassNormOneProj, ModulatedLCAGroup.coe_kerProdEquiv_fst,
        ideleClassModulated_norm, ideleClassNorm_radialIdeleClassSection,
        ideleClassModulated_sectionHom,
        mul_inv_cancel (G := IdeleClassGroup (𝓞 F) F),
        mul_one (M := IdeleClassGroup (𝓞 F) F)]
    · dsimp only
      rw [hnorm, coe_posRealOfIoi]
  right_inv c := by
    dsimp only
    rw [posRealOfIoi_eq_of_coe (u := ideleClassNorm c) rfl, coe_ideleClassNormOneProj,
      ModulatedLCAGroup.coe_kerProdEquiv_fst, ideleClassModulated_norm,
      ideleClassModulated_sectionHom,
      inv_mul_cancel_right (G := IdeleClassGroup (𝓞 F) F)]
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((radialIdeleClassSection F).continuous.comp (continuous_posRealOfIoi.comp continuous_snd))
  continuous_invFun :=
    (ideleClassNormOneProj F).continuous.prodMk
      ((NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)).subtype_mk
        _)

/-- Measurable splitting equivalence `C_F¹ × ℝ_{>0} ≃ᵐ C_F`. -/
def ideleClassSplitEquiv (F : Type*) [Field F] [NumberField F] :
    IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ) ≃ᵐ IdeleClassGroup (𝓞 F) F :=
  (ideleClassSplitHomeo F).toMeasurableEquiv

/-- Product Haar measure on `IdeleClassGroup (𝓞 F) F` induced by `μ₁` on `C_F¹` and
`mulHaarPos` (`dx / x`) on `Set.Ioi (0 : ℝ)`. -/
def ideleClassHaar (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) : Measure (IdeleClassGroup (𝓞 F) F) :=
  Measure.map (ideleClassSplitEquiv F) (μ₁.prod mulHaarPos)

/-- Definitional formula for `ideleClassHaar F μ₁`. -/
theorem ideleClassHaar_def (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) :
    ideleClassHaar F μ₁ = Measure.map (ideleClassSplitEquiv F) (μ₁.prod mulHaarPos) := by rfl

/-- `ideleClassSplitEquiv F` is measure-preserving from `μ₁.prod mulHaarPos` to
`ideleClassHaar F μ₁`. -/
theorem measurePreserving_ideleClassSplitEquiv (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) :
    MeasurePreserving (ideleClassSplitEquiv F) (μ₁.prod mulHaarPos) (ideleClassHaar F μ₁) :=
  ⟨(ideleClassSplitEquiv F).measurable, rfl⟩

/-- Norm-one projection of `ideleClassSplitEquiv F p` recovers `p.1`. -/
@[simp]
theorem ideleClassNormOneProj_splitEquiv (F : Type*) [Field F] [NumberField F]
    (p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ)) :
    ideleClassNormOneProj F (ideleClassSplitEquiv F p) = p.1 := by
  have hl := congrArg Prod.fst ((ideleClassSplitHomeo F).left_inv p)
  unfold ideleClassSplitEquiv ideleClassSplitHomeo at hl ⊢
  exact hl

/-- Real idele-class norm of `ideleClassSplitEquiv F p` equals the radial coordinate `p.2.1`. -/
@[simp]
theorem ideleClassNorm_splitEquiv (F : Type*) [Field F] [NumberField F]
    (p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ)) :
    ((ideleClassNorm (ideleClassSplitEquiv F p) : ℝ≥0) : ℝ) = p.2.1 := by
  have heq : ideleClassSplitEquiv F p = p.1.1 * radialIdeleClassSection F (posRealOfIoi p.2) := by
    unfold ideleClassSplitEquiv ideleClassSplitHomeo
    rfl
  rw [heq, map_mul, IdeleClassGroup.mem_normOne_iff.mp p.1.2, one_mul,
    ideleClassNorm_radialIdeleClassSection, coe_posRealOfIoi]

private def mulLeftIoi {r : ℝ} (hr : 0 < r) : Set.Ioi (0 : ℝ) ≃ᵐ Set.Ioi (0 : ℝ) where
  toFun x := ⟨r * x.1, Set.mem_Ioi.mpr (mul_pos hr x.2)⟩
  invFun y := ⟨r⁻¹ * y.1, Set.mem_Ioi.mpr (mul_pos (inv_pos.mpr hr) y.2)⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ hr.ne' x.1)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ hr.ne' y.1)
  measurable_toFun := (measurable_const.mul continuous_subtype_val.measurable).subtype_mk
  measurable_invFun := (measurable_const.mul continuous_subtype_val.measurable).subtype_mk

private lemma measurePreserving_mulLeftIoi {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (mulLeftIoi hr) mulHaarPos mulHaarPos := by
  refine ⟨(mulLeftIoi hr).measurable, ?_⟩
  have hm_def : mulHaarPos = Measure.map expMeasEquiv volume := rfl
  rw [hm_def, Measure.map_map (mulLeftIoi hr).measurable expMeasEquiv.measurable]
  have hcomp : mulLeftIoi hr ∘ expMeasEquiv = expMeasEquiv ∘ (fun u : ℝ ↦ Real.log r + u) := by
    funext u
    apply Subtype.ext
    change r * Real.exp u = Real.exp (Real.log r + u)
    rw [Real.exp_add, Real.exp_log hr]
  rw [hcomp, ← Measure.map_map expMeasEquiv.measurable (measurable_const_add _),
    (measurePreserving_add_left volume (Real.log r)).map_eq]

/-- Left multiplication by any `c₀ : IdeleClassGroup (𝓞 F) F` preserves `ideleClassHaar F μ₁`. -/
theorem measurePreserving_mul_left_ideleClassHaar (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (c₀ : IdeleClassGroup (𝓞 F) F) :
    MeasurePreserving (c₀ * ·) (ideleClassHaar F μ₁) (ideleClassHaar F μ₁) := by
  have : SigmaFinite mulHaarPos := expMeasEquiv.measurableEmbedding.sigmaFinite_map
  have hm : Measurable (c₀ * · : IdeleClassGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F) :=
    (continuous_const_mul c₀).measurable
  refine ⟨hm, ?_⟩
  let h₀ := ideleClassNormOneProj F c₀
  let r₀ : ℝ := ((ideleClassNorm c₀ : ℝ≥0) : ℝ)
  have hr₀ : 0 < r₀ := coe_ideleClassNorm_pos c₀
  let T := Prod.map (h₀ * ·) (mulLeftIoi hr₀)
  have hT_mp : MeasurePreserving T (μ₁.prod mulHaarPos) (μ₁.prod mulHaarPos) :=
    (measurePreserving_mul_left μ₁ h₀).prod (measurePreserving_mulLeftIoi hr₀)
  have hsplit_val (p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ)) :
      ideleClassSplitEquiv F p = p.1.1 * radialIdeleClassSection F (posRealOfIoi p.2) := by
    unfold ideleClassSplitEquiv ideleClassSplitHomeo
    rfl
  have hcomp : (c₀ * ·) ∘ ideleClassSplitEquiv F = ideleClassSplitEquiv F ∘ T := by
    funext ⟨h, x⟩
    simp only [Function.comp_apply, hsplit_val, T, Prod.map_apply]
    have hc₀_eq : c₀ = h₀.1 * radialIdeleClassSection F (ideleClassNorm c₀) := by
      dsimp only [h₀]
      rw [coe_ideleClassNormOneProj, ModulatedLCAGroup.coe_kerProdEquiv_fst,
        ideleClassModulated_norm, ideleClassModulated_sectionHom,
        inv_mul_cancel_right (G := IdeleClassGroup (𝓞 F) F)]
    have hrad_mul : posRealOfIoi (mulLeftIoi hr₀ x) = ideleClassNorm c₀ * posRealOfIoi x :=
      posRealOfIoi_eq_of_coe <| by
        rw [Units.val_mul, NNReal.coe_mul, coe_posRealOfIoi]
        rfl
    rw [Subgroup.coe_mul, hrad_mul, map_mul]
    conv_lhs => rw [hc₀_eq]
    rw [← mul_assoc (G := IdeleClassGroup (𝓞 F) F),
      mul_right_comm (G := IdeleClassGroup (𝓞 F) F) h₀.1
        (radialIdeleClassSection F (ideleClassNorm c₀)) h.1,
      mul_assoc (G := IdeleClassGroup (𝓞 F) F)]
  rw [ideleClassHaar, Measure.map_map hm (ideleClassSplitEquiv F).measurable, hcomp,
    ← Measure.map_map (ideleClassSplitEquiv F).measurable hT_mp.measurable, hT_mp.map_eq]

/-- Inversion `c ↦ c⁻¹` on `IdeleClassGroup (𝓞 F) F` preserves `ideleClassHaar F μ₁`. -/
theorem measurePreserving_inv_ideleClassHaar (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure] :
    MeasurePreserving Inv.inv (ideleClassHaar F μ₁) (ideleClassHaar F μ₁) := by
  have : μ₁.IsInvInvariant := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ₁
  have : SigmaFinite mulHaarPos := expMeasEquiv.measurableEmbedding.sigmaFinite_map
  have hm : Measurable (Inv.inv : IdeleClassGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F) :=
    continuous_inv.measurable
  refine ⟨hm, ?_⟩
  let T := Prod.map (Inv.inv : IdeleClassGroup.normOne F → IdeleClassGroup.normOne F) posInv
  have hT_mp : MeasurePreserving T (μ₁.prod mulHaarPos) (μ₁.prod mulHaarPos) :=
    (Measure.measurePreserving_inv μ₁).prod measurePreserving_posInv
  have hsplit_val (p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ)) :
      ideleClassSplitEquiv F p = p.1.1 * radialIdeleClassSection F (posRealOfIoi p.2) := by
    unfold ideleClassSplitEquiv ideleClassSplitHomeo
    rfl
  have hcomp : Inv.inv ∘ ideleClassSplitEquiv F = ideleClassSplitEquiv F ∘ T := by
    funext ⟨h, x⟩
    simp only [Function.comp_apply, hsplit_val, T, Prod.map_apply]
    have hinv_rad : posRealOfIoi (posInv x) = (posRealOfIoi x)⁻¹ :=
      posRealOfIoi_eq_of_coe <| by
        rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_posRealOfIoi]
        rfl
    rw [Subgroup.coe_inv, hinv_rad, map_inv,
      mul_inv_rev (G := IdeleClassGroup (𝓞 F) F),
      mul_comm (G := IdeleClassGroup (𝓞 F) F)]
  rw [ideleClassHaar, Measure.map_map hm (ideleClassSplitEquiv F).measurable, hcomp,
    ← Measure.map_map (ideleClassSplitEquiv F).measurable hT_mp.measurable, hT_mp.map_eq]

/-- The unit-norm hypersurface `{c : C_F | ‖c‖ = 1}` has `ideleClassHaar` measure zero. -/
theorem ideleClassHaar_norm_eq_one_zero (F : Type*) [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) :
    ideleClassHaar F μ₁ {c : IdeleClassGroup (𝓞 F) F |
      ((ideleClassNorm c : ℝ≥0) : ℝ) = 1} = 0 := by
  have : SigmaFinite mulHaarPos := expMeasEquiv.measurableEmbedding.sigmaFinite_map
  have hms : MeasurableSet {c : IdeleClassGroup (𝓞 F) F |
      ((ideleClassNorm c : ℝ≥0) : ℝ) = 1} :=
    measurableSet_eq_fun
      (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)).measurable
      measurable_const
  rw [ideleClassHaar, Measure.map_apply (ideleClassSplitEquiv F).measurable hms]
  have hpre : ideleClassSplitEquiv F ⁻¹'
      {c : IdeleClassGroup (𝓞 F) F | ((ideleClassNorm c : ℝ≥0) : ℝ) = 1} =
      Set.univ ×ˢ {x : Set.Ioi (0 : ℝ) | posNorm x = 1} := by
    ext ⟨h, x⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq, ideleClassNorm_splitEquiv]
    exact ⟨fun hx ↦ ⟨trivial, hx⟩, fun hx ↦ hx.2⟩
  rw [hpre, Measure.prod_prod, mulHaarPos_unit_eq_zero, mul_zero]

/-- Punctured $n$-variable vector theta series on `IdeleGroup (𝓞 F) F`:
$\Theta_\Phi^{\mathrm{id}}(g, a) = \sum_{\xi \in F^n \setminus \{0\}} \Phi(a \cdot (\xi \, g))$. -/
def vecThetaIdele {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (a : IdeleGroup (𝓞 F) F) : ℂ :=
  ∑' ξ : {v : Fin n → F // v ≠ 0},
    Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j)

private lemma summable_norm_vecThetaIdele {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (a : IdeleGroup (𝓞 F) F) :
    Summable fun ξ : {v : Fin n → F // v ≠ 0} ↦
      ‖Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j)‖ := by
  let h : GL (Fin n) (AdeleRing (𝓞 F) F) := g * Matrix.GeneralLinearGroup.scalar (Fin n) a
  have hfun (ξ : Fin n → F) :
      Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ) g.val j) =
      glAct h Φ (ratAdelicVec F ξ) := by
    rw [glAct_apply]
    refine congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) ?_
    change _ = Matrix.vecMul _ (g.val * Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F))
    rw [← Matrix.vecMul_vecMul, vecMul_scalar_eq]
    rfl
  exact ((summable_norm_adelicFactorizedVec (glAct h Φ)).congr fun ξ ↦ by
    rw [← hfun ξ]).comp_injective Subtype.val_injective

private lemma tsum_vec_eq_zero_add_vecThetaIdele {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (a : IdeleGroup (𝓞 F) F) :
    (∑' ξ : Fin n → F,
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ) g.val j)) =
      Φ 0 + vecThetaIdele Φ g a := by
  let f : (Fin n → F) → ℂ := fun ξ ↦
    Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ) g.val j)
  have hf : Summable f := by
    let h : GL (Fin n) (AdeleRing (𝓞 F) F) := g * Matrix.GeneralLinearGroup.scalar (Fin n) a
    refine (summable_norm_adelicFactorizedVec (glAct h Φ)).of_norm.congr fun ξ ↦ ?_
    rw [glAct_apply]
    refine congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) ?_
    change Matrix.vecMul _ (g.val * Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F)) = _
    rw [← Matrix.vecMul_vecMul, vecMul_scalar_eq]
    rfl
  have hf0 : f 0 = Φ 0 :=
    congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) <| funext fun j ↦ by
      have hz : ratAdelicVec F (0 : Fin n → F) = 0 := funext fun _ ↦ map_zero _
      rw [hz, Matrix.zero_vecMul, Pi.zero_apply, mul_zero]
  rw [← hf.sum_add_tsum_compl (s := ({0} : Finset (Fin n → F))), Finset.sum_singleton, hf0]
  congr 1
  let e : ({x : Fin n → F | x ∉ ({0} : Finset (Fin n → F))} : Type _) ≃ {v : Fin n → F // v ≠ 0} :=
    { toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change (∑' x : ({x : Fin n → F | x ∉ ({0} : Finset (Fin n → F))} : Type _), f x.1) =
    ∑' v : {v : Fin n → F // v ≠ 0}, f v.1
  exact e.tsum_eq fun v ↦ f v.1

/-- Mirabolic right-coset unfolding of `vecThetaIdele`: for $n \ge 1$, summing over nonzero
rational vectors equals summing $\Phi(a \cdot (e_n \, (\gamma g)))$ over $\gamma \in P_n(F)
\backslash \mathrm{GL}_n(F)$. -/
theorem vecThetaIdele_eq_tsum_mirabolicBottom {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (a : IdeleGroup (𝓞 F) F) :
    vecThetaIdele Φ g a =
      ∑' q : AutomorphicForm.RightCosetQuotient (mirabolicBottomSubgroup n F),
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) *
          Matrix.vecMul (stdBottomRow n (AdeleRing (𝓞 F) F))
            ((AutomorphicForm.rationalGLHom (𝓞 F) F n q.out * g).val) j) :=
  (tsum_mirabolicBottom_cosets hn (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) a g).symm

private lemma vecThetaIdele_mul_unitEmbedding {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (u : Fˣ) (a : IdeleGroup (𝓞 F) F) :
    vecThetaIdele Φ g (IdeleGroup.unitEmbedding (𝓞 F) F u * a) = vecThetaIdele Φ g a := by
  let e : {v : Fin n → F // v ≠ 0} ≃ {v : Fin n → F // v ≠ 0} :=
    { toFun := fun ξ ↦ ⟨(u : F) • ξ.1, fun h0 ↦ ξ.2 <| funext fun i ↦
        (mul_eq_zero.mp (congrFun h0 i)).resolve_left u.ne_zero⟩
      invFun := fun ξ ↦ ⟨((u⁻¹ : Fˣ) : F) • ξ.1, fun h0 ↦ ξ.2 <| funext fun i ↦
        (mul_eq_zero.mp (congrFun h0 i)).resolve_left (u⁻¹).ne_zero⟩
      left_inv := fun ξ ↦ Subtype.ext (by simp [smul_smul])
      right_inv := fun ξ ↦ Subtype.ext (by simp [smul_smul]) }
  rw [vecThetaIdele, vecThetaIdele]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun ξ ↦ congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) (funext fun j ↦ ?_)
  have hrat : ratAdelicVec F ((u : F) • ξ.1) =
      (algebraMap F (AdeleRing (𝓞 F) F) (u : F)) • ratAdelicVec F ξ.1 :=
    funext fun i ↦ by
      change algebraMap F _ ((u : F) * ξ.1 i) = _
      rw [map_mul]
      rfl
  rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply]
  change (algebraMap F (AdeleRing (𝓞 F) F) (u : F) * (a : AdeleRing (𝓞 F) F)) *
      Matrix.vecMul (ratAdelicVec F ξ.1) g.val j =
    (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ((u : F) • ξ.1)) g.val j
  rw [hrat, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Global punctured $n$-variable vector theta series on `IdeleClassGroup (𝓞 F) F`, descending
`vecThetaIdele Φ g` modulo principal ideles $F^\times$. -/
def vecTheta {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    IdeleClassGroup (𝓞 F) F → ℂ :=
  Quotient.lift (vecThetaIdele Φ g) fun a₁ a₂ hrel ↦ by
    obtain ⟨u, hu⟩ := (QuotientGroup.leftRel_apply.mp hrel :
      a₁⁻¹ * a₂ ∈ IdeleGroup.principalSubgroup (𝓞 F) F)
    have ha₂ : a₂ = IdeleGroup.unitEmbedding (𝓞 F) F u * a₁ := by
      rw [mul_comm, hu, mul_inv_cancel_left]
    rw [ha₂, vecThetaIdele_mul_unitEmbedding]

/-- Evaluation of `vecTheta` on the quotient class of `a : IdeleGroup (𝓞 F) F`. -/
@[simp]
theorem vecTheta_mk {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (a : IdeleGroup (𝓞 F) F) :
    vecTheta Φ g (a : IdeleClassGroup (𝓞 F) F) = vecThetaIdele Φ g a := by
  unfold vecTheta
  rfl

/-- Left $\mathrm{GL}_n(F)$-invariance of `vecTheta`. -/
theorem vecTheta_mul_rationalGLHom {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (γ : GL (Fin n) F)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (c : IdeleClassGroup (𝓞 F) F) :
    vecTheta Φ (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g) c = vecTheta Φ g c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [vecTheta_mk, vecTheta_mk, vecThetaIdele, vecThetaIdele]
  let e : {v : Fin n → F // v ≠ 0} ≃ {v : Fin n → F // v ≠ 0} :=
    { toFun := fun ξ ↦ ⟨Matrix.vecMul ξ.1 γ.val, fun h0 ↦ ξ.2 <| by
        have hm := congrArg (fun u ↦ Matrix.vecMul u (γ⁻¹).val) h0
        rwa [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at hm⟩
      invFun := fun ξ ↦ ⟨Matrix.vecMul ξ.1 (γ⁻¹).val, fun h0 ↦ ξ.2 <| by
        have hm := congrArg (fun u ↦ Matrix.vecMul u γ.val) h0
        rwa [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one, Matrix.zero_vecMul] at hm⟩
      left_inv := fun ξ ↦ Subtype.ext <| by
        dsimp only
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      right_inv := fun ξ ↦ Subtype.ext <| by
        dsimp only
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] }
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun ξ ↦ congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) (funext fun j ↦ ?_)
  congr 1
  have hrat : ratAdelicVec F (Matrix.vecMul ξ.1 γ.val) =
      Matrix.vecMul (ratAdelicVec F ξ.1) (AutomorphicForm.rationalGLHom (𝓞 F) F n γ).val := by
    funext k
    change algebraMap F (AdeleRing (𝓞 F) F) (∑ i : Fin n, ξ.1 i * γ.val i k) =
      ∑ i : Fin n, algebraMap F (AdeleRing (𝓞 F) F) (ξ.1 i) *
        algebraMap F (AdeleRing (𝓞 F) F) (γ.val i k)
    simp [map_sum, map_mul]
  rw [Units.val_mul]
  change Matrix.vecMul (ratAdelicVec F ξ.1)
      ((AutomorphicForm.rationalGLHom (𝓞 F) F n γ).val * g.val) j =
    Matrix.vecMul (ratAdelicVec F (Matrix.vecMul ξ.1 γ.val)) g.val j
  rw [hrat, Matrix.vecMul_vecMul]

/-- Central idele shift identity for `vecTheta`:
$\Theta_\Phi(\mathrm{diag}(z) g, c) = \Theta_\Phi(g, z c)$. -/
theorem vecTheta_mul_scalar {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (z : IdeleGroup (𝓞 F) F)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (c : IdeleClassGroup (𝓞 F) F) :
    vecTheta Φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) c =
      vecTheta Φ g ((z : IdeleClassGroup (𝓞 F) F) * c) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_mul, vecTheta_mk, vecTheta_mk, vecThetaIdele, vecThetaIdele]
  refine tsum_congr fun ξ ↦ congrArg (Φ : (Fin n → AdeleRing (𝓞 F) F) → ℂ) (funext fun j ↦ ?_)
  change (a : AdeleRing (𝓞 F) F) *
      Matrix.vecMul (ratAdelicVec F ξ.1)
        (Matrix.scalar (Fin n) (z : AdeleRing (𝓞 F) F) * g.val) j =
    ((z : AdeleRing (𝓞 F) F) * (a : AdeleRing (𝓞 F) F)) *
      Matrix.vecMul (ratAdelicVec F ξ.1) g.val j
  rw [← Matrix.vecMul_vecMul, vecMul_scalar_eq, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Global Vector Theta Functional Equation on `IdeleClassGroup (𝓞 F) F`**:
$$\Phi(0) + \Theta_\Phi(g, c) = |\det g|_{\mathbb{A}_F}^{-1} \|c\|^{-n}
  \bigl(\widehat{\Phi}(0) + \Theta_{\widehat{\Phi}}((g^T)^{-1}, c^{-1})\bigr).$$ -/
theorem vecTheta_functional_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (c : IdeleClassGroup (𝓞 F) F) :
    Φ 0 + vecTheta Φ g c =
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) *
        (vecAdelicFourier Φ 0 +
          vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹) c⁻¹) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_inv, vecTheta_mk, vecTheta_mk, ideleClassNorm_mk]
  have hp := adelic_vec_poisson_summation Φ a g
  have htr : transposeGL g⁻¹ = (transposeGL g)⁻¹ :=
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  rw [tsum_vec_eq_zero_add_vecThetaIdele,
    tsum_vec_eq_zero_add_vecThetaIdele (vecAdelicFourier Φ) (transposeGL g)⁻¹ a⁻¹, ← htr] at hp
  exact hp

/-- **Cuspidal-at-Zero Vector Theta Inversion ($\Phi(0) = 0$)**: when $\Phi(0) = 0$, the $s = 0$
boundary term vanishes identically and only the $\eta = 0$ dual term $\widehat{\Phi}(0)$ remains. -/
theorem vecTheta_functional_eq_of_apply_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (c : IdeleClassGroup (𝓞 F) F) :
    vecTheta Φ g c =
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) *
        vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹) c⁻¹ +
      ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ) *
        ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) * vecAdelicFourier Φ 0 := by
  have h := vecTheta_functional_eq Φ g c
  rw [hΦ0, zero_add, mul_add, add_comm] at h
  exact h

end IdeleClassHaarAndVecTheta

/-! ### 2. Canonical Adelic Matrix Height and Polynomial-in-Height Rapid Theta Decay -/

section AdelicMatrixHeightAndDecay

/-- Archimedean matrix norm $\max\bigl(1, \max_{i,j} \|g_{\infty,ij}\|,
\max_{i,j} \|(g_\infty^{-1})_{ij}\|\bigr)$ on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
def archGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ :=
  let g_mix : GL (Fin n) (mixedSpace F) :=
    Matrix.GeneralLinearGroup.map
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g
  max 1 (max
    ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖g_mix.val p.1 p.2‖₊ : ℝ≥0) : ℝ)
    ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_mix⁻¹).val p.1 p.2‖₊ : ℝ≥0) : ℝ))

/-- Local finite-place matrix norm at `v : HeightOneSpectrum (𝓞 F)`. -/
def localFinGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  let g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    Matrix.GeneralLinearGroup.map
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  max 1 (max
    ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖g_fin.val p.1 p.2 v‖₊ : ℝ≥0) : ℝ)
    ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊ : ℝ≥0) : ℝ))

/-- Global finite-adelic matrix norm $\prod_v^{\mathrm{fin}} \mathrm{localFinGLNorm}(g, v)$. -/
def finGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFinGLNorm F n g v

/-- Canonical global adelic height on $\mathrm{GL}_n(\mathbb{A}_F)$, combining archimedean,
finite-adelic, and determinant norms symmetrically in $g$ and $g^{-1}$. -/
def adelicGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ :=
  archGLNorm F n g * finGLNorm F n g *
    max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹)

/-- Quotient height on $Z_n(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$.
-/
def automorphicQuotientHeight (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ :=
  sInf (Set.range fun p : IdeleGroup (𝓞 F) F × GL (Fin n) F ↦
    adelicGLNorm F n
      (Matrix.GeneralLinearGroup.scalar (Fin n) p.1 *
        AutomorphicForm.rationalGLHom (𝓞 F) F n p.2 * g))

/-- Definitional formula for `archGLNorm F n g`. -/
theorem archGLNorm_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    archGLNorm F n g =
      let g_mix : GL (Fin n) (mixedSpace F) :=
        Matrix.GeneralLinearGroup.map
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
            (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g
      max 1 (max
        ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖g_mix.val p.1 p.2‖₊ : ℝ≥0) : ℝ)
        ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_mix⁻¹).val p.1 p.2‖₊ : ℝ≥0) : ℝ)) := by rfl

/-- Definitional formula for `localFinGLNorm F n g v`. -/
theorem localFinGLNorm_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F)) :
    localFinGLNorm F n g v =
      let g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
        Matrix.GeneralLinearGroup.map
          (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
      max 1 (max
        ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖g_fin.val p.1 p.2 v‖₊ : ℝ≥0) : ℝ)
        ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊ : ℝ≥0) : ℝ)) := by
  rfl

/-- Definitional formula for `finGLNorm F n g`. -/
theorem finGLNorm_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    finGLNorm F n g = ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFinGLNorm F n g v := by rfl

/-- Definitional formula for `adelicGLNorm F n g`. -/
theorem adelicGLNorm_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicGLNorm F n g = archGLNorm F n g * finGLNorm F n g *
      max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹) := by rfl

/-- Definitional formula for `automorphicQuotientHeight F n g`. -/
theorem automorphicQuotientHeight_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    automorphicQuotientHeight F n g =
      sInf (Set.range fun p : IdeleGroup (𝓞 F) F × GL (Fin n) F ↦
        adelicGLNorm F n
          (Matrix.GeneralLinearGroup.scalar (Fin n) p.1 *
            AutomorphicForm.rationalGLHom (𝓞 F) F n p.2 * g)) := by rfl

private lemma norm_le_one_of_mem_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : v.adicCompletion F}
    (hx : x ∈ v.adicCompletionIntegers F) : ‖x‖ ≤ 1 := by
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    exact zero_le_one
  · rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx0]
    have hv1 : Valued.v x ≤ 1 := (mem_adicCompletionIntegers (𝓞 F) F v).mp hx
    rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx0), WithZero.exp_le_one_iff] at hv1
    exact zpow_le_one_of_nonpos₀
      (by exact_mod_cast le_of_lt (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hv1

private lemma mem_adicCompletionIntegers_of_norm_le_one {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : v.adicCompletion F} (hx : ‖x‖ ≤ 1) :
    x ∈ v.adicCompletionIntegers F := by
  rw [mem_adicCompletionIntegers]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  · rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx0] at hx
    have hN1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal v
    have hlog : WithZero.log (Valued.v x) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hx (one_lt_zpow₀ hN1 hgt)
    rwa [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx0), WithZero.exp_le_one_iff]

private lemma finite_mulSupport_localFinGLNorm {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (Function.mulSupport (localFinGLNorm F n g)).Finite := by
  let g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    Matrix.GeneralLinearGroup.map
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  have hbad : {v : HeightOneSpectrum (𝓞 F) | ∃ i j : Fin n,
      g_fin.val i j v ∉ v.adicCompletionIntegers F ∨
      (g_fin⁻¹).val i j v ∉ v.adicCompletionIntegers F}.Finite := by
    have hunion : {v : HeightOneSpectrum (𝓞 F) | ∃ i j : Fin n,
        g_fin.val i j v ∉ v.adicCompletionIntegers F ∨
        (g_fin⁻¹).val i j v ∉ v.adicCompletionIntegers F} = ⋃ (i : Fin n) (j : Fin n),
          {v | g_fin.val i j v ∉ v.adicCompletionIntegers F} ∪
          {v | (g_fin⁻¹).val i j v ∉ v.adicCompletionIntegers F} := by
      ext v
      simp
    rw [hunion]
    exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
      (Filter.eventually_cofinite.mp (g_fin.val i j).cofinite_mem_adicCompletionIntegers).union
        (Filter.eventually_cofinite.mp ((g_fin⁻¹).val i j).cofinite_mem_adicCompletionIntegers)
  refine hbad.subset fun v hv ↦ ?_
  rw [Function.mem_mulSupport] at hv
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_or, not_not] at hnot
  apply hv
  have h1 : ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖g_fin.val p.1 p.2 v‖₊ : ℝ≥0) : ℝ) ≤ 1 := by
    exact_mod_cast Finset.sup_le fun p _ ↦ by
      exact_mod_cast norm_le_one_of_mem_adicCompletionIntegers v (hnot p.1 p.2).1
  have h2 :
      ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊ : ℝ≥0) : ℝ) ≤ 1 := by
    exact_mod_cast Finset.sup_le fun p _ ↦ by
      exact_mod_cast norm_le_one_of_mem_adicCompletionIntegers v (hnot p.1 p.2).2
  exact max_eq_left (max_le h1 h2)

/-- `adelicGLNorm F n g ≥ 1` for every `g : GL (Fin n) (AdeleRing (𝓞 F) F)`. -/
theorem one_le_adelicGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : 1 ≤ adelicGLNorm F n g := by
  have ha : 1 ≤ archGLNorm F n g := le_max_left _ _
  have hf : 1 ≤ finGLNorm F n g := by
    rw [finGLNorm, finprod_eq_prod _ (finite_mulSupport_localFinGLNorm n g)]
    exact Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  have hd_pos : 0 < GodementJacquet.adelicDetNorm F g := GodementJacquet.adelicDetNorm_pos g
  have hd : 1 ≤
      max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹) := by
    by_cases h1 : 1 ≤ GodementJacquet.adelicDetNorm F g
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      exact (one_le_inv₀ hd_pos).mpr h1.le |>.trans (le_max_right _ _)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hf) hd

/-- Determinant norm bounds `adelicDetNorm F g ≤ adelicGLNorm F n g` and
`(adelicDetNorm F g)⁻¹ ≤ adelicGLNorm F n g`. -/
theorem adelicDetNorm_le_adelicGLNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    GodementJacquet.adelicDetNorm F g ≤ adelicGLNorm F n g ∧
      (GodementJacquet.adelicDetNorm F g)⁻¹ ≤ adelicGLNorm F n g := by
  have ha : 1 ≤ archGLNorm F n g := le_max_left _ _
  have hf : 1 ≤ finGLNorm F n g := by
    rw [finGLNorm, finprod_eq_prod _ (finite_mulSupport_localFinGLNorm n g)]
    exact Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  have hp := GodementJacquet.adelicDetNorm_pos g
  have hm : 0 ≤ max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹) :=
    hp.le.trans (le_max_left _ _)
  have hle_prod : max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹) ≤
      adelicGLNorm F n g :=
    le_mul_of_one_le_left hm (one_le_mul_of_one_le_of_one_le ha hf)
  exact ⟨(le_max_left _ _).trans hle_prod, (le_max_right _ _).trans hle_prod⟩

private lemma sup_swap_eq {n : ℕ} (f : Fin n → Fin n → ℝ≥0) :
    (Finset.univ.sup fun p : Fin n × Fin n ↦ f p.2 p.1) =
      Finset.univ.sup fun p : Fin n × Fin n ↦ f p.1 p.2 :=
  le_antisymm
    (Finset.sup_le fun p _ ↦
      Finset.le_sup (f := fun q : Fin n × Fin n ↦ f q.1 q.2) (Finset.mem_univ (p.2, p.1)))
    (Finset.sup_le fun p _ ↦
      Finset.le_sup (f := fun q : Fin n × Fin n ↦ f q.2 q.1) (Finset.mem_univ (p.2, p.1)))

/-- Symmetry of `adelicGLNorm` under contragredient transpose-inversion `g ↦ transposeGL g⁻¹`. -/
theorem adelicGLNorm_transpose_inv (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicGLNorm F n (transposeGL g⁻¹) = adelicGLNorm F n g := by
  have htr_inv : (transposeGL g⁻¹)⁻¹ = transposeGL g := Units.ext rfl
  have harch : archGLNorm F n (transposeGL g⁻¹) = archGLNorm F n g := by
    let φ_mix := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    have hs1 : (Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖(Matrix.GeneralLinearGroup.map φ_mix (transposeGL g⁻¹)).val p.1 p.2‖₊) =
        Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖((Matrix.GeneralLinearGroup.map φ_mix g)⁻¹).val p.1 p.2‖₊ := by
      have hm (p : Fin n × Fin n) :
          ‖(Matrix.GeneralLinearGroup.map φ_mix (transposeGL g⁻¹)).val p.1 p.2‖₊ =
            ‖((Matrix.GeneralLinearGroup.map φ_mix g)⁻¹).val p.2 p.1‖₊ := by
        rw [← map_inv]
        rfl
      simp_rw [hm]
      exact sup_swap_eq fun i j ↦ ‖((Matrix.GeneralLinearGroup.map φ_mix g)⁻¹).val i j‖₊
    have hs2 : (Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖((Matrix.GeneralLinearGroup.map φ_mix (transposeGL g⁻¹))⁻¹).val p.1 p.2‖₊) =
        Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖(Matrix.GeneralLinearGroup.map φ_mix g).val p.1 p.2‖₊ := by
      have hm (p : Fin n × Fin n) :
          ‖((Matrix.GeneralLinearGroup.map φ_mix (transposeGL g⁻¹))⁻¹).val p.1 p.2‖₊ =
            ‖(Matrix.GeneralLinearGroup.map φ_mix g).val p.2 p.1‖₊ := by
        rw [← map_inv, htr_inv]
        rfl
      simp_rw [hm]
      exact sup_swap_eq fun i j ↦ ‖(Matrix.GeneralLinearGroup.map φ_mix g).val i j‖₊
    rw [archGLNorm, archGLNorm, hs1, hs2, max_comm (((Finset.univ.sup _) : ℝ≥0) : ℝ)]
  have hloc (v : HeightOneSpectrum (𝓞 F)) :
      localFinGLNorm F n (transposeGL g⁻¹) v = localFinGLNorm F n g v := by
    let φ_fin := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    have hs1 : (Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖(Matrix.GeneralLinearGroup.map φ_fin (transposeGL g⁻¹)).val p.1 p.2 v‖₊) =
        Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖((Matrix.GeneralLinearGroup.map φ_fin g)⁻¹).val p.1 p.2 v‖₊ := by
      have hm (p : Fin n × Fin n) :
          ‖(Matrix.GeneralLinearGroup.map φ_fin (transposeGL g⁻¹)).val p.1 p.2 v‖₊ =
            ‖((Matrix.GeneralLinearGroup.map φ_fin g)⁻¹).val p.2 p.1 v‖₊ := by
        rw [← map_inv]
        rfl
      simp_rw [hm]
      exact sup_swap_eq fun i j ↦ ‖((Matrix.GeneralLinearGroup.map φ_fin g)⁻¹).val i j v‖₊
    have hs2 : (Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖((Matrix.GeneralLinearGroup.map φ_fin (transposeGL g⁻¹))⁻¹).val p.1 p.2 v‖₊) =
        Finset.univ.sup fun p : Fin n × Fin n ↦
          ‖(Matrix.GeneralLinearGroup.map φ_fin g).val p.1 p.2 v‖₊ := by
      have hm (p : Fin n × Fin n) :
          ‖((Matrix.GeneralLinearGroup.map φ_fin (transposeGL g⁻¹))⁻¹).val p.1 p.2 v‖₊ =
            ‖(Matrix.GeneralLinearGroup.map φ_fin g).val p.2 p.1 v‖₊ := by
        rw [← map_inv, htr_inv]
        rfl
      simp_rw [hm]
      exact sup_swap_eq fun i j ↦ ‖(Matrix.GeneralLinearGroup.map φ_fin g).val i j v‖₊
    rw [localFinGLNorm, localFinGLNorm, hs1, hs2, max_comm (((Finset.univ.sup _) : ℝ≥0) : ℝ)]
  have hfin : finGLNorm F n (transposeGL g⁻¹) = finGLNorm F n g :=
    finprod_congr hloc
  have hdet_tr : Matrix.GeneralLinearGroup.det (transposeGL g⁻¹) =
      Matrix.GeneralLinearGroup.det g⁻¹ :=
    Units.ext (Matrix.det_transpose (g⁻¹).val)
  have hdet : GodementJacquet.adelicDetNorm F (transposeGL g⁻¹) =
      (GodementJacquet.adelicDetNorm F g)⁻¹ := by
    rw [GodementJacquet.adelicDetNorm_def, GodementJacquet.adelicDetNorm_def,
      hdet_tr, map_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  rw [adelicGLNorm, adelicGLNorm, harch, hfin, hdet, inv_inv, max_comm]

/-- `1 ≤ automorphicQuotientHeight F n g`, `automorphicQuotientHeight F n g ≤ adelicGLNorm F n g`,
and existence of a left `(Z_n(𝔸_F), GL_n(F))` representative of norm `< 2 * H̄(g)`. -/
theorem automorphicQuotientHeight_bounds (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    1 ≤ automorphicQuotientHeight F n g ∧
      automorphicQuotientHeight F n g ≤ adelicGLNorm F n g ∧
      ∃ (z : IdeleGroup (𝓞 F) F) (γ : GL (Fin n) F),
        adelicGLNorm F n
          (Matrix.GeneralLinearGroup.scalar (Fin n) z *
            AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g) <
          2 * automorphicQuotientHeight F n g := by
  let S : Set ℝ := Set.range fun p : IdeleGroup (𝓞 F) F × GL (Fin n) F ↦
    adelicGLNorm F n
      (Matrix.GeneralLinearGroup.scalar (Fin n) p.1 *
        AutomorphicForm.rationalGLHom (𝓞 F) F n p.2 * g)
  have hne : S.Nonempty := ⟨_, ⟨(1, 1), rfl⟩⟩
  have hlow : ∀ r ∈ S, 1 ≤ r := by
    rintro _ ⟨p, rfl⟩
    exact one_le_adelicGLNorm F n _
  have h1 : 1 ≤ automorphicQuotientHeight F n g := le_csInf hne hlow
  have hqp : 0 < sInf S := lt_of_lt_of_le zero_lt_one h1
  obtain ⟨_, ⟨⟨z, γ⟩, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (lt_two_mul_self hqp)
  exact ⟨h1, csInf_le ⟨1, hlow⟩ ⟨(1, 1), by simp⟩, z, γ, hr⟩

private lemma group_reassoc_left {G : Type*} [Group G] (a b c d e : G) (hcb : c * b = b * c) :
    a * b * (c * d) * e = a * c * (b * d * e) := by
  rw [mul_assoc a b, ← mul_assoc b c d, ← hcb, mul_assoc c b d, ← mul_assoc a c,
    mul_assoc (a * c)]

private lemma group_reassoc_inv {G : Type*} [Group G] (z z₀ γ γ₀ g : G)
    (hcomm : (γ * γ₀⁻¹) * z₀ = z₀ * (γ * γ₀⁻¹)) :
    (z * z₀⁻¹) * (γ * γ₀⁻¹) * (z₀ * γ₀ * g) = z * γ * g :=
  calc (z * z₀⁻¹) * (γ * γ₀⁻¹) * (z₀ * γ₀ * g)
      = z * (z₀⁻¹ * ((γ * γ₀⁻¹) * z₀)) * γ₀ * g := by simp only [mul_assoc]
    _ = z * ((z₀⁻¹ * z₀) * (γ * (γ₀⁻¹ * γ₀))) * g := by
          rw [hcomm]
          simp only [mul_assoc]
    _ = z * γ * g := by rw [inv_mul_cancel, inv_mul_cancel, mul_one, one_mul]

/-- Left invariance of `automorphicQuotientHeight` under `GL (Fin n) F` and `Z_n(𝔸_F)`. -/
theorem automorphicQuotientHeight_mul_left (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (z₀ : IdeleGroup (𝓞 F) F) (γ₀ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    automorphicQuotientHeight F n
      (Matrix.GeneralLinearGroup.scalar (Fin n) z₀ *
        AutomorphicForm.rationalGLHom (𝓞 F) F n γ₀ * g) =
      automorphicQuotientHeight F n g := by
  have hz_center : Matrix.GeneralLinearGroup.scalar (Fin n) z₀ ∈
      Subgroup.center (GL (Fin n) (AdeleRing (𝓞 F) F)) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨z₀, rfl⟩
  have hcomm (M : GL (Fin n) (AdeleRing (𝓞 F) F)) :
      M * Matrix.GeneralLinearGroup.scalar (Fin n) z₀ =
      Matrix.GeneralLinearGroup.scalar (Fin n) z₀ * M :=
    Subgroup.mem_center_iff.mp hz_center M
  rw [automorphicQuotientHeight, automorphicQuotientHeight]
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨z, γ⟩, rfl⟩
    refine ⟨(z * z₀, γ * γ₀), ?_⟩
    dsimp only
    rw [map_mul, map_mul, group_reassoc_left _ _ _ _ _ (hcomm _)]
  · rintro ⟨⟨z, γ⟩, rfl⟩
    refine ⟨(z * z₀⁻¹, γ * γ₀⁻¹), ?_⟩
    dsimp only
    rw [map_mul, map_mul, map_inv, map_inv, group_reassoc_inv _ _ _ _ _ (hcomm _)]

private lemma exists_denomClearNat {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ finGLNorm F n g ∧
      ∀ i j : Fin n,
        (M : FiniteAdeleRing (𝓞 F) F) *
          (Matrix.GeneralLinearGroup.map
            (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g⁻¹).val i j ∈
          finiteIdealSubgroup F 1 := by
  classical
  let g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    Matrix.GeneralLinearGroup.map
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  let S : Finset (HeightOneSpectrum (𝓞 F)) := (finite_mulSupport_localFinGLNorm n g).toFinset
  let k (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
    Finset.univ.sup fun p : Fin n × Fin n ↦
      (WithZero.log (Valued.v ((g_fin⁻¹).val p.1 p.2 v))).toNat
  let M : ℕ := ∏ v ∈ S, (v.asIdeal.absNorm) ^ (k v)
  have hM_pos : 0 < M := Finset.prod_pos fun v _ ↦
    pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _
  have hnat_le1 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) : ‖(m : v.adicCompletion F)‖ ≤ 1 := by
    have hm : (m : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (m : 𝓞 F)) := by simp
    rw [hm]
    refine norm_le_one_of_mem_adicCompletionIntegers v
      ((mem_adicCompletionIntegers (𝓞 F) F v).mpr ?_)
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation',
      v.valuation_of_algebraMap]
    exact v.intValuation_le_one (m : 𝓞 F)
  have habs_inv (v : HeightOneSpectrum (𝓞 F)) :
      ‖(v.asIdeal.absNorm : v.adicCompletion F)‖ ≤ (v.asIdeal.absNorm : ℝ)⁻¹ := by
    let m : ℕ := v.asIdeal.absNorm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
    have hm_ne : (m : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hm_ne]
    have hv_le : Valued.v (m : v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) := by
      have hm_eq : (m : v.adicCompletion F) =
          algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (m : 𝓞 F)) := by simp
      rw [hm_eq]
      simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation',
        v.valuation_of_algebraMap]
      exact (v.intValuation_le_pow_iff_mem (m : 𝓞 F) 1).mpr
        (by simpa [m] using v.asIdeal.absNorm_mem)
    rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hm_ne), WithZero.exp_le_exp] at hv_le
    exact (zpow_le_zpow_right₀ (by exact_mod_cast hm_pos) hv_le).trans_eq (zpow_neg_one _)
  have hM_le : (M : ℝ) ≤ finGLNorm F n g := by
    rw [finGLNorm, finprod_eq_prod _ (finite_mulSupport_localFinGLNorm n g)]
    push_cast [M]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ ?_
    by_cases hkv : k v = 0
    · rw [hkv, pow_zero]
      exact le_max_left _ _
    · have hsup_pos : 0 < k v := Nat.pos_of_ne_zero hkv
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [k, hemp] at hsup_pos
      obtain ⟨p₀, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun p : Fin n × Fin n ↦ (WithZero.log (Valued.v ((g_fin⁻¹).val p.1 p.2 v))).toNat)
      set x₀ := (g_fin⁻¹).val p₀.1 p₀.2 v
      have hp₀_pos : 0 < (WithZero.log (Valued.v x₀)).toNat := hmax ▸ hsup_pos
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [x₀, h0] at hp₀_pos
      have hlog_pos : 0 < WithZero.log (Valued.v x₀) := by omega
      rw [show (v.asIdeal.absNorm : ℝ) ^ (k v) = ‖x₀‖ by
        dsimp only [k]
        rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx₀_ne, ← zpow_natCast,
          hmax, Int.toNat_of_nonneg hlog_pos.le]]
      have hle_sup : ‖x₀‖ ≤
          ((Finset.univ.sup fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊ : ℝ≥0) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊)
          (Finset.mem_univ p₀)
      exact hle_sup.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M, hM_pos, hM_le, fun i j ↦ ?_⟩
  have hm : (M : FiniteAdeleRing (𝓞 F) F) * (g_fin⁻¹).val i j ∈
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) := by
    rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
    intro v
    refine mem_adicCompletionIntegers_of_norm_le_one v ?_
    let ev_v : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
      { toFun := fun x ↦ x v, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hval_M : ((M : FiniteAdeleRing (𝓞 F) F) v) = (M : v.adicCompletion F) :=
      map_natCast ev_v M
    change ‖((M : FiniteAdeleRing (𝓞 F) F) v) * ((g_fin⁻¹).val i j v)‖ ≤ 1
    rw [hval_M, norm_mul]
    by_cases hvS : v ∈ S
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun u ↦ (u.asIdeal.absNorm) ^ (k u)) hvS
      have hq_M : M = (v.asIdeal.absNorm) ^ (k v) * q := hq
      have hnorm_M : ‖(M : v.adicCompletion F)‖ ≤ ((v.asIdeal.absNorm : ℝ)⁻¹) ^ (k v) := by
        rw [hq_M, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
        calc ‖(v.asIdeal.absNorm : v.adicCompletion F)‖ ^ (k v) * ‖(q : v.adicCompletion F)‖
            ≤ ‖(v.asIdeal.absNorm : v.adicCompletion F)‖ ^ (k v) * 1 :=
              mul_le_mul_of_nonneg_left (hnat_le1 v q) (by positivity)
          _ ≤ ((v.asIdeal.absNorm : ℝ)⁻¹) ^ (k v) := by
              rw [mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) (habs_inv v) _
      by_cases hx0 : (g_fin⁻¹).val i j v = 0
      · rw [hx0, norm_zero, mul_zero]
        exact zero_le_one
      · have hle_k : WithZero.log (Valued.v ((g_fin⁻¹).val i j v)) ≤ (k v : ℤ) := by
          have h1 : (WithZero.log (Valued.v ((g_fin⁻¹).val i j v))).toNat ≤ k v :=
            Finset.le_sup (f := fun p : Fin n × Fin n ↦
              (WithZero.log (Valued.v ((g_fin⁻¹).val p.1 p.2 v))).toNat) (Finset.mem_univ (i, j))
          omega
        have hN_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
        have hnorm_x : ‖(g_fin⁻¹).val i j v‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (k v) := by
          rw [NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx0]
          exact (zpow_le_zpow_right₀
            (by exact_mod_cast le_of_lt (HeightOneSpectrum.one_lt_absNorm_nnreal v))
            hle_k).trans_eq (zpow_natCast _ _)
        calc ‖(M : v.adicCompletion F)‖ * ‖(g_fin⁻¹).val i j v‖
            ≤ ((v.asIdeal.absNorm : ℝ)⁻¹) ^ (k v) * (v.asIdeal.absNorm : ℝ) ^ (k v) :=
              mul_le_mul hnorm_M hnorm_x (norm_nonneg _) (by positivity)
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow]
    · have hloc1 : localFinGLNorm F n g v = 1 := by
        by_contra hne1
        exact hvS ((Set.Finite.mem_toFinset _).mpr (Function.mem_mulSupport.mpr hne1))
      have hnorm_x : ‖(g_fin⁻¹).val i j v‖ ≤ 1 := by
        have hs : ‖(g_fin⁻¹).val i j v‖ ≤
            ((Finset.univ.sup fun p : Fin n × Fin n ↦
              ‖(g_fin⁻¹).val p.1 p.2 v‖₊ : ℝ≥0) : ℝ) := by
          exact_mod_cast Finset.le_sup
            (f := fun p : Fin n × Fin n ↦ ‖(g_fin⁻¹).val p.1 p.2 v‖₊) (Finset.mem_univ (i, j))
        exact hs.trans (((le_max_right _ _).trans (le_max_right _ _)).trans_eq hloc1)
      exact (mul_le_mul (hnat_le1 v M) hnorm_x (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [← finiteIdealSubgroup_one F] at hm
  rwa [map_inv]

private lemma exists_euclidVec_idealLattice {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (J₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ (Lₙ : Submodule ℤ (EuclidVec F n)) (_ : DiscreteTopology Lₙ) (_ : IsZLattice ℝ Lₙ),
      ∀ w : EuclidVec F n,
        w ∈ Lₙ ↔ ∀ i : Fin n, ((mixedVecToEuclid F n).symm w) i ∈ idealLattice F J₁ := by
  let E₁ := EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)
  let L₁ : Submodule ℤ E₁ :=
    ZLattice.comap ℝ (idealLattice F J₁) (coordMixedToEuclid F).symm.toLinearMap
  let o₁ := EuclideanSpace.basisFun (NumberField.mixedEmbedding.index F) ℝ
  obtain ⟨A₁, hA₁, -, -⟩ := ZLattice.exists_comap_span_orthonormalBasis_eq L₁ o₁
  let oₙ := EuclideanSpace.basisFun (Fin n × NumberField.mixedEmbedding.index F) ℝ
  let Aₙ : EuclidVec F n ≃L[ℝ] EuclidVec F n :=
    (uncurryEuclid F n).symm.trans
      ((ContinuousLinearEquiv.piCongrRight fun _ : Fin n ↦ A₁).trans (uncurryEuclid F n))
  let Lₙ : Submodule ℤ (EuclidVec F n) :=
    ZLattice.comap ℝ (Submodule.span ℤ (Set.range oₙ.toBasis)) Aₙ.symm.toLinearMap
  refine ⟨Lₙ, inferInstance, inferInstance, fun w ↦ ?_⟩
  rw [ZLattice.mem_comap, oₙ.toBasis.mem_span_iff_repr_mem ℤ]
  have hrepr : ∀ p : Fin n × NumberField.mixedEmbedding.index F,
      oₙ.toBasis.repr (Aₙ.symm.toLinearMap w) p =
        o₁.toBasis.repr (A₁.symm.toLinearMap ((uncurryEuclid F n).symm w p.1)) p.2 :=
    fun ⟨i, k⟩ ↦ by
      rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr]
      rfl
  simp_rw [hrepr]
  rw [Prod.forall]
  refine forall_congr' fun i ↦ ?_
  dsimp only
  rw [← o₁.toBasis.mem_span_iff_repr_mem ℤ]
  have hm : A₁.symm.toLinearMap ((uncurryEuclid F n).symm w i) ∈
      Submodule.span ℤ (Set.range o₁) ↔ (uncurryEuclid F n).symm w i ∈ L₁ := by
    rw [← hA₁]
    exact Iff.rfl
  rw [← o₁.coe_toBasis] at hm
  rw [hm, ZLattice.mem_comap]
  rfl

private lemma exists_compact_radial_majorant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) {W : Set (IdeleGroup (𝓞 F) F)} (hW : IsCompact W) (N : ℕ) :
    ∃ C > 0, ∃ K : ℕ, ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ∃ maj : {v : Fin n → F // v ≠ 0} → ℝ, Summable maj ∧
        ∀ (w : IdeleGroup (𝓞 F) F), w ∈ W → ∀ (t : ℝ≥0ˣ), 1 ≤ ((t : ℝ≥0) : ℝ) →
          (∀ ξ : {v : Fin n → F // v ≠ 0},
            ‖Φ (fun j ↦ ((w * radialIdele F t : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
              Matrix.vecMul (ratAdelicVec F ξ.1) g.val j)‖ ≤
              (((t : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * maj ξ) ∧
          (∑' ξ : {v : Fin n → F // v ≠ 0}, maj ξ) ≤ C * (adelicGLNorm F n g) ^ K := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, 0, fun g ↦ ⟨fun _ ↦ 0, summable_zero, fun w _ t _ ↦ ?_⟩⟩
    have hemp : IsEmpty {v : Fin 0 → F // v ≠ 0} := ⟨fun v ↦ v.2 (funext fun i ↦ Fin.elim0 i)⟩
    exact ⟨fun ξ ↦ hemp.elim ξ, by simp⟩
  classical
  obtain ⟨_, J, _, hsupp, _⟩ := Φ.exists_fin_level
  have hcont_fin_inv : Continuous (fun w : IdeleGroup (𝓞 F) F ↦
      (((IdeleGroup.toFiniteIdele (𝓞 F) F w)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
        FiniteAdeleRing (𝓞 F) F)) :=
    (continuous_snd.comp (Units.continuous_val.comp continuous_inv)).congr fun w ↦ by
      rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
      rfl
  obtain ⟨J₁, hJ₁_sub⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F <|
    ((hW.image hcont_fin_inv).prod (isCompact_finiteIdealSubgroup F J)).image continuous_mul
  have hcont_inf_inv : Continuous (fun w : IdeleGroup (𝓞 F) F ↦
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((w⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1‖) :=
    continuous_norm.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
      (continuous_fst.comp (Units.continuous_val.comp continuous_inv)))
  obtain ⟨C_W₀, hCW₀⟩ := (hW.image hcont_inf_inv).bddAbove
  let C_W : ℝ := max 1 C_W₀
  obtain ⟨Lₙ, hdisc, _, hmem_Lₙ⟩ := exists_euclidVec_idealLattice n J₁
  let r : ℕ := Module.finrank ℤ Lₙ + 1
  have hsum_Lₙ : Summable (fun v : Lₙ ↦ ‖(v : EuclidVec F n)‖⁻¹ ^ r) :=
    ZLattice.summable_norm_pow_inv Lₙ r (Nat.lt_succ_self _)
  obtain ⟨U₀, hU₀_open, hU₀_zero⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({0} : Set Lₙ))
  have h0_in_U₀ : (0 : EuclidVec F n) ∈ U₀ := by
    have h0_pre : (0 : Lₙ) ∈ (Subtype.val : Lₙ → EuclidVec F n) ⁻¹' U₀ := by
      rw [hU₀_zero]
      exact Set.mem_singleton 0
    exact h0_pre
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0_in_U₀
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_le (v : Lₙ) (hv : v ≠ 0) : δ ≤ ‖(v : EuclidVec F n)‖ := by
    by_contra hlt
    push Not at hlt
    have hball : (v : EuclidVec F n) ∈ Metric.ball (0 : EuclidVec F n) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [δ] at hlt
      linarith
    have hv_in : v ∈ (Subtype.val : Lₙ → EuclidVec F n) ⁻¹' U₀ := hδ₀_ball hball
    rw [hU₀_zero, Set.mem_singleton_iff] at hv_in
    exact hv hv_in
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let k : ℕ := d * N + r
  let C_arch : ℝ := max 1 (SchwartzMap.seminorm ℝ k 0 Φ.arch)
  obtain ⟨I_f, _, Q_f, -, -, hcoset_f⟩ := exists_fin_coset_sum Φ
  let C_fin : ℝ := max 1 (∑ q ∈ Q_f, ‖Φ.fin (ratFinVec F q)‖)
  have hfin_bdd (b : Fin n → FiniteAdeleRing (𝓞 F) F) : ‖Φ.fin b‖ ≤ C_fin := by
    refine le_trans ?_ (le_max_right 1 _)
    rw [hcoset_f b]
    refine (norm_sum_le Q_f _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    by_cases hi : b i ∈ ratFinVec F q i +ᵥ finIdealSet F I_f
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]
  let C_op : ℝ := max 1 (‖(mixedVecToEuclid F n : (Fin n → mixedSpace F) →L[ℝ] EuclidVec F n)‖ *
    ((n : ℝ) * C_W))
  let S_lat : ℝ := ∑' v : Lₙ, ‖(v : EuclidVec F n)‖⁻¹ ^ r
  have : 0 ≤ S_lat := tsum_nonneg fun _ ↦ by positivity
  let C_tot : ℝ := C_fin * C_arch * C_op ^ k * (δ⁻¹ ^ (d * N)) * (S_lat + 1)
  refine ⟨C_tot, by positivity, 2 * k, fun g ↦ ?_⟩
  obtain ⟨M_g, hMg_pos, hMg_le, hMg_int⟩ := exists_denomClearNat n g
  have hMg_F_ne : (M_g : F) ≠ 0 := Nat.cast_ne_zero.mpr hMg_pos.ne'
  let S_mem : Set {v : Fin n → F // v ≠ 0} := {ξ | ∀ i : Fin n, (M_g : F) * ξ.1 i ∈ (J₁ : Set F)}
  let B₀ : ℝ := C_fin * C_arch * C_op ^ k * (δ⁻¹ ^ (d * N)) * (adelicGLNorm F n g) ^ (2 * k)
  have hB₀_nn : 0 ≤ B₀ := by
    have := one_le_adelicGLNorm F n g
    positivity
  let g_maj : {v : Fin n → F // v ≠ 0} → ℝ := fun ξ ↦
    B₀ * ‖mixedVecToEuclid F n (fun i ↦ mixedEmbedding F ((M_g : F) * ξ.1 i))‖⁻¹ ^ r
  let maj : {v : Fin n → F // v ≠ 0} → ℝ := S_mem.indicator g_maj
  let inj_ξ : S_mem → Lₙ := fun z ↦
    ⟨mixedVecToEuclid F n (fun i ↦ mixedEmbedding F ((M_g : F) * z.1.1 i)),
      (hmem_Lₙ _).mpr fun i ↦ by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (mem_idealLattice F J₁).mpr ⟨(M_g : F) * z.1.1 i, z.2 i, rfl⟩⟩
  have hinj_ξ : Function.Injective inj_ξ := fun z₁ z₂ h ↦ Subtype.ext <| Subtype.ext <|
    funext fun i ↦ mul_left_cancel₀ hMg_F_ne <| mixedEmbedding_injective F <|
      congrFun ((mixedVecToEuclid F n).injective (congrArg Subtype.val h)) i
  have hsub_sum : Summable (g_maj ∘ (Subtype.val : S_mem → _)) :=
    (hsum_Lₙ.comp_injective hinj_ξ).mul_left B₀
  have hmaj_sum : Summable maj := summable_subtype_iff_indicator.mp hsub_sum
  have htsum_maj : (∑' ξ : {v : Fin n → F // v ≠ 0}, maj ξ) ≤
      C_tot * (adelicGLNorm F n g) ^ (2 * k) := by
    have heq_sub : (∑' ξ, maj ξ) = B₀ * ∑' z : S_mem, ‖(inj_ξ z : EuclidVec F n)‖⁻¹ ^ r := by
      dsimp only [maj]
      rw [← tsum_subtype S_mem g_maj]
      exact tsum_mul_left
    have hle_S : (∑' z : S_mem, ‖(inj_ξ z : EuclidVec F n)‖⁻¹ ^ r) ≤ S_lat :=
      Summable.tsum_le_tsum_of_inj inj_ξ hinj_ξ (fun _ _ ↦ by positivity)
        (fun _ ↦ le_rfl) (hsum_Lₙ.comp_injective hinj_ξ) hsum_Lₙ
    rw [heq_sub]
    calc B₀ * ∑' z : S_mem, ‖(inj_ξ z : EuclidVec F n)‖⁻¹ ^ r
        ≤ B₀ * (S_lat + 1) := mul_le_mul_of_nonneg_left (by linarith) hB₀_nn
      _ = C_tot * (adelicGLNorm F n g) ^ (2 * k) := by
          dsimp only [B₀, C_tot]
          ring
  refine ⟨maj, hmaj_sum, fun w hwW t ht_ge1 ↦ ⟨fun ξ ↦ ?_, htsum_maj⟩⟩
  let a : IdeleGroup (𝓞 F) F := w * radialIdele F t
  let g_mix : GL (Fin n) (mixedSpace F) :=
    Matrix.GeneralLinearGroup.map
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g
  let g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  by_cases hfin_J : ∀ j : Fin n,
      ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).2 ∈
        finiteIdealSubgroup F J
  · have hmem_J₁ : ξ ∈ S_mem := by
      have hvec_J₁ (j : Fin n) :
          Matrix.vecMul (ratFinVec F ξ.1) g_fin.val j ∈ finiteIdealSubgroup F J₁ := by
        have ha_fin : ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).2 =
            ((IdeleGroup.toFiniteIdele (𝓞 F) F w : (FiniteAdeleRing (𝓞 F) F)ˣ) :
              FiniteAdeleRing (𝓞 F) F) * Matrix.vecMul (ratFinVec F ξ.1) g_fin.val j := by
          change ((w : AdeleRing (𝓞 F) F).2 * (radialIdele F t : AdeleRing (𝓞 F) F).2) * _ = _
          rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele,
            toFiniteIdele_radialIdele, Units.val_one, mul_one]
          congr 1
          change (∑ x : Fin n, ratAdelicVec F ξ.1 x * g.val x j).2 =
            ∑ x : Fin n, ratFinVec F ξ.1 x * (g.val x j).2
          rw [Prod.snd_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        have hy : (((IdeleGroup.toFiniteIdele (𝓞 F) F w)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
            FiniteAdeleRing (𝓞 F) F) *
            ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).2 ∈
            finiteIdealSubgroup F J₁ := hJ₁_sub ⟨(_, _), ⟨⟨w, hwW, rfl⟩, hfin_J j⟩, rfl⟩
        rwa [ha_fin, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hy
      intro i
      rw [← algebraMap_mem_finiteIdealSubgroup_iff F]
      have hid : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((M_g : F) * ξ.1 i) =
          ∑ j : Fin n, Matrix.vecMul (ratFinVec F ξ.1) g_fin.val j *
            ((M_g : FiniteAdeleRing (𝓞 F) F) * (g_fin⁻¹).val j i) := by
        have h1 : ratFinVec F ξ.1 i =
            Matrix.vecMul (Matrix.vecMul (ratFinVec F ξ.1) g_fin.val) (g_fin⁻¹).val i := by
          rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
        rw [map_mul, map_natCast, show algebraMap F _ (ξ.1 i) = ratFinVec F ξ.1 i from rfl, h1]
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hid]
      refine (finiteIdealSubgroup F J₁).sum_mem fun j _ ↦ ?_
      have hmul := mul_mem_finiteIdealSubgroup (hvec_J₁ j) (hMg_int j i)
      rwa [mul_one] at hmul
    rw [AdelicFactorizedVec.coe_apply, norm_mul]
    have hmaj_mem : maj ξ = g_maj ξ := Set.indicator_of_mem hmem_J₁ g_maj
    rw [hmaj_mem]
    let v_lat : Lₙ := inj_ξ ⟨ξ, hmem_J₁⟩
    have hv_ne : v_lat ≠ 0 := fun h0 ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ξ.2
      have h0_val : mixedVecToEuclid F n (fun i ↦ mixedEmbedding F ((M_g : F) * ξ.1 i)) =
          mixedVecToEuclid F n 0 :=
        (congrArg Subtype.val h0).trans (map_zero _).symm
      have hval0 : mixedEmbedding F ((M_g : F) * ξ.1 i₀) = mixedEmbedding F 0 :=
        (congrFun ((mixedVecToEuclid F n).injective h0_val) i₀).trans (map_zero _).symm
      exact mul_ne_zero hMg_F_ne hi₀ (mixedEmbedding_injective F hval0)
    have hv_ge_δ : δ ≤ ‖(v_lat : EuclidVec F n)‖ := hδ_le v_lat hv_ne
    let s_rad : ℝ := ((t : ℝ≥0) : ℝ) ^ ((d : ℝ)⁻¹)
    have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := lt_of_lt_of_le zero_lt_one ht_ge1
    have hs_pos : 0 < s_rad := Real.rpow_pos_of_pos ht_pos _
    have hs_ge1 : 1 ≤ s_rad := Real.one_le_rpow ht_ge1 (inv_nonneg.mpr hd_pos.le)
    have hsd : s_rad ^ d = ((t : ℝ≥0) : ℝ) := by
      dsimp only [s_rad]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    let u_arch : Fin n → mixedSpace F := fun j ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).1
    let w_inv_mix : mixedSpace F :=
      InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((w⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1
    have hw_inv_le : ‖w_inv_mix‖ ≤ C_W := (hCW₀ ⟨w, hwW, rfl⟩).trans (le_max_right 1 _)
    have hη_from_u : (fun i ↦ mixedEmbedding F ((M_g : F) * ξ.1 i)) =
        ((M_g : ℝ) * s_rad⁻¹) •
          Matrix.vecMul (fun j ↦ w_inv_mix * u_arch j) (g_mix⁻¹).val := by
      funext i
      have h1 : (fun j ↦ w_inv_mix * u_arch j) =
          s_rad • Matrix.vecMul (fun l ↦ mixedEmbedding F (ξ.1 l)) g_mix.val := by
        funext j
        have hrad_smul (z : mixedSpace F) :
            InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F t : AdeleRing (𝓞 F) F).1 * z =
            s_rad • z := by
          rw [ringEquiv_mixedSpace_radialIdele, mul_comm]
          ext w'
          · simp [mixedSpaceOfRealSpace_apply, s_rad, d, mul_comm]
          · simp [mixedSpaceOfRealSpace_apply, Complex.real_smul, s_rad, d, mul_comm]
        have hm1 : w_inv_mix * InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).1 =
            InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F t : AdeleRing (𝓞 F) F).1 *
              InfiniteAdeleRing.ringEquiv_mixedSpace F
                (Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).1 := by
          rw [← map_mul, ← map_mul]
          congr 1
          change ((w⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1 *
            (((w : AdeleRing (𝓞 F) F).1 * (radialIdele F t : AdeleRing (𝓞 F) F).1) * _) = _
          rw [← mul_assoc, ← mul_assoc]
          change (((w⁻¹ * w : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1) * _ * _ = _
          rw [inv_mul_cancel, Units.val_one, Prod.fst_one, one_mul]
        rw [hm1, hrad_smul, Pi.smul_apply]
        congr 1
        rw [Matrix.vecMul, dotProduct, Prod.fst_sum, map_sum, Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        change InfiniteAdeleRing.ringEquiv_mixedSpace F ((ratAdelicVec F ξ.1 l).1 *
            (g.val l j).1) = mixedEmbedding F (ξ.1 l) * g_mix.val l j
        rw [map_mul, ratAdelicVec_apply, AdeleRing.algebraMap_fst_def,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        rfl
      rw [h1, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one,
        Pi.smul_apply, Pi.smul_apply, smul_smul, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one,
        map_mul, map_natCast, Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul]
    have hvec_norm : ‖Matrix.vecMul (fun j ↦ w_inv_mix * u_arch j) (g_mix⁻¹).val‖ ≤
        (n : ℝ) * C_W * archGLNorm F n g * ‖u_arch‖ := by
      refine (pi_norm_le_iff_of_nonneg (by
        have ha1 : 0 ≤ archGLNorm F n g := zero_le_one.trans (le_max_left _ _)
        have : 0 ≤ C_W := zero_le_one.trans (le_max_left _ _)
        positivity)).mpr fun i ↦ ?_
      rw [Matrix.vecMul, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin n, ‖(w_inv_mix * u_arch j) * (g_mix⁻¹).val j i‖
          ≤ ∑ _j : Fin n, (C_W * ‖u_arch‖) * archGLNorm F n g := by
            refine Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans ?_
            have h1 : ‖w_inv_mix * u_arch j‖ ≤ C_W * ‖u_arch‖ :=
              (norm_mul_le _ _).trans (mul_le_mul hw_inv_le (norm_le_pi_norm u_arch j)
                (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
            have h2 : ‖(g_mix⁻¹).val j i‖ ≤ archGLNorm F n g := by
              have hs : ‖(g_mix⁻¹).val j i‖ ≤ ((Finset.univ.sup fun p : Fin n × Fin n ↦
                  ‖(g_mix⁻¹).val p.1 p.2‖₊ : ℝ≥0) : ℝ) := by
                exact_mod_cast Finset.le_sup
                  (f := fun p : Fin n × Fin n ↦ ‖(g_mix⁻¹).val p.1 p.2‖₊)
                  (Finset.mem_univ (j, i))
              exact hs.trans ((le_max_right _ _).trans (le_max_right _ _))
            exact mul_le_mul h1 h2 (norm_nonneg _) (by
              have : 0 ≤ C_W := zero_le_one.trans (le_max_left _ _)
              positivity)
        _ = (n : ℝ) * C_W * archGLNorm F n g * ‖u_arch‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hv_le_u : ‖(v_lat : EuclidVec F n)‖ * s_rad ≤
        C_op * (adelicGLNorm F n g) ^ 2 * ‖u_arch‖ := by
      have hv_eq : (v_lat : EuclidVec F n) =
          ((M_g : ℝ) * s_rad⁻¹) •
            mixedVecToEuclid F n (Matrix.vecMul (fun j ↦ w_inv_mix * u_arch j) (g_mix⁻¹).val) := by
        change mixedVecToEuclid F n (fun i ↦ mixedEmbedding F ((M_g : F) * ξ.1 i)) = _
        rw [hη_from_u, map_smul]
      have hd_ge1 : 1 ≤
          max (GodementJacquet.adelicDetNorm F g) ((GodementJacquet.adelicDetNorm F g)⁻¹) := by
        have hp := GodementJacquet.adelicDetNorm_pos g
        by_cases h1 : 1 ≤ GodementJacquet.adelicDetNorm F g
        · exact h1.trans (le_max_left _ _)
        · push Not at h1
          exact (one_le_inv₀ hp).mpr h1.le |>.trans (le_max_right _ _)
      have ha1 : 1 ≤ archGLNorm F n g := le_max_left _ _
      have hf1 : 1 ≤ finGLNorm F n g := hMg_le.trans' (by exact_mod_cast hMg_pos)
      have hMg_gl : (M_g : ℝ) ≤ adelicGLNorm F n g :=
        hMg_le.trans ((le_mul_of_one_le_left (zero_le_one.trans hf1) ha1).trans
          (le_mul_of_one_le_right (by positivity) hd_ge1))
      have ha_gl : archGLNorm F n g ≤ adelicGLNorm F n g :=
        (le_mul_of_one_le_right (zero_le_one.trans ha1) hf1).trans
          (le_mul_of_one_le_right (by positivity) hd_ge1)
      rw [hv_eq, _root_.norm_smul, Real.norm_of_nonneg (by positivity)]
      have hop := ContinuousLinearMap.le_opNorm
        (mixedVecToEuclid F n : (Fin n → mixedSpace F) →L[ℝ] EuclidVec F n)
        (Matrix.vecMul (fun j ↦ w_inv_mix * u_arch j) (g_mix⁻¹).val)
      have hop_le : ‖mixedVecToEuclid F n (Matrix.vecMul (fun j ↦ w_inv_mix * u_arch j)
          (g_mix⁻¹).val)‖ ≤ C_op * adelicGLNorm F n g * ‖u_arch‖ := by
        have hc1 : ‖(mixedVecToEuclid F n : (Fin n → mixedSpace F) →L[ℝ] EuclidVec F n)‖ *
            ((n : ℝ) * C_W) ≤ C_op := le_max_right 1 _
        refine hop.trans ((mul_le_mul_of_nonneg_left hvec_norm (norm_nonneg _)).trans ?_)
        calc ‖(mixedVecToEuclid F n : (Fin n → mixedSpace F) →L[ℝ] EuclidVec F n)‖ *
              ((n : ℝ) * C_W * archGLNorm F n g * ‖u_arch‖)
            = (‖(mixedVecToEuclid F n : (Fin n → mixedSpace F) →L[ℝ] EuclidVec F n)‖ *
                ((n : ℝ) * C_W)) * archGLNorm F n g * ‖u_arch‖ := by ring
          _ ≤ C_op * adelicGLNorm F n g * ‖u_arch‖ := by gcongr
      calc (((M_g : ℝ) * s_rad⁻¹) * ‖mixedVecToEuclid F n _‖) * s_rad
          = (M_g : ℝ) * ‖mixedVecToEuclid F n _‖ * (s_rad⁻¹ * s_rad) := by ring
        _ = (M_g : ℝ) * ‖mixedVecToEuclid F n _‖ := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
        _ ≤ adelicGLNorm F n g * (C_op * adelicGLNorm F n g * ‖u_arch‖) := by
            have : 0 ≤ C_op := zero_le_one.trans (le_max_left 1 _)
            have hg_nn : 0 ≤ adelicGLNorm F n g := zero_le_one.trans (one_le_adelicGLNorm F n g)
            exact mul_le_mul hMg_gl hop_le (norm_nonneg _) (by positivity)
        _ = C_op * (adelicGLNorm F n g) ^ 2 * ‖u_arch‖ := by ring
    have hsemi : ‖u_arch‖ ^ k * ‖Φ.arch u_arch‖ ≤ C_arch := by
      have hs0 := SchwartzMap.le_seminorm ℝ k 0 Φ.arch u_arch
      rw [norm_iteratedFDeriv_zero] at hs0
      exact hs0.trans (le_max_right 1 _)
    have hv_pos : 0 < ‖(v_lat : EuclidVec F n)‖ := lt_of_lt_of_le hδ_pos hv_ge_δ
    have hden_pos : 0 < ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r) := by
      positivity
    have hlow_vs : ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r) ≤
        (C_op * (adelicGLNorm F n g) ^ 2) ^ k * ‖u_arch‖ ^ k := by
      calc ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r)
          = (δ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r) * (((t : ℝ≥0) : ℝ) ^ N * 1) := by ring
        _ ≤ (‖(v_lat : EuclidVec F n)‖ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r) *
              (((t : ℝ≥0) : ℝ) ^ N * s_rad ^ r) := by
            have h1 := pow_le_pow_left₀ hδ_pos.le hv_ge_δ (d * N)
            have h2 : 1 ≤ s_rad ^ r := one_le_pow₀ hs_ge1
            gcongr
        _ = (‖(v_lat : EuclidVec F n)‖ * s_rad) ^ k := by
            dsimp only [k]
            rw [mul_pow, pow_add _ (d * N) r, pow_add _ (d * N) r, pow_mul s_rad d N, hsd]
        _ ≤ (C_op * (adelicGLNorm F n g) ^ 2 * ‖u_arch‖) ^ k :=
            pow_le_pow_left₀ (by positivity) hv_le_u k
        _ = (C_op * (adelicGLNorm F n g) ^ 2) ^ k * ‖u_arch‖ ^ k := mul_pow _ _ _
    have harch_le : ‖Φ.arch u_arch‖ ≤
        C_arch * C_op ^ k * (δ⁻¹ ^ (d * N)) * (adelicGLNorm F n g) ^ (2 * k) *
          (((t : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * ‖(v_lat : EuclidVec F n)‖⁻¹ ^ r := by
      have h1 : ‖Φ.arch u_arch‖ *
          (((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖(v_lat : EuclidVec F n)‖ ^ r)) ≤
          C_arch * (C_op * (adelicGLNorm F n g) ^ 2) ^ k := by
        calc ‖Φ.arch u_arch‖ * _
            ≤ ‖Φ.arch u_arch‖ * ((C_op * (adelicGLNorm F n g) ^ 2) ^ k * ‖u_arch‖ ^ k) :=
              mul_le_mul_of_nonneg_left hlow_vs (norm_nonneg _)
          _ = (C_op * (adelicGLNorm F n g) ^ 2) ^ k * (‖u_arch‖ ^ k * ‖Φ.arch u_arch‖) := by ring
          _ ≤ (C_op * (adelicGLNorm F n g) ^ 2) ^ k * C_arch :=
              mul_le_mul_of_nonneg_left hsemi (by
                have := one_le_adelicGLNorm F n g
                positivity)
          _ = C_arch * (C_op * (adelicGLNorm F n g) ^ 2) ^ k := mul_comm _ _
      refine ((le_div_iff₀ hden_pos).mpr h1).trans_eq ?_
      have ht_rpow : (((t : ℝ≥0) : ℝ) ^ N)⁻¹ = ((t : ℝ≥0) : ℝ) ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      rw [div_eq_mul_inv, mul_pow, ← pow_mul, mul_inv, mul_inv, ht_rpow, inv_pow, inv_pow]
      ring
    calc ‖Φ.arch u_arch‖ * ‖Φ.fin _‖
        ≤ (C_arch * C_op ^ k * (δ⁻¹ ^ (d * N)) * (adelicGLNorm F n g) ^ (2 * k) *
            (((t : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * ‖(v_lat : EuclidVec F n)‖⁻¹ ^ r) * C_fin :=
          mul_le_mul harch_le (hfin_bdd _) (norm_nonneg _) (by
            have := one_le_adelicGLNorm F n g
            positivity)
      _ = (((t : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * g_maj ξ := by
          dsimp only [g_maj, B₀, v_lat, inj_ξ]
          ring
  · push Not at hfin_J
    rw [AdelicFactorizedVec.coe_apply, hsupp _ hfin_J, mul_zero, norm_zero]
    have hmaj_nn : 0 ≤ maj ξ := Set.indicator_nonneg (fun _ _ ↦ by positivity) ξ
    have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := lt_of_lt_of_le zero_lt_one ht_ge1
    exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) hmaj_nn

/-- **Polynomial-in-Height Rapid Norm Decay of `vecTheta`**: for every `Φ : AdelicFactorizedVec F n`
and every decay exponent `N : ℕ`, there exist `C > 0` and `K : ℕ` such that
`‖vecTheta Φ g c‖ ≤ C * (adelicGLNorm F n g) ^ K * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ))`
for all `g ∈ GL_n(𝔸_F)` and all `c ∈ C_F` with `1 ≤ ‖c‖`. -/
theorem exists_norm_vecTheta_le_adelicGLNorm_pow {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (N : ℕ) :
    ∃ C > 0, ∃ K : ℕ, ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (c : IdeleClassGroup (𝓞 F) F),
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖vecTheta Φ g c‖ ≤
          C * (adelicGLNorm F n g) ^ K * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ)) := by
  obtain ⟨W, hW_comp, hW_lift⟩ := exists_isCompact_lift_normOne F
  obtain ⟨C, hC_pos, K, hmaj_all⟩ := exists_compact_radial_majorant Φ hW_comp N
  refine ⟨C, hC_pos, K, fun g c hc_ge1 ↦ ?_⟩
  obtain ⟨w, hwW, -, hc_eq⟩ := hW_lift c
  obtain ⟨maj, hmaj_sum, hmaj_spec⟩ := hmaj_all g
  obtain ⟨hterm, hsum_le⟩ := hmaj_spec w hwW (ideleClassNorm c) hc_ge1
  conv_lhs => rw [hc_eq, vecTheta_mk]
  have ht_nn : 0 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ)) :=
    Real.rpow_nonneg (coe_ideleClassNorm_pos c).le _
  calc ‖vecThetaIdele Φ g (w * radialIdele F (ideleClassNorm c))‖
      ≤ ∑' ξ : {v : Fin n → F // v ≠ 0},
          ‖Φ (fun j ↦ ((w * radialIdele F (ideleClassNorm c) : IdeleGroup (𝓞 F) F) :
            AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_vecThetaIdele Φ g _)
    _ ≤ ∑' ξ, (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * maj ξ :=
        (summable_norm_vecThetaIdele Φ g _).tsum_le_tsum hterm (hmaj_sum.mul_left _)
    _ = (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * ∑' ξ, maj ξ := tsum_mul_left
    _ ≤ (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ))) * (C * (adelicGLNorm F n g) ^ K) :=
        mul_le_mul_of_nonneg_left hsum_le ht_nn
    _ = C * (adelicGLNorm F n g) ^ K * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℝ)) := mul_comm _ _

/-- Continuity of `vecTheta Φ g` on `IdeleClassGroup (𝓞 F) F`. -/
theorem continuous_vecTheta {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Continuous (vecTheta Φ g) := by
  refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun a₀ ↦ ?_)
  have hcomp_eq : vecTheta Φ g ∘ QuotientGroup.mk = vecThetaIdele Φ g :=
    funext (vecTheta_mk Φ g)
  rw [hcomp_eq]
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds a₀
  obtain ⟨_, _, _, hmaj_all⟩ := exists_compact_radial_majorant Φ hK₀_comp 0
  obtain ⟨maj, hmaj_sum, hmaj_spec⟩ := hmaj_all g
  obtain ⟨I_f, _, Q_f, -, -, hcoset_f⟩ := exists_fin_coset_sum Φ
  have hfin_c : Continuous Φ.fin := by
    rw [funext hcoset_f]
    refine continuous_finsetSum Q_f fun q _ ↦ continuous_const.mul <|
      continuous_finsetProd Finset.univ fun i _ ↦ continuous_iff_continuousAt.mpr fun b ↦ ?_
    let S_q := ratFinVec F q i +ᵥ finIdealSet F I_f
    have hopen : IsOpen S_q := (isOpen_finiteIdealSubgroup F I_f).vadd _
    have hcl : IsClosed S_q :=
      ((finiteIdealSubgroup F I_f).isClosed_of_isOpen (isOpen_finiteIdealSubgroup F I_f)).vadd _
    by_cases hb : b i ∈ S_q
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((continuous_apply i).continuousAt.preimage_mem_nhds (hopen.mem_nhds hb))
        fun y hy ↦ (Set.indicator_of_mem hy _).symm)
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((continuous_apply i).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hb))
        fun y hy ↦ (Set.indicator_of_notMem hy _).symm)
  have hcont_term (ξ : {v : Fin n → F // v ≠ 0}) :
      Continuous (fun a : IdeleGroup (𝓞 F) F ↦
        Φ (fun j ↦ (a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j)) := by
    have harch_c : Continuous (fun a : IdeleGroup (𝓞 F) F ↦
        Φ.arch (fun j ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((a : AdeleRing (𝓞 F) F) * Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).1)) :=
      Φ.arch.continuous.comp (continuous_pi fun j ↦
        (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
          (continuous_fst.comp ((Units.continuous_val.comp continuous_id).mul continuous_const)))
    have hfin_comp : Continuous (fun a : IdeleGroup (𝓞 F) F ↦
        Φ.fin (fun j ↦ ((a : AdeleRing (𝓞 F) F) *
          Matrix.vecMul (ratAdelicVec F ξ.1) g.val j).2)) :=
      hfin_c.comp (continuous_pi fun j ↦
        continuous_snd.comp ((Units.continuous_val.comp continuous_id).mul continuous_const))
    exact (harch_c.mul hfin_comp).congr fun a ↦ (AdelicFactorizedVec.coe_apply Φ _).symm
  refine (continuousOn_tsum (fun ξ ↦ (hcont_term ξ).continuousOn) hmaj_sum
    fun ξ a haK ↦ ?_).continuousAt hK₀_nhds
  have ht := (hmaj_spec a haK 1 (by simp)).1 ξ
  simpa [map_one, mul_one] using ht

end AdelicMatrixHeightAndDecay

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

end PaperLib
end
