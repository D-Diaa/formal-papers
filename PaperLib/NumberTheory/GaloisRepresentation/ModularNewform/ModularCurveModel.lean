module

public import PaperLib.NumberTheory.ModularForms.UniformizerDescent
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic

import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Separation
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Boundary
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Function Field Model, Places, and Cuspidal Manin Boundary on $X_1(L)$

For every integer level $L \ge 5$, this module constructs the compactified modular curve
$X_1(L)$, its meromorphic Tate normal form coordinates $(a_L, b_L)$ generating the complex
meromorphic function field $\mathcal{M}(X_1(L)) = \mathbb{C}(j, a_L, b_L)$, the bijection
$X_1(L) \simeq \mathrm{Place}(\mathcal{M}(X_1(L))/\mathbb{C})$ identifying analytic and valuation
orders, and the cuspidal Manin boundary homomorphism identifying parabolic-trivial homomorphisms
on $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ with homomorphisms out of
$\ker(\partial : \mathbb{M}_0(\Gamma; \mathbb{Z}) \to
\mathbb{Z}[\Gamma \backslash \mathbb{P}^1(\mathbb{Q})])$, under standard Lean axioms.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PeriodPair Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.EisensteinSeries TauCeti.Fuchsian TauCeti.ModularGroup TensorProduct UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel

/-! ### 1. Compactified Modular Curve `X1 L` and Meromorphic Tate Normal Form Functions -/

/-- The compactified modular curve $X_1(L)$ for level $L \in \mathbb{N}$. -/
abbrev X1 (L : ℕ) : Type := ((Gamma1 L).map sl2zToPSL2R).CompactifiedQuotient

scoped instance instFiniteIndexGamma1 (L : ℕ) [NeZero L] : (Gamma1 L).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)

scoped instance instCompactSpaceX1 (L : ℕ) [NeZero L] : CompactSpace (X1 L) :=
  (Gamma1 L).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Finite holomorphic $j$-covering $j_{\Gamma_1(L)} : X_1(L) \to \widehat{\mathbb{C}}$. -/
@[expose]
def jGamma1 (L : ℕ) [NeZero L] : RiemannSurface.FiniteHolomorphicMap (X1 L) (OnePoint ℂ) :=
  jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap (Gamma1 L).map_sl2zToPSL2R_le_range_psl2zToPSL2R)

theorem coe_jGamma1 (L : ℕ) [NeZero L] : ⇑(jGamma1 L) =
    jSphere ∘ compactifiedQuotientMap (Gamma1 L).map_sl2zToPSL2R_le_range_psl2zToPSL2R := by
  simp [jGamma1, RiemannSurface.FiniteHolomorphicMap.coe_comp, coe_jFiniteHolomorphicMap]

@[simp] theorem jGamma1_ofQuotient_mk (L : ℕ) [NeZero L] (z : ℍ) :
    jGamma1 L (.ofQuotient (Quotient.mk'' z)) = (TauCeti.ModularForm.j z : OnePoint ℂ) := by
  rw [coe_jGamma1, Function.comp_apply, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk, jSphere_ofQuotient, jQuotient_mk]

@[simp] theorem jGamma1_ofCusp (L : ℕ) [NeZero L] (C : ((Gamma1 L).map sl2zToPSL2R).CuspOrbit) :
    jGamma1 L (.ofCusp C) = (∞ : OnePoint ℂ) := by
  rw [coe_jGamma1, Function.comp_apply, compactifiedQuotientMap_ofCusp, jSphere_ofCusp]

theorem branchValues_jGamma1_subset (L : ℕ) [NeZero L] :
    ((jGamma1 L).branchValues : Set (OnePoint ℂ)) ⊆
      {((0 : ℂ) : OnePoint ℂ), ((1728 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
  intro y hy; unfold jGamma1 at hy
  rw [RiemannSurface.FiniteHolomorphicMap.branchValues_comp] at hy
  have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false,
      RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
    rintro ⟨u, -, hlt⟩
    have hle := RiemannSurface.localMultiplicity_le_degree jFiniteHolomorphicMap u
    have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    omega
  rw [hjbr, Set.union_empty] at hy; rcases hy with ⟨u, hu, rfl⟩; rw [coe_jFiniteHolomorphicMap]
  rcases TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
    (Gamma1 L).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu with ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
  · rw [ellipticOrbits_psl2zToPSL2RRange] at hq; rcases hq with rfl | rfl
    · exact Or.inl (coe_jBiholomorph ▸ jBiholomorph_ρ)
    · exact Or.inr (Or.inl (coe_jBiholomorph ▸ jBiholomorph_I))
  · exact Or.inr (Or.inr (jSphere_ofCusp C))

/-- Pulling back rational functions along `jGamma1 L`. -/
@[expose] def ratFuncHomX1 (L : ℕ) [NeZero L] :
    RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1 L) (jGamma1 L).holomorphic
    (jGamma1 L).nonconstant).comp RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom

theorem ratFuncHomX1_injective (L : ℕ) [NeZero L] : Function.Injective (ratFuncHomX1 L) :=
  (RiemannSurface.MeromorphicFunction.comapₐ_injective _ _ _).comp
    RiemannSurface.MeromorphicFunction.ratFuncEquiv.injective

/-- The `RatFunc ℂ`-algebra structure on $\mathcal{M}(X_1(L))$ induced by the modular
$j$-invariant pullback `ratFuncHomX1 L`. -/
scoped instance instAlgebraRatFuncMeromorphicFunctionX1 (L : ℕ) [NeZero L] :
    Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) :=
  (ratFuncHomX1 L).toRingHom.toAlgebra

scoped instance instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 (L : ℕ) [NeZero L] :
    IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) :=
  IsScalarTower.of_algebraMap_eq' (ratFuncHomX1 L).comp_algebraMap.symm

theorem algebraMap_ratFuncX1 (L : ℕ) [NeZero L] :
    algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) =
      (ratFuncHomX1 L).toRingHom := rfl

scoped instance instIsIntegralRatFuncMeromorphicFunctionX1 (L : ℕ) [NeZero L] :
    Algebra.IsIntegral (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) :=
  ⟨fun g ↦ RiemannSurface.MeromorphicFunction.isIntegral_ratFunc (jGamma1 L) g
    (algebraMap_ratFuncX1 L)⟩

/-- The modular invariant $j$ viewed as an element of $\mathcal{M}(X_1(L))$. -/
@[expose] def jFuncX1 (L : ℕ) [NeZero L] : RiemannSurface.MeromorphicFunction (X1 L) :=
  RiemannSurface.MeromorphicFunction.comap (jGamma1 L) (jGamma1 L).holomorphic
    (jGamma1 L).nonconstant RiemannSurface.MeromorphicFunction.coordinate

@[simp] theorem jFuncX1_apply (L : ℕ) [NeZero L] (x : X1 L) : jFuncX1 L x = jGamma1 L x := by
  simp [jFuncX1, RiemannSurface.MeromorphicFunction.comap_apply,
    RiemannSurface.MeromorphicFunction.coordinate_apply]

theorem jFuncX1_eq_algebraMap_X (L : ℕ) [NeZero L] :
    jFuncX1 L = algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) RatFunc.X := by
  simp [jFuncX1, algebraMap_ratFuncX1, ratFuncHomX1,
    RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.ratFuncEquiv_X]

private lemma zeroOne_vecMul_gamma1 {L : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 L) :
    (![0, 1] : Fin 2 → ZMod L) ᵥ* ((γ : SL(2, ZMod L)) : Matrix (Fin 2) (Fin 2) (ZMod L)) =
      ![0, 1] := by
  obtain ⟨-, h11, h10⟩ := (Gamma1_mem L γ).mp hγ; ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, h10, h11]

private def weightedG2Gamma1 (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
  _root_.ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedG2MF (Pi.single (![0, 1] : Fin 2 → ZMod L) 1)) <| by
      rintro _ ⟨γ, hγ, rfl⟩; rw [coe_weightedG2MF]
      change weightedG2 (Pi.single ![0, 1] 1) ∣[(2 : ℤ)] γ = weightedG2 (Pi.single ![0, 1] 1)
      rw [weightedG2_single_slash, zeroOne_vecMul_gamma1 hγ]

private def weightedE3Gamma1 (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 3 :=
  _root_.ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedEisensteinSeriesMF (Pi.single (![0, 1] : Fin 2 → ZMod L) 1) (by norm_num)) <| by
      rintro _ ⟨γ, hγ, rfl⟩; rw [coe_weightedEisensteinSeriesMF]
      change weightedEisensteinSeries (Pi.single ![0, 1] 1) 3 ∣[(3 : ℤ)] γ = _
      rw [weightedEisensteinSeries_slash_apply]; congr 1; ext a; simp only [Pi.single_apply]
      exact if_congr (by rw [Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv, ← map_inv,
        inv_inv, zeroOne_vecMul_gamma1 hγ]) rfl rfl

private def wpGamma1MF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
  ((L : ℂ) ^ 2) • weightedG2Gamma1 L

private def dwpGamma1MF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 3 :=
  (-2 * (L : ℂ) ^ 3) • weightedE3Gamma1 L

private def g2Gamma1MF (L : ℕ) :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
  (4 * (Real.pi : ℂ) ^ 4 / 3) •
    _root_.ModularForm.restrict (Subgroup.map_le_range _ _) _root_.ModularForm.E₄

private def g3Gamma1MF (L : ℕ) :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 6 :=
  (8 * (Real.pi : ℂ) ^ 6 / 27) •
    _root_.ModularForm.restrict (Subgroup.map_le_range _ _) _root_.ModularForm.E₆

private def psi3Gamma1MF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 8 :=
  (3 : ℂ) • ((wpGamma1MF L).mul (wpGamma1MF L) |>.mul ((wpGamma1MF L).mul (wpGamma1MF L))
      |>.mcast (by omega)) -
    (3 / 2 : ℂ) • ((g2Gamma1MF L).mul ((wpGamma1MF L).mul (wpGamma1MF L)) |>.mcast (by omega)) -
    (3 : ℂ) • ((g3Gamma1MF L).mul (wpGamma1MF L) |>.mcast (by omega)) -
    (1 / 16 : ℂ) • ((g2Gamma1MF L).mul (g2Gamma1MF L) |>.mcast (by omega))

private lemma wpGamma1MF_apply {L : ℕ} [NeZero L] (hL : 2 ≤ L) (z : ℍ) :
    wpGamma1MF L z = ℘[z.periodPair] (1 / L) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L ▸ Nat.mod_eq_of_lt (by omega)
  have hw := weightedG2_single_apply (![0, 1] : Fin 2 → ZMod L) z
  simp only [Matrix.cons_val_zero, ZMod.val_zero, Nat.cast_zero, zero_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h1, Nat.cast_one, zero_add] at hw
  unfold wpGamma1MF weightedG2Gamma1
  rw [_root_.smul_apply, smul_eq_mul, _root_.ModularForm.coe_ofSlashInvariant, coe_weightedG2MF,
    hw, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hL0), one_mul]

private lemma dwpGamma1MF_apply (L : ℕ) [NeZero L] (z : ℍ) :
    dwpGamma1MF L z = ℘'[z.periodPair] (1 / L) := by
  have h := derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries (N := L) ![0, 1] z
  have hb : (((↑) : ℤ → ZMod L) ∘ (![0, 1] : Fin 2 → ℤ)) = (![0, 1] : Fin 2 → ZMod L) := by
    ext i; fin_cases i <;> simp
  simp only [Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_one, zero_add, hb] at h
  unfold dwpGamma1MF weightedE3Gamma1
  rw [_root_.smul_apply, smul_eq_mul, _root_.ModularForm.coe_ofSlashInvariant,
    coe_weightedEisensteinSeriesMF, ← h]

private lemma psi3Gamma1MF_apply {L : ℕ} [NeZero L] (hL : 2 ≤ L) (z : ℍ) :
    psi3Gamma1MF L z = z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / L)) := by
  have hg2 : g2Gamma1MF L z = z.periodPair.g₂ := (g₂_periodPair z).symm
  have hg3 : g3Gamma1MF L z = z.periodPair.g₃ := (g₃_periodPair z).symm
  unfold psi3Gamma1MF
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.ModularForm.coe_mcast,
    _root_.ModularForm.coe_mul, Pi.mul_apply, smul_eq_mul, wpGamma1MF_apply hL z, hg2, hg3,
    WeierstrassCurve.eval_Ψ₃, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
    weierstrassCurve_a₄, weierstrassCurve_a₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

/-- Weight-`12` numerator modular form on $\Gamma_1(L)$ for the Tate coefficient $a_L$. -/
def tateANumMF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 :=
  ((2 : ℂ) • psi3Gamma1MF L).mul
    ((3 : ℂ) • (((wpGamma1MF L).mul (wpGamma1MF L)).mcast (by omega : (2 : ℤ) + 2 = 4)) -
      (1 / 4 : ℂ) • g2Gamma1MF L) |>.mcast (by omega : (8 : ℤ) + 4 = 12)

/-- Weight-`12` nowhere-vanishing denominator $\wp'(1/L)^4$ on $\Gamma_1(L)$ for $a_L$. -/
def tateADenMF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 :=
  ((dwpGamma1MF L).mul (dwpGamma1MF L)).mul ((dwpGamma1MF L).mul (dwpGamma1MF L))
    |>.mcast (by omega)

/-- Weight-`24` numerator modular form on $\Gamma_1(L)$ for the Tate coefficient $b_L$. -/
def tateBNumMF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 24 :=
  ((psi3Gamma1MF L).mul (psi3Gamma1MF L)).mul (psi3Gamma1MF L) |>.mcast (by omega)

/-- Weight-`24` nowhere-vanishing denominator $\wp'(1/L)^8$ on $\Gamma_1(L)$ for $b_L$. -/
def tateBDenMF (L : ℕ) [NeZero L] :
    ModularForm ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 24 :=
  (tateADenMF L).mul (tateADenMF L) |>.mcast (by omega)

theorem tateADenMF_apply (L : ℕ) [NeZero L] (z : ℍ) :
    tateADenMF L z = ℘'[z.periodPair] (1 / L) ^ 4 := by
  unfold tateADenMF
  simp only [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
    dwpGamma1MF_apply]; ring

theorem tateBDenMF_apply (L : ℕ) [NeZero L] (z : ℍ) :
    tateBDenMF L z = ℘'[z.periodPair] (1 / L) ^ 8 := by
  unfold tateBDenMF
  simp only [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
    tateADenMF_apply]; ring

theorem tateADenMF_ne_zero {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) : tateADenMF L z ≠ 0 :=
  tateADenMF_apply L z ▸ pow_ne_zero 4 (derivWeierstrassP_periodPair_one_div_ne_zero hL z)

theorem tateBDenMF_ne_zero {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) : tateBDenMF L z ≠ 0 :=
  tateBDenMF_apply L z ▸ pow_ne_zero 8 (derivWeierstrassP_periodPair_one_div_ne_zero hL z)

theorem tateANumMF_div_tateADenMF {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) :
    tateANumMF L z / tateADenMF L z = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
  have hg2 : g2Gamma1MF L z = z.periodPair.g₂ := (g₂_periodPair z).symm
  rw [tateNormalFormCoeffs_pointedWeierstrassCurve, tateADenMF_apply]; congr 1; unfold tateANumMF
  simp only [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul, psi3Gamma1MF_apply (by omega : 2 ≤ L),
    wpGamma1MF_apply (by omega : 2 ≤ L), hg2]; ring

theorem tateBNumMF_div_tateBDenMF {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) :
    tateBNumMF L z / tateBDenMF L z = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  rw [tateNormalFormCoeffs_pointedWeierstrassCurve, tateBDenMF_apply]; congr 1; unfold tateBNumMF
  simp only [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
    psi3Gamma1MF_apply (by omega : 2 ≤ L)]; ring

/-- Meromorphic Tate normal form coefficient $a_L \in \mathcal{M}(X_1(L))$. -/
def tateA (L : ℕ) [NeZero L] : RiemannSurface.MeromorphicFunction (X1 L) :=
  Subgroup.compactifiedQuotientComap (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le
    (_root_.ModularForm.exists_meromorphicFunction_div (tateANumMF L) (tateADenMF L)).choose

/-- Meromorphic Tate normal form coefficient $b_L \in \mathcal{M}(X_1(L))$. -/
def tateB (L : ℕ) [NeZero L] : RiemannSurface.MeromorphicFunction (X1 L) :=
  Subgroup.compactifiedQuotientComap (Subgroup.detOnePSLImage_map_mapGL (Gamma1 L)).symm.le
    (_root_.ModularForm.exists_meromorphicFunction_div (tateBNumMF L) (tateBDenMF L)).choose

theorem tateA_ofQuotient_mk {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) :
    tateA L (.ofQuotient (Quotient.mk'' z)) =
      ((z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 : OnePoint ℂ) := by
  have hspec := (_root_.ModularForm.exists_meromorphicFunction_div (tateANumMF L)
    (tateADenMF L)).choose_spec.2 z (tateADenMF_ne_zero hL z)
  unfold tateA; rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk]
  exact hspec.trans (congrArg OnePoint.some (tateANumMF_div_tateADenMF hL z))

theorem tateB_ofQuotient_mk {L : ℕ} (hL : 3 ≤ L) [NeZero L] (z : ℍ) :
    tateB L (.ofQuotient (Quotient.mk'' z)) =
      ((z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 : OnePoint ℂ) := by
  have hspec := (_root_.ModularForm.exists_meromorphicFunction_div (tateBNumMF L)
    (tateBDenMF L)).choose_spec.2 z (tateBDenMF_ne_zero hL z)
  unfold tateB; rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk]
  exact hspec.trans (congrArg OnePoint.some (tateBNumMF_div_tateBDenMF hL z))

/-- `tateA L` and `tateB L` separate all interior $\Gamma_1(L)$-orbits on $X_1(L)$ for $L \ge 4$. -/
theorem tateA_eq_and_tateB_eq_iff_ofQuotient_eq {L : ℕ} (hL : 4 ≤ L) [NeZero L] (z z' : ℍ) :
    (tateA L (.ofQuotient (Quotient.mk'' z)) = tateA L (.ofQuotient (Quotient.mk'' z')) ∧
      tateB L (.ofQuotient (Quotient.mk'' z)) = tateB L (.ofQuotient (Quotient.mk'' z'))) ↔
      (.ofQuotient (Quotient.mk'' z) : X1 L) = .ofQuotient (Quotient.mk'' z') := by
  rw [tateA_ofQuotient_mk (by omega) z, tateA_ofQuotient_mk (by omega) z',
    tateB_ofQuotient_mk (by omega) z, tateB_ofQuotient_mk (by omega) z',
    OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, ← Prod.ext_iff,
    tateNormalFormCoeffs_pointedWeierstrassCurve_eq_iff hL, CompactifiedQuotient.ofQuotient.injEq,
    Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨⟨sl2zToPSL2R γ⁻¹, Subgroup.mem_map.mpr ⟨γ⁻¹, inv_mem hγ, rfl⟩⟩, ?_⟩,
    fun ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, h⟩ ↦ ⟨γ⁻¹, inv_mem hγ, ?_⟩⟩
  · subst h; change sl2zToPSL2R γ⁻¹ • (γ • z) = z; rw [sl2zToPSL2R_smul, inv_smul_smul]
  · change sl2zToPSL2R γ • z' = z at h; rw [sl2zToPSL2R_smul] at h; rw [← h, inv_smul_smul]

private theorem exists_unbranched_fiber_injOn_linear_comb {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    ∃ (y₀ : OnePoint ℂ) (c : ℂ), y₀ ∉ (jGamma1 L).branchValues ∧
      (∀ x ∈ (jGamma1 L) ⁻¹' {y₀}, (tateA L + c • tateB L) x ≠ (∞ : OnePoint ℂ)) ∧
      ((jGamma1 L) ⁻¹' {y₀}).InjOn (tateA L + c • tateB L) := by
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix _ _ ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  let B : Set ℍ := (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
    (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ})
  have hB_count : B.Countable := (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  obtain ⟨t, ht⟩ : ((Set.univ : Set ℝ) \ ((fun z : ℍ ↦ (z : ℂ).re) '' B)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h ↦
      Set.not_countable_univ ((hB_count.image _).mono (Set.sdiff_eq_empty.1 h))
  let z₀ : ℍ := ⟨t + Complex.I, by simp⟩
  have hz₀ : z₀ ∉ B := fun hz ↦ ht.2 ⟨z₀, hz, by simp [z₀]⟩
  let y₀ : OnePoint ℂ := (TauCeti.ModularForm.j z₀ : OnePoint ℂ)
  have hy₀ : y₀ ∉ (jGamma1 L).branchValues := by
    intro hy; rcases branchValues_jGamma1_subset L hy with hj0 | hj1728 | hjinf
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj0).trans TauCeti.ModularForm.j_ρ.symm).symm
      exact hz₀ (Or.inr (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj1728).trans TauCeti.ModularForm.j_I.symm).symm
      exact hz₀ (Or.inl (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · exact OnePoint.coe_ne_infty _ hjinf
  let s : Set (X1 L) := (jGamma1 L) ⁻¹' {y₀}
  have hs_fin : s.Finite := (jGamma1 L).finite_fiber y₀
  have hs_int : ∀ x ∈ s, ∃ z : ℍ, x = .ofQuotient (Quotient.mk'' z) := fun x hx ↦ by
    cases x with
    | ofCusp C =>
      rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma1_ofCusp] at hx
      exact (OnePoint.coe_ne_infty _ hx.symm).elim
    | ofQuotient p => induction p using Quotient.inductionOn' with | h z => exact ⟨z, rfl⟩
  have hfinA : ∀ x ∈ s, tateA L x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := hs_int x hx
    rw [tateA_ofQuotient_mk (by omega)]; exact OnePoint.coe_ne_infty _
  have hfinB : ∀ x ∈ s, tateB L x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := hs_int x hx
    rw [tateB_ofQuotient_mk (by omega)]; exact OnePoint.coe_ne_infty _
  let badPairs := {p : X1 L × X1 L | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ tateB L p.1 ≠ tateB L p.2}
  let ratio : X1 L × X1 L → ℂ := fun p ↦
    -((tateA L).finitePart p.1 - (tateA L).finitePart p.2) /
      ((tateB L).finitePart p.1 - (tateB L).finitePart p.2)
  obtain ⟨c, hc⟩ := (((hs_fin.prod hs_fin).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩ :
    badPairs.Finite).image ratio).exists_notMem
  refine ⟨y₀, c, hy₀, fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
  · have hcb : (c • tateB L) x ≠ (∞ : OnePoint ℂ) := by
      rw [Algebra.smul_def, RiemannSurface.MeromorphicFunction.mul_apply (by simp) (hfinB x hx)]
      exact OnePoint.coe_ne_infty _
    rw [RiemannSurface.MeromorphicFunction.add_apply (hfinA x hx) hcb]
    exact OnePoint.coe_ne_infty _
  · by_contra hne
    obtain ⟨z₁, rfl⟩ := hs_int x₁ hx₁; obtain ⟨z₂, rfl⟩ := hs_int x₂ hx₂
    have ha₁ := tateA_ofQuotient_mk (L := L) (by omega) z₁
    have ha₂ := tateA_ofQuotient_mk (L := L) (by omega) z₂
    have hb₁ := tateB_ofQuotient_mk (L := L) (by omega) z₁
    have hb₂ := tateB_ofQuotient_mk (L := L) (by omega) z₂
    have hval (z : ℍ) : (tateA L + c • tateB L) (.ofQuotient (Quotient.mk'' z)) =
        (((z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 +
          c * (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 : ℂ) : OnePoint ℂ) := by
      have hc_eq : (algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 L)) c)
          (.ofQuotient (Quotient.mk'' z)) = (c : OnePoint ℂ) := by
        rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]
      exact RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
        (tateA_ofQuotient_mk (by omega) z)
        (Algebra.smul_def c (tateB L) ▸
          RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hc_eq
            (tateB_ofQuotient_mk (by omega) z))
    rw [hval z₁, hval z₂, OnePoint.coe_eq_coe] at heq
    by_cases hB :
        tateB L (.ofQuotient (Quotient.mk'' z₁)) = tateB L (.ofQuotient (Quotient.mk'' z₂))
    · have hB' := OnePoint.coe_injective (hb₁.symm.trans (hB.trans hb₂))
      have hA' : (z₁.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 =
          (z₂.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
        linear_combination heq - c * hB'
      exact hne ((tateA_eq_and_tateB_eq_iff_ofQuotient_eq hL z₁ z₂).mp ⟨by rw [ha₁, ha₂, hA'], hB⟩)
    · have hB_ne : (tateB L).finitePart (.ofQuotient (Quotient.mk'' z₁)) -
          (tateB L).finitePart (.ofQuotient (Quotient.mk'' z₂)) ≠ 0 := by
        rw [RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hb₁,
          RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hb₂, sub_ne_zero]
        exact fun h ↦ hB (by rw [hb₁, hb₂, h])
      refine hc ⟨(.ofQuotient (Quotient.mk'' z₁), .ofQuotient (Quotient.mk'' z₂)),
        ⟨hx₁, hx₂, hne, hB⟩, ?_⟩
      simp only [ratio, RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ha₁,
        RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ha₂,
        RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hb₁,
        RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hb₂] at hB_ne ⊢
      rw [div_eq_iff hB_ne]; linear_combination -heq

/-- For $L \ge 5$, `jFuncX1 L`, `tateA L`, and `tateB L` generate $\mathcal{M}(X_1(L))$ over
$\mathbb{C}$. -/
theorem adjoin_jFuncX1_tateA_tateB_eq_top {L : ℕ} (hL : 5 ≤ L) :
    have : NeZero L := ⟨by omega⟩
    IntermediateField.adjoin ℂ
      ({jFuncX1 L, tateA L, tateB L} : Set (RiemannSurface.MeromorphicFunction (X1 L))) = ⊤ := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨y₀, c, hy₀, hfin, hinj⟩ := exists_unbranched_fiber_injOn_linear_comb (L := L) (by omega)
  have htop := RiemannSurface.MeromorphicFunction.adjoin_simple_eq_top_of_injOn_fiber (jGamma1 L)
    (algebraMap_ratFuncX1 L) (tateA L + c • tateB L) hy₀ hfin hinj
  let K := IntermediateField.adjoin ℂ
    ({jFuncX1 L, tateA L, tateB L} : Set (RiemannSurface.MeromorphicFunction (X1 L)))
  have hjK : jFuncX1 L ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have haK : tateA L ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hbK : tateB L ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hpK (P : Polynomial ℂ) : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L))
      (algebraMap (Polynomial ℂ) _ P) ∈ K := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add]; exact K.add_mem ih₁ ih₂
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      refine K.mul_mem ?_ (pow_mem ?_ m)
      · rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ),
          ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ)]
        exact K.algebraMap_mem a
      · rw [RatFunc.algebraMap_X, ← jFuncX1_eq_algebraMap_X]; exact hjK
  have hrK (r : RatFunc ℂ) :
      algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) r ∈ K := by
    induction r using RatFunc.induction_on with
    | f p q _ =>
      rw [div_eq_mul_inv, map_mul, map_inv₀]; exact K.mul_mem (hpK p) (K.inv_mem (hpK q))
  let K' : IntermediateField (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) :=
    { K.toSubfield with algebraMap_mem' := hrK }
  have huK' : tateA L + c • tateB L ∈ K' := K.add_mem haK (K.smul_mem hbK)
  have hle : IntermediateField.adjoin (RatFunc ℂ) {tateA L + c • tateB L} ≤ K' :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr huK')
  rw [eq_top_iff]
  intro g _
  have hg : g ∈ K' := hle (htop.symm ▸ IntermediateField.mem_top)
  exact hg

theorem finiteDimensional_ratFunc_meromorphicFunction_X1 {L : ℕ} (hL : 5 ≤ L) :
    have : NeZero L := ⟨by omega⟩
    FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨y₀, c, hy₀, hfin, hinj⟩ := exists_unbranched_fiber_injOn_linear_comb (L := L) (by omega)
  have htop := RiemannSurface.MeromorphicFunction.adjoin_simple_eq_top_of_injOn_fiber (jGamma1 L)
    (algebraMap_ratFuncX1 L) (tateA L + c • tateB L) hy₀ hfin hinj
  have hfd := IntermediateField.adjoin.finiteDimensional
    (RiemannSurface.MeromorphicFunction.isIntegral_ratFunc (jGamma1 L) (tateA L + c • tateB L)
      (algebraMap_ratFuncX1 L))
  rw [htop] at hfd; exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem finrank_ratFunc_meromorphicFunction_X1 {L : ℕ} (hL : 5 ≤ L) :
    have : NeZero L := ⟨by omega⟩
    Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) =
      RiemannSurface.degree (jGamma1 L) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨y₀, c, hy₀, -, hinj⟩ := exists_unbranched_fiber_injOn_linear_comb (L := L) (by omega)
  exact RiemannSurface.MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber
    (jGamma1 L) (algebraMap_ratFuncX1 L) hy₀ fun x hx x' hx' hne ↦
      ⟨tateA L + c • tateB L, fun heq ↦ hne (hinj hx hx' heq)⟩

/-- $\mathcal{M}(X_1(L))$ is an algebraic function field in one variable over $\mathbb{C}$ for
every $L \ge 5$. -/
theorem isFunctionField_X1 {L : ℕ} (hL : 5 ≤ L) :
    IsFunctionField ℂ (RiemannSurface.MeromorphicFunction (X1 L)) := by
  have : NeZero L := ⟨by omega⟩
  have _fd := finiteDimensional_ratFunc_meromorphicFunction_X1 hL
  exact IsFunctionField.finite_extension (IsFunctionField.ratFunc ℂ)

/-- $\mathbb{C}$ is integrally closed in $\mathcal{M}(X_1(L))$ for every $L \in \mathbb{N}$. -/
theorem isIntegrallyClosedIn_X1 (L : ℕ) :
    IsIntegrallyClosedIn ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
  isIntegrallyClosedIn_of_isAlgClosed

/-! ### 2A. Cuspidal Manin Boundary Map and Parabolic Homomorphism Isomorphism -/

/-- Rational cusp orbits $\Gamma \backslash \mathbb{P}^1(\mathbb{Q})$ under $\Gamma \le
\mathrm{SL}_2(\mathbb{Z})$. -/
abbrev CuspOrbitQ (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ)) (OnePoint ℚ)

private lemma eq_evalCusp_smul_one {R : Type*} [CommRing R]
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) :
    P = ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) P •
      (1 : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) := by
  have hp : (P : MvPolynomial (Fin 2) R) ∈ (1 : Submodule R (MvPolynomial (Fin 2) R)) := by
    simpa only [MvPolynomial.homogeneousSubmodule_zero] using P.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp hp
  have hc' : (P : MvPolynomial (Fin 2) R) = MvPolynomial.C c := by
    rw [← hc, MvPolynomial.algebraMap_eq]
  apply Subtype.ext
  change (P : MvPolynomial (Fin 2) R) = ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) P • 1
  rw [ModularSymbols.evalCusp_infty, hc', MvPolynomial.eval_C, Algebra.smul_def, mul_one,
    MvPolynomial.algebraMap_eq]

private lemma binaryFormRep_zero_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) :
    binaryFormRep R 0 (MulOpposite.op M) P = P := by
  have h1 : binaryFormRep R 0 (MulOpposite.op M) 1 = 1 :=
    Subtype.ext (by simp [coe_binaryFormRep_apply])
  conv_lhs => rw [eq_evalCusp_smul_one P, _root_.map_smul, h1]
  exact (eq_evalCusp_smul_one P).symm

private lemma binaryFormSLRep_zero_apply {R : Type*} [CommRing R] (g : SL(2, ℤ))
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) :
    ModularSymbols.binaryFormSLRep R 0 g P = P := by
  rw [ModularSymbols.binaryFormSLRep_apply, binaryFormRep_zero_apply]

private def cuspOrbitProjLinear (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    MonoidAlgebra R (OnePoint ℚ) →ₗ[R] MonoidAlgebra R (CuspOrbitQ Γ) :=
  Finsupp.linearCombination R (fun α ↦ MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ) 1) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma cuspOrbitProjLinear_single (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (α : OnePoint ℚ) (r : R) :
    cuspOrbitProjLinear R Γ (MonoidAlgebra.single α r) =
      MonoidAlgebra.single (Quotient.mk'' α) r := by simp [cuspOrbitProjLinear]

private lemma cuspOrbitProjLinear_divisorRep (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (D : MonoidAlgebra R (OnePoint ℚ)) :
    cuspOrbitProjLinear R Γ (ModularSymbols.divisorRep R γ D) = cuspOrbitProjLinear R Γ D := by
  induction D using MonoidAlgebra.induction_linear with
  | zero => simp
  | add D₁ D₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single α r =>
    rw [ModularSymbols.divisorRep_single, cuspOrbitProjLinear_single, cuspOrbitProjLinear_single]
    congr 1; apply Quotient.sound'; rw [MulAction.orbitRel_apply]
    exact ⟨⟨Matrix.SpecialLinearGroup.mapGL ℚ γ, Subgroup.mem_map_of_mem _ hγ⟩, rfl⟩

/-- The cuspidal boundary homomorphism $\partial : \mathbb{M}_0(\Gamma; R) \to
R[\Gamma \backslash \mathbb{P}^1(\mathbb{Q})]$ sending `symbol Γ α β 1` to `[α]_Γ - [β]_Γ`. -/
def cuspOrbitBoundary (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    ModularSymbols R Γ 0 →ₗ[R] MonoidAlgebra R (CuspOrbitQ Γ) :=
  Representation.Coinvariants.lift _
    ((TensorProduct.rid R (MonoidAlgebra R (CuspOrbitQ Γ))).toLinearMap ∘ₗ
      TensorProduct.map (cuspOrbitProjLinear R Γ ∘ₗ (ModularSymbols.degreeZero R).subtype)
        (ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ)))
    fun γ ↦ TensorProduct.ext' fun D P ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, ModularSymbols.symbolRep_tmul, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Submodule.coe_subtype,
        ModularSymbols.coe_degreeZeroRep_apply, binaryFormSLRep_zero_apply,
        cuspOrbitProjLinear_divisorRep R Γ γ.2]

theorem cuspOrbitBoundary_symbol (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (α β : OnePoint ℚ) :
    cuspOrbitBoundary R Γ (ModularSymbols.symbol Γ α β 1) =
      MonoidAlgebra.single (Quotient.mk'' α) 1 - MonoidAlgebra.single (Quotient.mk'' β) 1 := by
  unfold cuspOrbitBoundary; rw [ModularSymbols.symbol_apply, Representation.Coinvariants.lift_mk]
  have h1 : ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) 1 = 1 := by
    rw [ModularSymbols.evalCusp_infty]; simp
  simp [h1, cuspOrbitProjLinear_single]

/-- Subgroup of parabolic-trivial group homomorphisms $\Gamma \to M$. -/
@[expose] def parabolicHomSubgroup (Γ : Subgroup SL(2, ℤ)) (M : Type*) [CommGroup M] :
    Subgroup (↥Γ →* M) where
  carrier := { χ | ∀ (γ : ↥Γ) (α : OnePoint ℚ),
    Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α = α → χ γ = 1 }
  one_mem' _ _ _ := rfl
  mul_mem' h₁ h₂ γ α hα := by simp [h₁ γ α hα, h₂ γ α hα]
  inv_mem' h γ α hα := by simp [h γ α hα]

/-- Additive subgroup of parabolic-trivial homomorphisms `Additive ↥Γ →+ A`. -/
@[expose] def parabolicAddHomSubgroup (Γ : Subgroup SL(2, ℤ)) (A : Type*) [AddCommGroup A] :
    AddSubgroup (Additive ↥Γ →+ A) where
  carrier := { χ | ∀ (γ : ↥Γ) (α : OnePoint ℚ),
    Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α = α → χ (Additive.ofMul γ) = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ γ α hα := by simp [h₁ γ α hα, h₂ γ α hα]
  neg_mem' h γ α hα := by simp [h γ α hα]

theorem mem_parabolicHomSubgroup_iff {Γ : Subgroup SL(2, ℤ)} {M : Type*} [CommGroup M]
    {χ : ↥Γ →* M} :
    χ ∈ parabolicHomSubgroup Γ M ↔
      ∀ (γ : ↥Γ) (α : OnePoint ℚ), Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α = α → χ γ = 1 :=
  Iff.rfl

theorem mem_parabolicAddHomSubgroup_iff {Γ : Subgroup SL(2, ℤ)} {A : Type*}
    [AddCommGroup A] {χ : Additive ↥Γ →+ A} :
    χ ∈ parabolicAddHomSubgroup Γ A ↔
      ∀ (γ : ↥Γ) (α : OnePoint ℚ),
        Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α = α → χ (Additive.ofMul γ) = 0 :=
  Iff.rfl

private lemma symbol_mapGL_smul_sub_eq_infty (Γ : Subgroup SL(2, ℤ)) (γ : ↥Γ) (α : OnePoint ℚ) :
    ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α) α
        (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
      ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1 := by
  have h1 : ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α)
      (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ))
      (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
      ModularSymbols.symbol Γ α (∞ : OnePoint ℚ) 1 := by
    rw [ModularSymbols.symbol_mapGL_smul Γ γ.2, binaryFormRep_zero_apply]
  have h2 := LinearMap.congr_fun (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) Γ
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α) α (∞ : OnePoint ℚ)) 1
  have h3 := LinearMap.congr_fun (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) Γ
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α)
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ)) 1
  simp only [LinearMap.add_apply] at h2 h3; rw [h1, add_comm] at h3
  exact add_right_cancel (h2.trans h3.symm)

/-- The canonical Manin homomorphism `Additive ↥Γ →+ ker(cuspOrbitBoundary ℤ Γ)` sending
$\gamma \in \Gamma$ to $\{\gamma \infty, \infty\}$. -/
@[expose] def maninKerHom (Γ : Subgroup SL(2, ℤ)) :
    Additive ↥Γ →+ LinearMap.ker (cuspOrbitBoundary ℤ Γ) where
  toFun g :=
    ⟨ModularSymbols.symbol Γ
        (Matrix.SpecialLinearGroup.mapGL ℚ (Additive.toMul g).1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1, by
      rw [LinearMap.mem_ker, cuspOrbitBoundary_symbol, sub_eq_zero]; congr 1
      apply Quotient.sound'; rw [MulAction.orbitRel_apply]
      exact ⟨⟨Matrix.SpecialLinearGroup.mapGL ℚ (Additive.toMul g).1,
        Subgroup.mem_map_of_mem _ (Additive.toMul g).2⟩, rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' g₁ g₂ := Subtype.ext <| by
    let γ₁ := Additive.toMul g₁; let γ₂ := Additive.toMul g₂
    change ModularSymbols.symbol Γ
        (Matrix.SpecialLinearGroup.mapGL ℚ (γ₁.1 * γ₂.1) • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 =
      ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ₁.1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1 +
      ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ₂.1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1
    rw [map_mul, mul_smul, ← symbol_mapGL_smul_sub_eq_infty Γ γ₁
      (Matrix.SpecialLinearGroup.mapGL ℚ γ₂.1 • (∞ : OnePoint ℚ))]
    exact (LinearMap.congr_fun (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) Γ
      (Matrix.SpecialLinearGroup.mapGL ℚ γ₁.1 •
        (Matrix.SpecialLinearGroup.mapGL ℚ γ₂.1 • (∞ : OnePoint ℚ)))
      (Matrix.SpecialLinearGroup.mapGL ℚ γ₂.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ)) 1).symm

private def cuspLift (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) : ↥Γ :=
  have hrel : MulAction.orbitRel (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ)) (OnePoint ℚ)
      α (Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ)) :=
    Quotient.exact' (Quotient.out_eq (Quotient.mk'' α : CuspOrbitQ Γ)).symm
  let g := (MulAction.orbitRel_apply.mp hrel).choose
  ⟨(Subgroup.mem_map.mp g.2).choose, (Subgroup.mem_map.mp g.2).choose_spec.1⟩

private lemma cuspLift_smul (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) :
    Matrix.SpecialLinearGroup.mapGL ℚ (cuspLift Γ α).1 •
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) = α := by
  have hrel : MulAction.orbitRel (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ)) (OnePoint ℚ)
      α (Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ)) :=
    Quotient.exact' (Quotient.out_eq (Quotient.mk'' α : CuspOrbitQ Γ)).symm
  let g := (MulAction.orbitRel_apply.mp hrel).choose
  have hmap : Matrix.SpecialLinearGroup.mapGL ℚ (cuspLift Γ α).1 = g.1 :=
    (Subgroup.mem_map.mp g.2).choose_spec.2
  rw [hmap]; exact (MulAction.orbitRel_apply.mp hrel).choose_spec

private lemma parabolic_cuspLift_smul {Γ : Subgroup SL(2, ℤ)} {A : Type*} [AddCommGroup A]
    (χ : parabolicAddHomSubgroup Γ A) (δ : ↥Γ) (α : OnePoint ℚ) :
    χ.1 (Additive.ofMul (cuspLift Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α))) =
      χ.1 (Additive.ofMul δ) + χ.1 (Additive.ofMul (cuspLift Γ α)) := by
  have hquot : (Quotient.mk'' (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α) : CuspOrbitQ Γ) =
      Quotient.mk'' α := by
    apply Quotient.sound'; rw [MulAction.orbitRel_apply]
    exact ⟨⟨Matrix.SpecialLinearGroup.mapGL ℚ δ.1, Subgroup.mem_map_of_mem _ δ.2⟩, rfl⟩
  let γ₁ := cuspLift Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α); let γ₂ := δ * cuspLift Γ α
  have hfix : Matrix.SpecialLinearGroup.mapGL ℚ (γ₁⁻¹ * γ₂).1 •
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) =
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) := by
    change Matrix.SpecialLinearGroup.mapGL ℚ (γ₁.1⁻¹ * (δ.1 * (cuspLift Γ α).1)) • _ = _
    rw [map_mul, map_mul, mul_smul, mul_smul, cuspLift_smul, map_inv, inv_smul_eq_iff]
    have h1 := cuspLift_smul Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α)
    rw [hquot] at h1; exact h1.symm
  have h0 := χ.2 (γ₁⁻¹ * γ₂) _ hfix
  rw [ofMul_mul, map_add, ofMul_inv, map_neg, neg_add_eq_zero] at h0; rw [h0, ofMul_mul, map_add]

private def cuspOutLift (Γ : Subgroup SL(2, ℤ)) :
    MonoidAlgebra ℤ (CuspOrbitQ Γ) →ₗ[ℤ] MonoidAlgebra ℤ (OnePoint ℚ) :=
  Finsupp.linearCombination ℤ (fun q : CuspOrbitQ Γ ↦ MonoidAlgebra.single q.out (1 : ℤ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private lemma cuspOutLift_proj_single (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) (r : ℤ) :
    cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ (MonoidAlgebra.single α r)) =
      MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out r := by
  simp [cuspOutLift, cuspOrbitProjLinear_single]

private def modularSymbolMk (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    ModularSymbols.degreeZero R ⊗[R] MvPolynomial.homogeneousSubmodule (Fin 2) R 0 →ₗ[R]
      ModularSymbols R Γ 0 :=
  Representation.Coinvariants.mk _

private lemma modularSymbolMk_surjective (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (modularSymbolMk R Γ) :=
  Representation.Coinvariants.mk_surjective _

private lemma cuspOrbitBoundary_modularSymbolMk (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (D : ModularSymbols.degreeZero R) :
    cuspOrbitBoundary R Γ (modularSymbolMk R Γ
      (D ⊗ₜ[R] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) R 0))) =
      cuspOrbitProjLinear R Γ D.1 := by
  unfold cuspOrbitBoundary modularSymbolMk
  rw [Representation.Coinvariants.lift_mk]
  have h1 : ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) 1 = 1 := by
    rw [ModularSymbols.evalCusp_infty]; simp
  simp [h1]

private lemma modularSymbolMk_single_sub_single (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ))
    (α β : OnePoint ℚ) :
    modularSymbolMk R Γ
      ((⟨MonoidAlgebra.single α 1 - MonoidAlgebra.single β 1,
        ModularSymbols.single_sub_single_mem_degreeZero α β⟩ : ModularSymbols.degreeZero R) ⊗ₜ[R]
        (1 : MvPolynomial.homogeneousSubmodule (Fin 2) R 0)) =
      ModularSymbols.symbol Γ α β 1 := by
  dsimp only [modularSymbolMk]; rw [← ModularSymbols.symbol_apply]

private lemma coinvariants_mk_exists_tmul_one (Γ : Subgroup SL(2, ℤ))
    (t : ModularSymbols.degreeZero ℤ ⊗[ℤ] MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) :
    ∃ D : ModularSymbols.degreeZero ℤ,
      modularSymbolMk ℤ Γ t =
        modularSymbolMk ℤ Γ (D ⊗ₜ[ℤ] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) := by
  induction t using TensorProduct.inductionOn with
  | tmul D P =>
    refine ⟨ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ) P • D, ?_⟩
    conv_lhs => rw [eq_evalCusp_smul_one P, tmul_smul]
    rw [smul_tmul']
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨D₁, h₁⟩ := ih₁; obtain ⟨D₂, h₂⟩ := ih₂
    exact ⟨D₁ + D₂, by rw [map_add, h₁, h₂, add_tmul, map_add]⟩

private lemma sub_cuspOutLift_mem_degreeZero (Γ : Subgroup SL(2, ℤ))
    (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
    E - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ E) ∈ ModularSymbols.degreeZero ℤ := by
  induction E using MonoidAlgebra.induction_linear with
  | zero => simp
  | add E₁ E₂ ih₁ ih₂ => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ih₁ ih₂
  | single α r =>
    rw [cuspOutLift_proj_single, ModularSymbols.mem_degreeZero_iff, map_sub,
      ModularSymbols.degree_single, ModularSymbols.degree_single, sub_self]

private lemma exists_maninKerHom_eq_sub_cuspOutLift (Γ : Subgroup SL(2, ℤ))
    (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
    ∃ g : Additive ↥Γ, (maninKerHom Γ g).1 =
      modularSymbolMk ℤ Γ
        ((⟨E - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ E),
          sub_cuspOutLift_mem_degreeZero Γ E⟩ : ModularSymbols.degreeZero ℤ) ⊗ₜ[ℤ]
          (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) := by
  induction E using MonoidAlgebra.induction_linear with
  | zero =>
    have h0 : (⟨(0 : MonoidAlgebra ℤ (OnePoint ℚ)) -
        cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ 0),
        sub_cuspOutLift_mem_degreeZero Γ 0⟩ : ModularSymbols.degreeZero ℤ) = 0 :=
      Subtype.ext (by simp)
    exact ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, h0, zero_tmul, map_zero]⟩
  | add E₁ E₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁⟩ := ih₁; obtain ⟨g₂, hg₂⟩ := ih₂
    have hsub : (⟨E₁ + E₂ - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ (E₁ + E₂)),
        sub_cuspOutLift_mem_degreeZero Γ (E₁ + E₂)⟩ : ModularSymbols.degreeZero ℤ) =
        ⟨E₁ - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ E₁),
          sub_cuspOutLift_mem_degreeZero Γ E₁⟩ +
          ⟨E₂ - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ E₂),
            sub_cuspOutLift_mem_degreeZero Γ E₂⟩ :=
      Subtype.ext (by simp [add_sub_add_comm])
    exact ⟨g₁ + g₂, by rw [map_add, AddMemClass.coe_add, hg₁, hg₂, hsub, add_tmul, map_add]⟩
  | single α r =>
    have hsub : (⟨MonoidAlgebra.single α r -
        cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ (MonoidAlgebra.single α r)),
        sub_cuspOutLift_mem_degreeZero Γ (MonoidAlgebra.single α r)⟩ :
        ModularSymbols.degreeZero ℤ) =
        r • ⟨MonoidAlgebra.single α 1 -
          MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
          ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ := by
      apply Subtype.ext
      change MonoidAlgebra.single α r -
          cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ (MonoidAlgebra.single α r)) =
        r • (MonoidAlgebra.single α 1 -
          MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1)
      rw [cuspOutLift_proj_single]; simp [smul_sub]
    refine ⟨r • Additive.ofMul (cuspLift Γ α), ?_⟩
    have htm : (r • (⟨MonoidAlgebra.single α 1 -
        MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
        ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ :
          ModularSymbols.degreeZero ℤ)) ⊗ₜ[ℤ]
        (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
        r • (⟨MonoidAlgebra.single α 1 -
          MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
          ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ ⊗ₜ[ℤ]
          (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) :=
      smul_tmul' r _ _
    rw [map_zsmul, AddSubgroupClass.coe_zsmul, hsub, htm, map_zsmul]
    refine congrArg (r • ·) ?_
    change ModularSymbols.symbol Γ
        (Matrix.SpecialLinearGroup.mapGL ℚ (cuspLift Γ α).1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1 = _
    rw [modularSymbolMk_single_sub_single]
    have hsym := (symbol_mapGL_smul_sub_eq_infty Γ (cuspLift Γ α)
      (Quotient.mk'' α : CuspOrbitQ Γ).out).symm
    rw [cuspLift_smul Γ α] at hsym; exact hsym

private lemma maninKerHom_surjective (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (maninKerHom Γ) := by
  rintro ⟨x, hx⟩
  obtain ⟨t, ht⟩ := modularSymbolMk_surjective ℤ Γ x
  obtain ⟨D, hD⟩ := coinvariants_mk_exists_tmul_one Γ t
  have hD_ker : cuspOrbitProjLinear ℤ Γ D.1 = 0 := by
    rw [← cuspOrbitBoundary_modularSymbolMk ℤ Γ D, ← hD, ht]
    exact LinearMap.mem_ker.mp hx
  obtain ⟨g, hg⟩ := exists_maninKerHom_eq_sub_cuspOutLift Γ D.1
  have hD_eq : (⟨D.1 - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ D.1),
      sub_cuspOutLift_mem_degreeZero Γ D.1⟩ : ModularSymbols.degreeZero ℤ) = D := by
    apply Subtype.ext
    change (D : MonoidAlgebra ℤ (OnePoint ℚ)) - cuspOutLift Γ (cuspOrbitProjLinear ℤ Γ D.1) = D.1
    rw [hD_ker, map_zero, sub_zero]
  refine ⟨g, Subtype.ext ?_⟩
  rw [hg, hD_eq, ← hD, ht]

private def maninPullback (Γ : Subgroup SL(2, ℤ)) {A : Type*} [AddCommGroup A]
    (φ : LinearMap.ker (cuspOrbitBoundary ℤ Γ) →+ A) : parabolicAddHomSubgroup Γ A :=
  ⟨φ.comp (maninKerHom Γ), fun γ α hα ↦ by
    simp only [AddMonoidHom.comp_apply]
    have h0 : maninKerHom Γ (Additive.ofMul γ) = 0 := Subtype.ext <| by
      change ModularSymbols.symbol Γ
        (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 = 0
      rw [← symbol_mapGL_smul_sub_eq_infty Γ γ α, hα, ModularSymbols.symbol_self,
        LinearMap.zero_apply]
    rw [h0, map_zero]⟩

private def maninExtendHom (Γ : Subgroup SL(2, ℤ)) {A : Type*} [AddCommGroup A]
    (χ : parabolicAddHomSubgroup Γ A) : ModularSymbols ℤ Γ 0 →+ A :=
  let fDiv : MonoidAlgebra ℤ (OnePoint ℚ) →ₗ[ℤ] A :=
    Finsupp.linearCombination ℤ (fun α ↦ χ.1 (Additive.ofMul (cuspLift Γ α))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  (Representation.Coinvariants.lift _
    ((TensorProduct.rid ℤ A).toLinearMap ∘ₗ
      TensorProduct.map (fDiv ∘ₗ (ModularSymbols.degreeZero ℤ).subtype)
        (ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ)))
    fun δ ↦ TensorProduct.ext' fun D P ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, ModularSymbols.symbolRep_tmul, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Submodule.coe_subtype,
        ModularSymbols.coe_degreeZeroRep_apply, binaryFormSLRep_zero_apply]
      congr 1
      have hdeg0 : ModularSymbols.degree ℤ D.1 = 0 := ModularSymbols.mem_degreeZero_iff.mp D.2
      have hsumD (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
          fDiv (ModularSymbols.divisorRep ℤ δ.1 E) =
            ModularSymbols.degree ℤ E • χ.1 (Additive.ofMul δ) + fDiv E := by
        induction E using MonoidAlgebra.induction_linear with
        | zero => simp
        | add E₁ E₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, add_zsmul, map_add]; abel
        | single α r => simp [fDiv, parabolic_cuspLift_smul χ δ α, smul_add]
      rw [hsumD D.1, hdeg0, zero_smul, zero_add]).toAddMonoidHom

private lemma maninExtendHom_maninKerHom (Γ : Subgroup SL(2, ℤ)) {A : Type*} [AddCommGroup A]
    (χ : parabolicAddHomSubgroup Γ A) (γ : ↥Γ) :
    maninExtendHom Γ χ (maninKerHom Γ (Additive.ofMul γ)).1 = χ.1 (Additive.ofMul γ) := by
  have h1 : ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ) 1 = 1 := by
    rw [ModularSymbols.evalCusp_infty]; simp
  change maninExtendHom Γ χ (ModularSymbols.symbol Γ
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) = _
  unfold maninExtendHom
  rw [ModularSymbols.symbol_apply, LinearMap.toAddMonoidHom_coe,
    Representation.Coinvariants.lift_mk]; simp [h1, parabolic_cuspLift_smul χ γ (∞ : OnePoint ℚ)]

/-- Canonical Manin isomorphism between homomorphisms out of `ker(cuspOrbitBoundary ℤ Γ)` and
parabolic-trivial homomorphisms on `Γ`. -/
def kerCuspOrbitBoundaryHomEquiv (Γ : Subgroup SL(2, ℤ)) (A : Type*) [AddCommGroup A] :
    (LinearMap.ker (cuspOrbitBoundary ℤ Γ) →+ A) ≃+ parabolicAddHomSubgroup Γ A where
  toFun := maninPullback Γ
  invFun χ := (maninExtendHom Γ χ).comp
    (LinearMap.ker (cuspOrbitBoundary ℤ Γ)).subtype.toAddMonoidHom
  left_inv φ := by
    ext x; obtain ⟨g, rfl⟩ := maninKerHom_surjective Γ x; let γ := Additive.toMul g
    change maninExtendHom Γ (maninPullback Γ φ) (maninKerHom Γ (Additive.ofMul γ)).1 =
      φ (maninKerHom Γ (Additive.ofMul γ))
    rw [maninExtendHom_maninKerHom]; rfl
  right_inv χ := Subtype.ext <| AddMonoidHom.ext fun g ↦ by
    let γ := Additive.toMul g
    change maninExtendHom Γ χ (maninKerHom Γ (Additive.ofMul γ)).1 = χ.1 (Additive.ofMul γ)
    exact maninExtendHom_maninKerHom Γ χ γ
  map_add' _ _ := rfl

/-- For finite-index $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ and any finite abelian group $A$,
`parabolicAddHomSubgroup Γ A` is finite. -/
theorem finite_parabolicAddHomSubgroup (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (parabolicAddHomSubgroup Γ A) := by
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := ModularSymbols ℤ Γ 0)
  refine Finite.of_injective (fun χ (i : Fin m) ↦ maninExtendHom Γ χ (b i)) fun χ₁ χ₂ h ↦ ?_
  have hext : maninExtendHom Γ χ₁ = maninExtendHom Γ χ₂ := by
    ext x; have hx : x ∈ Submodule.span ℤ (Set.range b) := hb.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    obtain ⟨i, rfl⟩ := hy; exact congrFun h i
  refine Subtype.ext (AddMonoidHom.ext fun g ↦ ?_); let γ := Additive.toMul g
  change χ₁.1 (Additive.ofMul γ) = χ₂.1 (Additive.ofMul γ)
  rw [← maninExtendHom_maninKerHom Γ χ₁ γ, ← maninExtendHom_maninKerHom Γ χ₂ γ, hext]

/-! ### 2B. Analytic Kummer–Picard Isomorphism on `X1 L` -/

private lemma order_eq_of_unit_mul_unif {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] [CompactSpace X] (x : X)
    {t : RiemannSurface.MeromorphicFunction X} (ht0 : t ≠ 0)
    {u : RiemannSurface.MeromorphicFunction X} (hu0 : u ≠ 0)
    (hu_ord : RiemannSurface.MeromorphicFunction.order x u = 0) (m : ℤ) :
    RiemannSurface.MeromorphicFunction.order x (t ^ m * u) =
      ↑m * RiemannSurface.MeromorphicFunction.order x t := by
  let ut := Units.mk0 t ht0
  let uu := Units.mk0 u hu0
  have h1 : (RiemannSurface.MeromorphicFunction.orderSystem X).ord x
      (Additive.ofMul (ut ^ m * uu)) =
      m * (RiemannSurface.MeromorphicFunction.orderSystem X).ord x (Additive.ofMul ut) +
        (RiemannSurface.MeromorphicFunction.orderSystem X).ord x (Additive.ofMul uu) := by
    rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, smul_eq_mul]
  have hu_sys :
      (RiemannSurface.MeromorphicFunction.orderSystem X).ord x (Additive.ofMul uu) = 0 := by
    rw [← WithTop.coe_inj, RiemannSurface.MeromorphicFunction.coe_ord_orderSystem]; exact hu_ord
  rw [hu_sys, add_zero, ← WithTop.coe_inj,
    RiemannSurface.MeromorphicFunction.coe_ord_orderSystem, WithTop.coe_mul,
    RiemannSurface.MeromorphicFunction.coe_ord_orderSystem] at h1
  simpa [ut, uu] using h1

private lemma order_unit_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] (x : X)
    (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction X))
    (hint : ∀ f : RiemannSurface.MeromorphicFunction X, f ∈ P.integers ↔ f x ≠ (∞ : OnePoint ℂ))
    (v : P.integersˣ) :
    RiemannSurface.MeromorphicFunction.order x (v : RiemannSurface.MeromorphicFunction X) = 0 := by
  have hv_ne : (v : RiemannSurface.MeromorphicFunction X) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have h1 : (0 : WithTop ℤ) ≤
      RiemannSurface.MeromorphicFunction.order x (v : RiemannSurface.MeromorphicFunction X) :=
    RiemannSurface.MeromorphicFunction.order_nonneg_iff.mpr ((hint _).mp v.1.2)
  have h2 : (0 : WithTop ℤ) ≤
      RiemannSurface.MeromorphicFunction.order x (v : RiemannSurface.MeromorphicFunction X)⁻¹ := by
    have hinv : ((v⁻¹ : P.integersˣ) : RiemannSurface.MeromorphicFunction X) =
        (v : RiemannSurface.MeromorphicFunction X)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by exact_mod_cast v.mul_inv)
    exact hinv ▸ RiemannSurface.MeromorphicFunction.order_nonneg_iff.mpr ((hint _).mp (v⁻¹).1.2)
  rw [AddValuation.map_inv] at h2
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hv_ne)
  rw [← hz] at h1 h2 ⊢
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_nonneg] at h2
  have hz1 : 0 ≤ z := WithTop.coe_nonneg.mp h1
  rw [show z = 0 by omega]; rfl

private def regularSubringAtX1 (L : ℕ) (x : X1 L) :
    ValuationSubring (RiemannSurface.MeromorphicFunction (X1 L)) where
  toSubring :=
    { carrier := { f : RiemannSurface.MeromorphicFunction (X1 L) | f x ≠ (∞ : OnePoint ℂ) }
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.add_apply ha hb]; simp
      neg_mem' := fun ha ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.neg_apply ha]; simp
      mul_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq, RiemannSurface.MeromorphicFunction.mul_apply ha hb]; simp }
  mem_or_inv_mem' f := by
    by_cases hf : f x = (∞ : OnePoint ℂ)
    · exact Or.inr <| by
        change f⁻¹ x ≠ (∞ : OnePoint ℂ)
        rw [RiemannSurface.MeromorphicFunction.inv_apply_of_eq_infty hf]; simp
    · exact Or.inl hf

private lemma regularSubringAtX1_hk (L : ℕ) (x : X1 L) (c : ℂ) :
    algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 L)) c ∈ regularSubringAtX1 L x := by
  change (algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 L)) c) x ≠ (∞ : OnePoint ℂ)
  rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]; exact OnePoint.coe_ne_infty _

private lemma regularSubringAtX1_ne_top (L : ℕ) [NeZero L] (x : X1 L) :
    regularSubringAtX1 L x ≠ ⊤ := by
  intro htop
  obtain ⟨u, hu, hu0⟩ :=
    RiemannSurface.MeromorphicFunction.exists_ne_zero_apply_eq_zero (jGamma1 L x)
  let g := RiemannSurface.MeromorphicFunction.comap (jGamma1 L) (jGamma1 L).holomorphic
    (jGamma1 L).nonconstant u
  have hg0 : g ≠ 0 := fun h ↦ hu (RiemannSurface.MeromorphicFunction.comapₐ_injective
    (jGamma1 L) (jGamma1 L).holomorphic (jGamma1 L).nonconstant
    (by simpa [g, RiemannSurface.MeromorphicFunction.comapₐ_apply] using h))
  have hord : (0 : WithTop ℤ) < RiemannSurface.MeromorphicFunction.order x g :=
    RiemannSurface.MeromorphicFunction.order_pos_iff.mpr
      (by rw [RiemannSurface.MeromorphicFunction.comap_apply, hu0])
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hg0)
  have hinv : RiemannSurface.MeromorphicFunction.order x g⁻¹ < 0 := by
    rw [AddValuation.map_inv, ← hk, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_lt_zero]
    have hkpos : 0 < k := WithTop.coe_pos.mp (hk ▸ hord); omega
  exact (htop.symm ▸ trivial : g⁻¹ ∈ regularSubringAtX1 L x)
    (RiemannSurface.MeromorphicFunction.order_neg_iff.mp hinv)

/-- Algebraic place of $\mathcal{M}(X_1(L)) / \mathbb{C}$ attached to $x \in X_1(L)$. -/
def placeOfPointX1 {L : ℕ} (hL : 5 ≤ L) (x : X1 L) :
    TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
  have : NeZero L := ⟨by omega⟩
  TauCeti.Place.ofValuationSubring (isFunctionField_X1 hL)
    (regularSubringAtX1_hk L x) (regularSubringAtX1_ne_top L x)

theorem integers_placeOfPointX1 {L : ℕ} (hL : 5 ≤ L) (x : X1 L)
    (f : RiemannSurface.MeromorphicFunction (X1 L)) :
    f ∈ (placeOfPointX1 hL x).integers ↔ f x ≠ (∞ : OnePoint ℂ) := by
  have : NeZero L := ⟨by omega⟩
  have h := TauCeti.Place.integers_ofValuationSubring (isFunctionField_X1 hL)
    (regularSubringAtX1_hk L x) (regularSubringAtX1_ne_top L x)
  unfold placeOfPointX1; rw [h]; rfl

private lemma placeOfPointX1_restrict_eq {L : ℕ} (hL : 5 ≤ L) [NeZero L] (x : X1 L) :
    (placeOfPointX1 hL x).restrict ℂ (RatFunc ℂ) =
      PaperLib.ModularCurve.spherePlace (jGamma1 L x) := by
  apply TauCeti.Place.integers_injective; ext r
  rw [TauCeti.Place.mem_integers_restrict_iff, integers_placeOfPointX1,
    PaperLib.ModularCurve.mem_integers_spherePlace_iff, algebraMap_ratFuncX1]
  change (ratFuncHomX1 L r) x ≠ (∞ : OnePoint ℂ) ↔ _
  rw [ratFuncHomX1, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply]

private lemma order_uniformizer_eq_nat_X1 {L : ℕ} (hL : 5 ≤ L) (x : X1 L)
    {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    (hP : P = placeOfPointX1 hL x) {t : RiemannSurface.MeromorphicFunction (X1 L)}
    (ht : P.valuation.IsUniformizer t) :
    ∃ k : ℕ, 1 ≤ k ∧ RiemannSurface.MeromorphicFunction.order x t = (k : WithTop ℤ) := by
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  have htinv_inf : t⁻¹ x = (∞ : OnePoint ℂ) := by
    by_contra hne; have hmem := (hP ▸ integers_placeOfPointX1 hL x t⁻¹).mpr hne
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv, ht1] at hmem; omega
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp
    (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr ht0)
  have hlt := RiemannSurface.MeromorphicFunction.order_neg_iff.mpr htinv_inf
  rw [AddValuation.map_inv, ← hz, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    WithTop.coe_lt_zero] at hlt
  exact ⟨z.toNat, by omega, hz.symm.trans (congrArg ((↑) : ℤ → WithTop ℤ)
    (Int.toNat_of_nonneg (by omega)).symm)⟩

private lemma order_algebraMap_unif_mul_X1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] (x : X1 L)
    {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    (hP : P = placeOfPointX1 hL x) {t : RiemannSurface.MeromorphicFunction (X1 L)}
    (ht : P.valuation.IsUniformizer t) {k : ℕ}
    (hk : RiemannSurface.MeromorphicFunction.order x t = (k : WithTop ℤ)) :
    (P.ord (algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L))
      (TauCeti.Place.exists_isUniformizer
        (PaperLib.ModularCurve.spherePlace (jGamma1 L x))).choose) : ℤ) * (k : ℤ) =
      (RiemannSurface.localMultiplicity (jGamma1 L) x : ℤ) := by
  let y := jGamma1 L x
  let u := (TauCeti.Place.exists_isUniformizer (PaperLib.ModularCurve.spherePlace y)).choose
  have hu1 : (PaperLib.ModularCurve.spherePlace y).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
      (TauCeti.Place.exists_isUniformizer (PaperLib.ModularCurve.spherePlace y)).choose_spec
  have hu0 : u ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at hu1; omega
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  let g := algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 L)) u
  have hg0 : g ≠ 0 := fun h ↦ hu0 (ratFuncHomX1_injective L (h.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hg0
  have hv_ne : (v : RiemannSurface.MeromorphicFunction (X1 L)) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero x P (fun f ↦ hP ▸ integers_placeOfPointX1 hL x f) v
  have hord_alg : RiemannSurface.MeromorphicFunction.order x g =
      (((P.ord g : ℤ) * (k : ℤ) : ℤ) : WithTop ℤ) := by
    have hmul := order_eq_of_unit_mul_unif x ht0 hv_ne hv0 (P.ord g)
    conv_lhs => rw [hv]
    rw [hmul, hk]; push_cast; rfl
  have hg_comap : g = RiemannSurface.MeromorphicFunction.comap (jGamma1 L) (jGamma1 L).holomorphic
      (jGamma1 L).nonconstant (RiemannSurface.MeromorphicFunction.ratFuncEquiv u) := by
    rw [show g = ratFuncHomX1 L u from rfl, ratFuncHomX1, AlgHom.comp_apply,
      AlgEquiv.toAlgHom_apply, RiemannSurface.MeromorphicFunction.comapₐ_apply]
  have hord_an : RiemannSurface.MeromorphicFunction.order x g =
      ((RiemannSurface.localMultiplicity (jGamma1 L) x : ℤ) : WithTop ℤ) := by
    rw [hg_comap, RiemannSurface.MeromorphicFunction.order_apply,
      RiemannSurface.MeromorphicFunction.meromorphicOrderAt_finitePart_comap,
      ← RiemannSurface.MeromorphicFunction.order_apply,
      ← PaperLib.ModularCurve.ord_spherePlace_eq_order y hu0, hu1, WithTop.coe_one, one_mul]
    push_cast; rfl
  exact WithTop.coe_inj.mp (hord_alg.symm.trans hord_an)

private lemma ramificationIdx_placeOfPointX1_le {L : ℕ} (hL : 5 ≤ L) [NeZero L] (x : X1 L) :
    TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) ≤
      RiemannSurface.localMultiplicity (jGamma1 L) x := by
  let P := placeOfPointX1 hL x; obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  obtain ⟨k, hk1, hk2⟩ := order_uniformizer_eq_nat_X1 hL x rfl ht
  have heq := order_algebraMap_unif_mul_X1 hL x rfl ht hk2
  let u := (TauCeti.Place.exists_isUniformizer
    (PaperLib.ModularCurve.spherePlace (jGamma1 L x))).choose
  have hu1 : (PaperLib.ModularCurve.spherePlace (jGamma1 L x)).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
      (TauCeti.Place.exists_isUniformizer
        (PaperLib.ModularCurve.spherePlace (jGamma1 L x))).choose_spec
  rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u,
    placeOfPointX1_restrict_eq hL x, hu1, mul_one] at heq
  exact (Nat.le_mul_of_pos_right _ hk1).trans_eq (by exact_mod_cast heq)

private lemma continuousAt_esymm_X1 (L : ℕ) [NeZero L]
    (f : RiemannSurface.MeromorphicFunction (X1 L))
    {y : OnePoint ℂ} (hf_fib : ∀ x ∈ (jGamma1 L) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ)) (k : ℕ) :
    ContinuousAt (fun y' ↦
      ((RiemannSurface.fiberMultiset (jGamma1 L) y').map f.finitePart).esymm k) y := by
  have han := RiemannSurface.analyticAt_esymm_map_fiberMultiset (jGamma1 L).holomorphic
    (jGamma1 L).not_eventuallyConst (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y)
    (fun x hx ↦ by
      filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hf_fib x hx))]
        with x' hx' using RiemannSurface.MeromorphicFunction.mdifferentiableAt_finitePart hx') k
  refine (han.continuousAt.comp ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))).congr ?_
  filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
  simp only [Function.comp_apply, (chartAt ℂ y).left_inv hy']

private lemma exists_placeOfPointX1_eq_of_restrict_eq {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (y : OnePoint ℂ) {P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    (hP : P.restrict ℂ (RatFunc ℂ) = PaperLib.ModularCurve.spherePlace y) :
    ∃ x ∈ (jGamma1 L) ⁻¹' {y}, placeOfPointX1 hL x = P := by
  let _decP : DecidableEq (TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :=
    Classical.typeDecidableEq _
  let fib := ((jGamma1 L).finite_fiber y).toFinset
  let S := fib.image (placeOfPointX1 hL)
  by_contra hnot
  obtain ⟨f, hf⟩ := TauCeti.Place.exists_forall_mem_ord_eq (insert P S)
    (fun Q ↦ if Q = P then -1 else 1)
  have hfP : P.ord f = -1 := by simpa using hf P (Finset.mem_insert_self P S)
  have hf_fib : ∀ x ∈ (jGamma1 L) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    rw [← integers_placeOfPointX1 hL x f, TauCeti.Place.mem_integers_iff_ord_nonneg]
    have hQ := hf (placeOfPointX1 hL x) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (((jGamma1 L).finite_fiber y).mem_toFinset.mpr hx)))
    have hne : placeOfPointX1 hL x ≠ P := fun h ↦ hnot ⟨x, hx, h⟩; simp [hne] at hQ; omega
  set d := RiemannSurface.degree (jGamma1 L)
  set Q : OnePoint ℂ → _root_.Polynomial ℂ := fun y' ↦
    (((RiemannSurface.fiberMultiset (jGamma1 L) y').map f.finitePart).map fun v ↦
      _root_.Polynomial.X - _root_.Polynomial.C v).prod
  have hcard (y' : OnePoint ℂ) :
      Multiset.card ((RiemannSurface.fiberMultiset (jGamma1 L) y').map f.finitePart) = d := by
    rw [Multiset.card_map, (jGamma1 L).card_fiberMultiset]
  have hQ (i : ℕ) (hi : i ≤ d) : (fun y' ↦ (Q y').coeff i) = fun y' ↦ (-1) ^ (d - i) *
      ((RiemannSurface.fiberMultiset (jGamma1 L) y').map f.finitePart).esymm (d - i) := by
    funext y'; simp only [Q]; rw [Multiset.prod_X_sub_C_coeff _ (hcard y' ▸ hi), hcard]
  have hmero (i : Fin d) (y' : OnePoint ℂ) :
      RiemannSurface.MeromorphicAt (fun w ↦ (Q w).coeff i) y' := by
    rw [hQ i i.2.le]; exact (RiemannSurface.meromorphicAt_const _ y').mul
      (RiemannSurface.MeromorphicFunction.meromorphicAt_esymm_map_finitePart_fiberMultiset
        (jGamma1 L) f _ y')
  set A : Fin d → RiemannSurface.MeromorphicFunction (OnePoint ℂ) :=
    fun i ↦ RiemannSurface.MeromorphicFunction.ofMeromorphic (hmero i)
  have hcoeff_mem (i : Fin d) : RiemannSurface.MeromorphicFunction.ratFuncEquiv.symm (A i) ∈
      (P.restrict ℂ (RatFunc ℂ)).integers := by
    rw [hP, PaperLib.ModularCurve.mem_integers_spherePlace_iff]
    have hcont : ContinuousAt (fun y' ↦ (Q y').coeff i) y := by
      rw [hQ i i.2.le]; exact continuousAt_const.mul (continuousAt_esymm_X1 L f hf_fib _)
    simp [A, RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hcont]
  let q : _root_.Polynomial ↥(P.restrict ℂ (RatFunc ℂ)).integers :=
    TauCeti.Polynomial.monicOfCoeff fun i ↦
      ⟨RiemannSurface.MeromorphicFunction.ratFuncEquiv.symm (A i), hcoeff_mem i⟩
  have heval_zero : (TauCeti.Polynomial.monicOfCoeff A).eval₂
      (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1 L) (jGamma1 L).holomorphic
        (jGamma1 L).nonconstant).toRingHom f = 0 := by
    refine RiemannSurface.MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun x ↦ ∀ x' ∈ (jGamma1 L) ⁻¹' {jGamma1 L x}, f x' ≠ (∞ : OnePoint ℂ))
      (fun x₀ ↦ ?_) fun x hx ↦ ?_
    · have hB : ((jGamma1 L) ⁻¹' ((jGamma1 L) '' {x | f x = (∞ : OnePoint ℂ)})).Finite :=
        (f.finite_setOf_eq_infty.image (jGamma1 L)).preimage' fun w _ ↦ (jGamma1 L).finite_fiber w
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete x₀]
        with x hx x' hx' hfx' using hx ⟨x', hfx', hx'⟩
    · have hcoeff (i : ℕ) (hi : i ∈ Finset.range (d + 1)) :
          (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1 L) (jGamma1 L).holomorphic
            (jGamma1 L).nonconstant).toRingHom
              ((TauCeti.Polynomial.monicOfCoeff A).coeff i) x = ↑((Q (jGamma1 L x)).coeff i) := by
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RiemannSurface.MeromorphicFunction.comapₐ_apply,
          RiemannSurface.MeromorphicFunction.comap_apply]
        rcases hi'.lt_or_eq with hin | rfl
        · rw [← Fin.val_mk hin, TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩]
          exact RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
            (by rw [hQ i hi']; exact continuousAt_const.mul (continuousAt_esymm_X1 L f hx _))
        · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self,
            RiemannSurface.MeromorphicFunction.coe_one, congrFun (hQ d le_rfl) (jGamma1 L x),
            Nat.sub_self, pow_zero, Multiset.esymm_zero, one_mul]
      rw [_root_.Polynomial.eval₂_eq_sum_range, TauCeti.Polynomial.natDegree_monicOfCoeff,
        RiemannSurface.MeromorphicFunction.coe_zero,
        RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun i hi ↦
          RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe (hcoeff i hi)
            (RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe
              (RiemannSurface.MeromorphicFunction.coe_finitePart (hx x rfl)).symm i),
        ← _root_.Polynomial.eval_eq_sum_range' (by
          simp only [Q]
          rw [_root_.Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]; omega),
        _root_.Polynomial.eval_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨f.finitePart x, ?_, by simp⟩))
      exact Multiset.mem_map_of_mem _ ((RiemannSurface.mem_fiberMultiset ((jGamma1 L).finite_fiber
        (jGamma1 L x))).2 ⟨rfl, RiemannSurface.localMultiplicity_pos (jGamma1 L) x⟩)
  have hq_eval : _root_.Polynomial.eval₂ (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers
      (RiemannSurface.MeromorphicFunction (X1 L))) f q = 0 := by
    have hcomp : algebraMap (P.restrict ℂ (RatFunc ℂ)).integers
        (RiemannSurface.MeromorphicFunction (X1 L)) =
        ((RiemannSurface.MeromorphicFunction.comapₐ (jGamma1 L) (jGamma1 L).holomorphic
          (jGamma1 L).nonconstant).toRingHom.comp
          RiemannSurface.MeromorphicFunction.ratFuncEquiv.toRingHom).comp
          (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)) :=
      RingHom.ext fun z ↦ by
        rw [IsScalarTower.algebraMap_apply (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)
          (RiemannSurface.MeromorphicFunction (X1 L)) z, algebraMap_ratFuncX1]
        rfl
    rw [hcomp, ← _root_.Polynomial.eval₂_map, ← _root_.Polynomial.eval₂_map]
    have hm : (q.map (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ))).map
        RiemannSurface.MeromorphicFunction.ratFuncEquiv.toRingHom =
        TauCeti.Polynomial.monicOfCoeff A := by
      dsimp only [q]; rw [TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.map_monicOfCoeff]
      simp
    rw [hm, heval_zero]
  have hf_mem := TauCeti.Place.mem_integers_of_isIntegral P
    (R := ↥(P.restrict ℂ (RatFunc ℂ)).integers)
    (fun r ↦ (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P (r : RatFunc ℂ)).mp r.2)
    ⟨q, TauCeti.Polynomial.monic_monicOfCoeff _, hq_eval⟩
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg, hfP] at hf_mem; omega

private lemma fiber_ramificationIdx_eq_and_injOn_X1 {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (y : OnePoint ℂ) :
    (((jGamma1 L).finite_fiber y).toFinset : Set (X1 L)).InjOn (placeOfPointX1 hL) ∧
      ∀ x ∈ (jGamma1 L) ⁻¹' {y},
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) =
          RiemannSurface.localMultiplicity (jGamma1 L) x := by
  let _decX : DecidableEq (X1 L) := Classical.typeDecidableEq _
  let _decP : DecidableEq (TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :=
    Classical.typeDecidableEq _
  have _fd := finiteDimensional_ratFunc_meromorphicFunction_X1 hL
  have hrel (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :
      TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P = 1 := by
    have h1 := (P.restrict ℂ (RatFunc ℂ)).degree_eq_one_of_isAlgClosed_of_isFunctionField
      (IsFunctionField.ratFunc ℂ)
    let e := (TauCeti.Place.residueFieldEquivOfDegreeEqOne
      (P.restrict ℂ (RatFunc ℂ)) h1).toRingEquiv
    have : IsAlgClosed (P.restrict ℂ (RatFunc ℂ)).ResidueField := IsAlgClosed.of_ringEquiv ℂ _ e
    have : CharZero (P.restrict ℂ (RatFunc ℂ)).ResidueField := RingHom.charZero e.symm.toRingHom
    exact TauCeti.Place.relativeDegree_eq_one_of_isSepClosed ℂ (RatFunc ℂ) P
  let fib := ((jGamma1 L).finite_fiber y).toFinset; let s := fib.image (placeOfPointX1 hL)
  have hs (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :
      P ∈ s ↔ P.restrict ℂ (RatFunc ℂ) = PaperLib.ModularCurve.spherePlace y := by
    refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      rw [placeOfPointX1_restrict_eq hL, ((jGamma1 L).finite_fiber y).mem_toFinset.mp hx]
    · obtain ⟨x, hx, hxp⟩ := exists_placeOfPointX1_eq_of_restrict_eq hL y hP
      exact hxp ▸ Finset.mem_image_of_mem _ (((jGamma1 L).finite_fiber y).mem_toFinset.mpr hx)
  have hdeg_eq : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P =
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1 L) x := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      ℂ (RatFunc ℂ) (PaperLib.ModularCurve.spherePlace y) hs
    simp_rw [hrel, mul_one] at h
    rw [h, finrank_ratFunc_meromorphicFunction_X1 hL,
      RiemannSurface.degree_eq_fiber_sum (jGamma1 L) y]
  have hsum_le1 : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
      ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) :=
    Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
  have hsum_le2 : ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) ≤
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1 L) x :=
    Finset.sum_le_sum fun x _ ↦ ramificationIdx_placeOfPointX1_le hL x
  have hsum_eq2 : ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) =
      ∑ x ∈ fib, RiemannSurface.localMultiplicity (jGamma1 L) x := by omega
  refine ⟨fun x₁ hx₁ x₂ hx₂ hpeq ↦ ?_, fun x hx ↦
    (Finset.sum_eq_sum_iff_of_le fun x' _ ↦ ramificationIdx_placeOfPointX1_le hL x').mp hsum_eq2 x
      (((jGamma1 L).finite_fiber y).mem_toFinset.mpr hx)⟩
  by_contra hne
  have himg : s = (fib.erase x₁).image (placeOfPointX1 hL) := by
    ext Q; simp only [s, Finset.mem_image, Finset.mem_erase]
    refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · rcases hQ with ⟨x, hx, hQx⟩
      by_cases hx1 : x = x₁
      · exact ⟨x₂, ⟨Ne.symm hne, hx₂⟩, hQx ▸ hx1 ▸ hpeq.symm⟩
      · exact ⟨x, ⟨hx1, hx⟩, hQx⟩
    · rcases hQ with ⟨x, ⟨-, hx⟩, hQx⟩
      exact ⟨x, hx, hQx⟩
  have hle_er : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
      ∑ x ∈ fib.erase x₁, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x) := by
    rw [himg]; exact Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
  have hpos1 := TauCeti.Place.ramificationIdx_pos (RatFunc ℂ) (placeOfPointX1 hL x₁)
  have hadd := Finset.add_sum_erase fib
    (fun x ↦ TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX1 hL x)) hx₁
  omega

/-- Canonical bijection $X_1(L) \simeq \mathrm{Place}(\mathcal{M}(X_1(L)) / \mathbb{C})$ for
$L \ge 5$. -/
def placeEquivX1 {L : ℕ} (hL : 5 ≤ L) :
    X1 L ≃ TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L)) := by
  have : NeZero L := ⟨by omega⟩
  refine Equiv.ofBijective (placeOfPointX1 hL) ⟨fun x₁ x₂ h ↦ ?_, fun P ↦ ?_⟩
  · have hr := congrArg (fun Q : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 L)) ↦
      Q.restrict ℂ (RatFunc ℂ)) h
    rw [placeOfPointX1_restrict_eq hL x₁, placeOfPointX1_restrict_eq hL x₂] at hr
    exact (fiber_ramificationIdx_eq_and_injOn_X1 hL (jGamma1 L x₁)).1
      (((jGamma1 L).finite_fiber _).mem_toFinset.mpr rfl)
      (((jGamma1 L).finite_fiber _).mem_toFinset.mpr
        (PaperLib.ModularCurve.spherePlace_injective hr).symm) h
  · obtain ⟨y, hy⟩ := PaperLib.ModularCurve.spherePlace_surjective (P.restrict ℂ (RatFunc ℂ))
    obtain ⟨x, -, hx⟩ := exists_placeOfPointX1_eq_of_restrict_eq hL y hy.symm; exact ⟨x, hx⟩

@[simp] theorem placeEquivX1_apply {L : ℕ} (hL : 5 ≤ L) (x : X1 L) :
    placeEquivX1 hL x = placeOfPointX1 hL x := by
  unfold placeEquivX1; rfl

theorem order_eq_ord_placeEquivX1 {L : ℕ} (hL : 5 ≤ L) (x : X1 L)
    {f : RiemannSurface.MeromorphicFunction (X1 L)} (hf : f ≠ 0) :
    RiemannSurface.MeromorphicFunction.order x f = ((placeEquivX1 hL x).ord f : WithTop ℤ) := by
  have : NeZero L := ⟨by omega⟩
  let P := placeEquivX1 hL x
  have hPeq : P = placeOfPointX1 hL x := placeEquivX1_apply hL x
  obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := fun hz ↦ by rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  obtain ⟨k, _, hk2⟩ := order_uniformizer_eq_nat_X1 hL x hPeq ht
  have hk_eq_one : k = 1 := by
    have heq := order_algebraMap_unif_mul_X1 hL x hPeq ht hk2
    let u := (TauCeti.Place.exists_isUniformizer
      (PaperLib.ModularCurve.spherePlace (jGamma1 L x))).choose
    have hu1 : (PaperLib.ModularCurve.spherePlace (jGamma1 L x)).ord u = 1 :=
      (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
        (TauCeti.Place.exists_isUniformizer
          (PaperLib.ModularCurve.spherePlace (jGamma1 L x))).choose_spec
    rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u, hPeq,
      placeOfPointX1_restrict_eq hL x, hu1, mul_one,
      (fiber_ramificationIdx_eq_and_injOn_X1 hL (jGamma1 L x)).2 x rfl] at heq
    have hmul_pos : 0 < (RiemannSurface.localMultiplicity (jGamma1 L) x : ℤ) :=
      Int.natCast_pos.mpr (RiemannSurface.localMultiplicity_pos (jGamma1 L) x)
    nlinarith
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hf
  have hv_ne : (v : RiemannSurface.MeromorphicFunction (X1 L)) ≠ 0 :=
    fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero x P (fun g ↦ hPeq ▸ integers_placeOfPointX1 hL x g) v
  have hmul := order_eq_of_unit_mul_unif x ht0 hv_ne hv0 (P.ord f)
  conv_lhs => rw [hv]
  rw [hmul, hk2, hk_eq_one, Nat.cast_one, mul_one]


end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
