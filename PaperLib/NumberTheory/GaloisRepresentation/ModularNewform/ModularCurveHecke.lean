module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveNorm
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveTorsion
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Diamond

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# Analytic Diamond and Hecke Operators on $X_1(L)$ and Kummer–Picard Equivariance

For every integer level $L \ge 5$, this module constructs:

1. The analytic diamond automorphism `analyticDiamondAut hL u` of $\mathcal{M}(X_1(L))$ for
   $u \in (\mathbb{Z}/L\mathbb{Z})^\times$, its induced endomorphism `analyticDiamondPicZero` on
   $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$, and its exact equivariance under the analytic
   Kummer–Picard isomorphism `analyticKummerPicardEquiv` with the cuspidal Manin-symbol diamond
   operator `cuspidalDiamondSymbol`.
2. The analytic Hecke correspondence $T_\ell$ on $X_1(L)$ for every prime $\ell \nmid L$ via the
   intermediate modular curve $X_1(L; \ell) = X(\Gamma_1(L) \cap \Gamma^0(\ell))$ with its two
   degeneracy maps $\pi_1(z) = z$ and $\pi_2(z) = z / \ell$, the induced endomorphism
   `analyticHeckeTPicZero` on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$, and its exact equivariance
   under `analyticKummerPicardEquiv` with the cuspidal Manin-symbol Hecke operator `cuspidalHeckeT`.

All results are proved under standard Lean axioms.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005.
* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PeriodPair Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Fuchsian TauCeti.ModularGroup UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveTorsion
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveNorm
open scoped Manifold MatrixGroups ModularForm Pointwise Topology
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke

/-! ### 1. Evaluation and Möbius Helpers -/

private def stdPrimitiveRoot (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

private lemma isPrimitiveRoot_stdPrimitiveRoot {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (stdPrimitiveRoot n) n :=
  ⟨Units.ext (by
      simpa [stdPrimitiveRoot] using (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one),
    fun l hl ↦ (Complex.isPrimitiveRoot_exp n (by omega)).dvd_of_pow_eq_one l
      (by simpa [stdPrimitiveRoot] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hl)⟩

private lemma kerCuspOrbitBoundaryHomEquiv_apply_maninKerHom (Γ : Subgroup SL(2, ℤ))
    (A : Type*) [AddCommGroup A] (φ : LinearMap.ker (cuspOrbitBoundary ℤ Γ) →+ A)
    (g : Additive ↥Γ) :
    (kerCuspOrbitBoundaryHomEquiv Γ A φ).1 g = φ (maninKerHom Γ g) := rfl

private lemma analyticKummerMultiplierEquiv_apply {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    analyticKummerMultiplierEquiv hL hn c = kummerMultiplierX1 hL hn c := rfl

private lemma analyticKummerPicardEquiv_apply_maninKerHom {L : ℕ} (hL : 5 ≤ L) {n : ℕ}
    (hn : 1 ≤ n) [NeZero n]
    (c : _root_.AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    (g : Additive ↥(Gamma1 L)) :
    analyticKummerPicardEquiv hL hn c (maninKerHom (Gamma1 L) g) =
      (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
        ((kummerMultiplierX1 hL hn c).1 g) := by
  let e := (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
  let χ : parabolicAddHomSubgroup (Gamma1 L) (ZMod n) :=
    ModularCurveKummer.parabolicAddHomCongr (Gamma1 L) e (analyticKummerMultiplierEquiv hL hn c)
  have h1 : analyticKummerPicardEquiv hL hn c =
      (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).symm χ := rfl
  have h2 := congrArg (fun ψ : parabolicAddHomSubgroup (Gamma1 L) (ZMod n) ↦ ψ.1 g)
    ((kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).apply_symm_apply χ)
  rw [kerCuspOrbitBoundaryHomEquiv_apply_maninKerHom] at h2
  have h3 : analyticKummerPicardEquiv hL hn c (maninKerHom (Gamma1 L) g) = χ.1 g :=
    (congrArg (fun φ : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n ↦
      φ (maninKerHom (Gamma1 L) g)) h1).trans h2
  exact h3.trans (congrArg (fun ψ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ e (ψ.1 g))
    (analyticKummerMultiplierEquiv_apply hL hn c))

private lemma kerCuspOrbitBoundary_hom_ext {Γ : Subgroup SL(2, ℤ)} {A : Type*} [AddCommGroup A]
    {φ₁ φ₂ : LinearMap.ker (cuspOrbitBoundary ℤ Γ) →+ A}
    (h : ∀ γ : ↥Γ, φ₁ (maninKerHom Γ (Additive.ofMul γ)) = φ₂ (maninKerHom Γ (Additive.ofMul γ))) :
    φ₁ = φ₂ := by
  ext x
  obtain ⟨g, rfl⟩ := ModularCurveModel.maninKerHom_surjective Γ x
  exact h (Additive.toMul g)

private lemma finitePart_eq_of_apply_eq {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : RiemannSurface.MeromorphicFunction X} {g : RiemannSurface.MeromorphicFunction Y}
    {x : X} {y : Y} (h : f x = g y) : f.finitePart x = g.finitePart y := by
  cases hg : g y with
  | infty =>
    rw [RiemannSurface.MeromorphicFunction.finitePart_of_eq_infty (h.trans hg),
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_infty hg]
  | coe a =>
    rw [RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (h.trans hg),
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hg]

private def gl2Mobius (M : GL (Fin 2) ℚ) (w : ℂ) : ℂ :=
  (((M : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ) * w + ((M : Matrix (Fin 2) (Fin 2) ℚ) 0 1 : ℂ)) /
  (((M : Matrix (Fin 2) (Fin 2) ℚ) 1 0 : ℂ) * w + ((M : Matrix (Fin 2) (Fin 2) ℚ) 1 1 : ℂ))

private lemma gl2MapReal_det_pos {M : GL (Fin 2) ℚ} (hdet : (0 : ℚ) < M.det) :
    (0 : ℝ) < (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det := by
  have h : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det : ℝˣ) : ℝ) =
      ((M.det : ℚ) : ℝ) := by
    change ((M.1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det =
      (algebraMap ℚ ℝ) M.1.det
    exact ((algebraMap ℚ ℝ).map_det M.1).symm
  rw [h]; exact_mod_cast hdet

private lemma gl2Mobius_eq_coe_smul {M : GL (Fin 2) ℚ} (hdet : (0 : ℚ) < M.det) {w : ℂ}
    (hw : w ∈ uhpOpen) :
    gl2Mobius M w =
      ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (gl2MapReal_det_pos hdet), UpperHalfPlane.num,
    UpperHalfPlane.denom, gl2Mobius]
  simp [Matrix.GeneralLinearGroup.map_apply]

private lemma gl2Mobius_uhp {M : GL (Fin 2) ℚ} (hdet : (0 : ℚ) < M.det) {w : ℂ}
    (hw : w ∈ uhpOpen) : gl2Mobius M w ∈ uhpOpen := by
  rw [gl2Mobius_eq_coe_smul hdet hw]
  exact (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M • (⟨w, hw⟩ : ℍ)).im_pos

private lemma gl2Mobius_analyticAt (M : GL (Fin 2) ℚ) {z : ℂ} (hz : z ∈ uhpOpen) :
    AnalyticAt ℂ (gl2Mobius M) z := by
  have hden : (((M : Matrix (Fin 2) (Fin 2) ℚ) 1 0 : ℂ) * z +
      ((M : Matrix (Fin 2) (Fin 2) ℚ) 1 1 : ℂ)) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply] using
      UpperHalfPlane.denom_ne_zero (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M) ⟨z, hz⟩
  exact (analyticAt_const.mul analyticAt_id |>.add analyticAt_const).div
    (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) hden

private lemma gl2Mobius_tendsto_nhdsNE {M : GL (Fin 2) ℚ} (hdet : (0 : ℚ) < M.det) {z : ℂ}
    (hz : z ∈ uhpOpen) : Tendsto (gl2Mobius M) (𝓝[≠] z) (𝓝[≠] (gl2Mobius M z)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(gl2Mobius_analyticAt M hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz), self_mem_nhdsWithin]
    with w hw hwne heq
  have heq' : gl2Mobius M w = gl2Mobius M z := Set.mem_singleton_iff.mp heq
  rw [gl2Mobius_eq_coe_smul hdet hw, gl2Mobius_eq_coe_smul hdet hz] at heq'
  exact hwne (Set.mem_singleton_iff.mpr (congrArg UpperHalfPlane.coe
    (MulAction.injective (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M)
      (UpperHalfPlane.ext heq' : _ = _))))

private lemma coe_mapGL_rat_fin_two (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![(γ 0 0 : ℚ), (γ 0 1 : ℚ); (γ 1 0 : ℚ), (γ 1 1 : ℚ)] := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma gl2Mobius_mapGL (γ : SL(2, ℤ)) :
    gl2Mobius (Matrix.SpecialLinearGroup.mapGL ℚ γ) = sl2MobiusComplex γ := by
  funext w
  change (((Matrix.SpecialLinearGroup.mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ) * w +
      ((Matrix.SpecialLinearGroup.mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ) 0 1 : ℂ)) /
      (((Matrix.SpecialLinearGroup.mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 : ℂ) * w +
      ((Matrix.SpecialLinearGroup.mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 : ℂ)) =
    (((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ)) / (((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))
  rw [coe_mapGL_rat_fin_two]
  simp

private lemma mapGL_det_pos (γ : SL(2, ℤ)) :
    (0 : ℚ) < (Matrix.SpecialLinearGroup.mapGL ℚ γ).det := by
  simp [Matrix.SpecialLinearGroup.det_mapGL]

/-! ### 2. Analytic Diamond Automorphism on `X₁(L)` and Equivariance -/

/-- Conjugation by any element of $\Gamma_0(L)$ stabilizes the projective image of $\Gamma_1(L)$
in $\mathrm{PSL}_2(\mathbb{R})$. -/
theorem gamma0_conj_Gamma1_map {L : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    ConjAct.toConjAct (sl2zToPSL2R γ) • ((Gamma1 L).map sl2zToPSL2R) =
      (Gamma1 L).map sl2zToPSL2R := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  constructor
  · rintro ⟨δ, hδ, hδx⟩
    refine ⟨γ * δ * γ⁻¹, Gamma0_normalizes_Gamma1 ⟨γ, hγ⟩ δ hδ, ?_⟩
    rw [map_mul, map_mul, map_inv, hδx]; group
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨γ⁻¹ * δ * γ, by simpa using Gamma0_normalizes_Gamma1 ⟨γ⁻¹, inv_mem hγ⟩ δ hδ, ?_⟩
    rw [map_mul, map_mul, map_inv]

/-- The analytic diamond automorphism $\langle u \rangle^*$ on $\mathcal{M}(X_1(L))$ for $L \ge 5$
and $u \in (\mathbb{Z}/L\mathbb{Z})^\times$, induced by a lift $\gamma_u \in \Gamma_0(L)$ with
lower-right entry congruent to $u \pmod{L}$. -/
def analyticDiamondAut {L : ℕ} (hL : 5 ≤ L) (u : (ZMod L)ˣ) :
    RiemannSurface.MeromorphicFunction (X1 L) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  have : NeZero L := ⟨by omega⟩
  Subgroup.compactifiedQuotientConjComap
    (gamma0_conj_Gamma1_map (gamma0TwistOfUnit_mem_Gamma0 u))

theorem analyticDiamondAut_eq_of_mem_Gamma0 {L : ℕ} (hL : 5 ≤ L) [NeZero L] {u : (ZMod L)ˣ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (hu : (Gamma0Map L).toHomUnits ⟨γ, hγ⟩ = u) :
    analyticDiamondAut hL u =
      Subgroup.compactifiedQuotientConjComap (gamma0_conj_Gamma1_map hγ) := by
  have hrel : γ * (gamma0TwistOfUnit u)⁻¹ ∈ Gamma1 L :=
    (mul_inv_mem_Gamma1_iff_Gamma0Map_eq ⟨γ, hγ⟩
      ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩).mpr
      (congrArg Units.val (hu.trans (Gamma0Map_toHomUnits_gamma0TwistOfUnit u).symm))
  refine AlgEquiv.ext fun F ↦
    Subgroup.CompactifiedQuotient.meromorphicFunction_ext (Γ := (Gamma1 L).map sl2zToPSL2R)
      fun z ↦ ?_
  simp only [analyticDiamondAut, Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk]
  congr 2; apply Quotient.sound
  refine ⟨⟨sl2zToPSL2R (gamma0TwistOfUnit u * γ⁻¹), Subgroup.mem_map_of_mem _ (by
    simpa [_root_.mul_inv_rev] using inv_mem hrel)⟩, ?_⟩
  change sl2zToPSL2R (gamma0TwistOfUnit u * γ⁻¹) • (sl2zToPSL2R γ • z) =
    sl2zToPSL2R (gamma0TwistOfUnit u) • z
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]

theorem analyticDiamondAut_apply_ofQuotient {L : ℕ} (hL : 5 ≤ L) [NeZero L] {u : (ZMod L)ˣ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (hu : (Gamma0Map L).toHomUnits ⟨γ, hγ⟩ = u)
    (F : RiemannSurface.MeromorphicFunction (X1 L)) (z : ℍ) :
    analyticDiamondAut hL u F (.ofQuotient (Quotient.mk'' z)) =
      F (.ofQuotient (Quotient.mk'' (γ • z))) := by
  rw [analyticDiamondAut_eq_of_mem_Gamma0 hL hγ hu, Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Quotient.mk''_eq_mk,
    Subgroup.quotientConjHomeomorph_mk, sl2zToPSL2R_smul]

theorem analyticDiamondAut_one {L : ℕ} (hL : 5 ≤ L) :
    analyticDiamondAut hL 1 = AlgEquiv.refl := by
  have : NeZero L := ⟨by omega⟩
  rw [analyticDiamondAut_eq_of_mem_Gamma0 hL (one_mem (Gamma0 L)) (map_one _)]
  exact Subgroup.compactifiedQuotientConjComap_of_mem (Γ := (Gamma1 L).map sl2zToPSL2R)
    (Subgroup.mem_map_of_mem _ (one_mem _)) _

theorem analyticDiamondAut_mul {L : ℕ} (hL : 5 ≤ L) (u₁ u₂ : (ZMod L)ˣ) :
    analyticDiamondAut hL (u₁ * u₂) =
      (analyticDiamondAut hL u₂).trans (analyticDiamondAut hL u₁) := by
  have : NeZero L := ⟨by omega⟩
  have hγ₁ := gamma0TwistOfUnit_mem_Gamma0 u₁
  have hγ₂ := gamma0TwistOfUnit_mem_Gamma0 u₂
  have hu12 : (Gamma0Map L).toHomUnits ⟨gamma0TwistOfUnit u₂ * gamma0TwistOfUnit u₁,
      mul_mem hγ₂ hγ₁⟩ = u₁ * u₂ := by
    change (Gamma0Map L).toHomUnits
        (⟨gamma0TwistOfUnit u₂, hγ₂⟩ * ⟨gamma0TwistOfUnit u₁, hγ₁⟩) = u₁ * u₂
    rw [map_mul, Gamma0Map_toHomUnits_gamma0TwistOfUnit,
      Gamma0Map_toHomUnits_gamma0TwistOfUnit, mul_comm]
  refine AlgEquiv.ext fun F ↦
    Subgroup.CompactifiedQuotient.meromorphicFunction_ext (Γ := (Gamma1 L).map sl2zToPSL2R)
      fun z ↦ ?_
  rw [AlgEquiv.trans_apply,
    analyticDiamondAut_apply_ofQuotient hL (mul_mem hγ₂ hγ₁) hu12,
    analyticDiamondAut_apply_ofQuotient hL hγ₁ (Gamma0Map_toHomUnits_gamma0TwistOfUnit u₁),
    analyticDiamondAut_apply_ofQuotient hL hγ₂ (Gamma0Map_toHomUnits_gamma0TwistOfUnit u₂),
    mul_smul]

theorem analyticDiamondAut_jFuncX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    analyticDiamondAut hL u (jFuncX1 L) = jFuncX1 L := by
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext (Γ := (Gamma1 L).map sl2zToPSL2R)
    fun z ↦ ?_
  rw [analyticDiamondAut_apply_ofQuotient hL (gamma0TwistOfUnit_mem_Gamma0 u)
      (Gamma0Map_toHomUnits_gamma0TwistOfUnit u),
    jFuncX1_apply, jFuncX1_apply, jGamma1_ofQuotient_mk, jGamma1_ofQuotient_mk]
  exact congrArg _ (TauCeti.ModularForm.j_smul (gamma0TwistOfUnit u) z)

private lemma pointedWeierstrassCurve_gamma0Twist_tateCoeffs {L : ℕ} [NeZero L]
    (u : (ZMod L)ˣ) (z : ℍ) :
    (((gamma0TwistOfUnit u) • z).pointedWeierstrassCurve L).tateNormalFormCoeffs =
      (⟨z.periodPair.weierstrassCurve,
        (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / L)⟩ :
          PointedWeierstrassCurve ℂ).tateNormalFormCoeffs := by
  have hpt : z.periodPair.weierstrassPoint (denom (gamma0TwistOfUnit u) z / L) =
      (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / L) := by
    rw [PeriodPair.nsmul_weierstrassPoint, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff,
      ModularGroup.denom_apply, gamma0TwistOfUnit_apply_one_zero, gamma0TwistOfUnit_apply_one_one]
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    convert z.periodPair.ω₁_mem_lattice using 1
    simp only [periodPair_ω₁, Int.cast_natCast]; field_simp [hL0]; ring
  rw [← UpperHalfPlane.smul_mk_weierstrassPoint_denom_div L (gamma0TwistOfUnit u) z, hpt,
    PointedWeierstrassCurve.tateNormalFormCoeffs_smul]

theorem analyticDiamondAut_tateA_ofQuotient_mk {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) (z : ℍ) :
    analyticDiamondAut hL u (tateA L) (.ofQuotient (Quotient.mk'' z)) =
      ((⟨z.periodPair.weierstrassCurve,
        (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / L)⟩ :
          PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.1 : OnePoint ℂ) := by
  rw [analyticDiamondAut_apply_ofQuotient hL (gamma0TwistOfUnit_mem_Gamma0 u)
      (Gamma0Map_toHomUnits_gamma0TwistOfUnit u),
    tateA_ofQuotient_mk (by omega), pointedWeierstrassCurve_gamma0Twist_tateCoeffs]

theorem analyticDiamondAut_tateB_ofQuotient_mk {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) (z : ℍ) :
    analyticDiamondAut hL u (tateB L) (.ofQuotient (Quotient.mk'' z)) =
      ((⟨z.periodPair.weierstrassCurve,
        (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / L)⟩ :
          PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.2 : OnePoint ℂ) := by
  rw [analyticDiamondAut_apply_ofQuotient hL (gamma0TwistOfUnit_mem_Gamma0 u)
      (Gamma0Map_toHomUnits_gamma0TwistOfUnit u),
    tateB_ofQuotient_mk (by omega), pointedWeierstrassCurve_gamma0Twist_tateCoeffs]

/-- The induced analytic diamond endomorphism on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$. -/
def analyticDiamondPicZero {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (u : (ZMod L)ˣ) :
    AddMonoid.End (_root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) where
  toFun c :=
    ⟨⟨analyticDiamondAut hL u • c.1.1, by
        obtain ⟨D, hD⟩ := (Place.orderSystem (isFunctionField_X1 hL)).divisorClass_surjective c.1.1
        rw [← hD, Divisor.smul_divisorClass, AddMonoidHom.mem_ker,
          Divisor.degreeClass_divisorClass, Divisor.degree_smul,
          ← Divisor.degreeClass_divisorClass (isFunctionField_X1 hL), hD]
        exact AddMonoidHom.mem_ker.mp c.1.2⟩,
     by
        apply Subtype.ext
        change (n : ℤ) • (analyticDiamondAut hL u • c.1.1) = 0
        have hc0 : (n : ℤ) • c.1.1 = 0 := congrArg Subtype.val c.2
        rw [← smul_comm, hc0, smul_zero]⟩
  map_zero' := Subtype.ext (Subtype.ext (smul_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (smul_add _ _ _))

@[simp]
theorem analyticDiamondPicZero_coe_coe {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (u : (ZMod L)ˣ)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    (analyticDiamondPicZero hL u c).1.1 = analyticDiamondAut hL u • c.1.1 := by
  unfold analyticDiamondPicZero; rfl

private lemma diamondSymbol_maninKerHom_val {L : ℕ} [NeZero L] (u : (ZMod L)ˣ)
    (γ : ↥(Gamma1 L)) :
    ModularSymbols.diamondSymbol ℤ 0 L u (maninKerHom (Gamma1 L) (Additive.ofMul γ)).1 =
      (maninKerHom (Gamma1 L) (Additive.ofMul
        ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
          Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩
            γ.1 γ.2⟩)).1 := by
  change ModularSymbols.diamondSymbol ℤ 0 L u
      (ModularSymbols.symbol (Gamma1 L)
        (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) = _
  rw [ModularSymbols.diamondSymbol_symbol
    ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩
    (Gamma0Map_toHomUnits_gamma0TwistOfUnit u)]
  have hb0 : binaryFormRep ℤ 0 (MulOpposite.op (Matrix.adjugate
      (HeckeRing.GLn.intMatrix 2 ⟨Matrix.SpecialLinearGroup.mapGL ℚ (gamma0TwistOfUnit u),
        HeckeRing.GLn.mapGL_mem_intEntries 2 (gamma0TwistOfUnit u)⟩)))
      (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) = 1 :=
    Subtype.ext (by simp [coe_binaryFormRep_apply])
  have hact : Matrix.SpecialLinearGroup.mapGL ℚ (gamma0TwistOfUnit u) •
      (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) =
      Matrix.SpecialLinearGroup.mapGL ℚ (gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹) •
        (Matrix.SpecialLinearGroup.mapGL ℚ (gamma0TwistOfUnit u) • (∞ : OnePoint ℚ)) := by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
  rw [hb0, hact]
  exact ModularCurveModel.symbol_mapGL_smul_sub_eq_infty (Gamma1 L)
    ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
      Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ γ.1 γ.2⟩ _

/-- The cuspidal Manin-symbol diamond operator, obtained by restricting
`ModularSymbols.diamondSymbol ℤ 0 L u` to $\ker(\partial_{\Gamma_1(L)})$. -/
def cuspidalDiamondSymbol {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) :
    Module.End ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) where
  toFun x :=
    ⟨ModularSymbols.diamondSymbol ℤ 0 L u x.1, by
      obtain ⟨g, hg⟩ := ModularCurveModel.maninKerHom_surjective (Gamma1 L) x
      rw [← hg, ← ofMul_toMul g, diamondSymbol_maninKerHom_val u (Additive.toMul g)]
      exact (maninKerHom (Gamma1 L) _).2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

theorem cuspidalDiamondSymbol_maninKerHom {L : ℕ} [NeZero L] (u : (ZMod L)ˣ)
    (γ : ↥(Gamma1 L)) :
    cuspidalDiamondSymbol u (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
      maninKerHom (Gamma1 L) (Additive.ofMul
        ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
          Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩
            γ.1 γ.2⟩) :=
  Subtype.ext (diamondSymbol_maninKerHom_val u γ)

private lemma diamond_unitMultiplier_eq {L : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ} (hn0 : n ≠ 0)
    (u : (ZMod L)ˣ) {H H' : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH'_eq : H'.1 = analyticDiamondAut hL u H.1)
    {G : ℂ → ℂ} (hG_m : MeromorphicOn G uhpOpen)
    (hG_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hG_pow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1) :
    let γu := gamma0TwistOfUnit u
    ∃ (hG'_m : MeromorphicOn (G ∘ sl2MobiusComplex γu) uhpOpen)
      (hG'_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt (G ∘ sl2MobiusComplex γu) z ≠ ⊤)
      (hG'_pow : ∀ z ∈ uhpOpen, (G ∘ sl2MobiusComplex γu) ^ n =ᶠ[𝓝[≠] z] pullbackUhp H'.1),
      ∀ γ : ↥(Gamma1 L),
        unitMultiplierOfRoot hn0 hG'_m hG'_nt hG'_pow
          (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H'.1 ⟨δ, hδ⟩ hz) γ =
        unitMultiplierOfRoot hn0 hG_m hG_nt hG_pow
          (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz)
          ⟨γu * γ.1 * γu⁻¹,
            Gamma0_normalizes_Gamma1 ⟨γu, gamma0TwistOfUnit_mem_Gamma0 u⟩ γ.1 γ.2⟩ := by
  let γu := gamma0TwistOfUnit u
  have hγu0 := gamma0TwistOfUnit_mem_Gamma0 u
  have hdet := mapGL_det_pos γu
  let G' : ℂ → ℂ := G ∘ sl2MobiusComplex γu
  have hmob : sl2MobiusComplex γu = gl2Mobius (Matrix.SpecialLinearGroup.mapGL ℚ γu) :=
    (gl2Mobius_mapGL γu).symm
  have hG'_m : MeromorphicOn G' uhpOpen := fun z hz ↦ by
    rw [show G' = G ∘ gl2Mobius (Matrix.SpecialLinearGroup.mapGL ℚ γu) by rw [← hmob]]
    exact (hG_m _ (gl2Mobius_uhp hdet hz)).comp_analyticAt (gl2Mobius_analyticAt _ hz)
  have hG'_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt G' z ≠ ⊤ := by
    have him : sl2MobiusComplex γu z ∈ uhpOpen := hmob ▸ gl2Mobius_uhp hdet hz
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hG'_m z hz)).mpr <|
      (hmob ▸ gl2Mobius_tendsto_nhdsNE hdet hz).eventually
        ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hG_m _ him)).mp (hG_nt _ him))
  have hG'_pow (z : ℂ) (hz : z ∈ uhpOpen) : G' ^ n =ᶠ[𝓝[≠] z] pullbackUhp H'.1 := by
    have him : sl2MobiusComplex γu z ∈ uhpOpen := hmob ▸ gl2Mobius_uhp hdet hz
    filter_upwards [(hmob ▸ gl2Mobius_tendsto_nhdsNE hdet hz).eventually (hG_pow _ him),
      nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hw hwu
    have hmobw : ofComplex (sl2MobiusComplex γu w) = γu • ofComplex w := by
      rw [sl2MobiusComplex_eq_coe_smul γu hwu, ofComplex_apply, ofComplex_apply_of_im_pos hwu]
    have hfp : pullbackUhp H'.1 w = pullbackUhp H.1 (sl2MobiusComplex γu w) := by
      change H'.1.finitePart (.ofQuotient (Quotient.mk'' (ofComplex w))) =
        H.1.finitePart (.ofQuotient (Quotient.mk'' (ofComplex (sl2MobiusComplex γu w))))
      rw [hmobw]
      exact finitePart_eq_of_apply_eq (hH'_eq ▸ analyticDiamondAut_apply_ofQuotient hL hγu0
        (Gamma0Map_toHomUnits_gamma0TwistOfUnit u) H.1 (ofComplex w))
    rw [hfp]; exact hw
  refine ⟨hG'_m, hG'_nt, hG'_pow, fun γ ↦ ?_⟩
  let γ' : ↥(Gamma1 L) := ⟨γu * γ.1 * γu⁻¹, Gamma0_normalizes_Gamma1 ⟨γu, hγu0⟩ γ.1 γ.2⟩
  refine unitMultiplierOfRoot_eq_of_eventuallyEq hn0 hG'_m hG'_nt hG'_pow
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H'.1 ⟨δ, hδ⟩ hz) γ fun z hz ↦ ?_
  have him : sl2MobiusComplex γu z ∈ uhpOpen := hmob ▸ gl2Mobius_uhp hdet hz
  have hspec := unitMultiplierOfRoot_spec hn0 hG_m hG_nt hG_pow
    (fun δ hδ _ hz' ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz') γ' _ him
  filter_upwards [(hmob ▸ gl2Mobius_tendsto_nhdsNE hdet hz).eventually hspec,
    nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hw hwu
  have hcomm : sl2MobiusComplex γu (sl2MobiusComplex γ.1 w) =
      sl2MobiusComplex γ'.1 (sl2MobiusComplex γu w) := by
    have h1 : 0 < (sl2MobiusComplex γ.1 w).im := by
      rw [sl2MobiusComplex_eq_coe_smul γ.1 hwu]; exact (γ.1 • (⟨w, hwu⟩ : ℍ)).im_pos
    have h2 : 0 < (sl2MobiusComplex γu w).im := hmob ▸ gl2Mobius_uhp hdet hwu
    rw [sl2MobiusComplex_eq_coe_smul γu h1, sl2MobiusComplex_eq_coe_smul γ'.1 h2]
    congr 1
    rw [show (⟨sl2MobiusComplex γ.1 w, h1⟩ : ℍ) = γ.1 • (⟨w, hwu⟩ : ℍ) from
        UpperHalfPlane.ext (sl2MobiusComplex_eq_coe_smul γ.1 hwu),
      show (⟨sl2MobiusComplex γu w, h2⟩ : ℍ) = γu • (⟨w, hwu⟩ : ℍ) from
        UpperHalfPlane.ext (sl2MobiusComplex_eq_coe_smul γu hwu), ← mul_smul, ← mul_smul]
    congr 1; change γu * γ.1 = (γu * γ.1 * γu⁻¹) * γu; group
  simpa only [G', Function.comp_apply, hcomm] using hw

private lemma kummerMultiplierX1_analyticDiamondPicZero {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    {n : ℕ} (hn : 1 ≤ n) (u : (ZMod L)ˣ)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    (γ : ↥(Gamma1 L)) :
    (kummerMultiplierX1 hL hn (analyticDiamondPicZero hL u c)).1 (Additive.ofMul γ) =
      (kummerMultiplierX1 hL hn c).1 (Additive.ofMul
        ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
          Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩
            γ.1 γ.2⟩) := by
  have hn0 : n ≠ 0 := by omega
  let γ' : ↥(Gamma1 L) := ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
    Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ γ.1 γ.2⟩
  refine (exists_unit_principal_eq_nsmul hL c).elim fun D hD ↦
    hD.elim fun H ⟨_, hcls, hH⟩ ↦ ?_
  let σ := analyticDiamondAut hL u
  let D' := σ • D
  let H' : (RiemannSurface.MeromorphicFunction (X1 L))ˣ := Units.map (σ : _ →* _) H
  have hcls' : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D' =
      (analyticDiamondPicZero hL u c).1.1 := by
    rw [analyticDiamondPicZero_coe_coe]
    exact (Divisor.smul_divisorClass σ (isFunctionField_X1 hL) D).symm.trans
      (congrArg (σ • ·) hcls)
  have hH' : Divisor.principal (isFunctionField_X1 hL) H' = n • D' :=
    (Divisor.principal_smul σ (isFunctionField_X1 hL) H).trans
      ((congrArg (σ • ·) hH).trans (smul_comm σ n D))
  have hrh := root_hypotheses_of_unit hL hH
  refine (exists_meromorphicNFOn_uhp_pow_eq hrh.1 hrh.2.1 hn0 hrh.2.2).elim
    fun G ⟨hG_nf, hG_nt, hG_pow⟩ ↦ ?_
  refine (diamond_unitMultiplier_eq hL hn0 u (H' := H') rfl hG_nf.meromorphicOn hG_nt hG_pow).elim
    fun hG'_m h1' ↦ h1'.elim fun hG'_nt h2' ↦ h2'.elim fun hG'_pow hmul ↦ ?_
  have h1 := congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul γ))
    (kummerMultiplierX1_apply_eq_of_unit hL hn (analyticDiamondPicZero hL u c) hcls' hH')
  have h2 := congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul γ'))
    (kummerMultiplierX1_apply_eq_of_unit hL hn c hcls hH)
  refine h1.trans ((?_ : _ = _).trans h2.symm)
  rw [homToAddParabolic_apply, homToAddParabolic_apply, toMul_ofMul, toMul_ofMul]
  refine congrArg Additive.ofMul ?_
  have hk1 := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity n ℂ ↦ φ γ)
    (kummerMultiplierOfUnit_eq_of_root hL hn hH' hG'_m hG'_nt hG'_pow)
  have hk2 := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity n ℂ ↦ φ γ')
    (kummerMultiplierOfUnit_eq_of_root hL hn hH hG_nf.meromorphicOn hG_nt hG_pow)
  exact hk1.trans ((hmul γ).trans hk2.symm)

/-- **Diamond equivariance of the analytic Kummer–Picard isomorphism.** For $L \ge 5$, $n \ge 1$,
and $u \in (\mathbb{Z}/L\mathbb{Z})^\times$, `analyticKummerPicardEquiv` intertwines
`analyticDiamondPicZero hL u` with the dual of `cuspidalDiamondSymbol u`. -/
theorem analyticKummerPicardEquiv_analyticDiamondPicZero {L : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ}
    (hn : 1 ≤ n) (u : (ZMod L)ˣ)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    analyticKummerPicardEquiv hL hn (analyticDiamondPicZero hL u c) =
      (analyticKummerPicardEquiv hL hn c).comp (cuspidalDiamondSymbol u).toAddMonoidHom := by
  have : NeZero n := ⟨by omega⟩
  refine kerCuspOrbitBoundary_hom_ext fun γ ↦ ?_
  change analyticKummerPicardEquiv hL hn (analyticDiamondPicZero hL u c)
      (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
    analyticKummerPicardEquiv hL hn c
      (cuspidalDiamondSymbol u (maninKerHom (Gamma1 L) (Additive.ofMul γ)))
  have hL0 := congrArg (analyticKummerPicardEquiv hL hn c) (cuspidalDiamondSymbol_maninKerHom u γ)
  have hL1 := analyticKummerPicardEquiv_apply_maninKerHom hL hn
    (analyticDiamondPicZero hL u c) (Additive.ofMul γ)
  have hL2 := analyticKummerPicardEquiv_apply_maninKerHom hL hn c (Additive.ofMul
    ⟨gamma0TwistOfUnit u * γ.1 * (gamma0TwistOfUnit u)⁻¹,
      Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ γ.1 γ.2⟩)
  exact hL1.trans ((congrArg
    (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
    (kummerMultiplierX1_analyticDiamondPicZero hL hn u c γ)).trans (hL2.symm.trans hL0.symm))

/-! ### 3. Analytic Hecke Correspondence $T_\ell$ on $X_1(L)$ and Equivariance -/

/-- The congruence subgroup $\Gamma_1(L) \cap \Gamma^0(\ell) \le \mathrm{SL}_2(\mathbb{Z})$
consisting of matrices in $\Gamma_1(L)$ whose upper-right entry is divisible by $\ell$. -/
@[expose]
def Gamma1Upper0 (L ℓ : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | γ ∈ Gamma1 L ∧ (ℓ : ℤ) ∣ γ 0 1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := fun {γ₁ γ₂} h₁ h₂ ↦ ⟨mul_mem h₁.1 h₂.1, by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right h₂.2 _) (dvd_mul_of_dvd_left h₁.2 _)⟩
  inv_mem' := fun {γ} h ↦ ⟨inv_mem h.1, by
    rw [SpecialLinearGroup.SL2_inv_expl]; simpa using dvd_neg.mpr h.2⟩

theorem Gamma1Upper0_le_Gamma1 (L ℓ : ℕ) : Gamma1Upper0 L ℓ ≤ Gamma1 L := fun _ h ↦ h.1

private lemma Gamma_mul_le_Gamma1Upper0 (L ℓ : ℕ) : Gamma (L * ℓ) ≤ Gamma1Upper0 L ℓ := fun γ hγ ↦
  ⟨Gamma1_le_Gamma1_of_dvd (dvd_mul_right L ℓ) (Gamma_le_Gamma1 (L * ℓ) hγ),
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left ℓ L))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) (L * ℓ)).mp (Gamma_mem.mp hγ).2.1)⟩

scoped instance instFiniteIndexGamma1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (Gamma1Upper0 L ℓ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_mul_le_Gamma1Upper0 L ℓ)

/-- The compactified intermediate modular curve $X_1(L; \ell) = X(\Gamma_1(L) \cap \Gamma^0(\ell))$
mediating the Hecke correspondence $T_\ell$ on $X_1(L)$. -/
abbrev X1Upper0 (L ℓ : ℕ) : Type :=
  ((Gamma1Upper0 L ℓ).map sl2zToPSL2R).CompactifiedQuotient

scoped instance instCompactSpaceX1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    CompactSpace (X1Upper0 L ℓ) :=
  (Gamma1Upper0 L ℓ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

scoped instance instIsFiniteRelIndexGamma1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    ((Gamma1Upper0 L ℓ).map sl2zToPSL2R).IsFiniteRelIndex ((Gamma1 L).map sl2zToPSL2R) :=
  (Subgroup.isFiniteRelIndex_of_finiteIndex (K := Gamma1 L)).map sl2zToPSL2R

/-- The upper half-plane point $z / \ell \in \mathbb{H}$ for $\ell > 0$. -/
@[expose]
def heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / (ℓ : ℂ), by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact div_pos z.im_pos (Nat.cast_pos.mpr (NeZero.pos ℓ))⟩

private abbrev Gamma1Lower0 (L ℓ : ℕ) : Subgroup SL(2, ℤ) := Gamma1 L ⊓ Gamma0 ℓ

private lemma Gamma_mul_le_Gamma1Lower0 (L ℓ : ℕ) : Gamma (L * ℓ) ≤ Gamma1Lower0 L ℓ :=
  le_inf (le_trans (Gamma_le_Gamma1 (L * ℓ)) (Gamma1_le_Gamma1_of_dvd (dvd_mul_right L ℓ)))
    (le_trans (Gamma_le_Gamma0 (L * ℓ)) (Gamma0_le_Gamma0_of_dvd (dvd_mul_left ℓ L)))

private def diagOneEllSL (ℓ : ℕ) [NeZero ℓ] : SL(2, ℝ) :=
  ⟨!![(Real.sqrt ℓ)⁻¹, 0; 0, Real.sqrt ℓ], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ)))]⟩

private def diagOneEllPSL (ℓ : ℕ) [NeZero ℓ] : PSL(2, ℝ) :=
  QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (diagOneEllSL ℓ)

private lemma diagOneEllPSL_smul (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    diagOneEllPSL ℓ • z = heckeDivEll ℓ z := by
  apply UpperHalfPlane.ext
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hsq : Real.sqrt ℓ ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsqC : ((Real.sqrt ℓ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
  have hsqc : ((Real.sqrt ℓ : ℝ) : ℂ) ^ 2 = (ℓ : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  change ((diagOneEllSL ℓ • z : ℍ) : ℂ) = (z : ℂ) / (ℓ : ℂ)
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [diagOneEllSL, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero,
    add_zero, zero_mul, zero_add, Complex.ofReal_inv]
  rw [← hsqc]
  field_simp [hsqC]

private lemma diagOneEllPSL_conj_eq (ℓ : ℕ) [NeZero ℓ] {γ δ : SL(2, ℤ)}
    (h00 : δ 0 0 = γ 0 0) (h01 : (ℓ : ℤ) * δ 0 1 = γ 0 1)
    (h10 : δ 1 0 = (ℓ : ℤ) * γ 1 0) (h11 : δ 1 1 = γ 1 1) :
    diagOneEllPSL ℓ * sl2zToPSL2R γ * (diagOneEllPSL ℓ)⁻¹ = sl2zToPSL2R δ := by
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hsq : Real.sqrt ℓ ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq2 : Real.sqrt ℓ * Real.sqrt ℓ = (ℓ : ℝ) := Real.mul_self_sqrt hpos.le
  have hSL : diagOneEllSL ℓ * SpecialLinearGroup.map (Int.castRingHom ℝ) γ *
      (diagOneEllSL ℓ)⁻¹ = SpecialLinearGroup.map (Int.castRingHom ℝ) δ := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.SL2_inv_expl]
    have hM (g : SL(2, ℤ)) :
        (SpecialLinearGroup.map (Int.castRingHom ℝ) g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(g 0 0 : ℝ), (g 0 1 : ℝ); (g 1 0 : ℝ), (g 1 1 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM γ, hM δ]
    simp only [diagOneEllSL, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero,
      Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · rw [h00]; field_simp [hsq]; ring
    · have h01R : (γ 0 1 : ℝ) = (ℓ : ℝ) * (δ 0 1 : ℝ) := by exact_mod_cast h01.symm
      rw [h01R]; field_simp [hsq]; linear_combination -(δ 0 1 : ℝ) * hsq2
    · rw [h10]; push_cast; linear_combination (γ 1 0 : ℝ) * hsq2
    · rw [h11]; field_simp [hsq]; ring
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hq (g : SL(2, ℤ)) : sl2zToPSL2R g = q (SpecialLinearGroup.map (Int.castRingHom ℝ) g) :=
    sl2zToPSL2R_apply g
  rw [hq γ, hq δ]
  change q (diagOneEllSL ℓ) * q _ * (q (diagOneEllSL ℓ))⁻¹ = q _
  rw [← map_inv, ← map_mul, ← map_mul, hSL]

private lemma conj_Gamma1Upper0_eq_Gamma1Lower0 {L ℓ : ℕ} [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    ConjAct.toConjAct (diagOneEllPSL ℓ) • ((Gamma1Upper0 L ℓ).map sl2zToPSL2R) =
      (Gamma1Lower0 L ℓ).map sl2zToPSL2R := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  constructor
  · rintro ⟨γ, hγ, hγx⟩
    obtain ⟨b', hb'⟩ := hγ.2
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, b'; (ℓ : ℤ) * γ 1 0, γ 1 1], by
      have hdet := γ.det_coe; rw [Matrix.det_fin_two, hb'] at hdet
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
    have hδ : δ ∈ Gamma1Lower0 L ℓ := by
      obtain ⟨h00, h11, h10⟩ := (Gamma1_mem L γ).mp hγ.1
      exact ⟨(Gamma1_mem L δ).mpr ⟨by simpa [δ] using h00, by simpa [δ] using h11,
        by simp [δ, h10]⟩, Gamma0_mem.mpr (by simp [δ])⟩
    refine ⟨δ, hδ, ?_⟩
    have hpsl := diagOneEllPSL_conj_eq ℓ (γ := γ) (δ := δ) rfl hb'.symm rfl rfl
    rw [← hpsl, hγx]; group
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (Gamma0_mem.mp hδ.2)
    let γ : SL(2, ℤ) := ⟨!![δ 0 0, (ℓ : ℤ) * δ 0 1; c', δ 1 1], by
      have hdet := δ.det_coe; rw [Matrix.det_fin_two, hc'] at hdet
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
    have hγ : γ ∈ Gamma1Upper0 L ℓ := by
      obtain ⟨h00, h11, h10⟩ := (Gamma1_mem L δ).mp hδ.1
      have hLc : (L : ℤ) ∣ c' :=
        (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left
          (hc' ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp h10)
      exact ⟨(Gamma1_mem L γ).mpr ⟨by simpa [γ] using h00, by simpa [γ] using h11,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr (by simpa [γ] using hLc)⟩, by simp [γ]⟩
    refine ⟨γ, hγ, ?_⟩
    have hpsl := diagOneEllPSL_conj_eq ℓ (γ := γ) (δ := δ) rfl rfl hc' rfl
    rw [← hpsl]; group

/-- First degeneracy map $\pi_1 : X_1(L; \ell) \to X_1(L)$, sending $[z] \mapsto [z]$. -/
def heckeProj₁ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L) :=
  compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (Gamma1Upper0_le_Gamma1 L ℓ))

/-- Second degeneracy map $\pi_2 : X_1(L; \ell) \to X_1(L)$, sending $[z] \mapsto [z / \ell]$. -/
def heckeProj₂ {L ℓ : ℕ} [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (X1 L) :=
  have : (Gamma1Lower0 L ℓ).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma_mul_le_Gamma1Lower0 L ℓ)
  have : ((Gamma1Lower0 L ℓ).map sl2zToPSL2R).IsFiniteRelIndex ((Gamma1 L).map sl2zToPSL2R) :=
    (Subgroup.isFiniteRelIndex_of_finiteIndex (K := Gamma1 L)).map sl2zToPSL2R
  let hconj := conj_Gamma1Upper0_eq_Gamma1Lower0 (L := L) (ℓ := ℓ) hcop
  let e : RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ)
      ((Gamma1Lower0 L ℓ).map sl2zToPSL2R).CompactifiedQuotient :=
    { toFun := Subgroup.compactifiedQuotientConj hconj
      holomorphic := Subgroup.CompactifiedQuotient.mdifferentiable_compactifiedQuotientConj hconj
      finite_fiber := fun y ↦ by
        rw [← Subgroup.CompactifiedQuotient.coe_conjBiholomorph hconj]
        exact (Set.finite_singleton y).preimage
          (Subgroup.CompactifiedQuotient.conjBiholomorph hconj).injective.injOn
      nonconstant := by
        obtain ⟨x₁, x₂, hne⟩ := Subgroup.exists_compactifiedQuotientMap_ne
          (Δ := (Gamma1Upper0 L ℓ).map sl2zToPSL2R) (Γ := (Gamma1 L).map sl2zToPSL2R)
          (Subgroup.map_mono (Gamma1Upper0_le_Gamma1 L ℓ))
        refine ⟨x₁, x₂, fun heq ↦ hne ?_⟩
        rw [← Subgroup.CompactifiedQuotient.coe_conjBiholomorph hconj] at heq
        exact congrArg _ ((Subgroup.CompactifiedQuotient.conjBiholomorph hconj).injective heq) }
  (compactifiedQuotientFiniteHolomorphicMap (Subgroup.map_mono (inf_le_left :
    Gamma1Lower0 L ℓ ≤ Gamma1 L))).comp e

@[simp]
theorem heckeProj₁_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    heckeProj₁ L ℓ (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' z) := by
  unfold heckeProj₁
  rw [coe_compactifiedQuotientFiniteHolomorphicMap, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk]

@[simp]
theorem heckeProj₂_ofQuotient_mk {L ℓ : ℕ} [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (z : ℍ) :
    heckeProj₂ hcop (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' (heckeDivEll ℓ z)) := by
  unfold heckeProj₂
  simp only [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
    coe_compactifiedQuotientFiniteHolomorphicMap]
  change compactifiedQuotientMap _ (Subgroup.compactifiedQuotientConj _
    (.ofQuotient (Quotient.mk'' z))) = _
  rw [Subgroup.compactifiedQuotientConj_ofQuotient, Quotient.mk''_eq_mk,
    Subgroup.quotientConjHomeomorph_mk, compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, diagOneEllPSL_smul]

/-- First pullback $\pi_1^* : \mathcal{M}(X_1(L)) \to \mathcal{M}(X_1(L; \ell))$ of the analytic
Hecke span. -/
def heckeComap₁ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.MeromorphicFunction (X1 L) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₁ L ℓ) (heckeProj₁ L ℓ).holomorphic
    (heckeProj₁ L ℓ).nonconstant

/-- Second pullback $\pi_2^* : \mathcal{M}(X_1(L)) \to \mathcal{M}(X_1(L; \ell))$ of the analytic
Hecke span. -/
def heckeComap₂ {L ℓ : ℕ} [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    RiemannSurface.MeromorphicFunction (X1 L) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  RiemannSurface.MeromorphicFunction.comapₐ (heckeProj₂ hcop) (heckeProj₂ hcop).holomorphic
    (heckeProj₂ hcop).nonconstant

@[simp]
theorem heckeComap₁_apply_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (F : RiemannSurface.MeromorphicFunction (X1 L)) (z : ℍ) :
    heckeComap₁ L ℓ F (.ofQuotient (Quotient.mk'' z)) = F (.ofQuotient (Quotient.mk'' z)) := by
  unfold heckeComap₁
  rw [RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply, heckeProj₁_ofQuotient_mk]

@[simp]
theorem heckeComap₂_apply_ofQuotient_mk {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (F : RiemannSurface.MeromorphicFunction (X1 L)) (z : ℍ) :
    heckeComap₂ hcop F (.ofQuotient (Quotient.mk'' z)) =
      F (.ofQuotient (Quotient.mk'' (heckeDivEll ℓ z))) := by
  unfold heckeComap₂
  rw [RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply, heckeProj₂_ofQuotient_mk]

/-! #### Right Coset Representatives and Fiber Multiset of `heckeProj₁` -/

private def heckeCosetRep {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) : Option (Fin ℓ) → SL(2, ℤ)
  | Option.some b => ModularGroup.T ^ (b : ℤ)
  | Option.none =>
      let σ := gamma0Twist L ℓ hcop
      ⟨!![σ 0 0 * (ℓ : ℤ), σ 0 1; (L : ℤ), 1], by
        have hdet := σ.det_coe
        rw [Matrix.det_fin_two, gamma0Twist_apply_one_zero hcop,
          gamma0Twist_apply_one_one hcop] at hdet
        rw [Matrix.det_fin_two_of]; linear_combination hdet⟩

private lemma heckeCosetRep_mem_Gamma1 {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) (i : Option (Fin ℓ)) :
    heckeCosetRep hcop i ∈ Gamma1 L := by
  cases i with
  | some b => exact T_zpow_mem_Gamma1 L (b : ℤ)
  | none =>
    let σ := gamma0Twist L ℓ hcop
    have hdet := σ.det_coe
    rw [Matrix.det_fin_two, gamma0Twist_apply_one_zero hcop,
      gamma0Twist_apply_one_one hcop] at hdet
    refine (Gamma1_mem L _).mpr ⟨?_, by simp [heckeCosetRep], by simp [heckeCosetRep]⟩
    have hmod := congrArg (Int.cast : ℤ → ZMod L) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, mul_zero,
      sub_zero, Int.cast_one] at hmod
    simpa [heckeCosetRep] using hmod

private lemma natDiagGL_mul_heckeCosetRep {L ℓ : ℕ} [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (i : Option (Fin ℓ)) :
    HeckeRing.GLn.natDiagGL 2 ![1, ℓ] * Matrix.SpecialLinearGroup.mapGL ℚ (heckeCosetRep hcop i) =
      HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i := by
  have hℓpos : 0 < ℓ := NeZero.pos ℓ
  cases i with
  | some b => simpa [heckeCosetRep] using HeckeRing.GL2.natDiagGL_mul_mapGL_T_zpow b
  | none =>
    apply Units.ext
    rw [Units.val_mul, HeckeRing.GL2.coe_natDiagGL_one hℓpos,
      HeckeRing.GL2.coe_primeRep_none hℓpos, coe_mapGL_rat_fin_two,
      Matrix.mul_fin_two, gamma0Twist_apply_one_zero hcop, gamma0Twist_apply_one_one hcop]
    simp only [heckeCosetRep, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congrm !![?_, ?_; ?_, ?_] <;> push_cast <;> ring

private lemma op_mapGL_smul_gamma1 {L : ℕ} (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma1 L) :
    MulOpposite.op (Matrix.SpecialLinearGroup.mapGL ℚ δ) •
      ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
    ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  ext x
  simp only [Set.mem_smul_set, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    SetLike.mem_coe, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α * δ, mul_mem hα hδ, map_mul _ _ _⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨Matrix.SpecialLinearGroup.mapGL ℚ (α * δ⁻¹), ⟨α * δ⁻¹, mul_mem hα (inv_mem hδ), rfl⟩,
      by rw [← map_mul, inv_mul_cancel_right]⟩

private lemma hecke_rightCoset_perm {L ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime ℓ L) (γ : ↥(Gamma1 L)) :
    ∃ (π : Equiv.Perm (Option (Fin ℓ))) (δ : Option (Fin ℓ) → ↥(Gamma1 L)),
      ∀ i, HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i *
            Matrix.SpecialLinearGroup.mapGL ℚ γ.1 =
          Matrix.SpecialLinearGroup.mapGL ℚ (δ i).1 *
            HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ (π i) := by
  let σ := gamma0Twist L ℓ hcop
  have hex (i : Option (Fin ℓ)) : ∃ (j : Option (Fin ℓ)) (δ : ↥(Gamma1 L)),
      HeckeRing.GL2.primeRep σ ℓ i * Matrix.SpecialLinearGroup.mapGL ℚ γ.1 =
        Matrix.SpecialLinearGroup.mapGL ℚ δ.1 * HeckeRing.GL2.primeRep σ ℓ j := by
    rw [← natDiagGL_mul_heckeCosetRep hcop i, mul_assoc, ← map_mul]
    obtain ⟨j, δ₀, hδ₀, heq⟩ := HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_primeRep
      hℓ (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)
      (mul_mem (heckeCosetRep_mem_Gamma1 hcop i) γ.2)
    exact ⟨j, ⟨δ₀, hδ₀⟩, heq⟩
  choose f δ hf using hex
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    apply HeckeRing.GL2.op_primeRep_smul_injective (G := Gamma1 L) (σ := σ) hℓ.one_lt
    have hmul (i : Option (Fin ℓ)) :
        MulOpposite.op (HeckeRing.GL2.primeRep σ ℓ i * Matrix.SpecialLinearGroup.mapGL ℚ γ.1) •
          ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        MulOpposite.op (HeckeRing.GL2.primeRep σ ℓ (f i)) •
          ((Gamma1 L).map (Matrix.SpecialLinearGroup.mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
      rw [hf i, MulOpposite.op_mul, mul_smul, op_mapGL_smul_gamma1 _ (δ i).2]
    have hcancel := congrArg
      (MulOpposite.op (Matrix.SpecialLinearGroup.mapGL ℚ γ.1)⁻¹ • ·)
      ((hmul i₁).trans ((congrArg (fun j ↦
        MulOpposite.op (HeckeRing.GL2.primeRep σ ℓ j) • _) heq).trans (hmul i₂).symm))
    simpa only [← mul_smul, ← MulOpposite.op_mul, mul_assoc, mul_inv_cancel, mul_one] using hcancel
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), δ, hf⟩

private lemma fiberMultiset_heckeProj₁_ofQuotient {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime ℓ L) (z : ℍ) :
    RiemannSurface.fiberMultiset (heckeProj₁ L ℓ) (.ofQuotient (Quotient.mk'' z)) =
      (Finset.univ : Finset (Option (Fin ℓ))).val.map
        fun i ↦ (.ofQuotient (Quotient.mk'' (heckeCosetRep hcop i • z)) : X1Upper0 L ℓ) := by
  classical
  let τ := heckeCosetRep hcop
  let f : Option (Fin ℓ) → X1Upper0 L ℓ := fun i ↦ .ofQuotient (Quotient.mk'' (τ i • z))
  have hfib_eq : (heckeProj₁ L ℓ) ⁻¹' {.ofQuotient (Quotient.mk'' z)} = Set.range f := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · intro hx
      cases x with
      | ofCusp C =>
        unfold heckeProj₁ at hx
        rw [coe_compactifiedQuotientFiniteHolomorphicMap, compactifiedQuotientMap_ofCusp] at hx
        exact nomatch hx
      | ofQuotient q =>
        induction q using Quotient.inductionOn' with
        | h w =>
          rw [heckeProj₁_ofQuotient_mk, CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'',
            orbitRel_apply, mem_orbit_iff] at hx
          obtain ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, hγw⟩ := hx
          have hγz : γ • z = w := by
            change sl2zToPSL2R γ • z = w at hγw; rwa [sl2zToPSL2R_smul] at hγw
          obtain ⟨i, δ, _, heq⟩ := HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_primeRep hℓ
            (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop) hγ
          rw [← natDiagGL_mul_heckeCosetRep hcop i] at heq
          have hrel : γ * (τ i)⁻¹ ∈ Gamma1Upper0 L ℓ := by
            refine ⟨mul_mem hγ (inv_mem (heckeCosetRep_mem_Gamma1 hcop i)), ?_⟩
            have hmat : HeckeRing.GLn.natDiagGL 2 ![1, ℓ] *
                Matrix.SpecialLinearGroup.mapGL ℚ (γ * (τ i)⁻¹) =
                Matrix.SpecialLinearGroup.mapGL ℚ δ * HeckeRing.GLn.natDiagGL 2 ![1, ℓ] := by
              rw [map_mul, ← mul_assoc, heq, mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel,
                map_one, mul_one]
            have h01 := congrArg (fun M : GL (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hmat
            rw [Units.val_mul, Units.val_mul, HeckeRing.GL2.coe_natDiagGL_one hℓ.pos,
              coe_mapGL_rat_fin_two, coe_mapGL_rat_fin_two, Matrix.mul_fin_two,
              Matrix.mul_fin_two] at h01
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, mul_zero] at h01
            exact ⟨δ 0 1, by exact_mod_cast (by push_cast; linarith :
              (((γ * (τ i)⁻¹) 0 1 : ℤ) : ℚ) = ((ℓ : ℤ) * δ 0 1 : ℤ))⟩
          refine ⟨i, ?_⟩
          dsimp only [f]
          rw [← hγz, CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply,
            mem_orbit_iff]
          refine ⟨⟨sl2zToPSL2R ((τ i) * γ⁻¹), Subgroup.mem_map_of_mem _ (by
            simpa [_root_.mul_inv_rev] using inv_mem hrel)⟩, ?_⟩
          change sl2zToPSL2R (τ i * γ⁻¹) • (γ • z) = τ i • z
          rw [sl2zToPSL2R_smul, mul_smul, inv_smul_smul]
    · rintro ⟨i, rfl⟩
      rw [heckeProj₁_ofQuotient_mk, CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'',
        orbitRel_apply, mem_orbit_iff]
      exact ⟨⟨sl2zToPSL2R (τ i), Subgroup.mem_map_of_mem _ (heckeCosetRep_mem_Gamma1 hcop i)⟩,
        by change sl2zToPSL2R (τ i) • z = τ i • z; rw [sl2zToPSL2R_smul]⟩
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply, mem_orbit_iff] at heq
    obtain ⟨⟨_, ⟨α, hα, rfl⟩⟩, hαz⟩ := heq
    change sl2zToPSL2R α • (τ i₂ • z) = τ i₁ • z at hαz
    rw [sl2zToPSL2R_smul, ← mul_smul] at hαz
    let g : SL(2, ℤ) := (τ i₁)⁻¹ * (α * τ i₂)
    have hmemG1 : g ∈ Gamma1 L :=
      mul_mem (inv_mem (heckeCosetRep_mem_Gamma1 hcop i₁))
        (mul_mem hα.1 (heckeCosetRep_mem_Gamma1 hcop i₂))
    have hstab : (⟨sl2zToPSL2R g, Subgroup.mem_map_of_mem _ hmemG1⟩ :
        ↥((Gamma1 L).map sl2zToPSL2R)) ∈ stabilizer ((Gamma1 L).map sl2zToPSL2R) z := by
      rw [mem_stabilizer_iff]
      change sl2zToPSL2R g • z = z
      rw [sl2zToPSL2R_smul, mul_smul, hαz, inv_smul_smul]
    rw [stabilizer_Gamma1_map_eq_bot (by omega) z] at hstab
    have hcent : g ∈ Subgroup.center SL(2, ℤ) :=
      sl2zToPSL2R_ker ▸ MonoidHom.mem_ker.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hstab))
    obtain ⟨s, hs_pow, hs_sc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hcent
    have hs1 : s = 1 := (sq_eq_one_iff.mp (by simpa using hs_pow)).resolve_right fun hsm1 ↦ by
      have h11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := by
        rw [← hs_sc, hsm1]; simp
      have hm1 : ((-1 : ℤ) : ZMod L) = 1 := by
        simpa [h11] using ((Gamma1_mem L g).mp hmemG1).2.1
      have hdvd : (L : ℤ) ∣ 1 - (-1) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 L).mp (by simpa using hm1)
      have hle := Int.le_of_dvd (by norm_num) hdvd; omega
    have heq1 : g = 1 := Subtype.ext (by rw [← hs_sc, hs1]; simp)
    have hα_eq : α = τ i₁ * (τ i₂)⁻¹ := by
      simpa [g, mul_assoc] using congrArg (τ i₁ * · * (τ i₂)⁻¹) heq1
    obtain ⟨b', hb'⟩ := hα.2
    let δ : SL(2, ℤ) := ⟨!![α 0 0, b'; (ℓ : ℤ) * α 1 0, α 1 1], by
      have hdet := α.det_coe; rw [Matrix.det_fin_two, hb'] at hdet
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
    have hδ : δ ∈ Gamma1 L := by
      obtain ⟨h00, h11, h10⟩ := (Gamma1_mem L α).mp hα.1
      exact (Gamma1_mem L δ).mpr ⟨by simpa [δ] using h00, by simpa [δ] using h11, by simp [δ, h10]⟩
    have hconj_q : HeckeRing.GLn.natDiagGL 2 ![1, ℓ] * Matrix.SpecialLinearGroup.mapGL ℚ α =
        Matrix.SpecialLinearGroup.mapGL ℚ δ * HeckeRing.GLn.natDiagGL 2 ![1, ℓ] := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, HeckeRing.GL2.coe_natDiagGL_one hℓ.pos,
        coe_mapGL_rat_fin_two, coe_mapGL_rat_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      congrm !![?_, ?_; ?_, ?_] <;> simp [δ, hb'] <;> ring
    have hrep_eq : HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i₁ =
        Matrix.SpecialLinearGroup.mapGL ℚ δ *
          HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i₂ := by
      rw [← natDiagGL_mul_heckeCosetRep hcop i₁, ← natDiagGL_mul_heckeCosetRep hcop i₂,
        ← mul_assoc, ← hconj_q, mul_assoc, ← map_mul, hα_eq, inv_mul_cancel_right]
    apply HeckeRing.GL2.op_primeRep_smul_injective (G := Gamma1 L) (σ := gamma0Twist L ℓ hcop)
      hℓ.one_lt
    dsimp only
    rw [hrep_eq, MulOpposite.op_mul, mul_smul, op_mapGL_smul_gamma1 _ hδ]
  have hmult (i : Option (Fin ℓ)) :
      RiemannSurface.localMultiplicity (heckeProj₁ L ℓ) (f i) = 1 := by
    unfold heckeProj₁
    rw [coe_compactifiedQuotientFiniteHolomorphicMap,
      localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
    exact ellipticRamificationIndex_eq_one_of_stabilizer_eq_bot _ _
      (stabilizer_Gamma1_map_eq_bot (by omega) _)
  rw [RiemannSurface.fiberMultiset_eq_sum ((heckeProj₁ L ℓ).finite_fiber _),
    show ((heckeProj₁ L ℓ).finite_fiber (.ofQuotient (Quotient.mk'' z))).toFinset =
        Finset.univ.image f from by ext x; simp [hfib_eq],
    Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
  simp only [hmult, Multiset.replicate_one, Finset.sum_eq_multiset_sum]
  rw [show (Finset.univ.val.map fun x ↦ ({f x} : Multiset _)) =
      (Finset.univ.val.map f).map ({·}) from (Multiset.map_map _ f _).symm,
    Multiset.sum_map_singleton]

/-! #### Analytic Hecke Action on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ and Equivariance -/

private def divisorEquivX1 {L : ℕ} (hL : 5 ≤ L) :
    WeilDivisor (X1 L) ≃+ Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
  Finsupp.domCongr (placeEquivX1 hL)

private lemma degree_divisorEquivX1 {L : ℕ} (hL : 5 ≤ L) (E : WeilDivisor (X1 L)) :
    Divisor.degree (divisorEquivX1 hL E) = WeilDivisor.degree E := by
  rw [Divisor.degree_eq_weightedDegree, WeilDivisor.weightedDegree_apply, WeilDivisor.degree_apply]
  have h1 (P : Place ℂ (RiemannSurface.MeromorphicFunction (X1 L))) : (P.degree : ℤ) = 1 := by
    exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField (isFunctionField_X1 hL)
  simp_rw [h1, mul_one]
  exact Finsupp.sum_equivMapDomain (placeEquivX1 hL) E fun _ n ↦ n

private lemma divisorEquivX1_principal {L : ℕ} (hL : 5 ≤ L)
    (u : (RiemannSurface.MeromorphicFunction (X1 L))ˣ) :
    have : NeZero L := ⟨by omega⟩
    divisorEquivX1 hL
        ((RiemannSurface.MeromorphicFunction.orderSystem (X1 L)).principalDivisor
          (Additive.ofMul u)) =
      Divisor.principal (isFunctionField_X1 hL) u := by
  have : NeZero L := ⟨by omega⟩
  refine WeilDivisor.ext fun P ↦ ?_
  obtain ⟨x, rfl⟩ := (placeEquivX1 hL).surjective P
  have hcoef : (divisorEquivX1 hL
      ((RiemannSurface.MeromorphicFunction.orderSystem (X1 L)).principalDivisor
        (Additive.ofMul u))).coeff (placeEquivX1 hL x) =
      ((RiemannSurface.MeromorphicFunction.orderSystem (X1 L)).principalDivisor
        (Additive.ofMul u)).coeff x := by
    change (Finsupp.equivMapDomain (placeEquivX1 hL) _) (placeEquivX1 hL x) = _
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]; rfl
  rw [hcoef, Divisor.coeff_principal]
  apply WithTop.coe_injective
  rw [RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem, toMul_ofMul,
    order_eq_ord_placeEquivX1 hL x u.ne_zero]

/-- The analytic Hecke operator $T_\ell = (\pi_1)_* \circ \pi_2^*$ on algebraic divisors of
$\mathcal{M}(X_1(L))$ for $L \ge 5$ and $\gcd(\ell, L) = 1$. -/
def analyticHeckeTDivisor {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)) →+
      Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
  (divisorEquivX1 hL).toAddMonoidHom.comp
    ((WeilDivisor.pushforward (heckeProj₁ L ℓ)).comp
      ((RiemannSurface.divisorPullback (heckeProj₂ hcop)).comp
        (divisorEquivX1 hL).symm.toAddMonoidHom))

theorem degree_analyticHeckeTDivisor {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :
    Divisor.degree (analyticHeckeTDivisor hL hcop D) =
      (RiemannSurface.degree (heckeProj₂ hcop) : ℤ) * Divisor.degree D := by
  unfold analyticHeckeTDivisor
  simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [degree_divisorEquivX1 hL, WeilDivisor.degree_pushforward,
    RiemannSurface.degree_divisorPullback, ← degree_divisorEquivX1 hL,
    AddEquiv.apply_symm_apply]

theorem analyticHeckeTDivisor_principal {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (u : (RiemannSurface.MeromorphicFunction (X1 L))ˣ) :
    analyticHeckeTDivisor hL hcop (Divisor.principal (isFunctionField_X1 hL) u) =
      Divisor.principal (isFunctionField_X1 hL)
        (Units.mk0 (normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L) (heckeComap₂ hcop u.1))
          (normMeromorphic_ne_zero (heckeProj₁ L ℓ) (jGamma1 L)
            (map_ne_zero (heckeComap₂ hcop) |>.mpr u.ne_zero))) := by
  unfold analyticHeckeTDivisor
  simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [← divisorEquivX1_principal hL u, AddEquiv.symm_apply_apply,
    ← RiemannSurface.MeromorphicFunction.principalDivisor_comap (heckeProj₂ hcop) u,
    principalDivisor_normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L),
    divisorEquivX1_principal hL]
  rfl

private def analyticHeckeTClassGroup {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    (Place.orderSystem (isFunctionField_X1 hL)).ClassGroup →+
      (Place.orderSystem (isFunctionField_X1 hL)).ClassGroup :=
  QuotientAddGroup.map _ _ (analyticHeckeTDivisor hL hcop) fun D hD ↦ by
    rw [AddSubgroup.mem_comap]
    obtain ⟨u, hu⟩ := (Divisor.mem_principalSubgroup_iff (isFunctionField_X1 hL)).mp hD
    rw [← hu, analyticHeckeTDivisor_principal hL hcop u]
    exact (Divisor.mem_principalSubgroup_iff (isFunctionField_X1 hL)).mpr ⟨_, rfl⟩

private lemma analyticHeckeTClassGroup_divisorClass {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))) :
    analyticHeckeTClassGroup hL hcop ((Place.orderSystem (isFunctionField_X1 hL)).divisorClass D) =
      (Place.orderSystem (isFunctionField_X1 hL)).divisorClass
        (analyticHeckeTDivisor hL hcop D) := by
  rw [WeilDivisor.OrderSystem.divisorClass_eq_mk', WeilDivisor.OrderSystem.divisorClass_eq_mk']
  exact QuotientAddGroup.map_mk' _ _ _ _ D

/-- The analytic Hecke endomorphism $T_\ell$ on $\mathrm{Pic}^0(\mathcal{M}(X_1(L)))[n]$ for
$L \ge 5$ and prime $\ell \nmid L$. -/
def analyticHeckeTPicZero {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓL : ¬ ℓ ∣ L) :
    AddMonoid.End (_root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :=
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  { toFun c :=
      ⟨⟨analyticHeckeTClassGroup hL hcop c.1.1, by
          obtain ⟨D, hD⟩ :=
            (Place.orderSystem (isFunctionField_X1 hL)).divisorClass_surjective c.1.1
          rw [← hD, analyticHeckeTClassGroup_divisorClass, AddMonoidHom.mem_ker,
            Divisor.degreeClass_divisorClass, degree_analyticHeckeTDivisor,
            ← Divisor.degreeClass_divisorClass (isFunctionField_X1 hL), hD,
            AddMonoidHom.mem_ker.mp c.1.2, mul_zero]⟩,
       by
          apply Subtype.ext
          change (n : ℤ) • analyticHeckeTClassGroup hL hcop c.1.1 = 0
          have hc0 : (n : ℤ) • c.1.1 = 0 := congrArg Subtype.val c.2
          rw [← map_zsmul, hc0, map_zero]⟩
    map_zero' := Subtype.ext (Subtype.ext (map_zero _))
    map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _)) }

private lemma analyticHeckeTPicZero_divisorClass {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] {n : ℕ}
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    {D : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 L))}
    (hcls : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass D = c.1.1) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    (Place.orderSystem (isFunctionField_X1 hL)).divisorClass
        (analyticHeckeTDivisor hL (hℓ.coprime_iff_not_dvd.mpr hℓL) D) =
      (analyticHeckeTPicZero hL hℓ hℓL c).1.1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have h1 : (analyticHeckeTPicZero hL hℓ hℓL c).1.1 =
      analyticHeckeTClassGroup hL (hℓ.coprime_iff_not_dvd.mpr hℓL) c.1.1 := rfl
  exact (analyticHeckeTClassGroup_divisorClass hL _ D).symm.trans
    ((congrArg (analyticHeckeTClassGroup hL _) hcls).trans h1.symm)

private lemma heckeTSymbol_maninKerHom_val {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime ℓ L) (γ : ↥(Gamma1 L))
    {π : Equiv.Perm (Option (Fin ℓ))} {δ : Option (Fin ℓ) → ↥(Gamma1 L)}
    (hperm : ∀ i, HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i *
        Matrix.SpecialLinearGroup.mapGL ℚ γ.1 =
      Matrix.SpecialLinearGroup.mapGL ℚ (δ i).1 *
        HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ (π i)) :
    ModularSymbols.heckeTSymbol ℤ 0 L ℓ (maninKerHom (Gamma1 L) (Additive.ofMul γ)).1 =
      ∑ i : Option (Fin ℓ), (maninKerHom (Gamma1 L) (Additive.ofMul (δ i))).1 := by
  let σ := gamma0Twist L ℓ hcop
  let a := HeckeRing.GL2.primeRep σ ℓ
  let A : Option (Fin ℓ) → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    match i with
    | Option.some b => !![1, (b : ℤ); 0, (ℓ : ℤ)]
    | Option.none => !![σ 0 0 * (ℓ : ℤ), σ 0 1; σ 1 0 * (ℓ : ℤ), σ 1 1]
  have hA (i : Option (Fin ℓ)) :
      (a i : Matrix (Fin 2) (Fin 2) ℚ) = (A i).map (Int.cast : ℤ → ℚ) := by
    cases i with
    | some b =>
      change (HeckeRing.GL2.primeRep σ ℓ (Option.some b) : Matrix (Fin 2) (Fin 2) ℚ) = _
      rw [HeckeRing.GL2.primeRep_some, HeckeRing.GL2.coe_upperTriRep]
      ext r c; fin_cases r <;> fin_cases c <;> simp [A]
    | none =>
      change (HeckeRing.GL2.primeRep σ ℓ Option.none : Matrix (Fin 2) (Fin 2) ℚ) = _
      rw [HeckeRing.GL2.coe_primeRep_none hℓ.pos]; ext r c; fin_cases r <;> fin_cases c <;> simp [A]
  have hcover := HeckeRing.GL2.doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime
    hℓ (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)
  have hinj := HeckeRing.GL2.op_primeRep_smul_injective (G := Gamma1 L) (σ := σ) hℓ.one_lt
  change ModularSymbols.heckeTSymbol ℤ 0 L ℓ
      (ModularSymbols.symbol (Gamma1 L)
        (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) = _
  rw [ModularSymbols.heckeTSymbol_def,
    ModularSymbols.heckeSymbol_symbol_eq_sum_of_rightCosets _ _ _ _ a A hA hcover hinj]
  have hterm (i : Option (Fin ℓ)) :
      ModularSymbols.symbol (Gamma1 L)
          (a i • (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)))
          (a i • (∞ : OnePoint ℚ))
          (binaryFormRep ℤ 0 (MulOpposite.op (Matrix.adjugate (A i))) 1) =
        (maninKerHom (Gamma1 L) (Additive.ofMul (δ i))).1 +
          ModularSymbols.symbol (Gamma1 L) (a (π i) • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 -
          ModularSymbols.symbol (Gamma1 L) (a i • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 := by
    have hb0 : binaryFormRep ℤ 0 (MulOpposite.op (Matrix.adjugate (A i)))
        (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) = 1 :=
      Subtype.ext (by simp [coe_binaryFormRep_apply])
    rw [hb0, ← mul_smul, hperm i, mul_smul]
    have hsplit1 := LinearMap.congr_fun
      (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) (Gamma1 L)
        (Matrix.SpecialLinearGroup.mapGL ℚ (δ i).1 • (a (π i) • (∞ : OnePoint ℚ)))
        (a (π i) • (∞ : OnePoint ℚ)) (a i • (∞ : OnePoint ℚ))) 1
    have hsplit2 := LinearMap.congr_fun
      (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) (Gamma1 L)
        (a (π i) • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) (a i • (∞ : OnePoint ℚ))) 1
    have hflip := LinearMap.congr_fun (ModularSymbols.symbol_swap (R := ℤ) (w := 0) (Gamma1 L)
      (∞ : OnePoint ℚ) (a i • (∞ : OnePoint ℚ))) 1
    simp only [LinearMap.add_apply, LinearMap.neg_apply] at hsplit1 hsplit2 hflip
    rw [← hsplit1, ModularCurveModel.symbol_mapGL_smul_sub_eq_infty (Gamma1 L) (δ i),
      ← hsplit2, hflip, sub_eq_add_neg, add_assoc, neg_neg]
    rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Equiv.sum_comp π fun j ↦ ModularSymbols.symbol (Gamma1 L) (a j • (∞ : OnePoint ℚ))
    (∞ : OnePoint ℚ) 1, add_sub_cancel_right]

/-- The cuspidal Manin-symbol Hecke operator $T_\ell$, obtained by restricting
`ModularSymbols.heckeTSymbol ℤ 0 L ℓ` to $\ker(\partial_{\Gamma_1(L)})$. -/
def cuspidalHeckeT {L ℓ : ℕ} [NeZero L] [NeZero ℓ] (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) :
    Module.End ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) where
  toFun x :=
    ⟨ModularSymbols.heckeTSymbol ℤ 0 L ℓ x.1, by
      obtain ⟨g, hg⟩ := ModularCurveModel.maninKerHom_surjective (Gamma1 L) x
      have hcop := hℓ.coprime_iff_not_dvd.mpr hℓL
      obtain ⟨π, δ, hperm⟩ := hecke_rightCoset_perm hℓ hcop (Additive.toMul g)
      rw [← hg, ← ofMul_toMul g, heckeTSymbol_maninKerHom_val hℓ hcop (Additive.toMul g) hperm]
      exact Submodule.sum_mem _ fun i _ ↦ (maninKerHom (Gamma1 L) (Additive.ofMul (δ i))).2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

private lemma natDiagGL_det_val {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ((HeckeRing.GLn.natDiagGL 2 ![1, ℓ]).det : ℚ) = (ℓ : ℚ) := by
  change ((HeckeRing.GLn.natDiagGL 2 ![1, ℓ] : Matrix (Fin 2) (Fin 2) ℚ)).det = (ℓ : ℚ)
  rw [HeckeRing.GL2.coe_natDiagGL_one hℓ, Matrix.det_fin_two_of]; simp

private lemma primeRep_det_pos {L ℓ : ℕ} [NeZero ℓ] (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime ℓ L)
    (i : Option (Fin ℓ)) :
    (0 : ℚ) < (HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i).det := by
  rw [← natDiagGL_mul_heckeCosetRep hcop i, map_mul, Units.val_mul,
    natDiagGL_det_val hℓ.pos, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, mul_one]
  exact_mod_cast hℓ.pos

private lemma meromorphicAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (h : ∀ i ∈ s, MeromorphicAt (f i) z) :
    MeromorphicAt (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    simpa only [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a t)).fun_mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hecke_unitMultiplier_eq {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime ℓ L) {n : ℕ} (hn0 : n ≠ 0)
    {H H' : (RiemannSurface.MeromorphicFunction (X1 L))ˣ}
    (hH'_eq : H'.1 = normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L) (heckeComap₂ hcop H.1))
    {G : ℂ → ℂ} (hG_m : MeromorphicOn G uhpOpen)
    (hG_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt G z ≠ ⊤)
    (hG_pow : ∀ z ∈ uhpOpen, G ^ n =ᶠ[𝓝[≠] z] pullbackUhp H.1) :
    let α := fun i : Option (Fin ℓ) ↦ HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i
    let F : ℂ → ℂ := fun w ↦ ∏ i : Option (Fin ℓ), G (gl2Mobius (α i) w)
    ∃ (hF_m : MeromorphicOn F uhpOpen)
      (hF_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt F z ≠ ⊤)
      (hF_pow : ∀ z ∈ uhpOpen, F ^ n =ᶠ[𝓝[≠] z] pullbackUhp H'.1),
      ∀ (γ : ↥(Gamma1 L)) (π : Equiv.Perm (Option (Fin ℓ))) (δ : Option (Fin ℓ) → ↥(Gamma1 L)),
        (∀ i, α i * Matrix.SpecialLinearGroup.mapGL ℚ γ.1 =
          Matrix.SpecialLinearGroup.mapGL ℚ (δ i).1 * α (π i)) →
        unitMultiplierOfRoot hn0 hF_m hF_nt hF_pow
          (fun β hβ _ hz ↦ pullbackUhp_comp_gamma1 H'.1 ⟨β, hβ⟩ hz) γ =
        ∏ i : Option (Fin ℓ), unitMultiplierOfRoot hn0 hG_m hG_nt hG_pow
          (fun β hβ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨β, hβ⟩ hz) (δ i) := by
  let α := fun i : Option (Fin ℓ) ↦ HeckeRing.GL2.primeRep (gamma0Twist L ℓ hcop) ℓ i
  let αℝ : Option (Fin ℓ) → GL (Fin 2) ℝ :=
    fun i ↦ Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (α i)
  have hdet (i : Option (Fin ℓ)) := primeRep_det_pos hℓ hcop i
  let F : ℂ → ℂ := fun w ↦ ∏ i : Option (Fin ℓ), G (gl2Mobius (α i) w)
  have hF_m : MeromorphicOn F uhpOpen := fun z hz ↦
    meromorphicAt_finset_prod Finset.univ fun i _ ↦
      (hG_m _ (gl2Mobius_uhp (hdet i) hz)).comp_analyticAt (gl2Mobius_analyticAt _ hz)
  have hF_nt (z : ℂ) (hz : z ∈ uhpOpen) : meromorphicOrderAt F z ≠ ⊤ := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hF_m z hz)).mpr ?_
    have hev (i : Option (Fin ℓ)) : ∀ᶠ w in 𝓝[≠] z, G (gl2Mobius (α i) w) ≠ 0 :=
      (gl2Mobius_tendsto_nhdsNE (hdet i) hz).eventually
        ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
          (hG_m _ (gl2Mobius_uhp (hdet i) hz))).mp (hG_nt _ (gl2Mobius_uhp (hdet i) hz)))
    filter_upwards [(Set.toFinite (Set.univ : Set (Option (Fin ℓ)))).eventually_all.mpr
      fun i _ ↦ hev i] with w hw
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i trivial
  have hα_diag (i : Option (Fin ℓ)) (z : ℍ) :
      heckeDivEll ℓ (heckeCosetRep hcop i • z) = αℝ i • z := by
    apply UpperHalfPlane.ext
    have hmul : αℝ i = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GLn.natDiagGL 2 ![1, ℓ]) *
        Matrix.SpecialLinearGroup.mapGL ℝ (heckeCosetRep hcop i) := by
      simp only [αℝ, α, ← natDiagGL_mul_heckeCosetRep hcop i, map_mul,
        Matrix.SpecialLinearGroup.map_mapGL]
    rw [hmul, mul_smul]
    have hdetD : (0 : ℚ) < (HeckeRing.GLn.natDiagGL 2 ![1, ℓ]).det := by
      rw [natDiagGL_det_val hℓ.pos]; exact_mod_cast hℓ.pos
    rw [show (heckeDivEll ℓ (heckeCosetRep hcop i • z) : ℂ) =
        ((heckeCosetRep hcop i • z : ℍ) : ℂ) / (ℓ : ℂ) from rfl,
      UpperHalfPlane.coe_smul_of_det_pos (gl2MapReal_det_pos hdetD),
      UpperHalfPlane.num, UpperHalfPlane.denom]
    simp [Matrix.GeneralLinearGroup.map_apply, HeckeRing.GL2.coe_natDiagGL_one hℓ.pos,
      MulAction.compHom_smul_def]
  have hF_pow (z : ℂ) (hz : z ∈ uhpOpen) : F ^ n =ᶠ[𝓝[≠] z] pullbackUhp H'.1 := by
    have hpoles : (heckeProj₁ L ℓ '' {x | heckeComap₂ hcop H.1 x = (∞ : OnePoint ℂ)}).Finite :=
      (heckeComap₂ hcop H.1).finite_setOf_eq_infty.image (heckeProj₁ L ℓ)
    have hno_pole : ∀ᶠ y in 𝓝[≠] (.ofQuotient (Quotient.mk'' (⟨z, hz⟩ : ℍ)) : X1 L),
        ∀ x ∈ heckeProj₁ L ℓ ⁻¹' {y}, heckeComap₂ hcop H.1 x ≠ (∞ : OnePoint ℂ) := by
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hpoles.compl_mem_codiscrete _]
        with y hy x hx hinf using hy ⟨x, hinf, hx⟩
    have htendX : Tendsto ((CompactifiedQuotient.ofQuotient (Γ := (Gamma1 L).map sl2zToPSL2R) ∘
        Quotient.mk _) ∘ ofComplex) (𝓝[≠] z)
        (𝓝[≠] (.ofQuotient (Quotient.mk _ (⟨z, hz⟩ : ℍ)) : X1 L)) := by
      refine (tendsto_nhdsWithin_iff.mpr
        ⟨(CompactifiedQuotient.continuous_ofQuotient.comp
          continuous_quotient_mk').continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩).comp
          (tendsto_ofComplex_nhdsNE hz)
      let ΓP := (Gamma1 L).map sl2zToPSL2R
      obtain ⟨U, hU, -, -, -, hUx, -⟩ :=
        TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
          (.of_forall (mdifferentiable_quotientMk ΓP)) (ΓP.not_eventuallyConst_quotientMk ⟨z, hz⟩)
          univ_mem
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hwU hwne hπeq
      have hmem : w ∈ Quotient.mk _ ⁻¹' {Quotient.mk (orbitRel ΓP ℍ) ⟨z, hz⟩} ∩ U :=
        ⟨CompactifiedQuotient.ofQuotient_injective hπeq, hwU⟩
      rw [hUx, mem_singleton_iff] at hmem; exact hwne hmem
    filter_upwards [htendX.eventually hno_pole,
      (Set.toFinite (Set.univ : Set (Option (Fin ℓ)))).eventually_all.mpr fun i _ ↦
        (gl2Mobius_tendsto_nhdsNE (hdet i) hz).eventually (hG_pow _ (gl2Mobius_uhp (hdet i) hz)),
      nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hnp hGw hwu
    have hnorm := normMeromorphic_apply_of_forall_ne_infty (heckeProj₁ L ℓ) (jGamma1 L)
      (heckeComap₂ hcop H.1) hnp
    change normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L) (heckeComap₂ hcop H.1)
      (.ofQuotient (Quotient.mk'' (ofComplex w))) =
      (((RiemannSurface.fiberMultiset (heckeProj₁ L ℓ)
        (.ofQuotient (Quotient.mk'' (ofComplex w)))).map (heckeComap₂ hcop H.1).finitePart).prod :
          OnePoint ℂ) at hnorm
    have hfp : pullbackUhp H'.1 w =
        ∏ i : Option (Fin ℓ), pullbackUhp H.1 (gl2Mobius (α i) w) := by
      change H'.1.finitePart (.ofQuotient (Quotient.mk'' (ofComplex w))) = _
      rw [hH'_eq, RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hnorm,
        fiberMultiset_heckeProj₁_ofQuotient hL hℓ hcop (ofComplex w), Multiset.map_map]
      change ∏ i : Option (Fin ℓ), (heckeComap₂ hcop H.1).finitePart
          (.ofQuotient (Quotient.mk'' (heckeCosetRep hcop i • ofComplex w))) = _
      refine Finset.prod_congr rfl fun i _ ↦ finitePart_eq_of_apply_eq ?_
      rw [heckeComap₂_apply_ofQuotient_mk, hα_diag i (ofComplex w)]
      refine congrArg (fun u : ℍ ↦ H.1 (.ofQuotient (Quotient.mk'' u))) (UpperHalfPlane.ext ?_)
      rw [ofComplex_apply_of_im_pos (gl2Mobius_uhp (hdet i) hwu), ofComplex_apply_of_im_pos hwu]
      exact (gl2Mobius_eq_coe_smul (hdet i) hwu).symm
    change (∏ i : Option (Fin ℓ), G (gl2Mobius (α i) w)) ^ n = _
    rw [hfp, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ hGw i trivial
  refine ⟨hF_m, hF_nt, hF_pow, fun γ π δ hperm ↦ ?_⟩
  refine unitMultiplierOfRoot_eq_of_eventuallyEq hn0 hF_m hF_nt hF_pow
    (fun β hβ _ hz ↦ pullbackUhp_comp_gamma1 H'.1 ⟨β, hβ⟩ hz) γ fun z hz ↦ ?_
  have hspec (i : Option (Fin ℓ)) := unitMultiplierOfRoot_spec hn0 hG_m hG_nt hG_pow
    (fun β hβ _ hz' ↦ pullbackUhp_comp_gamma1 H.1 ⟨β, hβ⟩ hz') (δ i) _
    (gl2Mobius_uhp (hdet (π i)) hz)
  filter_upwards [(Set.toFinite (Set.univ : Set (Option (Fin ℓ)))).eventually_all.mpr fun i _ ↦
      (gl2Mobius_tendsto_nhdsNE (hdet (π i)) hz).eventually (hspec i),
    nhdsWithin_le_nhds ((isOpen_uhpHalfPlane 0).mem_nhds hz)] with w hw hwu
  have hcomm (i : Option (Fin ℓ)) :
      gl2Mobius (α i) (sl2MobiusComplex γ.1 w) =
        sl2MobiusComplex (δ i).1 (gl2Mobius (α (π i)) w) := by
    have h1 : 0 < (sl2MobiusComplex γ.1 w).im := by
      rw [sl2MobiusComplex_eq_coe_smul γ.1 hwu]; exact (γ.1 • (⟨w, hwu⟩ : ℍ)).im_pos
    rw [gl2Mobius_eq_coe_smul (hdet i) h1,
      sl2MobiusComplex_eq_coe_smul (δ i).1 (gl2Mobius_uhp (hdet (π i)) hwu)]
    congr 1
    rw [show (⟨sl2MobiusComplex γ.1 w, h1⟩ : ℍ) = γ.1 • (⟨w, hwu⟩ : ℍ) from
        UpperHalfPlane.ext (sl2MobiusComplex_eq_coe_smul γ.1 hwu),
      show (⟨gl2Mobius (α (π i)) w, gl2Mobius_uhp (hdet (π i)) hwu⟩ : ℍ) =
        αℝ (π i) • (⟨w, hwu⟩ : ℍ) from
        UpperHalfPlane.ext (gl2Mobius_eq_coe_smul (hdet (π i)) hwu)]
    have hmul : αℝ i * Matrix.SpecialLinearGroup.mapGL ℝ γ.1 =
        Matrix.SpecialLinearGroup.mapGL ℝ (δ i).1 * αℝ (π i) := by
      simpa only [αℝ, map_mul, Matrix.SpecialLinearGroup.map_mapGL] using
        congrArg (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) (hperm i)
    rw [MulAction.compHom_smul_def (f := Matrix.SpecialLinearGroup.mapGL ℝ) γ.1,
      MulAction.compHom_smul_def (f := Matrix.SpecialLinearGroup.mapGL ℝ) (δ i).1,
      ← mul_smul, ← mul_smul, hmul]
  simp only [Function.comp_apply, F]
  have hprod : ∏ i : Option (Fin ℓ), G (gl2Mobius (α i) (sl2MobiusComplex γ.1 w)) =
      ∏ i : Option (Fin ℓ),
        ((((unitMultiplierOfRoot hn0 hG_m hG_nt hG_pow
          (fun β hβ _ hz' ↦ pullbackUhp_comp_gamma1 H.1 ⟨β, hβ⟩ hz') (δ i) :
            rootsOfUnity n ℂ) : ℂˣ) : ℂ) * G (gl2Mobius (α (π i)) w)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hcomm i]; exact hw i trivial
  rw [hprod, Finset.prod_mul_distrib, Equiv.prod_comp π (fun j ↦ G (gl2Mobius (α j) w))]
  have hcoe : ∀ (s : Finset (Option (Fin ℓ))) (u : Option (Fin ℓ) → rootsOfUnity n ℂ),
      ((((∏ i ∈ s, u i : rootsOfUnity n ℂ) : ℂˣ) : ℂ)) =
        ∏ i ∈ s, ((((u i : rootsOfUnity n ℂ) : ℂˣ) : ℂ)) := by
    intro s u
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Subgroup.coe_mul, Units.val_mul, ih]
  rw [hcoe]

private lemma kummerMultiplierX1_analyticHeckeTPicZero {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    {n : ℕ} (hn : 1 ≤ n) (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    (γ : ↥(Gamma1 L)) {π : Equiv.Perm (Option (Fin ℓ))} {δ : Option (Fin ℓ) → ↥(Gamma1 L)}
    (hperm : ∀ i, HeckeRing.GL2.primeRep (gamma0Twist L ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL)) ℓ i *
        Matrix.SpecialLinearGroup.mapGL ℚ γ.1 =
      Matrix.SpecialLinearGroup.mapGL ℚ (δ i).1 *
        HeckeRing.GL2.primeRep (gamma0Twist L ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL)) ℓ (π i)) :
    (kummerMultiplierX1 hL hn (analyticHeckeTPicZero hL hℓ hℓL c)).1 (Additive.ofMul γ) =
      ∑ i : Option (Fin ℓ), (kummerMultiplierX1 hL hn c).1 (Additive.ofMul (δ i)) := by
  have hn0 : n ≠ 0 := by omega
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  refine (exists_unit_principal_eq_nsmul hL c).elim fun D hD ↦
    hD.elim fun H ⟨_, hcls, hH⟩ ↦ ?_
  let D' := analyticHeckeTDivisor hL hcop D
  let H' : (RiemannSurface.MeromorphicFunction (X1 L))ˣ :=
    Units.mk0 (normMeromorphic (heckeProj₁ L ℓ) (jGamma1 L) (heckeComap₂ hcop H.1))
      (normMeromorphic_ne_zero (heckeProj₁ L ℓ) (jGamma1 L)
        ((map_ne_zero (heckeComap₂ hcop)).mpr H.ne_zero))
  have hcls' := analyticHeckeTPicZero_divisorClass hL hℓ hℓL c hcls
  have hH' : Divisor.principal (isFunctionField_X1 hL) H' = n • D' := by
    rw [← analyticHeckeTDivisor_principal hL hcop H, hH, map_nsmul]
  have hrh := root_hypotheses_of_unit hL hH
  refine (exists_meromorphicNFOn_uhp_pow_eq hrh.1 hrh.2.1 hn0 hrh.2.2).elim
    fun G ⟨hG_nf, hG_nt, hG_pow⟩ ↦ ?_
  refine (hecke_unitMultiplier_eq hL hℓ hcop hn0 (H' := H') rfl
    hG_nf.meromorphicOn hG_nt hG_pow).elim fun hF_m h1' ↦
    h1'.elim fun hF_nt h2' ↦ h2'.elim fun hF_pow hmul ↦ ?_
  have h1 := congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul γ))
    (kummerMultiplierX1_apply_eq_of_unit hL hn (analyticHeckeTPicZero hL hℓ hℓL c) hcls' hH')
  have h2 (i : Option (Fin ℓ)) :=
    congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul (δ i)))
      (kummerMultiplierX1_apply_eq_of_unit hL hn c hcls hH)
  refine h1.trans ((?_ : _ = _).trans (Finset.sum_congr rfl fun i _ ↦ (h2 i).symm))
  simp_rw [homToAddParabolic_apply, toMul_ofMul]
  rw [← ofMul_prod]
  refine congrArg Additive.ofMul ?_
  have hk1 := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity n ℂ ↦ φ γ)
    (kummerMultiplierOfUnit_eq_of_root hL hn hH' hF_m hF_nt hF_pow)
  have hk2 (i : Option (Fin ℓ)) := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity n ℂ ↦ φ (δ i))
    (kummerMultiplierOfUnit_eq_of_root hL hn hH hG_nf.meromorphicOn hG_nt hG_pow)
  exact hk1.trans ((hmul γ π δ hperm).trans (Finset.prod_congr rfl fun i _ ↦ (hk2 i).symm))

/-- **Hecke equivariance of the analytic Kummer–Picard isomorphism.** For $L \ge 5$, $n \ge 1$,
and any prime $\ell \nmid L$, `analyticKummerPicardEquiv` intertwines
`analyticHeckeTPicZero hL hℓ hℓL` with the dual of `cuspidalHeckeT hℓ hℓL`. -/
theorem analyticKummerPicardEquiv_analyticHeckeTPicZero {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L]
    [NeZero ℓ] {n : ℕ} (hn : 1 ≤ n) (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    (c : _root_.AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ)) :
    analyticKummerPicardEquiv hL hn (analyticHeckeTPicZero hL hℓ hℓL c) =
      (analyticKummerPicardEquiv hL hn c).comp (cuspidalHeckeT hℓ hℓL).toAddMonoidHom := by
  have : NeZero n := ⟨by omega⟩
  have hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  refine kerCuspOrbitBoundary_hom_ext fun γ ↦ ?_
  refine (hecke_rightCoset_perm hℓ hcop γ).elim fun π hπ ↦ hπ.elim fun δ hperm ↦ ?_
  change analyticKummerPicardEquiv hL hn (analyticHeckeTPicZero hL hℓ hℓL c)
      (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
    analyticKummerPicardEquiv hL hn c
      (cuspidalHeckeT hℓ hℓL (maninKerHom (Gamma1 L) (Additive.ofMul γ)))
  have hT : cuspidalHeckeT hℓ hℓL (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
      ∑ i : Option (Fin ℓ), maninKerHom (Gamma1 L) (Additive.ofMul (δ i)) :=
    Subtype.ext ((heckeTSymbol_maninKerHom_val hℓ hcop γ hperm).trans
      (Submodule.coe_sum (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) _ Finset.univ).symm)
  have hL0 := (congrArg (analyticKummerPicardEquiv hL hn c) hT).trans (map_sum _ _ _)
  have hL1 := analyticKummerPicardEquiv_apply_maninKerHom hL hn
    (analyticHeckeTPicZero hL hℓ hℓL c) (Additive.ofMul γ)
  have hL2 (i : Option (Fin ℓ)) :=
    analyticKummerPicardEquiv_apply_maninKerHom hL hn c (Additive.ofMul (δ i))
  let e := (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
  have hmid :
      e ((kummerMultiplierX1 hL hn (analyticHeckeTPicZero hL hℓ hℓL c)).1 (Additive.ofMul γ)) =
      ∑ i : Option (Fin ℓ), e ((kummerMultiplierX1 hL hn c).1 (Additive.ofMul (δ i))) :=
    (congrArg e (kummerMultiplierX1_analyticHeckeTPicZero hL hn hℓ hℓL c γ hperm)).trans
      (map_sum e _ _)
  exact hL1.trans ((hmid.trans (Finset.sum_congr rfl fun i _ ↦ (hL2 i).symm)).trans hL0.symm)

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
