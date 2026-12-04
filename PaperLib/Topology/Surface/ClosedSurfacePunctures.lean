/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.OrientabilityEnds
public import PaperLib.Topology.Surface.PolygonCrosscapHomology
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.Basic
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonMoebius
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceAtlas
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceHomology
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceOrientation
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.CWComplex.Classical.RealProjective

/-!
# Rational Homology of Punctured Closed Surfaces and Planarity Obstructions

This module develops finite-coproduct and Mayer--Vietoris formulas for rational Betti numbers
(`PaperLib.rationalBetti`) and the surface rational Euler characteristic
(`PaperLib.rationalEulerChar`), proves Betti finiteness, top-degree vanishing, and exact
genus/orientability bounds on closed connected topological surfaces, establishes path-connectedness
and the finite-puncture subtraction formula `χ_ℚ(M \ F) = χ_ℚ(M) - |F|`, and proves a transverse
circle-bicollar obstruction to planarity showing that a finitely punctured closed connected surface
is planar only when the underlying closed surface is a `2`-sphere. All proofs compile under
standard Lean axioms.

## Main declarations

* `PaperLib.rationalBetti_sigma_finite`, `PaperLib.rationalEulerChar_sigma_finite`: finite-coproduct
  additivity of rational Betti numbers and surface rational Euler characteristic.
* `PaperLib.finite_singularHomology_of_mayerVietoris_left`,
  `PaperLib.rationalEulerChar_mayerVietoris`: Mayer--Vietoris finite-dimensionality transfer and
  surface rational Euler characteristic inclusion-exclusion identity.
* `PaperLib.pathConnectedSpace_compl_finite`: path-connectedness of any connected topological
  surface punctured at a finite subset.
* `PaperLib.closedSurface_rationalEulerChar`: finite-dimensionality, vanishing in degrees `n ≥ 3`,
  nonnegativity of `2 - χ_ℚ(M)`, orientable genus formula `χ_ℚ(M) = 2 - 2g(M)`, and non-orientable
  bound `χ_ℚ(M) ≤ 1` for every closed connected topological surface `M`.
* `PaperLib.rationalEulerChar_compl_finite`: finite-dimensionality, degree `≥ 3` vanishing, and
  puncture formula `χ_ℚ(M \ F) = χ_ℚ(M) - |F|` for finitely punctured closed connected surfaces.
* `PaperLib.not_isPlanarSurface_of_transverse_circle_bicollar`,
  `PaperLib.nonempty_homeomorph_sphereWord_of_isPlanarSurface_compl_finite`: Jordan-curve
  transverse bicollar planarity obstruction and sphere recognition for planar finitely punctured
  closed surfaces.

## References

* John M. Lee, *Introduction to Topological Manifolds*, 2nd ed., Springer, New York, 2011,
  DOI: 10.1007/978-1-4419-7940-7.
* William S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer, New York, 1991,
  DOI: 10.1007/978-1-4939-9063-4.
* Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106
  (1963), 259–269, DOI: 10.1090/s0002-9947-1963-0143186-0.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology TopologicalSpace
open scoped DirectSum OnePoint unitInterval

namespace PaperLib

private abbrev QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private abbrev SingH (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of X)

private lemma finite_of_isZero_qmod {M : ModuleCat.{0} ℚ} (hM : IsZero M) : Module.Finite ℚ M := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero hM
  infer_instance

private lemma finrank_singularHomology_zero_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Module.Finite ℚ (SingH 0 X) ∧ Module.finrank ℚ (SingH 0 X) = 1 := by
  let iso : SingH 0 X ≅ QMod := asIso ((TopCat.of X).singularHomology₀ε QMod)
  exact ⟨Module.Finite.equiv iso.symm.toLinearEquiv,
    iso.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)⟩

private def mkCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma coe_mkCircle (z : ℂ) (hz : ‖z‖ = 1) : (mkCircle z hz : ℂ) = z := rfl

/-! ### 1. Finite Coproducts and Mayer--Vietoris Rational Homology -/

section SigmaAndMayerVietoris

/-- **Finite coproduct additivity of rational Betti numbers**: for a finite family `{X i}` of
spaces whose `n`-th rational singular homology is finite-dimensional, `H_n(Σ i, X i; ℚ)` is
finite-dimensional and `rationalBetti n (Sigma X) = ∑ i, rationalBetti n (X i)`. -/
theorem rationalBetti_sigma_finite {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] (n : ℕ)
    (hfin : ∀ i, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (X i)))) :
    Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (Sigma X))) ∧
      rationalBetti n (Sigma X) = ∑ i : ι, rationalBetti n (X i) := by
  classical
  let Y : ι → TopCat.{0} := fun i ↦ TopCat.of (X i)
  let hc := TauCeti.isColimitCofanSingularHomology Y (ModuleCat.{0} ℚ) QMod n
  let hc2 := ModuleCat.coproductCoconeIsColimit (fun i ↦ SingH n (X i))
  let leq : SingH n (Sigma X) ≃ₗ[ℚ] (∀ i : ι, SingH n (X i)) :=
    (hc.coconePointUniqueUpToIso hc2).toLinearEquiv.trans
      (DirectSum.linearEquivFunOnFintype ℚ ι (fun i ↦ SingH n (X i)))
  have : ∀ i, Module.Finite ℚ (SingH n (X i)) := hfin
  refine ⟨Module.Finite.equiv leq.symm, ?_⟩
  rw [rationalBetti_def, leq.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [rationalBetti_def]

/-- **Finite coproduct additivity of surface rational Euler characteristic**: if each `X i` has
finite-dimensional rational singular homology in degrees `n ≤ 2`, then
`rationalEulerChar (Sigma X) = ∑ i, rationalEulerChar (X i)`. -/
theorem rationalEulerChar_sigma_finite {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, TopologicalSpace (X i)]
    (hfin : ∀ i, ∀ n ≤ 2, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (X i)))) :
    rationalEulerChar (Sigma X) = ∑ i : ι, rationalEulerChar (X i) := by
  have h0 := (rationalBetti_sigma_finite X 0 (fun i ↦ hfin i 0 (by omega))).2
  have h1 := (rationalBetti_sigma_finite X 1 (fun i ↦ hfin i 1 (by omega))).2
  have h2 := (rationalBetti_sigma_finite X 2 (fun i ↦ hfin i 2 le_rfl)).2
  simp only [rationalEulerChar_def, h0, h1, h2, Nat.cast_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- **Mayer--Vietoris finite-dimensionality transfer**: if open subsets `U, V ⊆ X` cover `X` and
both `H_n(U ∩ V; ℚ)` and `H_n(X; ℚ)` are finite-dimensional, then `H_n(U; ℚ)` is
finite-dimensional. -/
theorem finite_singularHomology_of_mayerVietoris_left {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hUVfin : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(U ∩ V))))
    (hXfin : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) :
    Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥U)) := by
  have : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology QMod n) := hUVfin
  have : Module.Finite ℚ ↥((TopCat.toSSet.obj (TopCat.of X)).homology QMod n) := hXfin
  let fTo := SSet.mayerVietorisToBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
    n
  let fFrom := SSet.mayerVietorisFromBiprod QMod
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
    n
  have hex2 := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) QMod hU hV hUV n
  have hker_fin : Module.Finite ℚ (LinearMap.ker fFrom.hom) := by
    rw [← hex2.moduleCat_range_eq_ker]; exact Module.Finite.range fTo.hom
  have : Module.Finite ℚ (LinearMap.range fFrom.hom) := inferInstance
  have hquot_fin : Module.Finite ℚ
      (↥((TopCat.toSSet.obj (TopCat.of ↥U)).homology QMod n ⊞
        (TopCat.toSSet.obj (TopCat.of ↥V)).homology QMod n : ModuleCat.{0} ℚ) ⧸
        LinearMap.ker fFrom.hom) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange fFrom.hom).symm
  have hbip_fin0 : Module.Finite ℚ
      ↥((TopCat.toSSet.obj (TopCat.of ↥U)).homology QMod n ⊞
        (TopCat.toSSet.obj (TopCat.of ↥V)).homology QMod n : ModuleCat.{0} ℚ) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker fFrom.hom)
  have hbip_fin : Module.Finite ℚ ↥(SingH n ↥U ⊞ SingH n ↥V : ModuleCat.{0} ℚ) := hbip_fin0
  let proj : ↥(SingH n ↥U ⊞ SingH n ↥V : ModuleCat.{0} ℚ) →ₗ[ℚ] ↥(SingH n ↥U) :=
    (LinearMap.fst ℚ (SingH n ↥U) (SingH n ↥V)).comp
      (ModuleCat.biprodIsoProd (SingH n ↥U) (SingH n ↥V)).toLinearEquiv.toLinearMap
  exact Module.Finite.of_surjective proj (Prod.fst_surjective.comp
    (ModuleCat.biprodIsoProd (SingH n ↥U) (SingH n ↥V)).toLinearEquiv.surjective)

/-- **Mayer--Vietoris inclusion-exclusion for surface rational Euler characteristic**: if open
subsets `U, V ⊆ X` cover `X` and `X, U, V, U ∩ V` all have finite-dimensional rational singular
homology vanishing in degrees `n ≥ 3`, then
`rationalEulerChar X + rationalEulerChar ↥(U ∩ V) = rationalEulerChar ↥U + rationalEulerChar ↥V`. -/
theorem rationalEulerChar_mayerVietoris {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hXfin : ∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)))
    (hUfin : ∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥U)))
    (hVfin : ∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥V)))
    (hUVfin : ∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(U ∩ V))))
    (hX0 : ∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)))
    (hU0 : ∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥U)))
    (hV0 : ∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥V)))
    (hUV0 : ∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(U ∩ V)))) :
    rationalEulerChar X + rationalEulerChar ↥(U ∩ V) =
      rationalEulerChar ↥U + rationalEulerChar ↥V := by
  have : ∀ n, Module.Finite ℚ (SingH n X) := hXfin
  have : ∀ n, Module.Finite ℚ (SingH n ↥U) := hUfin
  have : ∀ n, Module.Finite ℚ (SingH n ↥V) := hVfin
  have : ∀ n, Module.Finite ℚ (SingH n ↥(U ∩ V)) := hUVfin
  have hfin_supp : (Function.support fun n ↦ Module.finrank ℚ (SingH n ↥(U ∩ V))).Finite := by
    refine (Finset.finite_toSet (Finset.range 3)).subset fun n hn ↦ ?_
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; exact hn (ModuleCat.finrank_eq_zero_of_isZero (hUV0 n (by omega)))
  have hmv := TauCeti.finsum_finrank_singularHomology_mayerVietoris
    (X := TopCat.of X) hU hV hUV ℚ hfin_supp
  let F : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n *
    ((Module.finrank ℚ (SingH n ↥(U ∩ V)) : ℤ) -
      (Module.finrank ℚ (SingH n ↥U) + Module.finrank ℚ (SingH n ↥V) : ℕ) +
      Module.finrank ℚ (SingH n X))
  have hF_supp : Function.support F ⊆ (Finset.range 3 : Set ℕ) := by
    intro n hn; rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; have h3 : 3 ≤ n := by omega
    apply hn; dsimp only [F]
    simp [ModuleCat.finrank_eq_zero_of_isZero (hUV0 n h3),
      ModuleCat.finrank_eq_zero_of_isZero (hU0 n h3),
      ModuleCat.finrank_eq_zero_of_isZero (hV0 n h3),
      ModuleCat.finrank_eq_zero_of_isZero (hX0 n h3)]
  have hsum : ∑ n ∈ Finset.range 3, F n = 0 := by
    rw [← finsum_eq_sum_of_support_subset F hF_supp]; exact hmv
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [F, pow_zero, one_mul, pow_one, neg_mul, even_two, Even.neg_pow, one_pow,
    Nat.cast_add] at hsum
  simp only [rationalEulerChar_def, rationalBetti_def]; linarith

end SigmaAndMayerVietoris

/-! ### 2. Closed Surface Betti Finiteness and Finite-Puncture Formula -/

section ClosedSurfaceAndPunctures

private lemma isZero_singularHomology_of_ge_three (X : Type) [TopologicalSpace X]
    [_root_.IsTopologicalSurface X] (n : ℕ) (hn : 3 ≤ n) : IsZero (SingH n X) := by
  let _ : ChartedSpace (ℝ × ℝ) X := IsTopologicalSurface.chartedSpacePlane X
  exact PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.isZero_singularHomology_of_gt
    QMod (E := ℝ × ℝ) (n := 2) (by simp) (by omega)

/-- Polar-coordinate homeomorphism `{z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} ≃ₜ Circle × Ioo a b`. -/
private def annulusPolarHomeomorph (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    ↥{z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} ≃ₜ Circle × Set.Ioo a b where
  toFun z :=
    have hpos : 0 < ‖(z : ℂ) - c‖ := lt_of_le_of_lt ha z.2.1
    (mkCircle ((‖(z : ℂ) - c‖⁻¹ : ℝ) • ((z : ℂ) - c)) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']),
     ⟨‖(z : ℂ) - c‖, z.2.1, z.2.2⟩)
  invFun p :=
    have hpos : 0 < (p.2 : ℝ) := lt_of_le_of_lt ha p.2.2.1
    have hnorm : ‖(p.2 : ℝ) • (p.1 : ℂ)‖ = (p.2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
    ⟨c + (p.2 : ℝ) • (p.1 : ℂ), by
      change a < ‖c + (p.2 : ℝ) • (p.1 : ℂ) - c‖ ∧ ‖c + (p.2 : ℝ) • (p.1 : ℂ) - c‖ < b
      rw [add_sub_cancel_left, hnorm]; exact p.2.2⟩
  left_inv z := by
    apply Subtype.ext; have hpos : 0 < ‖(z : ℂ) - c‖ := lt_of_le_of_lt ha z.2.1
    dsimp only; rw [coe_mkCircle, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  right_inv p := by
    have hpos : 0 < (p.2 : ℝ) := lt_of_le_of_lt ha p.2.2.1
    have hnorm : ‖(p.2 : ℝ) • (p.1 : ℂ)‖ = (p.2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
    apply Prod.ext <;> apply Subtype.ext
    · dsimp only; rw [coe_mkCircle, add_sub_cancel_left, hnorm, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    · dsimp only; rw [add_sub_cancel_left, hnorm]
  continuous_toFun := by
    have hsub : Continuous (fun z : ↥{z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} ↦ (z : ℂ) - c) :=
      continuous_subtype_val.sub continuous_const
    have hne : ∀ z : ↥{z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b}, ‖(z : ℂ) - c‖ ≠ 0 :=
      fun z ↦ (lt_of_le_of_lt ha z.2.1).ne'
    exact (((hsub.norm.inv₀ hne).smul hsub).subtype_mk _).prodMk (hsub.norm.subtype_mk _)
  continuous_invFun :=
    (continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _

private def puncturedBallComplexHomeomorph (c : ℂ) (r : ℝ) :
    ↥(Metric.ball c r \ ({c} : Set ℂ)) ≃ₜ Circle × Set.Ioo (0 : ℝ) r :=
  (_root_.Homeomorph.setCongr <| by
    ext z; simp only [mem_sdiff, Metric.mem_ball, dist_eq_norm, mem_singleton_iff,
      mem_ofPred_eq, norm_pos_iff, sub_ne_zero, and_comm]).trans (annulusPolarHomeomorph c le_rfl)

private def openPartialHomeomorphRestrict {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph X ℂ) {S : Set ℂ} (hS : S ⊆ φ.target) :
    ↥(φ.symm '' S) ≃ₜ ↥S :=
  have hsub : φ.symm '' S ⊆ φ.source := by rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hS hz)
  have hmem : ∀ y : ↥(φ.symm '' S), φ y.1 ∈ S := fun y ↦ by
    rcases y.2 with ⟨z, hz, hy⟩; rw [← hy, φ.right_inv (hS hz)]; exact hz
  { toFun := fun y ↦ ⟨φ y.1, hmem y⟩
    invFun := fun z ↦ ⟨φ.symm z.1, ⟨z.1, z.2, rfl⟩⟩
    left_inv := fun y ↦ Subtype.ext (φ.left_inv (hsub y.2))
    right_inv := fun z ↦ Subtype.ext (φ.right_inv (hS z.2))
    continuous_toFun :=
      (continuousOn_iff_continuous_domRestrict.mp (φ.continuousOn.mono hsub)).subtype_mk hmem
    continuous_invFun :=
      (continuousOn_iff_continuous_domRestrict.mp (φ.continuousOn_symm.mono hS)).subtype_mk
        (fun z ↦ ⟨z.1, z.2, rfl⟩) }

private def circleProdIooHomotopyEquiv (a b : ℝ) (hab : a < b) :
    ContinuousMap.HomotopyEquiv (Circle × Set.Ioo a b) Circle where
  toFun := ContinuousMap.fst
  invFun := ⟨fun u ↦ (u, ⟨(a + b) / 2, by linarith, by linarith⟩),
    continuous_id.prodMk continuous_const⟩
  left_inv := ⟨{
    toFun := fun p ↦ (p.2.1, ⟨(p.1 : ℝ) * p.2.2.1 + (1 - (p.1 : ℝ)) * ((a + b) / 2),
      ⟨by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.1, hab],
       by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.2, hab]⟩⟩)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
    map_zero_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring))
    map_one_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring)) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

private lemma isConnected_puncturedBall_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ ({c} : Set ℂ)) := by
  have : PathConnectedSpace Circle :=
    (AddCircle.homeomorphCircle one_ne_zero).surjective.pathConnectedSpace
      (AddCircle.homeomorphCircle one_ne_zero).continuous
  have : ContractibleSpace (Set.Ioo (0 : ℝ) r) :=
    (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨r / 2, by linarith, by linarith⟩
  have : ConnectedSpace (Circle × Set.Ioo (0 : ℝ) r) := inferInstance
  exact isConnected_iff_connectedSpace.mpr
    ((puncturedBallComplexHomeomorph c r).symm.surjective.connectedSpace
      (puncturedBallComplexHomeomorph c r).symm.continuous)

private lemma pathConnectedSpace_compl_singleton {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [_root_.IsTopologicalSurface X] (x : X) :
    PathConnectedSpace ↥(({x} : Set X)ᶜ) := by
  have : _root_.IsTopologicalSurface ↥(({x} : Set X)ᶜ) :=
    (Set.finite_singleton x).isTopologicalSurface_compl
  rw [← IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace]
  obtain ⟨φ₀, hx₀⟩ := _root_.IsTopologicalSurface.exists_openPartialHomeomorph x
  let φ : OpenPartialHomeomorph X ℂ := φ₀.transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx₀)
  let U : Set X := φ.symm '' Metric.ball (φ x) r
  let W : Set X := φ.symm '' (Metric.ball (φ x) r \ {φ x})
  have hU_open : IsOpen U := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxU : x ∈ U := ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hx₀⟩
  have hW_conn : IsConnected W := (isConnected_puncturedBall_complex (φ x) hr).image φ.symm
    (φ.continuousOn_symm.mono (Set.sdiff_subset.trans hball))
  have hW_eq : W = U \ {x} := by
    ext y; constructor
    · rintro ⟨z, ⟨hzb, hzne⟩, rfl⟩
      refine ⟨⟨z, hzb, rfl⟩, fun hyx ↦ hzne ?_⟩
      rw [Set.mem_singleton_iff] at hyx ⊢
      have := congrArg φ hyx; rwa [φ.right_inv (hball hzb)] at this
    · rintro ⟨⟨z, hzb, rfl⟩, hyx⟩
      refine ⟨z, ⟨hzb, fun hzx ↦ hyx ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hzx ⊢; rw [hzx, φ.left_inv hx₀]
  have hW_sub : W ⊆ ({x} : Set X)ᶜ := by rw [hW_eq]; exact fun _ h ↦ h.2
  rw [← isConnected_iff_connectedSpace]
  refine ⟨hW_conn.nonempty.mono hW_sub, fun A B hAo hBo hAB hA_ne hB_ne ↦ ?_⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  let A' : Set X := ({x} : Set X)ᶜ ∩ A; let B' : Set X := ({x} : Set X)ᶜ ∩ B
  have hdisj : Disjoint A' B' := Set.disjoint_iff_inter_eq_empty.mpr <| by
    ext y; simp only [A', B', mem_inter_iff, mem_empty_iff_false, iff_false]
    intro hy; have : y ∈ ({x} : Set X)ᶜ ∩ (A ∩ B) := ⟨hy.1.1, hy.1.2, hy.2.2⟩
    rw [hne] at this; exact this
  have hA'_o : IsOpen A' := isClosed_singleton.isOpen_compl.inter hAo
  have hB'_o : IsOpen B' := isClosed_singleton.isOpen_compl.inter hBo
  have hcovAB : ({x} : Set X)ᶜ ⊆ A' ∪ B' := fun y hy ↦ (hAB hy).imp (⟨hy, ·⟩) (⟨hy, ·⟩)
  have hW_cov : W ⊆ A' ∪ B' := hW_sub.trans hcovAB
  have hside : ∀ P Q : Set X, IsOpen P → IsOpen Q → Disjoint P Q →
      Q ⊆ ({x} : Set X)ᶜ → ({x} : Set X)ᶜ ⊆ P ∪ Q → Q.Nonempty → W ⊆ P → False :=
    fun P Q hPo hQo hPQ hQc hcov hQne hWP ↦ by
      have huniv : (P ∪ U) ∪ Q = Set.univ := by
        ext y; simp only [mem_union, mem_univ, iff_true]
        exact (em (y = x)).elim (fun h ↦ Or.inl (Or.inr (h ▸ hxU))) fun h ↦ (hcov h).imp Or.inl id
      have hdisj2 : Disjoint (P ∪ U) Q :=
        Set.disjoint_union_left.mpr ⟨hPQ, Set.disjoint_left.mpr fun y hyU hyQ ↦
          Set.disjoint_left.mp hPQ (hWP (by rw [hW_eq]; exact ⟨hyU, hQc hyQ⟩)) hyQ⟩
      obtain ⟨_, -, hy1, hy2⟩ := isPreconnected_univ (P ∪ U) Q (hPo.union hU_open) hQo
        (by rw [huniv]) ⟨x, mem_univ _, Or.inr hxU⟩ ⟨hQne.some, mem_univ _, hQne.some_mem⟩
      exact Set.disjoint_left.mp hdisj2 hy1 hy2
  by_cases hWA : (W ∩ A').Nonempty
  · by_cases hWB : (W ∩ B').Nonempty
    · obtain ⟨_, _, hyA, hyB⟩ := hW_conn.isPreconnected A' B' hA'_o hB'_o hW_cov hWA hWB
      exact Set.disjoint_left.mp hdisj hyA hyB
    · exact hside A' B' hA'_o hB'_o hdisj Set.inter_subset_left hcovAB hB_ne
        fun y hy ↦ (hW_cov hy).elim id fun hB ↦ (hWB ⟨y, hy, hB⟩).elim
  · exact hside B' A' hB'_o hA'_o hdisj.symm Set.inter_subset_left (Set.union_comm A' B' ▸ hcovAB)
      hA_ne fun y hy ↦ (hW_cov hy).elim (fun hA ↦ (hWA ⟨y, hy, hA⟩).elim) id

private def complInsertHomeomorph {M : Type*} [TopologicalSpace M] {s : Set M} {a : M}
    (ha : a ∉ s) :
    ↥(((insert a s : Set M)ᶜ : Set M)) ≃ₜ ↥(({(⟨a, ha⟩ : ↥sᶜ)} : Set ↥sᶜ)ᶜ) where
  toFun y := ⟨⟨y.1, fun hy ↦ y.2 (Or.inr hy)⟩, fun h ↦ y.2 (Or.inl (congrArg Subtype.val h))⟩
  invFun z := ⟨z.1.1, fun h ↦ h.elim (fun h ↦ z.2 (Subtype.ext h)) z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- **Path-connectedness of finitely punctured connected surfaces**: removing any finite subset `F`
from a connected topological surface `M` leaves a path-connected space `↥Fᶜ`. -/
theorem pathConnectedSpace_compl_finite {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [_root_.IsTopologicalSurface M] {F : Set M} (hF : F.Finite) :
    PathConnectedSpace ↥Fᶜ := by
  classical
  rw [← Set.Finite.coe_toFinset hF]
  induction hF.toFinset using Finset.induction_on with
  | empty =>
    have : PathConnectedSpace M :=
      (IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace M).mp inferInstance
    let e : ↥(((∅ : Finset M) : Set M)ᶜ) ≃ₜ M :=
      (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ M)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  | @insert a s ha ih =>
    have : _root_.IsTopologicalSurface ↥((s : Set M)ᶜ) := s.finite_toSet.isTopologicalSurface_compl
    have : ConnectedSpace ↥((s : Set M)ᶜ) := inferInstance
    have : PathConnectedSpace ↥(({(⟨a, ha⟩ : ↥((s : Set M)ᶜ))} : Set ↥((s : Set M)ᶜ))ᶜ) :=
      pathConnectedSpace_compl_singleton (⟨a, ha⟩ : ↥((s : Set M)ᶜ))
    let e : ↥(((insert a s : Finset M) : Set M)ᶜ) ≃ₜ
        ↥(({(⟨a, ha⟩ : ↥((s : Set M)ᶜ))} : Set ↥((s : Set M)ᶜ))ᶜ) :=
      (Homeomorph.setCongr (by rw [Finset.coe_insert])).trans (complInsertHomeomorph ha)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous

private lemma secondCountable_of_compact_chartedSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace ℂ X] : SecondCountableTopology X := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (chartAt ℂ x).source)
    (fun x ↦ (chartAt ℂ x).open_source) fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source ℂ x⟩
  have hsc : ∀ x : X, SecondCountableTopology ↥((chartAt ℂ x).source) := fun x ↦
    (chartAt ℂ x).toHomeomorphSourceTarget.isEmbedding.secondCountableTopology
  choose B hBc hBo hBb using fun x : X ↦
    @TopologicalSpace.exists_countable_basis ↥((chartAt ℂ x).source) _ (hsc x)
  let 𝓑 : Set (Set X) := ⋃ x ∈ s, (fun U ↦ (Subtype.val : ↥((chartAt ℂ x).source) → X) '' U) '' B x
  have h𝓑_c : 𝓑.Countable := s.countable_toSet.biUnion fun x _ ↦ (hBc x).image _
  have h𝓑_b : TopologicalSpace.IsTopologicalBasis 𝓑 :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨_, ⟨x, rfl⟩, ⟨_, ⟨_, rfl⟩, U, hUB, rfl⟩⟩
          exact (chartAt ℂ x).open_source.isOpenMap_subtype_val _ ((hBb x).isOpen hUB))
      (fun a V ha hVo ↦ by
        obtain ⟨x, hx_s, hax⟩ := by simpa using hs (mem_univ a)
        have hpre : IsOpen ((Subtype.val : ↥((chartAt ℂ x).source) → X) ⁻¹' V) :=
          hVo.preimage continuous_subtype_val
        have hmem : (⟨a, hax⟩ : ↥((chartAt ℂ x).source)) ∈ Subtype.val ⁻¹' V := ha
        obtain ⟨U, hUB, haU, hUV⟩ := (hBb x).mem_nhds_iff.mp (hpre.mem_nhds hmem)
        exact ⟨Subtype.val '' U, mem_biUnion hx_s ⟨U, hUB, rfl⟩, ⟨⟨a, hax⟩, haU, rfl⟩,
          fun _ ⟨_, hyU, hy⟩ ↦ hy ▸ hUV hyU⟩)
  exact ⟨⟨𝓑, h𝓑_c, h𝓑_b.eq_generateFrom⟩⟩

private lemma isTopologicalSurface_handleSurface (g : ℕ) :
    _root_.IsTopologicalSurface (TopologicalSpace.HandleSurface g) :=
  have : SecondCountableTopology (TopologicalSpace.HandleSurface g) :=
    secondCountable_of_compact_chartedSpace
  IsTopologicalSurface.of_chartedSpace ℂ Complex.finrank_real_complex

private lemma surfaceGenus_polygonQuotient_orientableWord {g : ℕ} (hg : 1 ≤ g) :
    TauCeti.surfaceGenus (Homeomorph.MappingClassGroup.PolygonQuotient
      (Homeomorph.MappingClassGroup.orientableWord g)) = g := by
  by_cases hg1 : g = 1
  · subst hg1
    obtain ⟨e⟩ := Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph
    rw [e.surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
  · have hg2 : 2 ≤ g := by omega
    have : NeZero g := ⟨by omega⟩
    let eH := TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
    rw [eH.surfaceGenus_eq, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]

private lemma nonempty_homeomorph_handleSurface_orientableWord {g : ℕ} (hg : 1 ≤ g) :
    Nonempty (TopologicalSpace.HandleSurface g ≃ₜ
      Homeomorph.MappingClassGroup.PolygonQuotient
        (Homeomorph.MappingClassGroup.orientableWord g)) := by
  open Homeomorph.MappingClassGroup in
  have : _root_.IsTopologicalSurface (TopologicalSpace.HandleSurface g) :=
    isTopologicalSurface_handleSurface g
  have hor : IsOrientableSurface (TopologicalSpace.HandleSurface g) :=
    IsOrientableSurface.of_homologicalOrientation Complex.finrank_real_complex
      (TopologicalSpace.handleSurfaceOrientation g)
  rcases normalForm_homeomorph_unique (S := TopologicalSpace.HandleSurface g) with
    ⟨⟨e⟩, -, -⟩ | ⟨⟨g', ⟨hg', ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · exfalso; obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
    have hgen := (e.trans eS).surfaceGenus_eq
    rw [TopologicalSpace.surfaceGenus_handleSurface, TauCeti.surfaceGenus_onePoint_complex] at hgen
    omega
  · have hgen := e.surfaceGenus_eq
    rw [TopologicalSpace.surfaceGenus_handleSurface,
      surfaceGenus_polygonQuotient_orientableWord hg'] at hgen
    subst hgen; exact ⟨e⟩
  · exfalso; obtain ⟨j, hj⟩ := exists_isOpenEmbedding_openMoebius_crosscapWord hk
    exact (isOrientableSurface_iff _).mp ((IsOrientableSurface.homeomorph_iff e).mp hor)
      j hj.isEmbedding

private def onePointComplexHomeomorphTopCatSphereTwo : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
  have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    rw [Complex.finrank_real_complex]; rfl
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 3))) := by simp
  ((onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).trans
    (TauCeti.sphereHomeomorphOfFinrankEq hfin)).trans (TauCeti.diskBoundaryHomeomorph.{0} 3).symm

private lemma isZero_singularHomology_one_realProjectiveSpace_two :
    IsZero (SingH 1 (TauCeti.RealProjectiveSpace 2)) := by
  have hsub : Subsingleton (ℚ ⧸ (ℚ ∙ (2 : ℚ))) := by
    rw [IsSimpleModule.span_singleton_eq_top ℚ (two_ne_zero : (2 : ℚ) ≠ 0)]; infer_instance
  exact ModuleCat.isZero_iff_subsingleton.2
    (TauCeti.RealProjectiveSpace.singularHomologyLinearEquivOfOdd (N := 2) ℚ odd_one
      (by omega)).toEquiv.subsingleton

private lemma nonempty_homeomorph_realProjectiveSpace_two_crosscapWord_one :
    Nonempty (TauCeti.RealProjectiveSpace 2 ≃ₜ
      Homeomorph.MappingClassGroup.PolygonQuotient
        (Homeomorph.MappingClassGroup.crosscapWord 1)) := by
  open Homeomorph.MappingClassGroup in
  have h2_zero : IsZero (SingH 2 (TauCeti.RealProjectiveSpace 2)) :=
    TauCeti.RealProjectiveSpace.isZero_singularHomology_of_even (N := 2) ℚ
      (isRegular_iff_ne_zero.2 two_ne_zero).right even_two two_ne_zero
  rcases normalForm_homeomorph_unique (S := TauCeti.RealProjectiveSpace 2) with
    ⟨⟨e⟩, -, -⟩ | ⟨⟨g, ⟨hg, ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · exfalso; obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
    have h2 := Homeomorph.rationalBetti_eq
      ((e.trans eS).trans onePointComplexHomeomorphTopCatSphereTwo) 2
    rw [rationalBetti_def, rationalBetti_def, ModuleCat.finrank_eq_zero_of_isZero h2_zero,
      ModuleCat.finrank_singularHomology_sphere QMod 2 2] at h2
    simp at h2
  · exfalso; have hgen := e.surfaceGenus_eq
    rw [TauCeti.surfaceGenus_realProjectiveSpace,
      surfaceGenus_polygonQuotient_orientableWord hg] at hgen
    omega
  · have h1 := Homeomorph.rationalBetti_eq e 1
    rw [rationalBetti_def, rationalBetti_def,
      ModuleCat.finrank_eq_zero_of_isZero isZero_singularHomology_one_realProjectiveSpace_two,
      finrank_singularHomology_one_crosscapWord hk] at h1
    have hk1 : k = 1 := by omega
    subst hk1; exact ⟨e⟩

/-- **Rational homology and Euler characteristic of closed connected surfaces**: every compact
connected topological surface `M` has finite-dimensional rational singular homology in all degrees,
vanishing in degrees `n ≥ 3`, satisfies `0 ≤ 2 - rationalEulerChar M`, satisfies
`Even (2 - rationalEulerChar M)` and `rationalEulerChar M = 2 - 2 * (TauCeti.surfaceGenus M : ℤ)`
when orientable, and satisfies `rationalEulerChar M ≤ 1` when non-orientable. -/
theorem closedSurface_rationalEulerChar {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [_root_.IsTopologicalSurface M] :
    (∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of M))) ∧
    (∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of M))) ∧
    0 ≤ 2 - rationalEulerChar M ∧
    (IsOrientableSurface M →
      Even (2 - rationalEulerChar M) ∧
        rationalEulerChar M = 2 - 2 * (TauCeti.surfaceGenus M : ℤ)) ∧
    (¬ IsOrientableSurface M → rationalEulerChar M ≤ 1) := by
  open Homeomorph.MappingClassGroup in
  have hge3 : ∀ n ≥ 3, IsZero (SingH n M) := fun n hn ↦ isZero_singularHomology_of_ge_three M n hn
  have hpcM : PathConnectedSpace M :=
    (IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace M).mp inferInstance
  have h0M := finrank_singularHomology_zero_of_pathConnected M
  have hb0 : rationalBetti 0 M = 1 := by rw [rationalBetti_def]; exact h0M.2
  rcases normalForm_homeomorph_unique (S := M) with
    ⟨⟨e⟩, -, -⟩ | ⟨⟨g, ⟨hg, ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
    let eS2 : M ≃ₜ TopCat.sphere.{0} 2 :=
      (e.trans eS).trans onePointComplexHomeomorphTopCatSphereTwo
    have hfin : ∀ n, Module.Finite ℚ (SingH n M) := fun n ↦ by
      have : Module.Finite ℚ (SingH n (TopCat.sphere.{0} 2)) :=
        ModuleCat.finite_singularHomology_sphere QMod 2 n
      exact Module.Finite.equiv (eS2.toHomotopyEquiv.singularHomologyIso QMod n).symm.toLinearEquiv
    have hb1 : rationalBetti 1 M = 0 := by
      rw [Homeomorph.rationalBetti_eq eS2 1, rationalBetti_def,
        ModuleCat.finrank_singularHomology_sphere QMod 2 1]; simp
    have hb2 : rationalBetti 2 M = 1 := by
      rw [Homeomorph.rationalBetti_eq eS2 2, rationalBetti_def,
        ModuleCat.finrank_singularHomology_sphere QMod 2 2]; simp
    have hχ : rationalEulerChar M = 2 := by rw [rationalEulerChar_def, hb0, hb1, hb2]; norm_num
    have hgen : TauCeti.surfaceGenus M = 0 := by
      rw [(e.trans eS).surfaceGenus_eq, TauCeti.surfaceGenus_onePoint_complex]
    have hor : IsOrientableSurface M :=
      (IsOrientableSurface.homeomorph_iff (e.trans eS)).mpr
        isPlanarSurface_onePoint_complex.isOrientableSurface
    exact ⟨hfin, hge3, by omega,
      fun _ ↦ ⟨by rw [hχ]; exact ⟨0, by norm_num⟩, by rw [hχ, hgen]; simp⟩,
      fun hno ↦ (hno hor).elim⟩
  · obtain ⟨eHO⟩ := nonempty_homeomorph_handleSurface_orientableWord hg
    let eH : M ≃ₜ TopologicalSpace.HandleSurface g := e.trans eHO.symm
    have h1_rk : Module.finrank ℚ (SingH 1 (TopologicalSpace.HandleSurface g)) = 2 * g :=
      TopologicalSpace.finrank_singularHomology_handleSurface_one g
    have : Module.Finite ℚ (SingH 1 (TopologicalSpace.HandleSurface g)) :=
      Module.finite_of_finrank_pos (by omega)
    have h2_leq_H : ℚ ≃ₗ[ℚ] SingH 2 (TopologicalSpace.HandleSurface g) :=
      (TopologicalSpace.handleSurfaceOrientation g).rationalFundamentalClassEquiv
        Complex.finrank_real_complex
    have : Module.Finite ℚ (SingH 2 (TopologicalSpace.HandleSurface g)) :=
      Module.Finite.equiv h2_leq_H
    have hfin : ∀ n, Module.Finite ℚ (SingH n M) := fun n ↦ match n with
      | 0 => h0M.1
      | 1 => Module.Finite.equiv (eH.toHomotopyEquiv.singularHomologyIso QMod 1).symm.toLinearEquiv
      | 2 => Module.Finite.equiv (eH.toHomotopyEquiv.singularHomologyIso QMod 2).symm.toLinearEquiv
      | m + 3 => finite_of_isZero_qmod (hge3 (m + 3) (by omega))
    have hb1 : rationalBetti 1 M = 2 * g := by
      rw [Homeomorph.rationalBetti_eq eH 1, rationalBetti_def, h1_rk]
    have hb2 : rationalBetti 2 M = 1 := by
      rw [Homeomorph.rationalBetti_eq eH 2, rationalBetti_def,
        h2_leq_H.finrank_eq.symm.trans (Module.finrank_self ℚ)]
    have hχ : rationalEulerChar M = 2 - 2 * (g : ℤ) := by
      rw [rationalEulerChar_def, hb0, hb1, hb2]; push_cast; ring
    have hgen : TauCeti.surfaceGenus M = g := by
      rw [eH.surfaceGenus_eq, TopologicalSpace.surfaceGenus_handleSurface]
    have hor : IsOrientableSurface M :=
      (IsOrientableSurface.homeomorph_iff eH).mpr
        (IsOrientableSurface.of_homologicalOrientation Complex.finrank_real_complex
          (TopologicalSpace.handleSurfaceOrientation g))
    exact ⟨hfin, hge3, by omega,
      fun _ ↦ ⟨by rw [hχ]; exact ⟨(g : ℤ), by ring⟩, by rw [hχ, hgen]⟩,
      fun hno ↦ (hno hor).elim⟩
  · have h1_fin_C : Module.Finite ℚ (SingH 1 (PolygonQuotient (crosscapWord k))) := by
      by_cases hk1 : k = 1
      · subst hk1; obtain ⟨eRP⟩ := nonempty_homeomorph_realProjectiveSpace_two_crosscapWord_one
        exact finite_of_isZero_qmod (isZero_singularHomology_one_realProjectiveSpace_two.of_iso
          (eRP.toHomotopyEquiv.singularHomologyIso QMod 1).symm)
      · exact Module.finite_of_finrank_pos (by
          rw [finrank_singularHomology_one_crosscapWord hk]; omega)
    have h2_zero_C : IsZero (SingH 2 (PolygonQuotient (crosscapWord k))) :=
      isZero_singularHomology_two_crosscapWord hk
    have hfin : ∀ n, Module.Finite ℚ (SingH n M) := fun n ↦ match n with
      | 0 => h0M.1
      | 1 => Module.Finite.equiv (e.toHomotopyEquiv.singularHomologyIso QMod 1).symm.toLinearEquiv
      | 2 => finite_of_isZero_qmod (h2_zero_C.of_iso (e.toHomotopyEquiv.singularHomologyIso QMod 2))
      | m + 3 => finite_of_isZero_qmod (hge3 (m + 3) (by omega))
    have hχ : rationalEulerChar M = 2 - (k : ℤ) := by
      rw [Homeomorph.rationalEulerChar_eq e, rationalEulerChar_crosscapWord hk]
    have hnot_or : ¬ IsOrientableSurface M := fun hor ↦ by
      obtain ⟨j, hj⟩ := exists_isOpenEmbedding_openMoebius_crosscapWord hk
      exact (isOrientableSurface_iff _).mp ((IsOrientableSurface.homeomorph_iff e).mp hor)
        j hj.isEmbedding
    exact ⟨hfin, hge3, by omega, fun hor ↦ (hnot_or hor).elim, fun _ ↦ by omega⟩

private lemma homology_circle_summary (n : ℕ) :
    Module.Finite ℚ (SingH n Circle) ∧
      (n = 0 → rationalBetti n Circle = 1) ∧
      (n = 1 → rationalBetti n Circle = 1) ∧
      (2 ≤ n → IsZero (SingH n Circle)) := by
  let iso : SingH n Circle ≅ SingH n (TopCat.sphere.{0} 1) :=
    TauCeti.circleHomeomorphTopCatSphereOne.toHomotopyEquiv.singularHomologyIso QMod n
  have : Module.Finite ℚ (SingH n (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere QMod 1 n
  refine ⟨Module.Finite.equiv iso.symm.toLinearEquiv, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Homeomorph.rationalBetti_eq TauCeti.circleHomeomorphTopCatSphereOne 0, rationalBetti_def,
      ModuleCat.finrank_singularHomology_sphere QMod 1 0]; simp
  · rintro rfl
    rw [Homeomorph.rationalBetti_eq TauCeti.circleHomeomorphTopCatSphereOne 1, rationalBetti_def,
      ModuleCat.finrank_singularHomology_sphere QMod 1 1]; simp
  · intro hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne QMod (n := 1) (q := k + 1)
      (by omega)).of_iso iso

private lemma rationalEulerChar_compl_singleton {X : Type} [TopologicalSpace X]
    [_root_.IsTopologicalSurface X] (hXfin : ∀ n, Module.Finite ℚ (SingH n X)) (x : X) :
    (∀ n, Module.Finite ℚ (SingH n ↥(({x} : Set X)ᶜ))) ∧
    (∀ n ≥ 3, IsZero (SingH n ↥(({x} : Set X)ᶜ))) ∧
    rationalEulerChar ↥(({x} : Set X)ᶜ) = rationalEulerChar X - 1 := by
  have : _root_.IsTopologicalSurface ↥(({x} : Set X)ᶜ) :=
    (Set.finite_singleton x).isTopologicalSurface_compl
  have hX0 : ∀ n ≥ 3, IsZero (SingH n X) := fun n hn ↦ isZero_singularHomology_of_ge_three X n hn
  have hU0 : ∀ n ≥ 3, IsZero (SingH n ↥(({x} : Set X)ᶜ)) := fun n hn ↦
    isZero_singularHomology_of_ge_three ↥(({x} : Set X)ᶜ) n hn
  obtain ⟨φ₀, hx₀⟩ := _root_.IsTopologicalSurface.exists_openPartialHomeomorph x
  let φ : OpenPartialHomeomorph X ℂ := φ₀.transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have hx : x ∈ φ.source := hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx)
  let U : Set X := ({x} : Set X)ᶜ
  let V : Set X := φ.symm '' Metric.ball (φ x) r
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl
  have hV_open : IsOpen V := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxV : x ∈ V := ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hx⟩
  have hUV : U ∪ V = Set.univ := by
    ext y; simp only [mem_union, mem_univ, iff_true]
    exact (em (y = x)).elim (fun h ↦ Or.inr (h ▸ hxV)) Or.inl
  have : ContractibleSpace (Metric.ball (φ x) r) :=
    (convex_ball (φ x) r).contractibleSpace ⟨φ x, Metric.mem_ball_self hr⟩
  have : ContractibleSpace ↥V := (openPartialHomeomorphRestrict φ hball).contractibleSpace
  have hVfin : ∀ n, Module.Finite ℚ (SingH n ↥V) := fun n ↦ by
    by_cases h0 : n = 0
    · subst h0; exact ModuleCat.finite_singularHomology_of_contractibleSpace QMod (TopCat.of ↥V) 0
    · exact finite_of_isZero_qmod
        (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace QMod (TopCat.of ↥V) h0)
  have hV0 : ∀ n ≥ 3, IsZero (SingH n ↥V) := fun n hn ↦
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace QMod (TopCat.of ↥V) (by omega)
  have hUV_eq : U ∩ V = φ.symm '' (Metric.ball (φ x) r \ {φ x}) := by
    ext y; constructor
    · rintro ⟨hyx, z, hz, rfl⟩
      refine ⟨z, ⟨hz, fun hzx ↦ hyx ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hzx; rw [hzx, φ.left_inv hx]; rfl
    · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
      refine ⟨fun hyx ↦ hzne ?_, z, hz, rfl⟩
      rw [Set.mem_singleton_iff] at hyx ⊢
      have := congrArg φ hyx; rwa [φ.right_inv (hball hz)] at this
  let eUV1 : ↥(U ∩ V) ≃ₜ ↥(Metric.ball (φ x) r \ {φ x}) :=
    (_root_.Homeomorph.setCongr hUV_eq).trans
      (openPartialHomeomorphRestrict φ (Set.sdiff_subset.trans hball))
  let heUV : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle :=
    (eUV1.trans (puncturedBallComplexHomeomorph (φ x) r)).toHomotopyEquiv.trans
      (circleProdIooHomotopyEquiv 0 r hr)
  have hUVfin : ∀ n, Module.Finite ℚ (SingH n ↥(U ∩ V)) := fun n ↦ by
    have : Module.Finite ℚ (SingH n Circle) := (homology_circle_summary n).1
    exact Module.Finite.equiv (heUV.singularHomologyIso QMod n).symm.toLinearEquiv
  have hUV0 : ∀ n ≥ 3, IsZero (SingH n ↥(U ∩ V)) := fun n hn ↦
    ((homology_circle_summary n).2.2.2 (by omega)).of_iso (heUV.singularHomologyIso QMod n)
  have hUV_chi : rationalEulerChar ↥(U ∩ V) = 0 := by
    have hb0 : rationalBetti 0 ↥(U ∩ V) = 1 := by
      rw [rationalBetti_def, (heUV.singularHomologyIso QMod 0).toLinearEquiv.finrank_eq,
        ← rationalBetti_def]; exact (homology_circle_summary 0).2.1 rfl
    have hb1 : rationalBetti 1 ↥(U ∩ V) = 1 := by
      rw [rationalBetti_def, (heUV.singularHomologyIso QMod 1).toLinearEquiv.finrank_eq,
        ← rationalBetti_def]; exact (homology_circle_summary 1).2.2.1 rfl
    have hb2 : rationalBetti 2 ↥(U ∩ V) = 0 := by
      rw [rationalBetti_def]
      exact ModuleCat.finrank_eq_zero_of_isZero
        (((homology_circle_summary 2).2.2.2 le_rfl).of_iso (heUV.singularHomologyIso QMod 2))
    rw [rationalEulerChar_def, hb0, hb1, hb2]; norm_num
  have hUfin : ∀ n, Module.Finite ℚ (SingH n ↥U) := fun n ↦
    finite_singularHomology_of_mayerVietoris_left hU_open hV_open hUV n (hUVfin n) (hXfin n)
  have hmv := rationalEulerChar_mayerVietoris hU_open hV_open hUV hXfin hUfin hVfin hUVfin
    hX0 hU0 hV0 hUV0
  rw [hUV_chi, rationalEulerChar_of_contractibleSpace ↥V] at hmv
  exact ⟨hUfin, hU0, by linarith⟩

/-- **Finite-puncture rational homology and Euler characteristic formula**: removing any finite
subset `F` from a closed connected topological surface `M` preserves finite-dimensionality of
rational singular homology in all degrees, vanishing in degrees `n ≥ 3`, and subtracts `F.ncard`
from `rationalEulerChar M`. -/
theorem rationalEulerChar_compl_finite {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [_root_.IsTopologicalSurface M] {F : Set M} (hF : F.Finite) :
    (∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥Fᶜ))) ∧
    (∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥Fᶜ))) ∧
    rationalEulerChar ↥Fᶜ = rationalEulerChar M - (F.ncard : ℤ) := by
  classical
  rw [← Set.Finite.coe_toFinset hF, Set.ncard_coe_finset]
  induction hF.toFinset using Finset.induction_on with
  | empty =>
    obtain ⟨hfinM, h0M, -⟩ := closedSurface_rationalEulerChar (M := M)
    let e : ↥(((∅ : Finset M) : Set M)ᶜ) ≃ₜ M :=
      (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ M)
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, by rw [Homeomorph.rationalEulerChar_eq e]; simp⟩
    · have : Module.Finite ℚ (SingH n M) := hfinM n
      exact Module.Finite.equiv (e.toHomotopyEquiv.singularHomologyIso QMod n).symm.toLinearEquiv
    · exact (h0M n hn).of_iso (e.toHomotopyEquiv.singularHomologyIso QMod n)
  | @insert a s ha ih =>
    obtain ⟨hfin_s, _, hχ_s⟩ := ih
    have : _root_.IsTopologicalSurface ↥((s : Set M)ᶜ) := s.finite_toSet.isTopologicalSurface_compl
    obtain ⟨hfin_step, h0_step, hχ_step⟩ :=
      rationalEulerChar_compl_singleton hfin_s (⟨a, ha⟩ : ↥((s : Set M)ᶜ))
    let e : ↥(((insert a s : Finset M) : Set M)ᶜ) ≃ₜ
        ↥(({(⟨a, ha⟩ : ↥((s : Set M)ᶜ))} : Set ↥((s : Set M)ᶜ))ᶜ) :=
      (Homeomorph.setCongr (by rw [Finset.coe_insert])).trans (complInsertHomeomorph ha)
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
    · have : Module.Finite ℚ (SingH n ↥(({(⟨a, ha⟩ : ↥((s : Set M)ᶜ))} : Set ↥((s : Set M)ᶜ))ᶜ)) :=
        hfin_step n
      exact Module.Finite.equiv (e.toHomotopyEquiv.singularHomologyIso QMod n).symm.toLinearEquiv
    · exact (h0_step n hn).of_iso (e.toHomotopyEquiv.singularHomologyIso QMod n)
    · rw [Homeomorph.rationalEulerChar_eq e, hχ_step, hχ_s, Finset.card_insert_of_notMem ha]
      push_cast; ring

end ClosedSurfaceAndPunctures

/-! ### 3. Planar Punctured Closed Surfaces Are Spheres -/

section PlanarPuncturedSurfaces

private def euclideanFinTwoHomeomorphComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
    (_root_.Homeomorph.piFinTwo fun _ ↦ ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph

private def sphereTwoComplSingletonHomeomorph
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ q} ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  have hq1 : ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere q
  have hq0 : (q : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ by simp [h] at hq1
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsrc : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | x ≠ q} =
      (stereographic hq1).source := by ext x; simp [stereographic_source]
  ((_root_.Homeomorph.setCongr hsrc).trans (stereographic hq1).toHomeomorphSourceTarget).trans <|
    ((_root_.Homeomorph.setCongr (stereographic_target hq1)).trans
      (_root_.Homeomorph.Set.univ _)).trans
        (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hq0).repr.toHomeomorph

private lemma isConnected_bicollar_side {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioo (-1) 1) {P : Set (Set.Ioo (-1 : ℝ) 1)}
    (hP : ∀ t : Set.Ioo (-1 : ℝ) 1, t ∈ P ↔ t.1 ∈ Set.Ioo a b) :
    _root_.IsConnected P := by
  let e : Set.Ioo a b ≃ₜ ↥P :=
    { toFun := fun s ↦ ⟨⟨s.1, hsub s.2⟩, (hP _).mpr s.2⟩
      invFun := fun t ↦ ⟨t.1.1, (hP t.1).mp t.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : ConnectedSpace (Set.Ioo a b) :=
    isConnected_iff_connectedSpace.mp
      ((convex_Ioo a b).isConnected ⟨(a + b) / 2, by linarith, by linarith⟩)
  exact isConnected_iff_connectedSpace.mpr (e.surjective.connectedSpace e.continuous)

/-- **Transverse circle bicollar obstruction to planarity**: if a topological surface `U` contains
an open bicollar `b : Circle × Ioo (-1) 1 ↪ U` and a connected subset `A ⊆ U` disjoint from the
core circle `b(Circle × {0})` that meets both sides `b(Circle × (-1, 0))` and `b(Circle × (0, 1))`,
and `U \ (range b ∪ A)` is nonempty, then `U` is not planar. -/
theorem not_isPlanarSurface_of_transverse_circle_bicollar {U : Type} [TopologicalSpace U]
    [_root_.IsTopologicalSurface U] {b : Circle × Set.Ioo (-1 : ℝ) 1 → U}
    (hb : Topology.IsOpenEmbedding b) {A : Set U} (hA : IsConnected A)
    (hdisj : Disjoint A (b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | (t : ℝ) = 0})))
    (hneg : (A ∩ b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | (t : ℝ) < 0})).Nonempty)
    (hpos : (A ∩ b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)})).Nonempty)
    (hcompl : ((Set.range b ∪ A)ᶜ : Set U).Nonempty) :
    ¬ IsPlanarSurface U := by
  intro hP
  obtain ⟨f, hf⟩ := (isPlanarSurface_iff U).mp hP
  obtain ⟨x₀, hx₀⟩ := hcompl
  have hx₀_b : x₀ ∉ Set.range b := fun h ↦ hx₀ (Or.inl h)
  have hx₀_A : x₀ ∉ A := fun h ↦ hx₀ (Or.inr h)
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := f x₀
  let eSph : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // p ≠ q} ≃ₜ ℂ :=
    (sphereTwoComplSingletonHomeomorph q).trans euclideanFinTwoHomeomorphComplex
  let U' : Set U := ({x₀} : Set U)ᶜ
  have : _root_.IsTopologicalSurface ↥U' := (Set.finite_singleton x₀).isTopologicalSurface_compl
  let _ : ChartedSpace (ℝ × ℝ) ↥U' := IsTopologicalSurface.chartedSpacePlane ↥U'
  let g : ↥U' → ℂ := fun x ↦ eSph ⟨f x.1, fun h ↦ x.2 (hf.injective h)⟩
  have hg_open : Topology.IsOpenEmbedding g :=
    (eSph.continuous.comp ((hf.continuous.comp continuous_subtype_val).subtype_mk _))
      |>.isOpenEmbedding_of_injective (E := ℝ × ℝ) (F := ℂ)
        (fun _ _ h ↦ Subtype.ext (hf.injective (congrArg Subtype.val (eSph.injective h))))
        (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex])
  let b' : Circle × Set.Ioo (-1 : ℝ) 1 → ↥U' := fun p ↦ ⟨b p, fun h ↦ hx₀_b ⟨p, h⟩⟩
  have hb'_open : Topology.IsOpenEmbedding b' :=
    ⟨⟨Topology.IsInducing.of_comp (hb.continuous.subtype_mk _) continuous_subtype_val
        hb.isEmbedding.isInducing, fun _ _ h ↦ hb.injective (congrArg Subtype.val h)⟩,
      isOpen_induced_iff.mpr ⟨Set.range b, hb.isOpen_range, by
        ext ⟨x, hx⟩; simp only [mem_preimage, mem_range, Subtype.ext_iff, b']⟩⟩
  let h : Circle × Set.Ioo (-1 : ℝ) 1 → ℂ := g ∘ b'
  have hh_open : Topology.IsOpenEmbedding h := hg_open.comp hb'_open
  let t0 : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hcore_emb : Topology.IsEmbedding (fun u : Circle ↦ h (u, t0)) :=
    hh_open.isEmbedding.comp ⟨Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const)
      continuous_fst Topology.IsInducing.id, fun _ _ heq ↦ congrArg Prod.fst heq⟩
  let C' : Set ℂ := Set.range fun u : Circle ↦ h (u, t0)
  have hC'_jord : TauCeti.IsJordanCurve C' :=
    TauCeti.isJordanCurve_iff.mpr ⟨hcore_emb.toHomeomorph.symm⟩
  let W_neg : Set ℂ := h '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | (t : ℝ) < 0})
  let W_pos : Set ℂ := h '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)})
  have h_circle_conn : IsConnected (Set.univ : Set Circle) := by
    have : PathConnectedSpace Circle :=
      (AddCircle.homeomorphCircle one_ne_zero).surjective.pathConnectedSpace
        (AddCircle.homeomorphCircle one_ne_zero).continuous
    exact isConnected_univ
  have hWneg_conn : IsConnected W_neg :=
    (h_circle_conn.prod (isConnected_bicollar_side (a := -1) (b := 0) (by norm_num)
      (fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
      (fun t ↦ ⟨fun ht ↦ ⟨t.2.1, ht⟩, fun ht ↦ ht.2⟩))).image h hh_open.continuous.continuousOn
  have hWpos_conn : IsConnected W_pos :=
    (h_circle_conn.prod (isConnected_bicollar_side (a := 0) (b := 1) (by norm_num)
      (fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩)
      (fun t ↦ ⟨fun ht ↦ ⟨ht, t.2.2⟩, fun ht ↦ ht.1⟩))).image h hh_open.continuous.continuousOn
  have hside_disj : ∀ P : Set (Set.Ioo (-1 : ℝ) 1), (∀ t ∈ P, (t : ℝ) ≠ 0) →
      Disjoint (h '' (Set.univ ×ˢ P)) C' := fun P hP ↦ Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases hz1 with ⟨⟨_, t₁⟩, ⟨-, ht₁⟩, rfl⟩; rcases hz2 with ⟨_, heq⟩
    exact hP t₁ ht₁
      (congrArg (fun p : Circle × Set.Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) (hh_open.injective heq).symm)
  have hRange_eq : Set.range h = W_neg ∪ C' ∪ W_pos := by
    ext z; constructor
    · rintro ⟨⟨u, t⟩, rfl⟩
      rcases lt_trichotomy (t : ℝ) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨(u, t), ⟨trivial, hlt⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨u, congrArg (fun s ↦ h (u, s)) (Subtype.ext heq.symm)⟩)
      · exact Or.inr ⟨(u, t), ⟨trivial, hgt⟩, rfl⟩
    · rintro ((⟨_, -, rfl⟩ | ⟨_, rfl⟩) | ⟨_, -, rfl⟩) <;> exact ⟨_, rfl⟩
  have hnot_same : ∀ D₁ D₂ : Set ℂ, Disjoint D₁ D₂ → Disjoint C' D₂ → frontier D₂ = C' →
      ¬ (W_neg ⊆ D₁ ∧ W_pos ⊆ D₁) := fun D₁ D₂ h12 hC2 hfr ⟨h1, h2⟩ ↦ by
    have hsub : Set.range h ⊆ D₁ ∪ C' := by
      rw [hRange_eq]
      exact Set.union_subset (Set.union_subset (h1.trans subset_union_left) subset_union_right)
        (h2.trans subset_union_left)
    have hcl : h (1, t0) ∈ closure D₂ := frontier_subset_closure (by rw [hfr]; exact ⟨1, rfl⟩)
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl (Set.range h) hh_open.isOpen_range ⟨(1, t0), rfl⟩
    exact Set.disjoint_left.mp ((Set.disjoint_union_left.mpr ⟨h12, hC2⟩).mono_left hsub) hw1 hw2
  have hSides :
      (W_neg ⊆ TauCeti.jordanInside C' ∧ W_pos ⊆ TauCeti.jordanOutside C') ∨
      (W_neg ⊆ TauCeti.jordanOutside C' ∧ W_pos ⊆ TauCeti.jordanInside C') := by
    rcases hC'_jord.subset_jordanInside_or_jordanOutside hWneg_conn.isPreconnected
        (hside_disj _ fun _ h ↦ ne_of_lt h) with hnI | hnO <;>
    rcases hC'_jord.subset_jordanInside_or_jordanOutside hWpos_conn.isPreconnected
        (hside_disj _ fun _ h ↦ ne_of_gt h) with hpI | hpO
    · exact (hnot_same _ _ (TauCeti.disjoint_jordanInside_jordanOutside C')
        (TauCeti.disjoint_self_jordanOutside C') hC'_jord.frontier_jordanOutside ⟨hnI, hpI⟩).elim
    · exact Or.inl ⟨hnI, hpO⟩
    · exact Or.inr ⟨hnO, hpI⟩
    · exact (hnot_same _ _ (TauCeti.disjoint_jordanInside_jordanOutside C').symm
        (TauCeti.disjoint_jordanInside_self C').symm hC'_jord.frontier_jordanInside
        ⟨hnO, hpO⟩).elim
  let A' : Set ↥U' := Subtype.val ⁻¹' A
  have hA'_val : Subtype.val '' A' = A := by
    ext x; simp only [A', mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hxA ↦ ⟨x, fun h ↦ hx₀_A (h ▸ hxA), hxA, rfl⟩⟩
  have hA'_conn : IsConnected A' :=
    ⟨let ⟨x, hx⟩ := hA.nonempty; ⟨⟨x, fun h ↦ hx₀_A (h ▸ hx)⟩, hx⟩,
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (hA'_val.symm ▸ hA.isPreconnected)⟩
  let gA : Set ℂ := g '' A'
  have hgA_disj : Disjoint gA C' := Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases hz1 with ⟨y, hyA, rfl⟩; rcases hz2 with ⟨u, heq⟩
    have hy_val : y.1 = b (u, t0) := congrArg Subtype.val (hg_open.injective heq.symm)
    exact Set.disjoint_left.mp hdisj hyA (hy_val ▸ ⟨(u, t0), ⟨trivial, rfl⟩, rfl⟩)
  have hgA_neg : (gA ∩ W_neg).Nonempty := by
    obtain ⟨_, hxA, p, hp, rfl⟩ := hneg; exact ⟨g (b' p), ⟨b' p, hxA, rfl⟩, ⟨p, hp, rfl⟩⟩
  have hgA_pos : (gA ∩ W_pos).Nonempty := by
    obtain ⟨_, hxA, p, hp, rfl⟩ := hpos; exact ⟨g (b' p), ⟨b' p, hxA, rfl⟩, ⟨p, hp, rfl⟩⟩
  have hd := TauCeti.disjoint_jordanInside_jordanOutside C'
  rcases hC'_jord.subset_jordanInside_or_jordanOutside
      (hA'_conn.image g hg_open.continuous.continuousOn).isPreconnected hgA_disj with hAI | hAO
  · rcases hSides with ⟨-, hpO⟩ | ⟨hnO, -⟩
    · obtain ⟨_, h1, h2⟩ := hgA_pos; exact Set.disjoint_left.mp hd (hAI h1) (hpO h2)
    · obtain ⟨_, h1, h2⟩ := hgA_neg; exact Set.disjoint_left.mp hd (hAI h1) (hnO h2)
  · rcases hSides with ⟨hnI, -⟩ | ⟨-, hpI⟩
    · obtain ⟨_, h1, h2⟩ := hgA_neg; exact Set.disjoint_left.mp hd (hnI h2) (hAO h1)
    · obtain ⟨_, h1, h2⟩ := hgA_pos; exact Set.disjoint_left.mp hd (hpI h2) (hAO h1)

private lemma exists_mem_Ioo_notMem_finite {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Finite) :
    ∃ x ∈ Set.Ioo a b, x ∉ S :=
  ((Set.Ioo_infinite hab).sdiff hS).nonempty

private lemma handleGluing_partner_unique {g : ℕ} {x₀ y₁ y₂ : TopologicalSpace.handleDomain g}
    (h1 : ∃ (i : Fin g) (u : Circle),
      (x₀.1 = TopologicalSpace.seamLeftPt i.1 u ∧ y₁.1 = TopologicalSpace.seamRightPt i.1 u) ∨
      (x₀.1 = TopologicalSpace.seamRightPt i.1 u ∧ y₁.1 = TopologicalSpace.seamLeftPt i.1 u))
    (h2 : ∃ (i : Fin g) (u : Circle),
      (x₀.1 = TopologicalSpace.seamLeftPt i.1 u ∧ y₂.1 = TopologicalSpace.seamRightPt i.1 u) ∨
      (x₀.1 = TopologicalSpace.seamRightPt i.1 u ∧ y₂.1 = TopologicalSpace.seamLeftPt i.1 u)) :
    y₁ = y₂ := by
  rcases h1 with ⟨i₁, u₁, ⟨hL1, hR1⟩ | ⟨hR1, hL1⟩⟩
  all_goals rcases h2 with ⟨i₂, u₂, ⟨hL2, hR2⟩ | ⟨hR2, hL2⟩⟩
  · have ⟨hi, hu⟩ := Prod.mk.inj (TopologicalSpace.seamLeftPt_injective (hL1.symm.trans hL2))
    exact Subtype.ext (hR1.trans (congrArg₂ TopologicalSpace.seamRightPt hi hu |>.trans hR2.symm))
  · exact (TopologicalSpace.seamLeftPt_ne_seamRightPt i₁.1 i₂.1 u₁ u₂ (hL1.symm.trans hR2)).elim
  · exact (TopologicalSpace.seamLeftPt_ne_seamRightPt i₂.1 i₁.1 u₂ u₁ (hL2.symm.trans hR1)).elim
  · have ⟨hi, hu⟩ := Prod.mk.inj (TopologicalSpace.seamRightPt_injective (hR1.symm.trans hR2))
    exact Subtype.ext (hL1.trans (congrArg₂ TopologicalSpace.seamLeftPt hi hu |>.trans hL2.symm))

private lemma finite_fiber_handleQuot (g : ℕ) (q : TopologicalSpace.HandleSurface g) :
    (TopologicalSpace.handleQuot g ⁻¹' {q}).Finite := by
  by_cases hq : ∃ x : TopologicalSpace.handleDomain g, TopologicalSpace.handleQuot g x = q
  · rcases hq with ⟨x₀, rfl⟩
    let P : Set (TopologicalSpace.handleDomain g) :=
      {y | ∃ (i : Fin g) (u : Circle),
        (x₀.1 = TopologicalSpace.seamLeftPt i.1 u ∧ y.1 = TopologicalSpace.seamRightPt i.1 u) ∨
        (x₀.1 = TopologicalSpace.seamRightPt i.1 u ∧ y.1 = TopologicalSpace.seamLeftPt i.1 u)}
    have hP_sub : P.Subsingleton := fun _ h1 _ h2 ↦ handleGluing_partner_unique h1 h2
    refine ((Set.finite_singleton x₀).union hP_sub.finite).subset fun y hy ↦ ?_
    exact (TopologicalSpace.handleQuot_eq_iff.mp hy.symm).imp Eq.symm id
  · convert Set.finite_empty
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h ↦ hq ⟨x, h⟩

private lemma isOpenEmbedding_annulusComplex {r δ : ℝ} (hδ : 0 < δ) (hlo : 0 < r - δ) :
    Topology.IsOpenEmbedding (fun p : Circle × Set.Ioo (-1 : ℝ) 1 ↦
      (r + δ * p.2.1) • (p.1 : ℂ)) := by
  let eI : Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo (r - δ) (r + δ) :=
    { toFun := fun t ↦ ⟨r + δ * t.1, by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
      invFun := fun s ↦ ⟨(s.1 - r) / δ, by rw [lt_div_iff₀ hδ]; linarith [s.2.1],
        by rw [div_lt_iff₀ hδ]; linarith [s.2.2]⟩
      left_inv := fun t ↦ Subtype.ext (by field_simp [hδ.ne']; ring)
      right_inv := fun s ↦ Subtype.ext (by field_simp [hδ.ne']; ring)
      continuous_toFun := (continuous_const.add (continuous_const.mul continuous_subtype_val))
        |>.subtype_mk _
      continuous_invFun := ((continuous_subtype_val.sub continuous_const).div_const δ)
        |>.subtype_mk _ }
  have hann_open : IsOpen {z : ℂ | r - δ < ‖z - 0‖ ∧ ‖z - 0‖ < r + δ} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hcomp : (fun p : Circle × Set.Ioo (-1 : ℝ) 1 ↦ (r + δ * p.2.1) • (p.1 : ℂ)) =
      Subtype.val ∘ (annulusPolarHomeomorph (0 : ℂ) hlo.le).symm ∘
        ((_root_.Homeomorph.refl Circle).prodCongr eI) := by
    ext ⟨u, t⟩; simp [annulusPolarHomeomorph, eI]
  rw [hcomp]
  exact hann_open.isOpenEmbedding_subtypeVal.comp
    ((annulusPolarHomeomorph (0 : ℂ) hlo.le).symm.isOpenEmbedding.comp
      ((_root_.Homeomorph.refl Circle).prodCongr eI).isOpenEmbedding)

private lemma handleSeg_mem_domain {g : ℕ} {y₀ x₀ s : ℝ} (hx₀_sq : x₀ ^ 2 = 1 / 4 - y₀ ^ 2)
    (hx₀_pos : 0 < x₀) (hs1 : x₀ ≤ s) (hs2 : s ≤ 4 - x₀) :
    ((⟨s, y₀⟩ : ℂ) : OnePoint ℂ) ∈ TopologicalSpace.handleDomain g := by
  rw [TopologicalSpace.coe_mem_handleDomain_iff]; intro k
  have hnorm_sq : ‖(⟨s, y₀⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ)‖ ^ 2 =
      (s - 4 * (k.1 : ℝ)) ^ 2 + y₀ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hge_sq : (1 / 2 : ℝ) ^ 2 ≤ ‖(⟨s, y₀⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ)‖ ^ 2 := by
    rw [hnorm_sq]
    by_cases hk0 : k.1 = 0
    · rw [hk0]; simp only [Nat.cast_zero, mul_zero, sub_zero]; nlinarith
    · by_cases hk1 : k.1 = 1
      · rw [hk1]; simp only [Nat.cast_one, mul_one]; nlinarith
      · have : (2 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (show 2 ≤ k.1 by omega)
        nlinarith [sq_nonneg y₀]
  nlinarith [norm_nonneg ((⟨s, y₀⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))]

private lemma handleAnnulus_target {g : ℕ} {r δ : ℝ} (hδ : 0 < δ) (hlo : 5 / 8 < r - δ)
    (hhi : r + δ < 7 / 8) (p : Circle × Set.Ioo (-1 : ℝ) 1) :
    (r + δ * p.2.1) • (p.1 : ℂ) ∈ TopologicalSpace.handleAmbientTarget g := by
  have hpos : 0 < r + δ * p.2.1 := by nlinarith [p.2.2.1]
  have hnorm : ‖(r + δ * p.2.1) • (p.1 : ℂ)‖ = r + δ * p.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
  intro k
  by_cases hk0 : k.1 = 0
  · rw [hk0]; simp only [Nat.cast_zero, mul_zero, Complex.ofReal_zero, sub_zero, hnorm]
    nlinarith [p.2.2.1]
  · have hlt78 : ‖(r + δ * p.2.1) • (p.1 : ℂ) - (4 * ((0 : ℕ) : ℝ) : ℂ)‖ < 7 / 8 := by
      simp only [Nat.cast_zero, mul_zero, Complex.ofReal_zero, sub_zero, hnorm]; nlinarith [p.2.2.2]
    linarith [TopologicalSpace.sub_lt_norm_of_norm_sub_lt (Ne.symm hk0) hlt78]

private lemma handleSeg_seam_glue {g : ℕ} (hg : 1 ≤ g) {y₀ x₀ : ℝ}
    (hx₀_sq : x₀ ^ 2 = 1 / 4 - y₀ ^ 2) (hx₀_pos : 0 < x₀) :
    TopologicalSpace.handleQuot g
      ⟨((⟨x₀, y₀⟩ : ℂ) : OnePoint ℂ), handleSeg_mem_domain hx₀_sq hx₀_pos le_rfl (by nlinarith)⟩ =
    TopologicalSpace.handleQuot g
      ⟨((⟨4 - x₀, y₀⟩ : ℂ) : OnePoint ℂ),
        handleSeg_mem_domain hx₀_sq hx₀_pos (by nlinarith) le_rfl⟩ := by
  let u₀ : Circle := mkCircle ⟨2 * x₀, 2 * y₀⟩ (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [one_pow]; linarith [hx₀_sq])
  have hL : TopologicalSpace.seamLeftPt 0 u₀ = ((⟨x₀, y₀⟩ : ℂ) : OnePoint ℂ) := by
    rw [TopologicalSpace.seamLeftPt_def, TopologicalSpace.seamLeftComplex_def, coe_mkCircle]
    congr 1; apply Complex.ext <;> simp
  have hR : TopologicalSpace.seamRightPt 0 u₀ = ((⟨4 - x₀, y₀⟩ : ℂ) : OnePoint ℂ) := by
    rw [TopologicalSpace.seamRightPt_def, TopologicalSpace.seamRightComplex_def, coe_mkCircle]
    congr 1; apply Complex.ext <;> simp
  have hgl := TopologicalSpace.handleQuot_seam_glue g ⟨0, hg⟩ u₀
  convert hgl using 2 <;> apply Subtype.ext <;> [exact hL.symm; exact hR.symm]

private lemma handleSeg_annulus_hit {r δ y₀ x₀ s_r : ℝ}
    (hr_lo : 5 / 8 < r) (hδ_pos : 0 < δ) (hδ_lo : 5 / 8 < r - δ) (hδ_hi : r + δ < 7 / 8)
    (hx₀_sq : x₀ ^ 2 = 1 / 4 - y₀ ^ 2) (hx₀_le : x₀ ≤ 1 / 2)
    (hsr_sq : s_r ^ 2 = r ^ 2 - y₀ ^ 2) (hsr_nn : 0 ≤ s_r) (t : Set.Ioo (-1 : ℝ) 1) :
    ∃ s : ℝ, x₀ ≤ s ∧ s ≤ 4 - x₀ ∧ (t.1 < 0 → s < s_r) ∧ (0 < t.1 → s_r < s) ∧
      ∃ u : Circle, (r + δ * t.1) • (u : ℂ) = ⟨s, y₀⟩ := by
  let rt : ℝ := r + δ * t.1
  have hrt_lo : 5 / 8 < rt := by dsimp only [rt]; nlinarith [t.2.1]
  have hrt_hi : rt < 7 / 8 := by dsimp only [rt]; nlinarith [t.2.2]
  have hrt_pos : 0 < rt := by linarith
  let st : ℝ := Real.sqrt (rt ^ 2 - y₀ ^ 2)
  have hst_sq : st ^ 2 = rt ^ 2 - y₀ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg x₀])
  have hst_nn : 0 ≤ st := Real.sqrt_nonneg _
  have hst_ge : x₀ ≤ st := by
    have : x₀ ^ 2 ≤ st ^ 2 := by nlinarith
    nlinarith
  have hst_le : st ≤ 4 - x₀ := by
    have : st < 1 := by nlinarith [sq_nonneg y₀]
    linarith
  have hlt_imp : t.1 < 0 → st < s_r := fun hlt ↦ by
    have hrt_lt : rt < r := by dsimp only [rt]; nlinarith
    have : st ^ 2 < s_r ^ 2 := by nlinarith
    nlinarith
  have hgt_imp : 0 < t.1 → s_r < st := fun hgt ↦ by
    have hrt_gt : r < rt := by dsimp only [rt]; nlinarith
    have : s_r ^ 2 < st ^ 2 := by nlinarith
    nlinarith
  have hzt_norm : ‖(⟨st, y₀⟩ : ℂ)‖ = rt := (sq_eq_sq₀ (norm_nonneg _) hrt_pos.le).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only; rw [← sq, ← sq, hst_sq]; ring
  let ut : Circle := mkCircle ((rt⁻¹ : ℝ) • (⟨st, y₀⟩ : ℂ)) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrt_pos), hzt_norm,
      inv_mul_cancel₀ hrt_pos.ne'])
  refine ⟨st, hst_ge, hst_le, hlt_imp, hgt_imp, ut, ?_⟩
  rw [coe_mkCircle]; change rt • ((rt⁻¹ : ℝ) • (⟨st, y₀⟩ : ℂ)) = ⟨st, y₀⟩
  rw [smul_smul, mul_inv_cancel₀ hrt_pos.ne', one_smul]

private lemma handleSurface_annulus_bicollar {g : ℕ} {F : Set (TopologicalSpace.HandleSurface g)}
    {r δ : ℝ} (hδ_pos : 0 < δ) (hδ_lo : 5 / 8 < r - δ) (hδ_hi : r + δ < 7 / 8)
    (havoid : ∀ p : Circle × Set.Ioo (-1 : ℝ) 1,
      TopologicalSpace.handleQuot g ⟨OnePoint.some ((r + δ * p.2.1) • (p.1 : ℂ)),
        TopologicalSpace.handleComplDisks_subset_handleDomain g
          ((TopologicalSpace.coe_mem_handleComplDisks_iff g _).mpr
            (handleAnnulus_target hδ_pos hδ_lo hδ_hi p))⟩ ∉ F) :
    ∃ b : Circle × Set.Ioo (-1 : ℝ) 1 → ↥Fᶜ, Topology.IsOpenEmbedding b ∧
      ∀ p, (b p).1 = TopologicalSpace.handleQuot g ⟨OnePoint.some ((r + δ * p.2.1) • (p.1 : ℂ)),
        TopologicalSpace.handleComplDisks_subset_handleDomain g
          ((TopologicalSpace.coe_mem_handleComplDisks_iff g _).mpr
            (handleAnnulus_target hδ_pos hδ_lo hδ_hi p))⟩ := by
  let annC : Circle × Set.Ioo (-1 : ℝ) 1 → ℂ := fun p ↦ (r + δ * p.2.1) • (p.1 : ℂ)
  have hannC_tgt : ∀ p, annC p ∈ TopologicalSpace.handleAmbientTarget g :=
    handleAnnulus_target hδ_pos hδ_lo hδ_hi
  have hannC_open : Topology.IsOpenEmbedding annC :=
    isOpenEmbedding_annulusComplex hδ_pos (by linarith)
  let φ := TopologicalSpace.handleAmbientChart g
  let bRaw : Circle × Set.Ioo (-1 : ℝ) 1 → TopologicalSpace.HandleSurface g :=
    fun p ↦ φ.symm (annC p)
  have hbRaw_eq : ∀ p, bRaw p = TopologicalSpace.handleQuot g ⟨OnePoint.some (annC p),
      TopologicalSpace.handleComplDisks_subset_handleDomain g
        ((TopologicalSpace.coe_mem_handleComplDisks_iff g (annC p)).mpr (hannC_tgt p))⟩ :=
    fun p ↦ TopologicalSpace.handleAmbientChart_symm_apply g (hannC_tgt p)
  have hbRaw_open : Topology.IsOpenEmbedding bRaw :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (φ.continuousOn_symm.comp_continuous hannC_open.continuous hannC_tgt)
      (fun p₁ p₂ h ↦ hannC_open.injective (φ.symm.injOn (hannC_tgt p₁) (hannC_tgt p₂) h))
      (fun U hU ↦ by
        rw [show bRaw '' U = φ.symm '' (annC '' U) by ext; simp [bRaw, Set.mem_image]]
        exact φ.symm.isOpen_image_of_subset_source (hannC_open.isOpenMap U hU)
          (by rintro _ ⟨p, -, rfl⟩; exact hannC_tgt p))
  let b : Circle × Set.Ioo (-1 : ℝ) 1 → ↥Fᶜ := fun p ↦ ⟨bRaw p, hbRaw_eq p ▸ havoid p⟩
  refine ⟨b, ⟨⟨Topology.IsInducing.of_comp (hbRaw_open.continuous.subtype_mk _)
      continuous_subtype_val hbRaw_open.isEmbedding.isInducing,
      fun _ _ h ↦ hbRaw_open.injective (congrArg Subtype.val h)⟩,
    isOpen_induced_iff.mpr ⟨Set.range bRaw, hbRaw_open.isOpen_range, by
      ext ⟨x, hx⟩; simp only [mem_preimage, mem_range, Subtype.ext_iff, b]⟩⟩, hbRaw_eq⟩

private lemma not_isPlanarSurface_handleSurface_compl_finite {g : ℕ} (hg : 1 ≤ g)
    {F : Set (TopologicalSpace.HandleSurface g)} (hF : F.Finite) :
    ¬ IsPlanarSurface ↥Fᶜ := by
  have : _root_.IsTopologicalSurface (TopologicalSpace.HandleSurface g) :=
    isTopologicalSurface_handleSurface g
  have : _root_.IsTopologicalSurface ↥Fᶜ := hF.isTopologicalSurface_compl
  let preF : Set (TopologicalSpace.handleDomain g) := TopologicalSpace.handleQuot g ⁻¹' F
  have hpreF : preF.Finite := hF.preimage' fun q _ ↦ finite_fiber_handleQuot g q
  let preFC : Set ℂ := {z : ℂ | ∃ x ∈ preF, x.1 = (z : OnePoint ℂ)}
  have hpreFC : preFC.Finite :=
    (hpreF.image fun x ↦ OnePoint.elim x.1 (0 : ℂ) id).subset fun z ⟨x, hx, hxz⟩ ↦
      ⟨x, hx, by simp [hxz]⟩
  obtain ⟨r, hr_mem, hr_avoid⟩ := exists_mem_Ioo_notMem_finite (by norm_num : (5 / 8 : ℝ) < 7 / 8)
    (hpreFC.image norm)
  obtain ⟨ε, hε, hball_r⟩ := Metric.mem_nhds_iff.mp
    ((hpreFC.image norm).isClosed.isOpen_compl.mem_nhds hr_avoid)
  set δ : ℝ := min (min ((r - 5 / 8) / 2) ((7 / 8 - r) / 2)) (ε / 2)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by linarith [hr_mem.1]) (by linarith [hr_mem.2])) (by linarith)
  have hδ_lo : 5 / 8 < r - δ := by
    have : δ ≤ (r - 5 / 8) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hr_mem.1]
  have hδ_hi : r + δ < 7 / 8 := by
    have : δ ≤ (7 / 8 - r) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hr_mem.2]
  have hδ_eps : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hann_norm : ∀ p : Circle × Set.Ioo (-1 : ℝ) 1,
      ‖(r + δ * p.2.1) • (p.1 : ℂ)‖ = r + δ * p.2.1 := fun p ↦ by
    have hpos : 0 < r + δ * p.2.1 := by nlinarith [p.2.2.1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
  obtain ⟨b, hb_open, hb_eq⟩ := handleSurface_annulus_bicollar hδ_pos hδ_lo hδ_hi fun p hmem ↦ by
    have hdist : dist ‖(r + δ * p.2.1) • (p.1 : ℂ)‖ r < ε := by
      rw [Real.dist_eq, hann_norm, show r + δ * p.2.1 - r = δ * p.2.1 by ring, abs_mul,
        abs_of_pos hδ_pos]
      have : |p.2.1| < 1 := abs_lt.mpr p.2.2; nlinarith
    exact hball_r hdist ⟨_, ⟨_, hmem, rfl⟩, rfl⟩
  obtain ⟨y₀, hy₀_mem, hy₀_avoid⟩ :=
    exists_mem_Ioo_notMem_finite (by norm_num : (-1 / 4 : ℝ) < 1 / 4) (hpreFC.image Complex.im)
  have hy₀_sq : y₀ ^ 2 < 1 / 16 := by nlinarith [hy₀_mem.1, hy₀_mem.2]
  set x₀ : ℝ := Real.sqrt (1 / 4 - y₀ ^ 2)
  have hx₀_sq : x₀ ^ 2 = 1 / 4 - y₀ ^ 2 := Real.sq_sqrt (by linarith)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by linarith)
  have hx₀_le : x₀ ≤ 1 / 2 := by nlinarith [sq_nonneg y₀]
  set s_r : ℝ := Real.sqrt (r ^ 2 - y₀ ^ 2)
  have hsr_sq : s_r ^ 2 = r ^ 2 - y₀ ^ 2 := Real.sq_sqrt (by nlinarith [hr_mem.1])
  have hx₀_lt_sr : x₀ < s_r := Real.sqrt_lt_sqrt (by linarith) (by nlinarith [hr_mem.1])
  have hsr_lt_right : s_r < 4 - x₀ := by
    have : s_r < 1 := by nlinarith [hr_mem.2, sq_nonneg y₀, Real.sqrt_nonneg (r ^ 2 - y₀ ^ 2)]
    linarith
  let segPt (s : ℝ) (hs1 : x₀ ≤ s) (hs2 : s ≤ 4 - x₀) : ↥Fᶜ :=
    ⟨TopologicalSpace.handleQuot g
      ⟨((⟨s, y₀⟩ : ℂ) : OnePoint ℂ), handleSeg_mem_domain hx₀_sq hx₀_pos hs1 hs2⟩,
      fun hmem ↦ hy₀_avoid ⟨⟨s, y₀⟩, ⟨_, hmem, rfl⟩, rfl⟩⟩
  let f1 : Set.Ico x₀ s_r → ↥Fᶜ := fun s ↦ segPt s.1 s.2.1 (by linarith [s.2.2, hsr_lt_right])
  let f2 : Set.Ioc s_r (4 - x₀) → ↥Fᶜ := fun s ↦ segPt s.1 (by linarith [s.2.1, hx₀_lt_sr]) s.2.2
  have hf1_cont : Continuous f1 :=
    ((TopologicalSpace.continuous_handleQuot g).comp ((OnePoint.continuous_coe.comp
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)).subtype_mk _
  have hf2_cont : Continuous f2 :=
    ((TopologicalSpace.continuous_handleQuot g).comp ((OnePoint.continuous_coe.comp
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)).subtype_mk _
  let A : Set ↥Fᶜ := Set.range f1 ∪ Set.range f2
  have hA_conn : _root_.IsConnected A := by
    have : ConnectedSpace (Set.Ico x₀ s_r) :=
      isConnected_iff_connectedSpace.mp ((convex_Ico x₀ s_r).isConnected ⟨x₀, le_rfl, hx₀_lt_sr⟩)
    have : ConnectedSpace (Set.Ioc s_r (4 - x₀)) :=
      isConnected_iff_connectedSpace.mp
        ((convex_Ioc s_r (4 - x₀)).isConnected ⟨4 - x₀, hsr_lt_right, le_rfl⟩)
    have hmeet : (Set.range f1 ∩ Set.range f2).Nonempty :=
      ⟨segPt x₀ le_rfl (by linarith), ⟨⟨x₀, le_rfl, hx₀_lt_sr⟩, rfl⟩,
        ⟨⟨4 - x₀, hsr_lt_right, le_rfl⟩,
          (Subtype.ext (handleSeg_seam_glue hg hx₀_sq hx₀_pos)).symm⟩⟩
    exact ⟨hmeet.mono Set.inter_subset_left |>.mono Set.subset_union_left,
      (isConnected_range hf1_cont).isPreconnected.union' hmeet
        (isConnected_range hf2_cont).isPreconnected⟩
  have hA_disj : Disjoint A (b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | (t : ℝ) = 0})) := by
    rw [Set.disjoint_left]
    rintro _ hzA ⟨⟨u, t⟩, ⟨-, ht0⟩, heq⟩
    have hnorm_b : ‖(r + δ * t.1) • (u : ℂ)‖ = r := by
      rw [hann_norm (u, t), show (t : ℝ) = 0 from ht0, mul_zero, add_zero]
    have hcompl_b : OnePoint.some ((r + δ * t.1) • (u : ℂ)) ∈ TopologicalSpace.handleComplDisks g :=
      (TopologicalSpace.coe_mem_handleComplDisks_iff g _).mpr
        (handleAnnulus_target hδ_pos hδ_lo hδ_hi (u, t))
    have hval := (hb_eq (u, t)).symm.trans (congrArg Subtype.val heq)
    have hcontra : ∀ s : ℝ, s ≠ s_r → x₀ ≤ s →
        ∀ hdom, TopologicalSpace.handleQuot g ⟨OnePoint.some ((r + δ * t.1) • (u : ℂ)),
          TopologicalSpace.handleComplDisks_subset_handleDomain g hcompl_b⟩ =
        TopologicalSpace.handleQuot g ⟨((⟨s, y₀⟩ : ℂ) : OnePoint ℂ), hdom⟩ → False :=
      fun s hne hs1 _ hq ↦ by
        have hz_eq : (r + δ * t.1) • (u : ℂ) = ⟨s, y₀⟩ := OnePoint.coe_eq_coe.mp (congrArg
          Subtype.val (TopologicalSpace.handleGluingRel_eq_of_mem_handleComplDisks hcompl_b
            (TopologicalSpace.handleQuot_eq_iff.mp hq)))
        have hsq : r ^ 2 = s ^ 2 + y₀ ^ 2 := by
          rw [← hnorm_b, hz_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [hsr_sq, hs1, hx₀_pos, hx₀_lt_sr]
    rcases hzA with ⟨⟨s, hs1, hs2⟩, rfl⟩ | ⟨⟨s, hs1, _⟩, rfl⟩
    · exact hcontra s hs2.ne hs1 _ hval
    · exact hcontra s hs1.ne' (by linarith) _ hval
  have hA_neg : (A ∩ b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | (t : ℝ) < 0})).Nonempty := by
    let tn : Set.Ioo (-1 : ℝ) 1 := ⟨-1 / 2, by norm_num, by norm_num⟩
    obtain ⟨s, hs1, _, hlt, -, u, hu⟩ := handleSeg_annulus_hit hr_mem.1 hδ_pos hδ_lo hδ_hi
      hx₀_sq hx₀_le hsr_sq (Real.sqrt_nonneg _) tn
    refine ⟨f1 ⟨s, hs1, hlt (by norm_num [tn])⟩, Or.inl ⟨⟨s, hs1, hlt (by norm_num [tn])⟩, rfl⟩,
      ⟨(u, tn), ⟨trivial, by norm_num [tn]⟩, Subtype.ext ?_⟩⟩
    rw [hb_eq (u, tn)]; congr 1; apply Subtype.ext; exact congrArg OnePoint.some hu
  have hA_pos : (A ∩ b '' (Set.univ ×ˢ {t : Set.Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)})).Nonempty := by
    let tp : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨s, _, hs2, -, hgt, u, hu⟩ := handleSeg_annulus_hit hr_mem.1 hδ_pos hδ_lo hδ_hi
      hx₀_sq hx₀_le hsr_sq (Real.sqrt_nonneg _) tp
    refine ⟨f2 ⟨s, hgt (by norm_num [tp]), hs2⟩, Or.inr ⟨⟨s, hgt (by norm_num [tp]), hs2⟩, rfl⟩,
      ⟨(u, tp), ⟨trivial, by norm_num [tp]⟩, Subtype.ext ?_⟩⟩
    rw [hb_eq (u, tp)]; congr 1; apply Subtype.ext; exact congrArg OnePoint.some hu
  obtain ⟨w, hw_mem, hw_avoid⟩ :=
    exists_mem_Ioo_notMem_finite (by norm_num : (-3 : ℝ) < -2) (hpreFC.image Complex.re)
  have hw_compl : ((w : ℂ) : OnePoint ℂ) ∈ TopologicalSpace.handleComplDisks g := by
    rw [TopologicalSpace.coe_mem_handleComplDisks_iff]; intro k
    have hsub : (w : ℂ) - (4 * (k.1 : ℝ) : ℂ) = ((w - 4 * (k.1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith [hw_mem.2, Nat.cast_nonneg (α := ℝ) k.1])]
    linarith [hw_mem.2, Nat.cast_nonneg (α := ℝ) k.1]
  have hw_notF : TopologicalSpace.handleQuot g
      ⟨((w : ℂ) : OnePoint ℂ),
        TopologicalSpace.handleComplDisks_subset_handleDomain g hw_compl⟩ ∉ F :=
    fun hmem ↦ hw_avoid ⟨(w : ℂ), ⟨_, hmem, rfl⟩, Complex.ofReal_re w⟩
  have hCompl : ((Set.range b ∪ A)ᶜ : Set ↥Fᶜ).Nonempty := by
    refine ⟨⟨TopologicalSpace.handleQuot g
      ⟨((w : ℂ) : OnePoint ℂ),
        TopologicalSpace.handleComplDisks_subset_handleDomain g hw_compl⟩, hw_notF⟩, ?_⟩
    rintro (⟨p, heq⟩ | (⟨⟨s, hs1, _⟩, heq⟩ | ⟨⟨s, hs1, _⟩, heq⟩))
    · have hval := (hb_eq p).symm.trans (congrArg Subtype.val heq)
      have hEq : (w : ℂ) = (r + δ * p.2.1) • (p.1 : ℂ) := OnePoint.coe_eq_coe.mp (congrArg
        Subtype.val (TopologicalSpace.handleGluingRel_eq_of_mem_handleComplDisks hw_compl
          (TopologicalSpace.handleQuot_eq_iff.mp hval.symm)))
      have hn : ‖(w : ℂ)‖ = -w := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hw_mem.2])]
      have hlt : ‖(r + δ * p.2.1) • (p.1 : ℂ)‖ < 7 / 8 := by rw [hann_norm p]; nlinarith [p.2.2.2]
      linarith [hEq ▸ hn, hw_mem.2]
    · have hre := congrArg Complex.re (OnePoint.coe_eq_coe.mp (congrArg Subtype.val
        (TopologicalSpace.handleGluingRel_eq_of_mem_handleComplDisks hw_compl
          (TopologicalSpace.handleQuot_eq_iff.mp (congrArg Subtype.val heq).symm))))
      simp only [Complex.ofReal_re] at hre; linarith [hw_mem.2, hs1, hx₀_pos]
    · have hre := congrArg Complex.re (OnePoint.coe_eq_coe.mp (congrArg Subtype.val
        (TopologicalSpace.handleGluingRel_eq_of_mem_handleComplDisks hw_compl
          (TopologicalSpace.handleQuot_eq_iff.mp (congrArg Subtype.val heq).symm))))
      simp only [Complex.ofReal_re] at hre; linarith [hw_mem.2, hs1, hx₀_pos, hx₀_lt_sr]
  exact not_isPlanarSurface_of_transverse_circle_bicollar hb_open hA_conn hA_disj hA_neg
    hA_pos hCompl

private def complImageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (F : Set X) : ↥Fᶜ ≃ₜ ↥((e '' F)ᶜ) where
  toFun x := ⟨e x.1, fun ⟨_, hyF, hyx⟩ ↦ x.2 (e.injective hyx ▸ hyF)⟩
  invFun y := ⟨e.symm y.1, fun hyF ↦ y.2 ⟨e.symm y.1, hyF, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- **Planar finitely punctured closed surfaces are spheres**: if `M` is a compact connected
topological surface and `M \ F` is planar for some finite subset `F ⊆ M`, then `M` is homeomorphic
to the `2`-sphere polygonal quotient `PolygonQuotient sphereWord`. -/
theorem nonempty_homeomorph_sphereWord_of_isPlanarSurface_compl_finite {M : Type}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [_root_.IsTopologicalSurface M]
    {F : Set M} (hF : F.Finite) (hP : IsPlanarSurface ↥Fᶜ) :
    Nonempty (M ≃ₜ Homeomorph.MappingClassGroup.PolygonQuotient
      Homeomorph.MappingClassGroup.sphereWord) := by
  open Homeomorph.MappingClassGroup in
  have horM : IsOrientableSurface M :=
    (IsOrientableSurface.compl_finite_iff hF).mp hP.isOrientableSurface
  rcases normalForm_homeomorph_unique (S := M) with
    ⟨hS, -, -⟩ | ⟨⟨g, ⟨hg, ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · exact hS
  · exfalso
    obtain ⟨eHO⟩ := nonempty_homeomorph_handleSurface_orientableWord hg
    let eH : M ≃ₜ TopologicalSpace.HandleSurface g := e.trans eHO.symm
    have hP' : IsPlanarSurface ↥((eH '' F)ᶜ) :=
      (IsPlanarSurface.homeomorph_iff (complImageHomeomorph eH F)).mp hP
    exact not_isPlanarSurface_handleSurface_compl_finite hg (hF.image eH) hP'
  · exfalso
    obtain ⟨j, hj⟩ := exists_isOpenEmbedding_openMoebius_crosscapWord hk
    exact (isOrientableSurface_iff _).mp ((IsOrientableSurface.homeomorph_iff e).mp horM)
      j hj.isEmbedding

end PlanarPuncturedSurfaces

-- Non-vacuity witness checking `rationalEulerChar_compl_finite` on `OnePoint ℂ \ {0}` (≃ `ℂ`).
example :
    rationalEulerChar ↥(({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ) =
      rationalEulerChar (OnePoint ℂ) - 1 := by
  have h := (rationalEulerChar_compl_finite (M := OnePoint ℂ)
    (Set.finite_singleton ((0 : ℂ) : OnePoint ℂ))).2.2
  simpa using h

end PaperLib
