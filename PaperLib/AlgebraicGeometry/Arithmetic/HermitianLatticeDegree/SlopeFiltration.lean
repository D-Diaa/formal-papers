/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.HarderNarasimhan
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds

import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.DeterminantDegreeFormula
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.KernelSiegelBounds
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeSectionBounds
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Harder–Narasimhan Slope Filtration for Adelic Hermitian Lattices

This module equips every adelic Hermitian lattice `E : HermitianLattice K V` over a number field
`K` with its supermodular Arakelov subspace degree functional `E.subspaceDegree`, proves
`Submodule.IsArakelovDegree E.subspaceDegree` unconditionally under standard Lean axioms, and
develops the full Harder–Narasimhan filtration API for `HermitianLattice`:

* **Subspace degree and supermodular Arakelov degree axioms**:
  `HermitianLattice.subspaceDegree`, `HermitianLattice.instIsArakelovDegreeSubspaceDegree`
  (zero normalization, Grassmannian supermodularity via `KernelSiegelBounds.covolume_le_of_core_le`,
  and Northcott upper-finiteness via exterior-power small sections).
* **Harder–Narasimhan filtration, extremal slopes, and semistability**:
  `HermitianLattice.hnFiltration`, `HermitianLattice.hnQuotient`, `HermitianLattice.IsSemistable`,
  `HermitianLattice.IsStable`, `HermitianLattice.muMax`, `HermitianLattice.muMin`, polygon
  dominance `HermitianLattice.hnFiltration_polygon_dominance`, and slope-bounded small-section
  and theta-cohomology estimates `HermitianLattice.smallSectionCount_le_of_muMax` and
  `HermitianLattice.h0Hat_le_of_muMax`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.subspaceDegree`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.hnFiltration`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.hnQuotient`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.IsSemistable`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.IsStable`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMax`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.muMin`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.instIsArakelovDegreeSubspaceDegree`:
  supermodular Arakelov degree axioms.
- In `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `hnFiltration_unique`, `hnFiltration_strictAnti_slope`, `hnFiltration_polygon_dominance`,
  `isSemistable_iff_muMax_eq_muHat`, and `isSemistable_iff_hnFiltration_length_eq_one`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.smallSectionCount_le_of_muMax`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h0Hat_le_of_muMax`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.globalNormSq_ge_of_muMax`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.thetaCount_le_of_muMax`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section SubspaceDegree

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x)
  subst hfn; rfl

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma placeFiberEquiv_comp_eq_map {𝕜 A B C : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (e : A ≃ₗ[K] B) (f : B →ₗ[K] C) (g : A →ₗ[K] C) (h : f.comp e.toLinearMap = g)
    (x : PlaceFiber φ A) :
    placeFiberMap φ f (placeFiberEquiv φ e x) = placeFiberMap φ g x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul]
    congr 1; exact LinearMap.congr_fun h v
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma placeFiberMap_comp_eq {𝕜 A B C : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : B →ₗ[K] C) (g : A →ₗ[K] B) (k : A →ₗ[K] C) (h : f.comp g = k) (x : PlaceFiber φ A) :
    placeFiberMap φ f (placeFiberMap φ g x) = placeFiberMap φ k x := by
  rw [← LinearMap.comp_apply, ← placeFiberMap_comp, h]

private lemma subspace_eq_comapEquiv_of_eq_top (E : HermitianLattice K V) {U : Submodule K V}
    (htop : U = ⊤) : E.subspace U = E.comapEquiv (LinearEquiv.ofTop U htop) := by
  let e : U ≃ₗ[K] V := LinearEquiv.ofTop U htop
  have hmap : ∀ {𝕜 : Type} [RCLike 𝕜] {φ : K →+* 𝕜} (x : PlaceFiber φ U),
      placeFiberMap φ U.subtype x = placeFiberEquiv φ e x := by
    intro 𝕜 _ φ x
    induction x using TensorProduct.inductionOn with
    | tmul a u => simp [e]
    | add x y hx hy => simp [map_add, hx, hy]
  ext1
  · ext u; simp [subspace_lattice, comapEquiv_lattice]
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · rw [subspace_metric, comapEquiv_metric, HermitianMetric.subspace_realCore_inner,
        HermitianMetric.comapLinearEquiv_realCore_inner, hmap x, hmap y]
    · rw [subspace_metric, comapEquiv_metric, HermitianMetric.subspace_complexCore_inner,
        HermitianMetric.comapLinearEquiv_complexCore_inner, hmap x, hmap y]

private def submoduleEquivComap {U₁ U₂ : Submodule K V} (h : U₁ ≤ U₂) :
    U₁ ≃ₗ[K] (U₁.comap U₂.subtype : Submodule K U₂) where
  toFun u := ⟨⟨u.1, h u.2⟩, u.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma subspace_subspace_comapEquiv (E : HermitianLattice K V) {U₁ U₂ : Submodule K V}
    (h : U₁ ≤ U₂) :
    ((E.subspace U₂).subspace (U₁.comap U₂.subtype)).comapEquiv (submoduleEquivComap h) =
      E.subspace U₁ := by
  let S : Submodule K U₂ := U₁.comap U₂.subtype
  let e := submoduleEquivComap h
  have hcomp : U₂.subtype.comp S.subtype = (U₁.subtype.comp e.symm.toLinearMap) := by
    ext x; rfl
  have hcomp' : S.subtype.comp e.toLinearMap = Submodule.inclusion h := by
    ext x; rfl
  have hincl : U₂.subtype.comp (Submodule.inclusion h) = U₁.subtype := by
    ext x; rfl
  ext1
  · ext u
    rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, mem_subspace_lattice, mem_subspace_lattice, mem_subspace_lattice]
    rfl
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, subspace_metric,
        subspace_metric, HermitianMetric.subspace_realCore_inner, subspace_metric,
        HermitianMetric.subspace_realCore_inner, HermitianMetric.subspace_realCore_inner]
      rw [placeFiberEquiv_comp_eq_map _ e S.subtype (Submodule.inclusion h) hcomp' x,
        placeFiberEquiv_comp_eq_map _ e S.subtype (Submodule.inclusion h) hcomp' y,
        placeFiberMap_comp_eq _ U₂.subtype (Submodule.inclusion h) U₁.subtype hincl x,
        placeFiberMap_comp_eq _ U₂.subtype (Submodule.inclusion h) U₁.subtype hincl y]
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, subspace_metric,
        subspace_metric, HermitianMetric.subspace_complexCore_inner, subspace_metric,
        HermitianMetric.subspace_complexCore_inner, HermitianMetric.subspace_complexCore_inner]
      rw [placeFiberEquiv_comp_eq_map _ e S.subtype (Submodule.inclusion h) hcomp' x,
        placeFiberEquiv_comp_eq_map _ e S.subtype (Submodule.inclusion h) hcomp' y,
        placeFiberMap_comp_eq _ U₂.subtype (Submodule.inclusion h) U₁.subtype hincl x,
        placeFiberMap_comp_eq _ U₂.subtype (Submodule.inclusion h) U₁.subtype hincl y]

private lemma arakelovDeg_subspace_comap (E : HermitianLattice K V) {U₁ U₂ : Submodule K V}
    (h : U₁ ≤ U₂) :
    ((E.subspace U₂).subspace (U₁.comap U₂.subtype)).arakelovDeg = (E.subspace U₁).arakelovDeg := by
  rw [← arakelovDeg_comapEquiv _ (submoduleEquivComap h), subspace_subspace_comapEquiv]

private lemma rank_subspace_comap (E : HermitianLattice K V) {U₁ U₂ : Submodule K V}
    (h : U₁ ≤ U₂) :
    ((E.subspace U₂).subspace (U₁.comap U₂.subtype)).rank = (E.subspace U₁).rank := by
  rw [← rank_comapEquiv _ (submoduleEquivComap h), subspace_subspace_comapEquiv]

/-- The Arakelov subspace degree functional `U ↦ (E.subspace U).arakelovDeg` attached to an
adelic Hermitian lattice `E`. -/
noncomputable def subspaceDegree (E : HermitianLattice K V) : Submodule K V → ℝ :=
  fun U ↦ (E.subspace U).arakelovDeg

/-- Definitional unfolding of `HermitianLattice.subspaceDegree`. -/
theorem subspaceDegree_def (E : HermitianLattice K V) (U : Submodule K V) :
    E.subspaceDegree U = (E.subspace U).arakelovDeg := by
  unfold subspaceDegree; rfl

/-- The subspace degree of the zero subspace `⊥` is `0`. -/
@[simp]
theorem subspaceDegree_bot (E : HermitianLattice K V) :
    E.subspaceDegree ⊥ = 0 := by
  rw [subspaceDegree_def]
  exact (E.subspace ⊥).arakelovDeg_of_rank_zero (by rw [rank_def, finrank_bot])

/-- The subspace degree of the ambient space `⊤` equals `E.arakelovDeg`. -/
@[simp]
theorem subspaceDegree_top (E : HermitianLattice K V) :
    E.subspaceDegree ⊤ = E.arakelovDeg := by
  rw [subspaceDegree_def, E.subspace_eq_comapEquiv_of_eq_top rfl, arakelovDeg_comapEquiv]

/-- The Arakelov slope of `U` with respect to `E.subspaceDegree` equals `(E.subspace U).muHat`. -/
@[simp]
theorem arakelovSlope_subspaceDegree (E : HermitianLattice K V) (U : Submodule K V) :
    Submodule.arakelovSlope E.subspaceDegree U = (E.subspace U).muHat := by
  rw [Submodule.arakelovSlope_def, subspaceDegree_def, muHat_def, rank_def]

/-- `(E.subspace ⊤).muHat` equals `E.muHat`. -/
@[simp]
theorem muHat_subspace_top (E : HermitianLattice K V) :
    (E.subspace ⊤).muHat = E.muHat := by
  rw [E.subspace_eq_comapEquiv_of_eq_top rfl, muHat_comapEquiv]

/-- The Arakelov slope of `⊤` with respect to `E.subspaceDegree` equals `E.muHat`. -/
theorem arakelovSlope_subspaceDegree_top (E : HermitianLattice K V) :
    Submodule.arakelovSlope E.subspaceDegree ⊤ = E.muHat := by
  rw [arakelovSlope_subspaceDegree, muHat_subspace_top]

end SubspaceDegree

section Supermodularity

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private noncomputable def secondIsoQuotientEquiv (U W : Submodule K V) :
    (↥U ⧸ (U ⊓ W).comap U.subtype) ≃ₗ[K] (↥(U ⊔ W) ⧸ W.comap (U ⊔ W).subtype) :=
  (Submodule.quotEquivOfEq ((U ⊓ W).comap U.subtype) (U.comap U.subtype ⊓ W.comap U.subtype)
    (Submodule.comap_inf U W U.subtype)).trans (LinearMap.quotientInfEquivSupQuotient U W)

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma secondIsoQuotientEquiv_apply_mk (U W : Submodule K V) (u : U) :
    secondIsoQuotientEquiv U W (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (Submodule.inclusion le_sup_left u) := by
  dsimp only [secondIsoQuotientEquiv]
  rw [LinearEquiv.trans_apply]
  change LinearMap.quotientInfEquivSupQuotient U W (Submodule.Quotient.mk u) = _
  rw [LinearMap.quotientInfEquivSupQuotient_apply_mk]

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma secondIsoQuotientEquiv_comp_mkQ (U W : Submodule K V) :
    (secondIsoQuotientEquiv U W).toLinearMap.comp ((U ⊓ W).comap U.subtype).mkQ =
      (W.comap (U ⊔ W).subtype).mkQ.comp (Submodule.inclusion le_sup_left) := by
  ext u
  exact secondIsoQuotientEquiv_apply_mk U W u

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma placeFiberEquiv_apply_eq_map {𝕜 A B : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) (x : PlaceFiber φ A) :
    placeFiberEquiv φ e x = placeFiberMap φ e.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [placeFiberEquiv_tmul, placeFiberMap_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma quotientRealEquiv_placeFiberMap_mkQ {W' : Type*} [AddCommGroup W'] [Module K W']
    (M : HermitianMetric K W') (S : Submodule K W') (w : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) W') :
    HermitianMetric.quotientRealEquiv M S w
        (placeFiberMap (w.1.embedding_of_isReal w.2) S.mkQ x) =
      Submodule.Quotient.mk (ArchRealFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [placeFiberMap_tmul, HermitianMetric.quotientRealEquiv_tmul_mk]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma quotientComplexEquiv_placeFiberMap_mkQ {W' : Type*} [AddCommGroup W'] [Module K W']
    (M : HermitianMetric K W') (S : Submodule K W') (w : {w : InfinitePlace K // w.IsComplex})
    (x : PlaceFiber w.1.embedding W') :
    HermitianMetric.quotientComplexEquiv M S w (placeFiberMap w.1.embedding S.mkQ x) =
      Submodule.Quotient.mk (ArchComplexFiber.of x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [placeFiberMap_tmul, HermitianMetric.quotientComplexEquiv_tmul_mk]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl

private lemma subspace_realCore_inner_eq (E : HermitianLattice K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal})
    (a b : PlaceFiber (w.1.embedding_of_isReal w.2) U) :
    ((E.subspace U).metric.realCore w).inner a b =
      (E.metric.realCore w).inner
        (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype a)
        (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype b) := by
  rw [subspace_metric, HermitianMetric.subspace_realCore_inner]

private lemma subspace_complexCore_inner_eq (E : HermitianLattice K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (a b : PlaceFiber w.1.embedding U) :
    ((E.subspace U).metric.complexCore w).inner a b =
      (E.metric.complexCore w).inner
        (placeFiberMap w.1.embedding U.subtype a)
        (placeFiberMap w.1.embedding U.subtype b) := by
  rw [subspace_metric, HermitianMetric.subspace_complexCore_inner]

private lemma subspaceDegree_supermodular (E : HermitianLattice K V) (U W : Submodule K V) :
    E.subspaceDegree U + E.subspaceDegree W ≤
      E.subspaceDegree (U ⊓ W) + E.subspaceDegree (U ⊔ W) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let S_U : Submodule K U := (U ⊓ W).comap U.subtype
  let S_UW : Submodule K ↥(U ⊔ W) := W.comap (U ⊔ W).subtype
  let φ := secondIsoQuotientEquiv U W
  let E₂ := (E.subspace U).quotient S_U
  let Q₁ := (E.subspace (U ⊔ W)).quotient S_UW
  let E₁ := Q₁.comapEquiv φ
  have hlat : E₂.lattice ≤ E₁.lattice := by
    intro q hq
    rw [mem_quotient_lattice] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, mem_quotient_lattice]
    refine ⟨Submodule.inclusion le_sup_left u, ?_, ?_⟩
    · rw [mem_subspace_lattice] at hu ⊢; exact hu
    · exact (secondIsoQuotientEquiv_apply_mk U W u).symm
  have hcomp_mkQ : φ.toLinearMap.comp S_U.mkQ = S_UW.mkQ.comp (Submodule.inclusion le_sup_left) :=
    secondIsoQuotientEquiv_comp_mkQ U W
  have hincl_sub : (U ⊔ W).subtype.comp (Submodule.inclusion (le_sup_left : U ≤ U ⊔ W)) =
      U.subtype := by
    ext u; rfl
  have hr_core : ∀ (w : {w : InfinitePlace K // w.IsReal})
      (z : PlaceFiber (w.1.embedding_of_isReal w.2) (↥U ⧸ S_U)),
      (E₁.metric.realCore w).inner z z ≤ (E₂.metric.realCore w).inner z z := by
    intro w z
    let φ_w := w.1.embedding_of_isReal w.2
    let M_U := (E.subspace U).metric
    let M_UW := (E.subspace (U ⊔ W)).metric
    let Sr₂ := HermitianMetric.quotientRealSub M_U S_U w
    let Sr₁ := HermitianMetric.quotientRealSub M_UW S_UW w
    have _ : CompleteSpace Sr₂ := FiniteDimensional.completeSpace ℝ _
    have _ : CompleteSpace Sr₁ := FiniteDimensional.completeSpace ℝ _
    let v₂ := Sr₂.quotientEquivOrthogonal (HermitianMetric.quotientRealEquiv M_U S_U w z)
    let x₀ : ArchRealFiber M_U w := v₂.1
    have hE2 : (E₂.metric.realCore w).inner z z = ‖x₀‖ ^ 2 := by
      rw [quotient_metric, HermitianMetric.quotient_realCore_inner]
      change inner ℝ v₂ v₂ = ‖x₀‖ ^ 2
      rw [real_inner_self_eq_norm_sq]; rfl
    have hmk_x₀ : Submodule.Quotient.mk (p := Sr₂) x₀ =
        HermitianMetric.quotientRealEquiv M_U S_U w z := by
      have hsym := Sr₂.quotientEquivOrthogonal_symm_eq_mk x₀ v₂.2
      change Sr₂.quotientEquivOrthogonal.symm v₂ = _ at hsym
      rw [← hsym, LinearIsometryEquiv.symm_apply_apply]
    have hx₀_mkQ : placeFiberMap φ_w S_U.mkQ x₀.val = z := by
      apply (HermitianMetric.quotientRealEquiv M_U S_U w).injective
      exact (quotientRealEquiv_placeFiberMap_mkQ M_U S_U w x₀.val).trans hmk_x₀
    let x₁ : ArchRealFiber M_UW w :=
      ArchRealFiber.of (placeFiberMap φ_w (Submodule.inclusion le_sup_left) x₀.val)
    have hx₁_norm : ‖x₁‖ ^ 2 = ‖x₀‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
      change ((E.subspace (U ⊔ W)).metric.realCore w).inner x₁.val x₁.val =
        ((E.subspace U).metric.realCore w).inner x₀.val x₀.val
      rw [subspace_realCore_inner_eq, subspace_realCore_inner_eq,
        placeFiberMap_comp_eq _ (U ⊔ W).subtype (Submodule.inclusion le_sup_left)
          U.subtype hincl_sub x₀.val]
    have hq₁ : HermitianMetric.quotientRealEquiv M_UW S_UW w (placeFiberEquiv φ_w φ z) =
        Submodule.Quotient.mk (p := Sr₁) x₁ := by
      rw [← hx₀_mkQ, placeFiberEquiv_apply_eq_map φ_w φ (placeFiberMap φ_w S_U.mkQ x₀.val),
        placeFiberMap_comp_eq _ φ.toLinearMap S_U.mkQ
          (S_UW.mkQ.comp (Submodule.inclusion le_sup_left)) hcomp_mkQ x₀.val,
        ← placeFiberMap_comp_eq _ S_UW.mkQ (Submodule.inclusion le_sup_left)
          (S_UW.mkQ.comp (Submodule.inclusion le_sup_left)) rfl x₀.val,
        quotientRealEquiv_placeFiberMap_mkQ]
    have hq₁_orth : Submodule.Quotient.mk (p := Sr₁) x₁ =
        Submodule.Quotient.mk (p := Sr₁) (x₁ - Sr₁.starProjection x₁) :=
      (Submodule.Quotient.eq Sr₁).mpr (by simp)
    rw [hE2, comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, quotient_metric,
      HermitianMetric.quotient_realCore_inner, hq₁, hq₁_orth]
    dsimp only
    rw [Submodule.quotientEquivOrthogonal_mk _ _ (Sr₁.sub_starProjection_mem_orthogonal x₁),
      real_inner_self_eq_norm_sq]
    change ‖x₁ - Sr₁.starProjection x₁‖ ^ 2 ≤ ‖x₀‖ ^ 2
    rw [← hx₁_norm, ← Submodule.starProjection_orthogonal_val,
      Submodule.norm_sq_eq_add_norm_sq_starProjection x₁ Sr₁]
    linarith [sq_nonneg ‖Sr₁.starProjection x₁‖]
  have hc_core : ∀ (w : {w : InfinitePlace K // w.IsComplex})
      (z : PlaceFiber w.1.embedding (↥U ⧸ S_U)),
      RCLike.re ((E₁.metric.complexCore w).inner z z) ≤
        RCLike.re ((E₂.metric.complexCore w).inner z z) := by
    intro w z
    let φ_w := w.1.embedding
    let M_U := (E.subspace U).metric
    let M_UW := (E.subspace (U ⊔ W)).metric
    let Sc₂ := HermitianMetric.quotientComplexSub M_U S_U w
    let Sc₁ := HermitianMetric.quotientComplexSub M_UW S_UW w
    have _ : CompleteSpace Sc₂ := FiniteDimensional.completeSpace ℂ _
    have _ : CompleteSpace Sc₁ := FiniteDimensional.completeSpace ℂ _
    let v₂ := Sc₂.quotientEquivOrthogonal (HermitianMetric.quotientComplexEquiv M_U S_U w z)
    let x₀ : ArchComplexFiber M_U w := v₂.1
    have hE2 : RCLike.re ((E₂.metric.complexCore w).inner z z) = ‖x₀‖ ^ 2 := by
      rw [quotient_metric, HermitianMetric.quotient_complexCore_inner]
      change RCLike.re (inner ℂ v₂ v₂) = ‖x₀‖ ^ 2
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
    have hmk_x₀ : Submodule.Quotient.mk (p := Sc₂) x₀ =
        HermitianMetric.quotientComplexEquiv M_U S_U w z := by
      have hsym := Sc₂.quotientEquivOrthogonal_symm_eq_mk x₀ v₂.2
      change Sc₂.quotientEquivOrthogonal.symm v₂ = _ at hsym
      rw [← hsym, LinearIsometryEquiv.symm_apply_apply]
    have hx₀_mkQ : placeFiberMap φ_w S_U.mkQ x₀.val = z := by
      apply (HermitianMetric.quotientComplexEquiv M_U S_U w).injective
      exact (quotientComplexEquiv_placeFiberMap_mkQ M_U S_U w x₀.val).trans hmk_x₀
    let x₁ : ArchComplexFiber M_UW w :=
      ArchComplexFiber.of (placeFiberMap φ_w (Submodule.inclusion le_sup_left) x₀.val)
    have hx₁_norm : ‖x₁‖ ^ 2 = ‖x₀‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
      change RCLike.re (((E.subspace (U ⊔ W)).metric.complexCore w).inner x₁.val x₁.val) =
        RCLike.re (((E.subspace U).metric.complexCore w).inner x₀.val x₀.val)
      rw [subspace_complexCore_inner_eq, subspace_complexCore_inner_eq,
        placeFiberMap_comp_eq _ (U ⊔ W).subtype (Submodule.inclusion le_sup_left)
          U.subtype hincl_sub x₀.val]
    have hq₁ : HermitianMetric.quotientComplexEquiv M_UW S_UW w (placeFiberEquiv φ_w φ z) =
        Submodule.Quotient.mk (p := Sc₁) x₁ := by
      rw [← hx₀_mkQ, placeFiberEquiv_apply_eq_map φ_w φ (placeFiberMap φ_w S_U.mkQ x₀.val),
        placeFiberMap_comp_eq _ φ.toLinearMap S_U.mkQ
          (S_UW.mkQ.comp (Submodule.inclusion le_sup_left)) hcomp_mkQ x₀.val,
        ← placeFiberMap_comp_eq _ S_UW.mkQ (Submodule.inclusion le_sup_left)
          (S_UW.mkQ.comp (Submodule.inclusion le_sup_left)) rfl x₀.val,
        quotientComplexEquiv_placeFiberMap_mkQ]
    have hq₁_orth : Submodule.Quotient.mk (p := Sc₁) x₁ =
        Submodule.Quotient.mk (p := Sc₁) (x₁ - Sc₁.starProjection x₁) :=
      (Submodule.Quotient.eq Sc₁).mpr (by simp)
    rw [hE2, comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, quotient_metric,
      HermitianMetric.quotient_complexCore_inner, hq₁, hq₁_orth]
    dsimp only
    rw [Submodule.quotientEquivOrthogonal_mk _ _ (Sc₁.sub_starProjection_mem_orthogonal x₁),
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    change ‖x₁ - Sc₁.starProjection x₁‖ ^ 2 ≤ ‖x₀‖ ^ 2
    rw [← hx₁_norm, ← Submodule.starProjection_orthogonal_val,
      Submodule.norm_sq_eq_add_norm_sq_starProjection x₁ Sc₁]
    linarith [sq_nonneg ‖Sc₁.starProjection x₁‖]
  have hcov_le : Q₁.covolume ≤ E₂.covolume := by
    simpa only [E₁, covolume_comapEquiv] using covolume_le_of_core_le hlat hr_core hc_core
  have hrk_eq : E₂.rank = Q₁.rank := by
    rw [rank_def, rank_def, φ.finrank_eq]
  have hdeg_le : E₂.arakelovDeg ≤ Q₁.arakelovDeg := by
    rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, hrk_eq]
    have hlog := Real.log_le_log Q₁.covolume_pos hcov_le
    linarith
  have hadd_U := (E.subspace U).arakelovDeg_add S_U
  rw [E.arakelovDeg_subspace_comap (inf_le_left : U ⊓ W ≤ U)] at hadd_U
  have hadd_UW := (E.subspace (U ⊔ W)).arakelovDeg_add S_UW
  rw [E.arakelovDeg_subspace_comap (le_sup_right : W ≤ U ⊔ W)] at hadd_UW
  rw [subspaceDegree_def, subspaceDegree_def, subspaceDegree_def, subspaceDegree_def]
  linarith

end Supermodularity

section ExteriorFiniteness

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma extPower_placeNorm_ιMulti_of_isReal {W : Type*} [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (E : HermitianLattice K W) (n : ℕ)
    {w : InfinitePlace K} (hw : w.IsReal) (v : Fin n → W) :
    (E.exteriorPower n).placeNorm w (_root_.exteriorPower.ιMulti K n v) ^ 2 =
      (Matrix.gram ℝ (fun i ↦
        ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v i))).det := by
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice E.lattice
  rw [placeNorm_of_isReal _ hw, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
    ArchRealFiber.inner_of_eq, exteriorPower_metric, HermitianMetric.exteriorPower_realCore_inner,
    placeFiberExteriorPower_tmul_ιMulti, ScalarLift.val_one, one_smul,
    LinearEquiv.exteriorPower_apply_ιMulti]
  simp only [Function.comp_def, ArchRealFiber.linearEquiv_symm_apply]
  rw [_root_.exteriorPower.inner_ιMulti_self]

private lemma extPower_placeNorm_ιMulti_of_isComplex {W : Type*} [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (E : HermitianLattice K W) (n : ℕ)
    {w : InfinitePlace K} (hw : w.IsComplex) (v : Fin n → W) :
    (E.exteriorPower n).placeNorm w (_root_.exteriorPower.ιMulti K n v) ^ 2 =
      RCLike.re (Matrix.gram ℂ (fun i ↦
        ArchComplexFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v i))).det := by
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice E.lattice
  rw [placeNorm_of_isComplex _ hw, norm_sq_eq_re_inner (𝕜 := ℂ),
    ArchComplexFiber.inner_of_eq, exteriorPower_metric,
    HermitianMetric.exteriorPower_complexCore_inner, placeFiberExteriorPower_tmul_ιMulti,
    ScalarLift.val_one, one_smul, LinearEquiv.exteriorPower_apply_ιMulti]
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), _root_.exteriorPower.norm_ιMulti_sq_complex]
  simp only [RCLike.re_to_complex]
  congr 2; ext i j
  simp only [Matrix.gram_apply, Function.comp_apply]
  rw [ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_symm_apply]

private lemma exteriorPower_subspace_placeNorm_ιMulti (E : HermitianLattice K V)
    (U : Submodule K V) (k : ℕ) (w : InfinitePlace K) (v : Fin k → U) :
    (E.exteriorPower k).placeNorm w (_root_.exteriorPower.ιMulti K k (fun i ↦ (v i : V))) =
      ((E.subspace U).exteriorPower k).placeNorm w (_root_.exteriorPower.ιMulti K k v) := by
  refine (sq_eq_sq₀ (placeNorm_nonneg _ _ _) (placeNorm_nonneg _ _ _)).mp ?_
  by_cases hw : w.IsReal
  · rw [extPower_placeNorm_ιMulti_of_isReal E k hw,
      extPower_placeNorm_ιMulti_of_isReal (E.subspace U) k hw]
    congr 1; ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, ArchRealFiber.inner_of_eq,
      ArchRealFiber.inner_of_eq, subspace_metric, HermitianMetric.subspace_realCore_inner,
      placeFiberMap_tmul, placeFiberMap_tmul, Submodule.subtype_apply, Submodule.subtype_apply]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [extPower_placeNorm_ιMulti_of_isComplex E k hc,
      extPower_placeNorm_ιMulti_of_isComplex (E.subspace U) k hc]
    congr 2; ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, ArchComplexFiber.inner_of_eq,
      ArchComplexFiber.inner_of_eq, subspace_metric, HermitianMetric.subspace_complexCore_inner,
      placeFiberMap_tmul, placeFiberMap_tmul, Submodule.subtype_apply, Submodule.subtype_apply]

private lemma exteriorPower_subspace_rank_deg (E : HermitianLattice K V) (U : Submodule K V)
    {k : ℕ} (hk : Module.finrank K U = k) :
    ((E.subspace U).exteriorPower k).rank = 1 ∧
      ((E.subspace U).exteriorPower k).arakelovDeg = (E.subspace U).arakelovDeg := by
  subst hk
  exact ⟨detBundle_def (E.subspace U) ▸ (E.subspace U).rank_detBundle,
    detBundle_def (E.subspace U) ▸ (E.subspace U).arakelovDeg_detBundle⟩

private lemma exteriorPower_map_subtype_mem_lattice (E : HermitianLattice K V)
    (U : Submodule K V) (k : ℕ) {η : ⋀[K]^k U}
    (hη : η ∈ ((E.subspace U).exteriorPower k).lattice) :
    _root_.exteriorPower.map k U.subtype η ∈ (E.exteriorPower k).lattice := by
  rw [exteriorPower_lattice, exteriorPowerLattice_def] at hη
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [_root_.exteriorPower.map_apply_ιMulti]
    exact E.ιMulti_mem_exteriorPower_lattice fun i ↦ (E.mem_subspace_lattice U (v i)).mp (hv i)
  | zero => rw [map_zero]; exact (E.exteriorPower k).lattice.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (E.exteriorPower k).lattice.add_mem ha hb
  | smul r _ _ ha =>
    rw [← algebraMap_smul K r _, map_smul, algebraMap_smul]
    exact (E.exteriorPower k).lattice.smul_mem r ha

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma exteriorPower_map_subtype_injective (U : Submodule K V) (k : ℕ) :
    Function.Injective (_root_.exteriorPower.map k U.subtype) := by
  obtain ⟨g, hg⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  refine Function.LeftInverse.injective (g := _root_.exteriorPower.map k g) fun x ↦ ?_
  change (_root_.exteriorPower.map k g).comp (_root_.exteriorPower.map k U.subtype) x = x
  rw [← _root_.exteriorPower.map_comp, hg, _root_.exteriorPower.map_id, LinearMap.id_apply]

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma exists_proj_vanishing_at (U₁ : Submodule K V) {v₂ : V} (hv₂ : v₂ ∉ U₁) :
    ∃ p : V →ₗ[K] U₁, p.comp U₁.subtype = LinearMap.id ∧ p v₂ = 0 := by
  let W₀ : Submodule K V := U₁ ⊔ (K ∙ v₂)
  obtain ⟨T₀, hWT₀⟩ := Submodule.exists_isCompl W₀
  let C : Submodule K V := (K ∙ v₂) ⊔ T₀
  have hdisj_U₁_v₂ : Disjoint U₁ (K ∙ v₂) :=
    Submodule.disjoint_span_singleton.mpr fun hmem ↦ (hv₂ hmem).elim
  have hcompl : IsCompl U₁ C := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxU hxC ↦ ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨y, hy_v₂, t, ht_T₀, hxy⟩ := Submodule.mem_sup.mp hxC
      have ht_W₀ : t ∈ W₀ := by
        have hsub : t = x - y := eq_sub_of_add_eq' hxy
        rw [hsub]
        exact W₀.sub_mem (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hy_v₂)
      have ht0 : t = 0 := hWT₀.disjoint.le_bot ⟨ht_W₀, ht_T₀⟩
      have hxy' : x = y := by rw [← hxy, ht0, add_zero]
      exact hdisj_U₁_v₂.le_bot ⟨hxU, hxy' ▸ hy_v₂⟩
    · change U₁ ⊔ ((K ∙ v₂) ⊔ T₀) = ⊤
      rw [← sup_assoc]
      exact hWT₀.codisjoint.eq_top
  let e := U₁.prodEquivOfIsCompl C hcompl
  let p : V →ₗ[K] U₁ := (LinearMap.fst K U₁ C).comp e.symm.toLinearMap
  refine ⟨p, ?_, ?_⟩
  · ext u
    have hu : (u : V) = e (u, 0) := by simp [e]
    calc (p (u : V) : V)
        = (LinearMap.fst K U₁ C (e.symm (e (u, 0))) : V) := by
          change (LinearMap.fst K U₁ C (e.symm (u : V)) : V) = _
          rw [hu]
      _ = (u : V) := by rw [e.symm_apply_apply]; rfl
  · change LinearMap.fst K U₁ C (e.symm v₂) = 0
    have hvC : v₂ ∈ C := Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₂)
    have hv : v₂ = e (0, ⟨v₂, hvC⟩) := by simp [e]
    rw [hv, e.symm_apply_apply]; rfl

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma subspace_unique_of_exteriorPower_eq [FiniteDimensional K V]
    {k : ℕ} {U₁ U₂ : Submodule K V} (hk₁ : Module.finrank K U₁ = k)
    (hk₂ : Module.finrank K U₂ = k) {η₁ : ⋀[K]^k U₁} {η₂ : ⋀[K]^k U₂}
    (hω : _root_.exteriorPower.map k U₁.subtype η₁ = _root_.exteriorPower.map k U₂.subtype η₂)
    (hω_ne : _root_.exteriorPower.map k U₁.subtype η₁ ≠ 0) :
    U₁ = U₂ := by
  have hle : U₂ ≤ U₁ := by
    by_contra hnot
    change ¬ ∀ x, x ∈ U₂ → x ∈ U₁ at hnot
    push Not at hnot
    obtain ⟨v₂, hv₂_in, hv₂_not⟩ := hnot
    obtain ⟨p, hp_id, hp_v₂⟩ := exists_proj_vanishing_at U₁ hv₂_not
    have h1 : _root_.exteriorPower.map k p (_root_.exteriorPower.map k U₁.subtype η₁) = η₁ := by
      rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp, hp_id,
        _root_.exteriorPower.map_id, LinearMap.id_apply]
    have hη₁_ne : η₁ ≠ 0 := fun h0 ↦ hω_ne (by rw [h0, map_zero])
    let q : U₂ →ₗ[K] U₁ := p.comp U₂.subtype
    have hker_ne : LinearMap.ker q ≠ ⊥ := by
      intro hbot
      have hv_ker : (⟨v₂, hv₂_in⟩ : U₂) ∈ LinearMap.ker q := by
        change p v₂ = 0; exact hp_v₂
      rw [hbot, Submodule.mem_bot] at hv_ker
      have hv_eq : v₂ = 0 := congrArg Subtype.val hv_ker
      exact hv₂_not (hv_eq.symm ▸ U₁.zero_mem)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker q) :=
      Submodule.one_le_finrank_iff.mpr hker_ne
    have hrk_add := LinearMap.finrank_range_add_finrank_ker q
    have hrk_lt : Module.finrank K (LinearMap.range q) < k := by rw [hk₂] at hrk_add; omega
    have hq_fact : q = (LinearMap.range q).subtype.comp q.rangeRestrict := by ext; rfl
    have h2 : _root_.exteriorPower.map k p (_root_.exteriorPower.map k U₂.subtype η₂) = 0 := by
      rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
      change _root_.exteriorPower.map k q η₂ = 0
      rw [hq_fact, _root_.exteriorPower.map_comp, LinearMap.comp_apply]
      have hz := _root_.exteriorPower.eq_zero_of_finrank_lt k hrk_lt
        (_root_.exteriorPower.map k q.rangeRestrict η₂)
      rw [hz, map_zero]
    rw [hω, h2] at h1
    exact hη₁_ne h1.symm
  exact (Submodule.eq_of_le_of_finrank_eq hle (hk₂.trans hk₁.symm)).symm

private lemma subspaceDegree_finite_ge (E : HermitianLattice K V) (c : ℝ) :
    {U : Submodule K V | c ≤ E.subspaceDegree U}.Finite := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hcover : {U : Submodule K V | c ≤ E.subspaceDegree U} ⊆
      ⋃ k ∈ Finset.range (E.rank + 1),
        {U : Submodule K V | Module.finrank K U = k ∧ c ≤ E.subspaceDegree U} := by
    intro U hU
    refine Set.mem_biUnion (Finset.mem_range.mpr ?_) ⟨rfl, hU⟩
    exact Nat.lt_succ_of_le (E.rank_def ▸ Submodule.finrank_le U)
  refine ((Finset.finite_toSet (Finset.range (E.rank + 1))).biUnion fun k _ ↦ ?_).subset hcover
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine (Set.finite_singleton (⊥ : Submodule K V)).subset fun U ⟨hk0, _⟩ ↦ ?_
    exact Submodule.finrank_eq_zero.mp hk0
  · let F := E.exteriorPower k
    let d : ℝ := Module.finrank ℚ K
    let B : ℝ := d * Real.exp (-2 * c / d) * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / d)
    have hB_nn : 0 ≤ B := by positivity
    let R : ℝ := Real.sqrt B
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg B
    let S : Set F.lattice := F.smallSections R
    have hS_fin : S.Finite := F.finite_smallSections R
    have hU_exists : ∀ U ∈ {U : Submodule K V | Module.finrank K U = k ∧ c ≤ E.subspaceDegree U},
        ∃ x : F.lattice, x ∈ S ∧ ∃ η : ⋀[K]^k U,
          _root_.exteriorPower.map k U.subtype η = (x : ⋀[K]^k V) ∧
            (x : ⋀[K]^k V) ≠ 0 := by
      intro U ⟨hkU, hcU⟩
      obtain ⟨hrk1, hdeg_eq⟩ := exteriorPower_subspace_rank_deg E U hkU
      obtain ⟨η, hη_lat, hη_ne, hη_sq⟩ :=
        ((E.subspace U).exteriorPower k).exists_nonzero_mem_lattice_globalNormSq_le_arakelovDeg
          (by omega)
      have hμ_ge : c ≤ ((E.subspace U).exteriorPower k).muHat := by
        rw [muHat_def, hrk1, Nat.cast_one, div_one, hdeg_eq]
        rwa [subspaceDegree_def] at hcU
      have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
      have hexp_le : Real.exp (-2 * ((E.subspace U).exteriorPower k).muHat / d) ≤
          Real.exp (-2 * c / d) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff_of_pos_right hd_pos]; linarith
      have hη_B : ((E.subspace U).exteriorPower k).globalNormSq η ≤ B := by
        refine hη_sq.trans ?_
        rw [hrk1, mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)) (by positivity)
      let b_U := Module.finBasisOfFinrankEq K U hkU
      obtain ⟨c', hc'⟩ := b_U.exists_smul_ιMulti_eq η
      have hnorm_eq : ∀ w : InfinitePlace K,
          F.placeNorm w (_root_.exteriorPower.map k U.subtype η) =
            ((E.subspace U).exteriorPower k).placeNorm w η := fun w ↦ by
        rw [← hc', map_smul, placeNorm_smul, placeNorm_smul, _root_.exteriorPower.map_apply_ιMulti]
        simp only [Function.comp_def, Submodule.subtype_apply]
        rw [exteriorPower_subspace_placeNorm_ιMulti]
      have hgsq_eq : F.globalNormSq (_root_.exteriorPower.map k U.subtype η) =
          ((E.subspace U).exteriorPower k).globalNormSq η := by
        rw [globalNormSq_def, globalNormSq_def]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [hnorm_eq w]
      have hmem_F := exteriorPower_map_subtype_mem_lattice E U k hη_lat
      have hne_F : _root_.exteriorPower.map k U.subtype η ≠ 0 := fun h0 ↦
        hη_ne ((exteriorPower_map_subtype_injective U k) (h0.trans (map_zero _).symm))
      have hmem_S : (⟨_root_.exteriorPower.map k U.subtype η, hmem_F⟩ : F.lattice) ∈ S := by
        rw [mem_smallSections]
        intro w
        have hw_sq : F.placeNorm w (_root_.exteriorPower.map k U.subtype η) ^ 2 ≤ B := by
          have hmult : (1 : ℝ) ≤ (w.mult : ℝ) := by exact_mod_cast w.mult_pos
          have hterm : F.placeNorm w (_root_.exteriorPower.map k U.subtype η) ^ 2 ≤
              (w.mult : ℝ) * F.placeNorm w (_root_.exteriorPower.map k U.subtype η) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hmult
          have hsum : (w.mult : ℝ) * F.placeNorm w (_root_.exteriorPower.map k U.subtype η) ^ 2 ≤
              F.globalNormSq (_root_.exteriorPower.map k U.subtype η) := by
            rw [globalNormSq_def]
            exact Finset.single_le_sum
              (f := fun u : InfinitePlace K ↦
                (u.mult : ℝ) * F.placeNorm u (_root_.exteriorPower.map k U.subtype η) ^ 2)
              (fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ w)
          exact (hterm.trans hsum).trans (hgsq_eq ▸ hη_B)
        exact Real.le_sqrt_of_sq_le hw_sq
      exact ⟨⟨_root_.exteriorPower.map k U.subtype η, hmem_F⟩, hmem_S, η, rfl, hne_F⟩
    let img : Set (⋀[K]^k V) := (fun x : F.lattice ↦ (x : ⋀[K]^k V)) '' S
    have himg_fin : img.Finite := hS_fin.image _
    refine Set.Finite.of_finite_image (f := fun U : Submodule K V ↦
        if hU : Module.finrank K U = k ∧ c ≤ E.subspaceDegree U then
          ((Classical.choose (hU_exists U hU) : F.lattice) : ⋀[K]^k V)
        else 0) ?_ ?_
    · refine himg_fin.subset ?_
      rintro _ ⟨U, hU, rfl⟩
      dsimp only
      split_ifs with h
      · exact ⟨Classical.choose (hU_exists U hU), (Classical.choose_spec (hU_exists U hU)).1, rfl⟩
      · exact absurd hU h
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      split_ifs at heq with h₁ h₂
      · obtain ⟨_, η₁, hη₁_eq, hη₁_ne⟩ := Classical.choose_spec (hU_exists U₁ hU₁)
        obtain ⟨_, η₂, hη₂_eq, _⟩ := Classical.choose_spec (hU_exists U₂ hU₂)
        have hω : _root_.exteriorPower.map k U₁.subtype η₁ =
            _root_.exteriorPower.map k U₂.subtype η₂ := hη₁_eq.trans (heq.trans hη₂_eq.symm)
        exact subspace_unique_of_exteriorPower_eq hU₁.1 hU₂.1 hω (hη₁_eq ▸ hη₁_ne)
      · exact absurd hU₂ h₂
      · exact absurd hU₁ h₁
      · exact absurd hU₁ h₁

/-- Canonical `Submodule.IsArakelovDegree` instance for the subspace degree functional
`E.subspaceDegree`. -/
instance instIsArakelovDegreeSubspaceDegree (E : HermitianLattice K V) :
    Submodule.IsArakelovDegree E.subspaceDegree where
  map_bot := E.subspaceDegree_bot
  supermodular := E.subspaceDegree_supermodular
  finite_ge := E.subspaceDegree_finite_ge

end ExteriorFiniteness

section HarderNarasimhanAPI

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma finrank_pos_of_rank_pos (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    0 < Module.finrank K V := E.rank_def ▸ hrk

private lemma top_ne_bot_of_rank_pos (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    (⊤ : Submodule K V) ≠ ⊥ := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial V := Module.finrank_pos_iff.mp (E.rank_def ▸ hrk)
  exact top_ne_bot

private lemma rank_pos_iff_top_ne_bot (E : HermitianLattice K V) :
    0 < E.rank ↔ (⊤ : Submodule K V) ≠ ⊥ := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  constructor
  · exact E.top_ne_bot_of_rank_pos
  · intro htop
    have _ : Nontrivial (⊤ : Submodule K V) := Submodule.nontrivial_iff_ne_bot.mpr htop
    rw [rank_def, ← finrank_top K V]; exact Module.finrank_pos

/-- The canonical Harder–Narasimhan filtration of `V` with respect to `E.subspaceDegree`. -/
noncomputable def hnFiltration (E : HermitianLattice K V) :
    Submodule.HarderNarasimhanFiltration E.subspaceDegree :=
  let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  Submodule.harderNarasimhanFiltration E.subspaceDegree

/-- Uniqueness of the Harder–Narasimhan filtration of `E`. -/
theorem hnFiltration_unique (E : HermitianLattice K V)
    (F : Submodule.HarderNarasimhanFiltration E.subspaceDegree) :
    F = E.hnFiltration :=
  let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  Submodule.harderNarasimhanFiltration_unique F E.hnFiltration

/-- Every positive-rank adelic Hermitian lattice has a Harder–Narasimhan filtration of positive
length. -/
theorem hnFiltration_length_pos (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    0 < E.hnFiltration.length := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial V := Module.finrank_pos_iff.mp (E.rank_def ▸ hrk)
  exact E.hnFiltration.length_pos

/-- The successive Harder–Narasimhan slopes of `E` strictly decrease. -/
theorem hnFiltration_strictAnti_slope (E : HermitianLattice K V) :
    StrictAnti E.hnFiltration.slope := by
  intro i j hij
  rw [Submodule.HarderNarasimhanFiltration.slope_def,
    Submodule.HarderNarasimhanFiltration.slope_def]
  exact E.hnFiltration.strictAnti_slope hij

/-- Slope-semistability of an adelic Hermitian lattice `E`. -/
def IsSemistable (E : HermitianLattice K V) : Prop :=
  Submodule.IsSlopeSemistable E.subspaceDegree ⊤

/-- Definitional unfolding of `HermitianLattice.IsSemistable`. -/
theorem isSemistable_def (E : HermitianLattice K V) :
    E.IsSemistable = Submodule.IsSlopeSemistable E.subspaceDegree ⊤ := by
  unfold IsSemistable; rfl

/-- Explicit characterization of slope-semistability in terms of sublattice slopes. -/
theorem isSemistable_iff (E : HermitianLattice K V) :
    E.IsSemistable ↔
      0 < E.rank ∧ ∀ U : Submodule K V, U ≠ ⊥ → (E.subspace U).muHat ≤ E.muHat := by
  rw [isSemistable_def, Submodule.isSlopeSemistable_iff, E.rank_pos_iff_top_ne_bot,
    arakelovSlope_subspaceDegree_top]
  simp only [arakelovSlope_subspaceDegree]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun U hU ↦ h2 U hU le_top⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun U hU _ ↦ h2 U hU⟩⟩

/-- Slope-stability of an adelic Hermitian lattice `E`. -/
def IsStable (E : HermitianLattice K V) : Prop :=
  Submodule.IsSlopeStable E.subspaceDegree ⊤

/-- Definitional unfolding of `HermitianLattice.IsStable`. -/
theorem isStable_def (E : HermitianLattice K V) :
    E.IsStable = Submodule.IsSlopeStable E.subspaceDegree ⊤ := by
  unfold IsStable; rfl

/-- Explicit characterization of slope-stability in terms of proper nonzero sublattices. -/
theorem isStable_iff (E : HermitianLattice K V) :
    E.IsStable ↔
      0 < E.rank ∧ ∀ U : Submodule K V, U ≠ ⊥ → U < ⊤ → (E.subspace U).muHat < E.muHat := by
  rw [isStable_def, Submodule.isSlopeStable_iff, E.rank_pos_iff_top_ne_bot,
    arakelovSlope_subspaceDegree_top]
  simp only [arakelovSlope_subspaceDegree]

/-- Every slope-stable adelic Hermitian lattice is slope-semistable. -/
theorem IsStable.isSemistable {E : HermitianLattice K V} (h : E.IsStable) : E.IsSemistable :=
  h.isSlopeSemistable

/-- The maximal slope $\widehat{\mu}_{\max}(\overline{E})$ among all nonzero sublattices of `E`. -/
noncomputable def muMax (E : HermitianLattice K V) : ℝ :=
  Submodule.maximalArakelovSlope E.subspaceDegree ⊤

/-- Definitional unfolding of `HermitianLattice.muMax`. -/
theorem muMax_def (E : HermitianLattice K V) :
    E.muMax = Submodule.maximalArakelovSlope E.subspaceDegree ⊤ := by
  unfold muMax; rfl

/-- Every nonzero sublattice of `E` has slope at most `E.muMax`. -/
theorem subspace_muHat_le_muMax (E : HermitianLattice K V) {U : Submodule K V} (hU : U ≠ ⊥) :
    (E.subspace U).muHat ≤ E.muMax := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [muMax_def, ← E.arakelovSlope_subspaceDegree U]
  exact Submodule.arakelovSlope_le_maximalArakelovSlope hU le_top

/-- When `0 < E.rank`, there exists a nonzero subspace `U ≤ V` attaining `E.muMax`. -/
theorem exists_subspace_muHat_eq_muMax (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ (E.subspace U).muHat = E.muMax := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨U, hU, _, hslope⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := E.subspaceDegree) (E.top_ne_bot_of_rank_pos hrk)
  exact ⟨U, hU, by simpa [E.arakelovSlope_subspaceDegree U, E.muMax_def] using hslope⟩

/-- The ambient slope `E.muHat` never exceeds `E.muMax`. -/
theorem muHat_le_muMax (E : HermitianLattice K V) : E.muHat ≤ E.muMax := by
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hbot : (⊤ : Submodule K V) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [finrank_top, ← E.rank_def, h0])
    have hemp : {U : Submodule K V | U ≠ ⊥ ∧ U ≤ ⊤} = ∅ := by
      ext U; simp [le_bot_iff.mp (hbot ▸ (le_top : U ≤ ⊤))]
    rw [E.muHat_of_rank_zero h0, muMax_def, Submodule.maximalArakelovSlope_def, hemp,
      Set.image_empty, Real.sSup_empty]
  · simpa [E.subspace_eq_comapEquiv_of_eq_top rfl, muHat_comapEquiv] using
      E.subspace_muHat_le_muMax (E.top_ne_bot_of_rank_pos hrk)

/-- When `0 < E.rank`, `E.muMax` equals the initial Harder–Narasimhan slope. -/
theorem muMax_eq_slope_zero (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    E.muMax = E.hnFiltration.slope ⟨0, E.hnFiltration_length_pos hrk⟩ := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial V := Module.finrank_pos_iff.mp (E.rank_def ▸ hrk)
  rw [muMax_def, E.hnFiltration.slope_zero_eq_maximalArakelovSlope]

/-- The minimal slope $\widehat{\mu}_{\min}(\overline{E})$ of the last Harder–Narasimhan
quotient (with totalized value `0` in rank `0`). -/
noncomputable def muMin (E : HermitianLattice K V) : ℝ :=
  if h : 0 < E.rank then
    E.hnFiltration.slope ⟨E.hnFiltration.length - 1,
      Nat.sub_lt (E.hnFiltration_length_pos h) zero_lt_one⟩
  else 0

/-- Characterization of `E.muMin` when `0 < E.rank`. -/
theorem muMin_def (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    E.muMin = E.hnFiltration.slope ⟨E.hnFiltration.length - 1,
      Nat.sub_lt (E.hnFiltration_length_pos hrk) zero_lt_one⟩ := by
  unfold muMin; split_ifs; rfl

/-- In rank `0`, `E.muMin = 0`. -/
@[simp]
theorem muMin_of_rank_zero (E : HermitianLattice K V) (h0 : E.rank = 0) : E.muMin = 0 := by
  unfold muMin
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

/-- The `i`-th successive Harder–Narasimhan quotient `(E.subspace E_{i+1}) / E_i`. -/
noncomputable def hnQuotient (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    HermitianLattice K
      (↥(E.hnFiltration.step i.succ) ⧸
        (E.hnFiltration.step i.castSucc).comap (E.hnFiltration.step i.succ).subtype) :=
  (E.subspace (E.hnFiltration.step i.succ)).quotient
    ((E.hnFiltration.step i.castSucc).comap (E.hnFiltration.step i.succ).subtype)

private lemma rank_hnQuotient (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    (E.hnQuotient i).rank + Module.finrank K (E.hnFiltration.step i.castSucc) =
      Module.finrank K (E.hnFiltration.step i.succ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let A := E.hnFiltration.step i.castSucc
  let B := E.hnFiltration.step i.succ
  have hAB : A ≤ B := (E.hnFiltration.strictMono i.castSucc_lt_succ).le
  have hadd := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
  have he : Module.finrank K (A.comap B.subtype) = Module.finrank K A :=
    (submoduleEquivComap hAB).symm.finrank_eq
  rw [he] at hadd
  simpa [hnQuotient, rank_def] using hadd

private lemma rank_hnQuotient_real (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    ((E.hnQuotient i).rank : ℝ) =
      (Module.finrank K (E.hnFiltration.step i.succ) : ℝ) -
        (Module.finrank K (E.hnFiltration.step i.castSucc) : ℝ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hAB_rk : Module.finrank K (E.hnFiltration.step i.castSucc) ≤
      Module.finrank K (E.hnFiltration.step i.succ) :=
    Submodule.finrank_mono (E.hnFiltration.strictMono i.castSucc_lt_succ).le
  rw [Nat.eq_sub_of_add_eq (E.rank_hnQuotient i), Nat.cast_sub hAB_rk]

private lemma rank_hnQuotient_pos (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    0 < (E.hnQuotient i).rank := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hlt : Module.finrank K (E.hnFiltration.step i.castSucc) <
      Module.finrank K (E.hnFiltration.step i.succ) :=
    Submodule.finrank_lt_finrank_of_lt (E.hnFiltration.strictMono i.castSucc_lt_succ)
  have hadd := E.rank_hnQuotient i
  omega

/-- The Arakelov degree of the `i`-th Harder–Narasimhan quotient equals the relative quotient
Arakelov degree of `E_{i+1} / E_i`. -/
theorem arakelovDeg_hnQuotient (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    (E.hnQuotient i).arakelovDeg =
      Submodule.quotientArakelovDegree E.subspaceDegree (E.hnFiltration.step i.castSucc)
        ((E.hnFiltration.step i.succ).map (E.hnFiltration.step i.castSucc).mkQ) := by
  let A := E.hnFiltration.step i.castSucc
  let B := E.hnFiltration.step i.succ
  have hAB : A ≤ B := (E.hnFiltration.strictMono i.castSucc_lt_succ).le
  have hadd := (E.subspace B).arakelovDeg_add (A.comap B.subtype)
  rw [E.arakelovDeg_subspace_comap hAB] at hadd
  rw [Submodule.quotientArakelovDegree_map_mkQ E.subspaceDegree hAB, subspaceDegree_def,
    subspaceDegree_def]
  dsimp only [hnQuotient] at *
  linarith

/-- The slope of the `i`-th Harder–Narasimhan quotient equals `E.hnFiltration.slope i`. -/
@[simp]
theorem muHat_hnQuotient (E : HermitianLattice K V) (i : Fin E.hnFiltration.length) :
    (E.hnQuotient i).muHat = E.hnFiltration.slope i := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hdeg := E.arakelovDeg_hnQuotient i
  have hAB : E.hnFiltration.step i.castSucc ≤ E.hnFiltration.step i.succ :=
    (E.hnFiltration.strictMono i.castSucc_lt_succ).le
  rw [Submodule.quotientArakelovDegree_map_mkQ E.subspaceDegree hAB] at hdeg
  rw [muHat_def, hdeg, E.rank_hnQuotient_real i, Submodule.HarderNarasimhanFiltration.slope_def,
    Submodule.quotientArakelovSlope_def]

private lemma sum_fin_succ_sub_castSucc_real : ∀ n (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by have := g 0; simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc_real n (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

/-- Rank additivity along the Harder–Narasimhan filtration. -/
theorem rank_eq_sum_hnFiltration (E : HermitianLattice K V) :
    E.rank = ∑ i : Fin E.hnFiltration.length, (E.hnQuotient i).rank := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hsum : (∑ i : Fin E.hnFiltration.length, ((E.hnQuotient i).rank : ℝ)) =
      (E.rank : ℝ) := by
    simp_rw [E.rank_hnQuotient_real]
    rw [sum_fin_succ_sub_castSucc_real _
        (fun k ↦ (Module.finrank K (E.hnFiltration.step k) : ℝ)),
      E.hnFiltration.step_last, E.hnFiltration.step_zero, finrank_top, finrank_bot, Nat.cast_zero,
      sub_zero, rank_def]
  exact_mod_cast hsum.symm

/-- Arakelov degree additivity along the Harder–Narasimhan filtration. -/
theorem arakelovDeg_eq_sum_hnFiltration (E : HermitianLattice K V) :
    E.arakelovDeg = ∑ i : Fin E.hnFiltration.length, (E.hnQuotient i).arakelovDeg := by
  have hterm : ∀ i : Fin E.hnFiltration.length, (E.hnQuotient i).arakelovDeg =
      E.subspaceDegree (E.hnFiltration.step i.succ) -
        E.subspaceDegree (E.hnFiltration.step i.castSucc) := fun i ↦ by
    have hAB : E.hnFiltration.step i.castSucc ≤ E.hnFiltration.step i.succ :=
      (E.hnFiltration.strictMono i.castSucc_lt_succ).le
    rw [E.arakelovDeg_hnQuotient i,
      Submodule.quotientArakelovDegree_map_mkQ E.subspaceDegree hAB]
  simp_rw [hterm]
  rw [sum_fin_succ_sub_castSucc_real _ (fun k ↦ E.subspaceDegree (E.hnFiltration.step k)),
    E.hnFiltration.step_last, E.hnFiltration.step_zero, subspaceDegree_top, subspaceDegree_bot,
    sub_zero]

/-- **Harder–Narasimhan polygon dominance**: every subspace `U ≤ V` satisfies the slope-weighted
upper bound against the Harder–Narasimhan filtration of `E`. -/
theorem hnFiltration_polygon_dominance (E : HermitianLattice K V) (U : Submodule K V) :
    (E.subspace U).arakelovDeg ≤ ∑ i : Fin E.hnFiltration.length,
      ((Module.finrank K (U ⊓ E.hnFiltration.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊓ E.hnFiltration.step i.castSucc : Submodule K V) : ℝ)) *
        E.hnFiltration.slope i := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [← E.subspaceDegree_def U]
  exact E.hnFiltration.le_sum_finrank_inf_mul_slope U

/-- `E.muMin ≤ E.muMax` in every rank. -/
theorem muMin_le_muMax (E : HermitianLattice K V) : E.muMin ≤ E.muMax := by
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.muMin_of_rank_zero h0]
    simpa [E.muHat_of_rank_zero h0] using E.muHat_le_muMax
  · rw [E.muMin_def hrk, E.muMax_eq_slope_zero hrk]
    exact E.hnFiltration_strictAnti_slope.antitone
      (show (⟨0, E.hnFiltration_length_pos hrk⟩ : Fin E.hnFiltration.length) ≤
          ⟨E.hnFiltration.length - 1, Nat.sub_lt (E.hnFiltration_length_pos hrk) zero_lt_one⟩
        from Nat.zero_le _)

/-- `E.muMin ≤ E.muHat` in every rank. -/
theorem muMin_le_muHat (E : HermitianLattice K V) : E.muMin ≤ E.muHat := by
  rcases Nat.eq_zero_or_pos E.rank with h0 | hrk
  · rw [E.muMin_of_rank_zero h0, E.muHat_of_rank_zero h0]
  · have hsum : (E.rank : ℝ) * E.muMin ≤ E.arakelovDeg := by
      have hrk_sum : (E.rank : ℝ) * E.muMin =
          ∑ i : Fin E.hnFiltration.length, ((E.hnQuotient i).rank : ℝ) * E.muMin := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast E.rank_eq_sum_hnFiltration
      rw [hrk_sum, E.arakelovDeg_eq_sum_hnFiltration]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdeg_i : (E.hnQuotient i).arakelovDeg =
          ((E.hnQuotient i).rank : ℝ) * E.hnFiltration.slope i := by
        rw [← E.muHat_hnQuotient i, (E.hnQuotient i).rank_mul_muHat (E.rank_hnQuotient_pos i)]
      rw [hdeg_i]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [E.muMin_def hrk]
      exact E.hnFiltration_strictAnti_slope.antitone (Nat.le_sub_one_of_lt i.isLt)
    have hrkR : (0 : ℝ) < (E.rank : ℝ) := Nat.cast_pos.mpr hrk
    rw [muHat_def, le_div_iff₀ hrkR]
    linarith

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma finrank_map_mkQ_eq_sub {U S : Submodule K V} [FiniteDimensional K V] :
    (Module.finrank K (S.map U.mkQ) : ℝ) =
      (Module.finrank K S : ℝ) - (Module.finrank K (U ⊓ S : Submodule K V) : ℝ) := by
  let f : S →ₗ[K] (V ⧸ U) := U.mkQ.comp S.subtype
  have hker : (LinearMap.ker f).map S.subtype = U ⊓ S := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_inf]
    exact ⟨fun ⟨y, hyU, hyx⟩ ↦ hyx ▸ ⟨hyU, y.2⟩, fun ⟨hxU, hxS⟩ ↦ ⟨⟨x, hxS⟩, hxU, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker f), hker] at hrn
  exact eq_sub_of_add_eq (by exact_mod_cast hrn)

/-- Every proper subspace `U < ⊤` has quotient slope `(E.quotient U).muHat ≥ E.muMin`. -/
theorem muMin_le_quotient_muHat (E : HermitianLattice K V) {U : Submodule K V} (hU : U < ⊤) :
    E.muMin ≤ (E.quotient U).muHat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrk_Q_pos : 0 < (E.quotient U).rank := by
    have _ : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hU.ne
    rw [rank_def]; exact Module.finrank_pos
  have hrk_pos : 0 < E.rank := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    rw [rank_def] at hrk_Q_pos ⊢; omega
  have hpoly := E.hnFiltration_polygon_dominance U
  have hdeg_E : E.arakelovDeg = ∑ i : Fin E.hnFiltration.length,
      ((Module.finrank K (E.hnFiltration.step i.succ) : ℝ) -
        (Module.finrank K (E.hnFiltration.step i.castSucc) : ℝ)) * E.hnFiltration.slope i := by
    rw [E.arakelovDeg_eq_sum_hnFiltration]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (E.hnQuotient i).rank_mul_muHat (E.rank_hnQuotient_pos i), E.muHat_hnQuotient,
      E.rank_hnQuotient_real i]
  have hq_deg : (E.quotient U).arakelovDeg = E.arakelovDeg - (E.subspace U).arakelovDeg := by
    linarith [E.arakelovDeg_add U]
  let w : Fin E.hnFiltration.length → ℝ := fun i ↦
    (Module.finrank K ((E.hnFiltration.step i.succ).map U.mkQ) : ℝ) -
      (Module.finrank K ((E.hnFiltration.step i.castSucc).map U.mkQ) : ℝ)
  have hw_nn : ∀ i : Fin E.hnFiltration.length, 0 ≤ w i := fun i ↦ by
    refine sub_nonneg.mpr ?_
    exact_mod_cast Submodule.finrank_mono
      (Submodule.map_mono (E.hnFiltration.strictMono i.castSucc_lt_succ).le)
  have hw_eq : ∀ i : Fin E.hnFiltration.length,
      w i = ((Module.finrank K (E.hnFiltration.step i.succ) : ℝ) -
          (Module.finrank K (E.hnFiltration.step i.castSucc) : ℝ)) -
        ((Module.finrank K (U ⊓ E.hnFiltration.step i.succ : Submodule K V) : ℝ) -
          (Module.finrank K (U ⊓ E.hnFiltration.step i.castSucc : Submodule K V) : ℝ)) :=
    fun i ↦ by dsimp only [w]; rw [finrank_map_mkQ_eq_sub, finrank_map_mkQ_eq_sub]; ring
  have hw_sum : ∑ i : Fin E.hnFiltration.length, w i = ((E.quotient U).rank : ℝ) := by
    dsimp only [w]
    rw [sum_fin_succ_sub_castSucc_real _
        (fun k ↦ (Module.finrank K ((E.hnFiltration.step k).map U.mkQ) : ℝ)),
      E.hnFiltration.step_last, E.hnFiltration.step_zero, Submodule.map_top, Submodule.range_mkQ,
      finrank_top, Submodule.map_bot, finrank_bot, Nat.cast_zero, sub_zero, rank_def]
  have hge_sum : ((E.quotient U).rank : ℝ) * E.muMin ≤ (E.quotient U).arakelovDeg := by
    calc ((E.quotient U).rank : ℝ) * E.muMin
        = ∑ i : Fin E.hnFiltration.length, w i * E.muMin := by rw [← Finset.sum_mul, hw_sum]
      _ ≤ ∑ i : Fin E.hnFiltration.length, w i * E.hnFiltration.slope i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
          rw [E.muMin_def hrk_pos]
          exact E.hnFiltration_strictAnti_slope.antitone (Nat.le_sub_one_of_lt i.isLt)
      _ = (∑ i : Fin E.hnFiltration.length,
            ((Module.finrank K (E.hnFiltration.step i.succ) : ℝ) -
              (Module.finrank K (E.hnFiltration.step i.castSucc) : ℝ)) *
              E.hnFiltration.slope i) -
          ∑ i : Fin E.hnFiltration.length,
            ((Module.finrank K (U ⊓ E.hnFiltration.step i.succ : Submodule K V) : ℝ) -
              (Module.finrank K (U ⊓ E.hnFiltration.step i.castSucc : Submodule K V) : ℝ)) *
              E.hnFiltration.slope i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hw_eq i]; ring
      _ ≤ E.arakelovDeg - (E.subspace U).arakelovDeg := by linarith
      _ = (E.quotient U).arakelovDeg := hq_deg.symm
  have hrkQR : (0 : ℝ) < ((E.quotient U).rank : ℝ) := Nat.cast_pos.mpr hrk_Q_pos
  rw [muHat_def, le_div_iff₀ hrkQR]
  linarith

/-- When `0 < E.rank`, the last Harder–Narasimhan step gives a proper subspace `U < ⊤` whose
quotient attains `E.muMin`. -/
theorem exists_quotient_muHat_eq_muMin (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    ∃ U : Submodule K V, U < ⊤ ∧ (E.quotient U).muHat = E.muMin := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let len := E.hnFiltration.length
  have hlen : 0 < len := E.hnFiltration_length_pos hrk
  let i_last : Fin len := ⟨len - 1, Nat.sub_lt hlen zero_lt_one⟩
  have hi_succ : i_last.succ = Fin.last len := Fin.ext (by simp [i_last]; omega)
  let U := E.hnFiltration.step i_last.castSucc
  have hU_lt : U < ⊤ := E.hnFiltration.step_last ▸
    E.hnFiltration.strictMono (by rw [← hi_succ]; exact i_last.castSucc_lt_succ)
  refine ⟨U, hU_lt, ?_⟩
  have hQ_eq : (E.quotient U).arakelovDeg = (E.hnQuotient i_last).arakelovDeg ∧
      (E.quotient U).rank = (E.hnQuotient i_last).rank := by
    have hadd_E := E.arakelovDeg_add U
    have hdeg_Q : (E.quotient U).arakelovDeg = E.arakelovDeg - (E.subspace U).arakelovDeg := by
      linarith
    have hB_top : E.hnFiltration.step i_last.succ = ⊤ := by
      rw [hi_succ, E.hnFiltration.step_last]
    have htop_deg : E.subspaceDegree (E.hnFiltration.step i_last.succ) = E.arakelovDeg := by
      rw [hB_top, subspaceDegree_top]
    have hdeg_hn := E.arakelovDeg_hnQuotient i_last
    rw [Submodule.quotientArakelovDegree_map_mkQ E.subspaceDegree
        (E.hnFiltration.strictMono i_last.castSucc_lt_succ).le,
      htop_deg, subspaceDegree_def] at hdeg_hn
    have hrk_E : (E.quotient U).rank + Module.finrank K (E.hnFiltration.step i_last.castSucc) =
        E.rank := by
      change (E.quotient U).rank + Module.finrank K U = E.rank
      rw [rank_def, rank_def]; exact Submodule.finrank_quotient_add_finrank U
    have htop_rk : Module.finrank K (E.hnFiltration.step i_last.succ) = E.rank := by
      rw [hB_top, finrank_top, ← E.rank_def]
    have hrk_hn := E.rank_hnQuotient i_last
    rw [htop_rk] at hrk_hn
    exact ⟨hdeg_Q.trans hdeg_hn.symm, by omega⟩
  rw [muHat_def, hQ_eq.1, hQ_eq.2, ← muHat_def, E.muHat_hnQuotient i_last, ← E.muMin_def hrk]

/-- A positive-rank lattice is slope-semistable iff `E.muMax = E.muHat`. -/
theorem isSemistable_iff_muMax_eq_muHat (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    E.IsSemistable ↔ E.muMax = E.muHat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [isSemistable_def, muMax_def, ← E.arakelovSlope_subspaceDegree_top]
  exact Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq (E.top_ne_bot_of_rank_pos hrk)

/-- Every rank-1 adelic Hermitian lattice is slope-stable. -/
theorem isStable_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1) : E.IsStable := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [isStable_def]
  exact Submodule.isSlopeStable_of_finrank_eq_one (by rw [finrank_top, ← E.rank_def, h1])

/-- Every rank-1 adelic Hermitian lattice is slope-semistable. -/
theorem isSemistable_of_rank_one (E : HermitianLattice K V) (h1 : E.rank = 1) : E.IsSemistable :=
  (E.isStable_of_rank_one h1).isSemistable

/-- A positive-rank lattice is slope-semistable iff its Harder–Narasimhan filtration has
length 1. -/
theorem isSemistable_iff_hnFiltration_length_eq_one (E : HermitianLattice K V) (hrk : 0 < E.rank) :
    E.IsSemistable ↔ E.hnFiltration.length = 1 := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  constructor
  · intro hss
    have hbot_lt_top : (⊥ : Submodule K V) < ⊤ :=
      bot_lt_iff_ne_bot.mpr (E.top_ne_bot_of_rank_pos hrk)
    let F₁ : Submodule.HarderNarasimhanFiltration E.subspaceDegree :=
      { length := 1
        step := ![⊥, ⊤]
        step_zero := rfl
        step_last := rfl
        strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
        semistable_quotient := fun i ↦ by
          fin_cases i
          change Submodule.IsSlopeSemistable
            (Submodule.quotientArakelovDegree E.subspaceDegree ⊥)
            ((⊤ : Submodule K V).map (⊥ : Submodule K V).mkQ)
          rw [Submodule.isSlopeSemistable_iff]
          have htop_map : (⊤ : Submodule K V).map (⊥ : Submodule K V).mkQ = ⊤ := by
            rw [Submodule.map_top, Submodule.range_mkQ]
          have hne : (⊤ : Submodule K V).map (⊥ : Submodule K V).mkQ ≠ ⊥ := by
            intro hbot
            have hcom := congrArg (Submodule.comap (⊥ : Submodule K V).mkQ) hbot
            rw [htop_map, Submodule.comap_top, Submodule.comap_bot, Submodule.ker_mkQ] at hcom
            exact E.top_ne_bot_of_rank_pos hrk hcom
          refine ⟨hne, fun Q hQ hQ_le ↦ ?_⟩
          have hQ_eq : (Q.comap (⊥ : Submodule K V).mkQ).map (⊥ : Submodule K V).mkQ = Q :=
            Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
          have hU_pos : (⊥ : Submodule K V) < Q.comap (⊥ : Submodule K V).mkQ := by
            refine lt_of_le_of_ne bot_le fun heq ↦ hQ ?_
            rw [← hQ_eq, ← heq, Submodule.map_bot]
          rw [← hQ_eq, Submodule.arakelovSlope_quotientArakelovDegree_map _ hU_pos,
            Submodule.arakelovSlope_quotientArakelovDegree_map _ hbot_lt_top,
            Submodule.quotientArakelovSlope_bot_left, Submodule.quotientArakelovSlope_bot_left]
          exact (Submodule.isSlopeSemistable_iff.mp hss).2 _ hU_pos.ne' le_top
        strictAnti_slope := fun i j hij ↦ by omega }
    exact (congrArg Submodule.HarderNarasimhanFiltration.length (E.hnFiltration_unique F₁)).symm
  · intro hlen
    have hrk_sum := E.rank_eq_sum_hnFiltration
    have hdeg_sum := E.arakelovDeg_eq_sum_hnFiltration
    let i₀ : Fin E.hnFiltration.length := ⟨0, by omega⟩
    have hi₀_uniq : ∀ i : Fin E.hnFiltration.length, i = i₀ := fun i ↦ Fin.ext (by omega)
    have hrk_eq : E.rank = (E.hnQuotient i₀).rank := by
      rw [hrk_sum]; exact Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀_uniq i) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hdeg_eq : E.arakelovDeg = (E.hnQuotient i₀).arakelovDeg := by
      rw [hdeg_sum]; exact Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀_uniq i) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hmu : E.muHat = E.muMax := by
      rw [muHat_def, hdeg_eq, hrk_eq, ← muHat_def, E.muHat_hnQuotient i₀,
        ← E.muMax_eq_slope_zero hrk]
    exact (E.isSemistable_iff_muMax_eq_muHat hrk).mpr hmu.symm

/-- `muMax`-bounded small-section count upper bound for `HermitianLattice`. -/
theorem smallSectionCount_le_of_muMax (E : HermitianLattice K V) {R : ℝ} (hR : 0 ≤ R) :
    (E.smallSectionCount R : ℝ) ≤
      polydiscVolumeFactor K E.rank /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        (1 + 2 * R * Real.exp (E.muMax / (Module.finrank ℚ K : ℝ)) /
          Real.sqrt (Module.finrank ℚ K)) ^ (Module.finrank ℚ K * E.rank) :=
  E.smallSectionCount_le_of_subspace_slope_le hR fun _ hU ↦ E.subspace_muHat_le_muMax hU

/-- `muMax`-bounded upper bound on Gillet–Soulé cohomology $h^0_{\mathrm{GS}}(\overline{E})$. -/
theorem h0Hat_le_of_muMax (E : HermitianLattice K V) :
    E.h0Hat ≤ (E.rank : ℝ) * max E.muMax 0 +
      Real.log (1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
          (Module.finrank ℚ K * E.rank) /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1))) :=
  E.h0Hat_le_of_subspace_slope_le fun _ hU ↦ E.subspace_muHat_le_muMax hU

/-- `muMax`-bounded minimum distance lower bound on nonzero lattice sections. -/
theorem globalNormSq_ge_of_muMax (E : HermitianLattice K V) {v : V} (hv : v ∈ E.lattice)
    (hv0 : v ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.exp (-2 * E.muMax / (Module.finrank ℚ K : ℝ)) ≤
      E.globalNormSq v :=
  E.globalNormSq_ge_of_subspace_slope_le (fun _ hU ↦ E.subspace_muHat_le_muMax hU) hv hv0

/-- `muMax`-bounded upper bound on the Gillet–Soulé theta sum $k^0_{\mathrm{GS}}(\overline{E})$. -/
theorem thetaCount_le_of_muMax (E : HermitianLattice K V) :
    E.thetaCount ≤ 1 +
      (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^ (Module.finrank ℚ K * E.rank) /
        (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
          Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
        Real.exp ((E.rank : ℝ) * E.muMax) :=
  E.thetaCount_le_of_subspace_slope_le fun _ hU ↦ E.subspace_muHat_le_muMax hU

end HarderNarasimhanAPI

section Witness

private lemma sum_mult_rat_log (c : ℝ) :
    ∑ w : InfinitePlace ℚ, (w.mult : ℝ) * Real.log c = Real.log c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self,
    Nat.cast_one, one_mul]

private lemma placeFiberProd_inl {K V₁ V₂ : Type*} [Field K] [NumberField K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] {𝕜 : Type*} [RCLike 𝕜]
    (φ : K →+* 𝕜) (z : PlaceFiber φ V₁) :
    placeFiberProd φ (placeFiberMap φ (LinearMap.inl K V₁ V₂) z) = (z, 0) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v₁ => rw [placeFiberMap_tmul, LinearMap.inl_apply, placeFiberProd_tmul,
      TensorProduct.tmul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]

private lemma orthSum_subspace_inl_eq {K V₁ V₂ : Type*} [Field K] [NumberField K]
    [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    let U := LinearMap.range (LinearMap.inl K V₁ V₂)
    let e : V₁ ≃ₗ[K] U :=
      { toFun := fun v₁ ↦ ⟨(v₁, 0), v₁, rfl⟩
        invFun := fun u ↦ u.1.1
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨_, ⟨v₁, rfl⟩⟩; rfl }
    ((E₁.orthSum E₂).subspace U).comapEquiv e = E₁ := by
  intro U e
  have hinl : U.subtype.comp e.toLinearMap = LinearMap.inl K V₁ V₂ := by ext1 _; rfl
  ext1
  · ext v₁; rw [comapEquiv_lattice, Submodule.mem_comap, mem_subspace_lattice]
    simp [orthSum_lattice, e]
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, subspace_metric,
        HermitianMetric.subspace_realCore_inner, orthSum_metric,
        HermitianMetric.orthSum_realCore_inner,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl x,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl y,
        placeFiberProd_inl, placeFiberProd_inl]
      have h0 : (E₂.metric.realCore w).inner 0 0 = 0 := by
        simpa using (E₂.metric.realCore w).smul_left 0 0 0
      rw [h0, add_zero]
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, subspace_metric,
        HermitianMetric.subspace_complexCore_inner, orthSum_metric,
        HermitianMetric.orthSum_complexCore_inner,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl x,
        placeFiberEquiv_comp_eq_map _ e U.subtype (LinearMap.inl K V₁ V₂) hinl y,
        placeFiberProd_inl, placeFiberProd_inl]
      have h0 : (E₂.metric.complexCore w).inner 0 0 = 0 := by
        simpa using (E₂.metric.complexCore w).smul_left 0 0 0
      rw [h0, add_zero]

/-- Non-degeneracy witness over `ℚ`: constructs an explicit unstable rank-2 lattice
`E := E₁ ⊕ E₂` (with `E₁ = trivial.scaleMetric (1/2)`, `E₂ = trivial.scaleMetric 2`) whose
Harder–Narasimhan filtration has length `2` and slopes `log 2 > -log 2`, alongside the semistable
rank-1 lattice `E₁`. -/
private theorem exists_nondegenerate_slope_filtration_witness :
    ∃ (E : HermitianLattice ℚ (ℚ × ℚ)) (E₀ : HermitianLattice ℚ ℚ),
      E.rank = 2 ∧
      0 < E.hnFiltration.length ∧
      E.hnFiltration.length = 2 ∧
      ¬ E.IsSemistable ∧
      E.muMin < E.muHat ∧ E.muHat < E.muMax ∧
      E.arakelovDeg = ∑ i : Fin E.hnFiltration.length, (E.hnQuotient i).arakelovDeg ∧
      E₀.rank = 1 ∧ E₀.IsSemistable ∧ E₀.hnFiltration.length = 1 ∧
      E₀.muMin = E₀.muHat ∧ E₀.muHat = E₀.muMax := by
  let E₁ : HermitianLattice ℚ ℚ :=
    (HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  let E₂ : HermitianLattice ℚ ℚ :=
    (HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
  let E : HermitianLattice ℚ (ℚ × ℚ) := E₁.orthSum E₂
  have htriv_rk : (HermitianLattice.trivial ℚ).rank = 1 := by rw [rank_def, Module.finrank_self]
  have hE₁_rk : E₁.rank = 1 := by rw [rank_def, Module.finrank_self]
  have hE₂_rk : E₂.rank = 1 := by rw [rank_def, Module.finrank_self]
  have hE_rk : E.rank = 2 := by rw [rank_def, Module.finrank_prod, Module.finrank_self]
  have hE₁_deg : E₁.arakelovDeg = Real.log 2 := by
    dsimp only [E₁]
    rw [arakelovDeg_scaleMetric, arakelovDeg_trivial, htriv_rk, Nat.cast_one, one_mul,
      zero_sub, sum_mult_rat_log, one_div, Real.log_inv, neg_neg]
  have hE₂_deg : E₂.arakelovDeg = -Real.log 2 := by
    dsimp only [E₂]
    rw [arakelovDeg_scaleMetric, arakelovDeg_trivial, htriv_rk, Nat.cast_one, one_mul,
      zero_sub, sum_mult_rat_log]
  have hE_deg : E.arakelovDeg = 0 := by
    dsimp only [E]; rw [arakelovDeg_orthSum, hE₁_deg, hE₂_deg, add_neg_cancel]
  have hE_mu : E.muHat = 0 := by rw [muHat_def, hE_deg, zero_div]
  let U₁ : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  have hU₁_rk : Module.finrank ℚ U₁ = 1 := by
    rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective), Module.finrank_self]
  have hU₁_ne : U₁ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have hU₁_lt : U₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hr : Module.finrank ℚ U₁ = Module.finrank ℚ (⊤ : Submodule ℚ (ℚ × ℚ)) := by rw [htop]
    rw [hU₁_rk, finrank_top, ← E.rank_def, hE_rk] at hr; omega
  have hU₁_deg : E.subspaceDegree U₁ = Real.log 2 := by
    have hsub := congrArg HermitianLattice.arakelovDeg (orthSum_subspace_inl_eq E₁ E₂)
    rw [arakelovDeg_comapEquiv] at hsub; rw [subspaceDegree_def, hsub, hE₁_deg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let F_exp : Submodule.HarderNarasimhanFiltration E.subspaceDegree :=
    { length := 2
      step := ![⊥, U₁, ⊤]
      step_zero := rfl
      step_last := rfl
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        · exact bot_lt_iff_ne_bot.mpr hU₁_ne
        · exact bot_lt_iff_ne_bot.mpr (E.top_ne_bot_of_rank_pos (by omega))
        · exact hU₁_lt
      semistable_quotient := fun i ↦ by
        fin_cases i
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          change Module.finrank ℚ (U₁.map (⊥ : Submodule ℚ (ℚ × ℚ)).mkQ) = 1
          have hinj : Function.Injective ((⊥ : Submodule ℚ (ℚ × ℚ)).mkQ) :=
            LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _)
          rw [(Submodule.equivMapOfInjective _ hinj U₁).symm.finrank_eq, hU₁_rk]
        · refine Submodule.isSlopeSemistable_of_finrank_eq_one ?_
          change Module.finrank ℚ ((⊤ : Submodule ℚ (ℚ × ℚ)).map U₁.mkQ) = 1
          rw [Submodule.map_top, Submodule.range_mkQ, finrank_top]
          have hadd := Submodule.finrank_quotient_add_finrank U₁
          simp only [Module.finrank_prod, Module.finrank_self, hU₁_rk] at hadd; omega
      strictAnti_slope := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        change Submodule.quotientArakelovSlope E.subspaceDegree U₁ ⊤ <
          Submodule.quotientArakelovSlope E.subspaceDegree ⊥ U₁
        rw [Submodule.quotientArakelovSlope_bot_left, E.arakelovSlope_subspaceDegree U₁,
          muHat_def, rank_def, hU₁_rk, Nat.cast_one, div_one, ← E.subspaceDegree_def, hU₁_deg,
          Submodule.quotientArakelovSlope_def, E.subspaceDegree_top, hE_deg, hU₁_deg,
          finrank_top, ← E.rank_def, hE_rk, hU₁_rk]
        norm_num; linarith }
  have hF_eq : E.hnFiltration = F_exp := (E.hnFiltration_unique F_exp).symm
  have hlen_eq : E.hnFiltration.length = 2 := by rw [hF_eq]
  have hlen_pos : 0 < E.hnFiltration.length := by omega
  have hnot_ss : ¬ E.IsSemistable := by
    rw [E.isSemistable_iff_hnFiltration_length_eq_one (by omega), hlen_eq]; omega
  have hmuMax : E.muMax = Real.log 2 := by
    rw [E.muMax_eq_slope_zero (by omega), Submodule.HarderNarasimhanFiltration.slope_def]
    have h0 : E.hnFiltration.step (⟨0, hlen_pos⟩ : Fin E.hnFiltration.length).castSucc = ⊥ :=
      E.hnFiltration.step_zero
    have h1 : E.hnFiltration.step (⟨0, hlen_pos⟩ : Fin E.hnFiltration.length).succ = U₁ :=
      (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree, T = F_exp →
        ∀ hT : 0 < T.length, T.step (⟨0, hT⟩ : Fin T.length).succ = U₁ by
          rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
    rw [h0, h1, Submodule.quotientArakelovSlope_bot_left, E.arakelovSlope_subspaceDegree U₁,
      muHat_def, rank_def, hU₁_rk, Nat.cast_one, div_one, ← E.subspaceDegree_def, hU₁_deg]
  have hmuMin : E.muMin = -Real.log 2 := by
    rw [E.muMin_def (by omega), Submodule.HarderNarasimhanFiltration.slope_def]
    have h0 : E.hnFiltration.step (⟨E.hnFiltration.length - 1,
        Nat.sub_lt hlen_pos zero_lt_one⟩ : Fin E.hnFiltration.length).castSucc = U₁ :=
      (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree, T = F_exp →
        ∀ hT : 0 < T.length, T.step (⟨T.length - 1, Nat.sub_lt hT zero_lt_one⟩ :
          Fin T.length).castSucc = U₁ by rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
    have h1 : E.hnFiltration.step (⟨E.hnFiltration.length - 1,
        Nat.sub_lt hlen_pos zero_lt_one⟩ : Fin E.hnFiltration.length).succ = ⊤ :=
      (show ∀ T : Submodule.HarderNarasimhanFiltration E.subspaceDegree, T = F_exp →
        ∀ hT : 0 < T.length, T.step (⟨T.length - 1, Nat.sub_lt hT zero_lt_one⟩ :
          Fin T.length).succ = ⊤ by rintro _ rfl _; rfl) E.hnFiltration hF_eq hlen_pos
    rw [h0, h1, Submodule.quotientArakelovSlope_def, E.subspaceDegree_top, hE_deg, hU₁_deg,
      finrank_top, ← E.rank_def, hE_rk, hU₁_rk]
    norm_num
  have hE₁_ss : E₁.IsSemistable := E₁.isSemistable_of_rank_one hE₁_rk
  have hE₁_len : E₁.hnFiltration.length = 1 :=
    (E₁.isSemistable_iff_hnFiltration_length_eq_one (by omega)).mp hE₁_ss
  have hE₁_muMax : E₁.muMax = E₁.muHat :=
    (E₁.isSemistable_iff_muMax_eq_muHat (by omega)).mp hE₁_ss
  have hE₁_muMin : E₁.muMin = E₁.muHat := by
    rw [E₁.muMin_def (by omega)]
    have hidx : (⟨E₁.hnFiltration.length - 1,
        Nat.sub_lt (E₁.hnFiltration_length_pos (by omega)) zero_lt_one⟩ :
        Fin E₁.hnFiltration.length) =
        ⟨0, E₁.hnFiltration_length_pos (by omega)⟩ := Fin.ext (by simp [hE₁_len])
    rw [hidx, ← E₁.muMax_eq_slope_zero (by omega), hE₁_muMax]
  exact ⟨E, E₁, hE_rk, hlen_pos, hlen_eq, hnot_ss, by linarith, by linarith,
    E.arakelovDeg_eq_sum_hnFiltration, hE₁_rk, hE₁_ss, hE₁_len, hE₁_muMin, hE₁_muMax.symm⟩

end Witness

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
