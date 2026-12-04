/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.FloerHomology.GridRealization.Polygon
public import PaperLib.KnotTheory.FloerHomology.KhovanovLee
public import PaperLib.KnotTheory.Khovanov.Reduced
public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.GaussCode.Grid
public import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
public import TauCeti.KnotTheory.Khovanov.Total
public import TauCeti.KnotTheory.Slice.Concordance
public import TauCeti.KnotTheory.Slice.Genus

import PaperLib.KnotTheory.FloerHomology.GenusFiberedness
import PaperLib.KnotTheory.Khovanov.Reidemeister.Invariance
import PaperLib.KnotTheory.Slice.SeifertPushing
import PaperLib.KnotTheory.FloerHomology.TrefoilKhovanov
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Algebra.Homology.Cube.Basic
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
import TauCeti.CategoryTheory.Functor.OfCubeEdges
import TauCeti.KnotTheory.Khovanov.Resolution.Face
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Saddle
import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

/-!
# Khovanov, Lee, and Bar-Natan Link Cohomology and Rasmussen's Slice-Genus Invariant

Deformed cube-of-resolutions link cohomology over `QuadraticAlgebra R a b`, ascending quantum
filtrations, Reidemeister invariance, Jones decategorification, and Rasmussen's `s`-invariant.

## Main definitions

* `PaperLib.KhovanovLee.BarNatanCircleTensor`, `PaperLib.KhovanovLee.barNatanCircleDuality`,
  `PaperLib.KhovanovLee.barNatanFiberwiseSplit`, `PaperLib.KhovanovLee.barNatanEdgeMap`,
  `PaperLib.KhovanovLee.barNatanResolutionCube`, `PaperLib.KhovanovLee.barNatanComplex`,
  `PaperLib.KhovanovLee.leeComplex`, `PaperLib.KhovanovLee.equivariantBarNatanComplex`.
* `PaperLib.KhovanovLee.barNatanCircleFiltration`, `PaperLib.KhovanovLee.barNatanFilteredComplex`,
  `PaperLib.KhovanovLee.leeHomologyFiltration`, `PaperLib.KhovanovLee.rasmussenSMin`,
  `PaperLib.KhovanovLee.rasmussenSMax`, `PaperLib.KhovanovLee.rasmussenS`.

## Main results

* `PaperLib.KhovanovLee.barNatanEdgeMap_comp_comm`: square-face commutativity of cube edge maps.
* `PaperLib.KhovanovLee.khovanovEulerChar_eq_of_reidemeisterEquiv`,
  `PaperLib.KhovanovLee.reducedKhovanovEulerChar_eq_of_reidemeisterEquiv`: Euler invariance.
* `PaperLib.KhovanovLee.leeHomologyUnknotEquiv`, `PaperLib.KhovanovLee.rasmussenS_unknot`: unknot.
* `PaperLib.KhovanovLee.khovanovHomology_reidemeisterEquiv`: Khovanov Reidemeister invariance.
* `PaperLib.KhovanovLee.rasmussen_sliceGenus_bound`: Rasmussen's slice-genus bound
  `|s(D)| ≤ 2 g_4(K)`.

## References

* M. Khovanov, *Duke Math. J.* **101** (2000), 359–426, DOI `10.1215/S0012-7094-00-10131-7`.
* D. Bar-Natan, *Algebr. Geom. Topol.* **2** (2002), 337–370, DOI `10.2140/agt.2002.2.337`.
* E. S. Lee, *Adv. Math.* **197** (2005), 554–586, DOI `10.1016/j.aim.2004.10.015`.
* M. Khovanov, *Fund. Math.* **190** (2006), 179–190, DOI `10.4064/fm190-0-6`.
* J. Rasmussen, *Invent. Math.* **182** (2010), 419–447, DOI `10.1007/s00222-010-0275-6`.
-/

public section

open CategoryTheory Finset PiTensorProduct DualNumber TrivSqZeroExt TauCeti
open scoped TensorProduct QuadraticAlgebra Manifold ContDiff

namespace PaperLib.KhovanovLee

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

universe u

/-! ### 1. Deformed Bar-Natan and Lee Circle Tensors, Dual Bases, and Split Maps -/

section CircleTensors
variable (R : Type u) [CommRing R] (a b : R)

private noncomputable def barNatanLabelRepr : QuadraticAlgebra R a b ≃ₗ[R] (Bool →₀ R) :=
  LinearEquiv.trans
    { toFun := fun z c ↦ bif c then z.im else z.re
      map_add' := fun _ _ ↦ by ext c; cases c <;> simp
      map_smul' := fun _ _ ↦ by ext c; cases c <;> simp
      invFun := fun f ↦ f false • (1 : QuadraticAlgebra R a b) + f true • QuadraticAlgebra.omega
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext c; cases c <;> simp }
    (Finsupp.linearEquivFunOnFinite R R Bool).symm
/-- Standard `{1, ω}` basis of `QuadraticAlgebra R a b` (`false ↦ 1`, `true ↦ ω`). -/
noncomputable def barNatanLabelBasis : Module.Basis Bool R (QuadraticAlgebra R a b) :=
  Module.Basis.ofRepr (barNatanLabelRepr R a b)
@[simp, grind =] theorem barNatanLabelBasis_false :
    barNatanLabelBasis R a b false = (1 : QuadraticAlgebra R a b) := by
  ext <;> simp [barNatanLabelBasis, barNatanLabelRepr]
@[simp, grind =] theorem barNatanLabelBasis_true :
    barNatanLabelBasis R a b true = (QuadraticAlgebra.omega : QuadraticAlgebra R a b) := by
  ext <;> simp [barNatanLabelBasis, barNatanLabelRepr]
@[simp, grind =] theorem barNatanLabelBasis_repr_false (z : QuadraticAlgebra R a b) :
    (barNatanLabelBasis R a b).repr z false = z.re := by
  simp [barNatanLabelBasis, barNatanLabelRepr]
@[simp, grind =] theorem barNatanLabelBasis_repr_true (z : QuadraticAlgebra R a b) :
    (barNatanLabelBasis R a b).repr z true = z.im := by
  simp [barNatanLabelBasis, barNatanLabelRepr]
private noncomputable def barNatanDualLabelRepr : QuadraticAlgebra R a b ≃ₗ[R] (Bool →₀ R) :=
  LinearEquiv.trans
    { toFun := fun z c ↦ bif c then z.re + b * z.im else z.im
      map_add' := fun _ _ ↦ by (ext c; cases c <;> simp); ring
      map_smul' := fun _ _ ↦ by (ext c; cases c <;> simp); ring
      invFun := fun f ↦ f false • ((QuadraticAlgebra.omega : QuadraticAlgebra R a b) -
        algebraMap R _ b) + f true • (1 : QuadraticAlgebra R a b)
      left_inv := fun _ ↦ by (ext <;> simp); ring
      right_inv := fun _ ↦ by (ext c; cases c <;> simp); ring }
    (Finsupp.linearEquivFunOnFinite R R Bool).symm
/-- Frobenius-dual basis `{ω - b, 1}` of `QuadraticAlgebra R a b` (`false ↦ ω - b`, `true ↦ 1`). -/
noncomputable def barNatanDualLabelBasis : Module.Basis Bool R (QuadraticAlgebra R a b) :=
  Module.Basis.ofRepr (barNatanDualLabelRepr R a b)
@[simp, grind =] theorem barNatanDualLabelBasis_false :
    barNatanDualLabelBasis R a b false =
      (QuadraticAlgebra.omega : QuadraticAlgebra R a b) - algebraMap R _ b := by
  ext <;> simp [barNatanDualLabelBasis, barNatanDualLabelRepr]
@[simp, grind =] theorem barNatanDualLabelBasis_true :
    barNatanDualLabelBasis R a b true = (1 : QuadraticAlgebra R a b) := by
  ext <;> simp [barNatanDualLabelBasis, barNatanDualLabelRepr]
/-- Exact Kronecker duality between `barNatanDualLabelBasis` and `barNatanLabelBasis` under the
Bar-Natan counit `ε_{a,b}(x * y) = (x * y).im`. -/
theorem barNatanCounit_dualLabelBasis_mul_labelBasis (c₁ c₂ : Bool) :
    QuadraticAlgebra.barNatanCounit a b
        (barNatanDualLabelBasis R a b c₁ * barNatanLabelBasis R a b c₂) =
      if c₁ = c₂ then 1 else 0 := by cases c₁ <;> cases c₂ <;> simp
/-- The deformed circle tensor `⨂_{i : ι} QuadraticAlgebra R a b` assigning one copy of the
rank-two Bar-Natan Frobenius algebra `R[ω] / (ω² - a - b ω)` to each resolved circle in `ι`. -/
abbrev BarNatanCircleTensor (ι : Type*) : Type _ :=
  PiTensorProduct R (fun _ : ι ↦ QuadraticAlgebra R a b)
/-- Labelling basis `⨂ₜ i, barNatanLabelBasis R a b (l i)` of `BarNatanCircleTensor R a b ι`. -/
noncomputable def barNatanCircleBasis (ι : Type*) [Finite ι] :
    Module.Basis (ι → Bool) R (BarNatanCircleTensor R a b ι) :=
  Basis.piTensorProduct fun _ ↦ barNatanLabelBasis R a b
/-- Dual labelling basis `⨂ₜ i, barNatanDualLabelBasis R a b (l i)` of
`BarNatanCircleTensor R a b ι`. -/
noncomputable def barNatanDualCircleBasis (ι : Type*) [Finite ι] :
    Module.Basis (ι → Bool) R (BarNatanCircleTensor R a b ι) :=
  Basis.piTensorProduct fun _ ↦ barNatanDualLabelBasis R a b
@[simp] theorem barNatanCircleBasis_apply {ι : Type*} [Finite ι] (l : ι → Bool) :
    barNatanCircleBasis R a b ι l = tprod R (fun i ↦ barNatanLabelBasis R a b (l i)) :=
  Basis.piTensorProduct_apply _ l
@[simp] theorem barNatanDualCircleBasis_apply {ι : Type*} [Finite ι] (l : ι → Bool) :
    barNatanDualCircleBasis R a b ι l = tprod R (fun i ↦ barNatanDualLabelBasis R a b (l i)) :=
  Basis.piTensorProduct_apply _ l
@[simp] theorem barNatanCircleBasis_repr_tprod {ι : Type*} [Fintype ι]
    (x : ι → QuadraticAlgebra R a b) (l : ι → Bool) :
    (barNatanCircleBasis R a b ι).repr (tprod R x) l =
      ∏ i, (barNatanLabelBasis R a b).repr (x i) (l i) :=
  Basis.piTensorProduct_repr_tprod_apply _ x l
theorem barNatanCircleBasis_const_false (ι : Type*) [Finite ι] :
    barNatanCircleBasis R a b ι (fun _ ↦ false) = 1 := by
  rw [barNatanCircleBasis_apply]; simp [PiTensorProduct.one_def, Pi.one_def]
/-- Tensor-product counit on `BarNatanCircleTensor R a b ι`, reading off the all-`ω` coordinate. -/
noncomputable def barNatanCircleCounit (ι : Type*) [Fintype ι] :
    BarNatanCircleTensor R a b ι →ₗ[R] R :=
  (Finsupp.lapply (fun _ : ι ↦ true)) ∘ₗ (barNatanCircleBasis R a b ι).repr.toLinearMap
@[simp] theorem barNatanCircleCounit_tprod {ι : Type*} [Fintype ι]
    (x : ι → QuadraticAlgebra R a b) :
    barNatanCircleCounit R a b ι (tprod R x) =
      ∏ i, QuadraticAlgebra.barNatanCounit a b (x i) := by
  simp [barNatanCircleCounit, QuadraticAlgebra.barNatanCounit_apply]

theorem barNatanCircleCounit_dual_mul_basis {ι : Type*} [Fintype ι] (l₁ l₂ : ι → Bool) :
    barNatanCircleCounit R a b ι
        (barNatanDualCircleBasis R a b ι l₁ * barNatanCircleBasis R a b ι l₂) =
      if l₁ = l₂ then 1 else 0 := by
  classical
  rw [barNatanDualCircleBasis_apply, barNatanCircleBasis_apply, tprod_mul_tprod,
    barNatanCircleCounit_tprod]
  simp_rw [Pi.mul_apply, barNatanCounit_dualLabelBasis_mul_labelBasis]
  by_cases h : l₁ = l₂
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Perfect Frobenius pairing `x ↦ (y ↦ ε_{a,b}^⊗(x * y))` on `BarNatanCircleTensor R a b ι`. -/
noncomputable def barNatanCircleDuality (ι : Type*) [Fintype ι] :
    BarNatanCircleTensor R a b ι ≃ₗ[R] Module.Dual R (BarNatanCircleTensor R a b ι) :=
  LinearEquiv.ofBijective
    ((LinearMap.mul R (BarNatanCircleTensor R a b ι)).compr₂ (barNatanCircleCounit R a b ι))
    ⟨fun x y hxy ↦ by
      classical
      apply (barNatanCircleBasis R a b ι).repr.injective; ext l
      have h := DFunLike.congr_fun hxy (barNatanDualCircleBasis R a b ι l)
      have eval_coord (z : BarNatanCircleTensor R a b ι) :
          barNatanCircleCounit R a b ι (z * barNatanDualCircleBasis R a b ι l) =
            (barNatanCircleBasis R a b ι).repr z l := by
        conv_lhs =>
          rw [mul_comm, ← (barNatanCircleBasis R a b ι).sum_equivFun z, Finset.mul_sum, map_sum]
        simp_rw [Module.Basis.equivFun_apply, mul_smul_comm, map_smul, smul_eq_mul,
          barNatanCircleCounit_dual_mul_basis]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simpa only [LinearMap.compr₂_apply, LinearMap.mul_apply', eval_coord] using h,
    fun φ ↦ by
      classical
      refine ⟨∑ l : ι → Bool, φ (barNatanCircleBasis R a b ι l) •
        barNatanDualCircleBasis R a b ι l, (barNatanCircleBasis R a b ι).ext fun k ↦ ?_⟩
      simp_rw [LinearMap.compr₂_apply, LinearMap.mul_apply', Finset.sum_mul, smul_mul_assoc,
        map_sum, map_smul, smul_eq_mul, barNatanCircleCounit_dual_mul_basis]
      simp⟩

@[simp] theorem barNatanCircleDuality_apply {ι : Type*} [Fintype ι]
    (x y : BarNatanCircleTensor R a b ι) :
    barNatanCircleDuality R a b ι x y = barNatanCircleCounit R a b ι (x * y) := by
  unfold barNatanCircleDuality; rfl

theorem barNatanCircleDuality_comm {ι : Type*} [Fintype ι]
    (x y : BarNatanCircleTensor R a b ι) :
    barNatanCircleDuality R a b ι x y = barNatanCircleDuality R a b ι y x := by
  rw [barNatanCircleDuality_apply, barNatanCircleDuality_apply, mul_comm]

theorem barNatanCircleDuality_dualBasis_basis {ι : Type*} [Fintype ι] (l₁ l₂ : ι → Bool) :
    barNatanCircleDuality R a b ι
        (barNatanDualCircleBasis R a b ι l₁) (barNatanCircleBasis R a b ι l₂) =
      if l₁ = l₂ then 1 else 0 :=
  barNatanCircleCounit_dual_mul_basis R a b l₁ l₂

/-- Fiberwise split map along `f : σ → τ` on `BarNatanCircleTensor R a b`, defined as the
Frobenius adjoint of `PiTensorProduct.fiberwiseMul` with respect to `barNatanCircleDuality`. -/
noncomputable def barNatanFiberwiseSplit {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) : BarNatanCircleTensor R a b τ →ₗ[R] BarNatanCircleTensor R a b σ :=
  (barNatanCircleDuality R a b σ).symm.toLinearMap ∘ₗ
    (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f).toLinearMap.dualMap ∘ₗ
      (barNatanCircleDuality R a b τ).toLinearMap

theorem barNatanCircleDuality_fiberwiseSplit {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq τ] (f : σ → τ) (x : BarNatanCircleTensor R a b τ)
    (y : BarNatanCircleTensor R a b σ) :
    barNatanCircleDuality R a b σ (barNatanFiberwiseSplit R a b f x) y =
      barNatanCircleDuality R a b τ x
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f y) := by
  simp [barNatanFiberwiseSplit]

theorem barNatanFiberwiseSplit_comp {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    [DecidableEq τ] [DecidableEq υ] (g : τ → υ) (f : σ → τ) :
    (barNatanFiberwiseSplit R a b f).comp (barNatanFiberwiseSplit R a b g) =
      barNatanFiberwiseSplit R a b (g ∘ f) := by
  apply LinearMap.ext; intro x; apply (barNatanCircleDuality R a b σ).injective
  apply LinearMap.ext; intro y
  rw [LinearMap.comp_apply, barNatanCircleDuality_fiberwiseSplit,
    barNatanCircleDuality_fiberwiseSplit, barNatanCircleDuality_fiberwiseSplit,
    ← AlgHom.comp_apply, fiberwiseMul_comp]

theorem barNatanFiberwiseSplit_comp_fiberwiseMul_equiv_comp
    {σ τ τ' υ : Type*} [Fintype σ] [Fintype τ] [Fintype τ'] [Fintype υ]
    [DecidableEq τ] [DecidableEq τ'] (e : τ ≃ τ') (f : σ → τ) (g : υ → τ) :
    barNatanFiberwiseSplit R a b (e ∘ g) ∘ₗ
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) (e ∘ f)).toLinearMap =
      barNatanFiberwiseSplit R a b g ∘ₗ
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f).toLinearMap := by
  apply LinearMap.ext; intro x; apply (barNatanCircleDuality R a b υ).injective
  apply LinearMap.ext; intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, barNatanCircleDuality_fiberwiseSplit,
    barNatanCircleDuality_fiberwiseSplit, barNatanCircleDuality_apply, barNatanCircleDuality_apply,
    ← fiberwiseMul_comp, ← fiberwiseMul_comp, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul]
  have hre (z : BarNatanCircleTensor R a b τ) :
      barNatanCircleCounit R a b τ'
          (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) e z) =
        barNatanCircleCounit R a b τ z := by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r h =>
      simp only [map_smul, fiberwiseMul_tprod_eq_tprod_prod, barNatanCircleCounit_tprod]
      congr 1; rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hflt : Finset.univ.filter (fun x : τ ↦ e x = e i) = {i} := by ext x; simp
      rw [hflt, Finset.prod_singleton]
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  exact hre _

/-- Frobenius projection identity: splitting after multiplying by `fiberwiseMul f x` pulls `x`
outside the split map. -/
theorem barNatanFiberwiseSplit_fiberwiseMul_mul
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) (x : BarNatanCircleTensor R a b σ) (z : BarNatanCircleTensor R a b τ) :
    barNatanFiberwiseSplit R a b f
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f x * z) =
      x * barNatanFiberwiseSplit R a b f z := by
  apply (barNatanCircleDuality R a b σ).injective; apply LinearMap.ext; intro y
  conv_lhs => rw [barNatanCircleDuality_fiberwiseSplit, barNatanCircleDuality_apply]
  conv_rhs =>
    rw [barNatanCircleDuality_apply,
      show x * barNatanFiberwiseSplit R a b f z * y =
        barNatanFiberwiseSplit R a b f z * (x * y) by ring,
      ← barNatanCircleDuality_apply, barNatanCircleDuality_fiberwiseSplit,
      barNatanCircleDuality_apply]
  congr 1; rw [map_mul]; ring

theorem barNatanFiberwiseSplit_eq_fiberwiseMul_surjInv_mul
    {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {f : ρ → σ} (hf : Function.Surjective f) (x : BarNatanCircleTensor R a b σ) :
    barNatanFiberwiseSplit R a b f x =
      fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) (Function.surjInv hf) x *
        barNatanFiberwiseSplit R a b f 1 := by
  have hsec :
      fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) (Function.surjInv hf) x) =
      x := by
    rw [← AlgHom.comp_apply, fiberwiseMul_comp,
      show f ∘ Function.surjInv hf = id from funext (Function.surjInv_eq hf),
      fiberwiseMul_id, AlgHom.id_apply]
  conv_lhs => rw [← hsec, ← mul_one (fiberwiseMul f _)]
  exact barNatanFiberwiseSplit_fiberwiseMul_mul R a b f _ 1

theorem barNatanFiberwiseMul_fiberwiseSplit
    {ρ σ υ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq σ] [DecidableEq υ]
    {f : ρ → σ} (hf : Function.Surjective f) {g : ρ → υ} {h : σ → υ} (hgh : h ∘ f = g)
    (x : BarNatanCircleTensor R a b σ) :
    fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) g
        (barNatanFiberwiseSplit R a b f x) =
      fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) h x *
        fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) g
          (barNatanFiberwiseSplit R a b f 1) := by
  classical
  rw [barNatanFiberwiseSplit_eq_fiberwiseMul_surjInv_mul R a b hf x, map_mul]
  congr 1
  rw [← AlgHom.comp_apply, fiberwiseMul_comp]
  have hsec : g ∘ Function.surjInv hf = h := by
    rw [← hgh, Function.comp_assoc,
      show f ∘ Function.surjInv hf = id from funext (Function.surjInv_eq hf), Function.comp_id]
  rw [hsec]

theorem barNatanFiberwiseSplit_fiberwiseMul_of_comp_eq
    {ρ σ τ υ : Type*} [Fintype ρ] [Fintype σ] [Fintype τ] [Fintype υ]
    [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
    {f' : ρ → σ} (hf' : Function.Surjective f') {g' : ρ → υ} {f : σ → τ} {g : υ → τ}
    (hcomm : f ∘ f' = g ∘ g')
    (hone : fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) g'
        (barNatanFiberwiseSplit R a b f' 1) = barNatanFiberwiseSplit R a b g 1)
    (x : BarNatanCircleTensor R a b σ) :
    barNatanFiberwiseSplit R a b g
        (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f x) =
      fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) g'
        (barNatanFiberwiseSplit R a b f' x) := by
  classical
  have hx : x = fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f'
      (fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) (Function.surjInv hf') x) := by
    rw [← AlgHom.comp_apply, fiberwiseMul_comp,
      show f' ∘ Function.surjInv hf' = id from funext (Function.surjInv_eq hf'),
      fiberwiseMul_id, AlgHom.id_apply]
  rw [hx, ← AlgHom.comp_apply, fiberwiseMul_comp, hcomm, ← fiberwiseMul_comp, AlgHom.comp_apply,
    ← mul_one (fiberwiseMul g _), barNatanFiberwiseSplit_fiberwiseMul_mul,
    ← mul_one (fiberwiseMul f' _), barNatanFiberwiseSplit_fiberwiseMul_mul, map_mul, hone]

/-- Explicit Bar-Natan split of `1` along a two-to-one saddle correspondence `f : σ → τ` merging
two distinct circles `p ≠ q` into one: `Δ_{a,b}(1) = ω_p + ω_q - b • 1`. -/
theorem barNatanFiberwiseSplit_one_of_eq_iff
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (hf : Function.Surjective f) {p q : σ} (hpq : p ≠ q)
    (hfeq : ∀ x y, f x = f y ↔ x = y ∨ (x = p ∨ x = q) ∧ (y = p ∨ y = q)) :
    barNatanFiberwiseSplit R a b f 1 =
      singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b) p QuadraticAlgebra.omega +
        singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b) q QuadraticAlgebra.omega -
        b • (1 : BarNatanCircleTensor R a b σ) := by
  apply (barNatanCircleDuality R a b σ).injective; apply (barNatanDualCircleBasis R a b σ).ext
  intro l
  have h_upd (r : σ) : singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b) r QuadraticAlgebra.omega =
      barNatanCircleBasis R a b σ (Function.update (fun _ ↦ false) r true) := by
    rw [barNatanCircleBasis_apply, singleAlgHom_apply]
    congr 1; funext i; by_cases hi : i = r <;> simp [hi]
  have hpair_rhs :
      barNatanCircleDuality R a b σ
        (singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b) p QuadraticAlgebra.omega +
          singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b) q QuadraticAlgebra.omega -
          b • (1 : BarNatanCircleTensor R a b σ)) (barNatanDualCircleBasis R a b σ l) =
      (if Function.update (fun _ ↦ false) p true = l then 1 else 0) +
        (if Function.update (fun _ ↦ false) q true = l then 1 else 0) -
        b * (if (fun _ ↦ false) = l then 1 else 0) := by
    rw [h_upd p, h_upd q, ← barNatanCircleBasis_const_false R a b σ, map_sub, map_add, map_smul,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      barNatanCircleDuality_comm R a b _ (barNatanDualCircleBasis R a b σ l),
      barNatanCircleDuality_comm R a b _ (barNatanDualCircleBasis R a b σ l),
      barNatanCircleDuality_comm R a b _ (barNatanDualCircleBasis R a b σ l),
      barNatanCircleDuality_dualBasis_basis, barNatanCircleDuality_dualBasis_basis,
      barNatanCircleDuality_dualBasis_basis]
    simp only [eq_comm]
  rw [barNatanCircleDuality_fiberwiseSplit, hpair_rhs, barNatanCircleDuality_apply, one_mul,
    barNatanDualCircleBasis_apply, fiberwiseMul_tprod_eq_tprod_prod, barNatanCircleCounit_tprod]
  have hfib_pq : Finset.univ.filter (fun i ↦ f i = f p) = {p, q} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hfeq i p]; tauto
  have hfib_other (j : τ) (hj : j ≠ f p) :
      ∃ i : σ, i ≠ p ∧ i ≠ q ∧ Finset.univ.filter (fun x ↦ f x = j) = {i} := by
    obtain ⟨i, rfl⟩ := hf j
    have hip : i ≠ p := fun h ↦ hj (h ▸ rfl)
    have hiq : i ≠ q := fun h ↦ hj (by
      rw [h, (hfeq q p).mpr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)])
    refine ⟨i, hip, hiq, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hfeq x i]; tauto
  by_cases hspec : ∃ i : σ, i ≠ p ∧ i ≠ q ∧ l i = true
  · obtain ⟨i₀, hi₀p, hi₀q, hli₀⟩ := hspec
    have hfne : f i₀ ≠ f p := fun h ↦ by
      rcases (hfeq i₀ p).mp h with rfl | ⟨rfl | rfl, -⟩ <;> contradiction
    obtain ⟨i₁, -, -, hset⟩ := hfib_other (f i₀) hfne
    obtain rfl : i₀ = i₁ := Finset.mem_singleton.mp
      (hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hzero : QuadraticAlgebra.barNatanCounit a b (∏ x ∈ Finset.univ.filter (fun x ↦ f x = f i₀),
        barNatanDualLabelBasis R a b (l x)) = 0 := by
      rw [hset, Finset.prod_singleton, hli₀, barNatanDualLabelBasis_true,
        QuadraticAlgebra.barNatanCounit_one]
    rw [Finset.prod_eq_zero (Finset.mem_univ (f i₀)) hzero]
    have hnp : Function.update (fun _ ↦ false) p true ≠ l := fun h ↦ by
      have := congrFun h i₀; simp [hi₀p, hli₀] at this
    have hnq : Function.update (fun _ ↦ false) q true ≠ l := fun h ↦ by
      have := congrFun h i₀; simp [hi₀q, hli₀] at this
    have hn0 : (fun _ ↦ false) ≠ l := fun h ↦ by have := congrFun h i₀; simp [hli₀] at this
    simp [hnp, hnq, hn0]
  · push Not at hspec
    have hspec' (i : σ) (hp : i ≠ p) (hq : i ≠ q) : l i = false :=
      Bool.eq_false_iff.mpr (hspec i hp hq)
    have hprod_other (j : τ) (hj : j ≠ f p) :
        QuadraticAlgebra.barNatanCounit a b
          (∏ x ∈ Finset.univ.filter (fun x ↦ f x = j), barNatanDualLabelBasis R a b (l x)) = 1 := by
      obtain ⟨i, hip, hiq, hset⟩ := hfib_other j hj
      rw [hset, Finset.prod_singleton, hspec' i hip hiq, barNatanDualLabelBasis_false]
      simp [QuadraticAlgebra.barNatanCounit_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (f p)),
      Finset.prod_eq_one (fun j hj ↦ hprod_other j (Finset.ne_of_mem_erase hj)), mul_one,
      hfib_pq, Finset.prod_pair hpq]
    have hpq_upd : Function.update (fun _ : σ ↦ false) p true ≠
        Function.update (fun _ : σ ↦ false) q true := fun h ↦ by
      have := congrFun h p; simp [hpq] at this
    have hupd_ne_zero (r : σ) : Function.update (fun _ : σ ↦ false) r true ≠ fun _ ↦ false :=
      fun h ↦ by have := congrFun h r; simp at this
    cases hlp : l p <;> cases hlq : l q
    · obtain rfl : l = fun _ ↦ false := funext fun x ↦ by
        by_cases hxp : x = p; · exact hxp ▸ hlp
        by_cases hxq : x = q; · exact hxq ▸ hlq
        exact hspec' x hxp hxq
      simp [hupd_ne_zero p, hupd_ne_zero q]
    · obtain rfl : l = Function.update (fun _ ↦ false) q true := funext fun x ↦ by
        by_cases hxq : x = q; · subst hxq; simp [hlq]
        by_cases hxp : x = p; · subst hxp; simp [hpq, hlp]
        simp [hxq, hspec' x hxp hxq]
      simp [hpq_upd, (hupd_ne_zero q).symm]
    · obtain rfl : l = Function.update (fun _ ↦ false) p true := funext fun x ↦ by
        by_cases hxp : x = p; · subst hxp; simp [hlp]
        by_cases hxq : x = q; · subst hxq; simp [hpq.symm, hlq]
        simp [hxp, hspec' x hxp hxq]
      simp [hpq_upd.symm, (hupd_ne_zero p).symm]
    · have hnp : Function.update (fun _ ↦ false) p true ≠ l := fun h ↦ by
        have := congrFun h q; simp [hpq.symm, hlq] at this
      have hnq : Function.update (fun _ ↦ false) q true ≠ l := fun h ↦ by
        have := congrFun h p; simp [hpq, hlp] at this
      have hn0 : (fun _ ↦ false) ≠ l := fun h ↦ by have := congrFun h p; simp [hlp] at this
      simp [hnp, hnq, hn0]

end CircleTensors

/-! ### 2. Deformed Cube of Resolutions, Bar-Natan and Lee Cochain Complexes -/

section DeformedCube

variable {n : ℕ} (D : PDCode n) (R : Type u) [CommRing R] (a b : R)

/-- Merge saddle map on `BarNatanCircleTensor R a b` when `#(D.circlesAt s c) = 2`. -/
noncomputable def barNatanMergeMap {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2) :
    BarNatanCircleTensor R a b (D.ResolvedCircle s) →ₐ[R]
      BarNatanCircleTensor R a b (D.ResolvedCircle t) :=
  fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b)
    (D.saddleResolvedCircleMap hst (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs))

/-- Split saddle map on `BarNatanCircleTensor R a b` when `#(D.circlesAt t c) = 2`. -/
noncomputable def barNatanSplitMap {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (ht : #(D.circlesAt t c) = 2) :
    BarNatanCircleTensor R a b (D.ResolvedCircle s) →ₗ[R]
      BarNatanCircleTensor R a b (D.ResolvedCircle t) :=
  barNatanFiberwiseSplit R a b (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
    (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj ↦ (hst j hj).symm) hc.symm ht))

theorem barNatanSplitMap_one {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (ht : #(D.circlesAt t c) = 2) :
    barNatanSplitMap D R a b hst hc ht 1 =
      singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b)
          (Sum.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle t) QuadraticAlgebra.omega +
        singleAlgHom (A := fun _ ↦ QuadraticAlgebra R a b)
          (Sum.inl ⟦D.crossing c 2⟧ : D.ResolvedCircle t) QuadraticAlgebra.omega -
        b • (1 : BarNatanCircleTensor R a b (D.ResolvedCircle t)) := by
  have hts : ∀ j, j ≠ c → t j = s j := fun j hj ↦ (hst j hj).symm
  have hs := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht
  exact barNatanFiberwiseSplit_one_of_eq_iff R a b
    (D.saddleResolvedCircleMap_surjective hts hs)
    (fun h ↦ (D.card_circlesAt_eq_two_iff t c).mp ht (Sum.inl.inj h))
    (D.saddleResolvedCircleMap_eq_iff hts hs)

/-- Deformed Bar-Natan saddle edge map along a cube edge `s → t` at crossing `c`. -/
noncomputable def barNatanEdgeMap {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) :
    BarNatanCircleTensor R a b (D.ResolvedCircle s) →ₗ[R]
      BarNatanCircleTensor R a b (D.ResolvedCircle t) :=
  if hs : #(D.circlesAt s c) = 2 then (barNatanMergeMap D R a b hst hc hs).toLinearMap
  else barNatanSplitMap D R a b hst hc (h.resolve_left hs)

@[simp] theorem barNatanEdgeMap_eq_merge {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) (hs : #(D.circlesAt s c) = 2) :
    barNatanEdgeMap D R a b hst hc h = (barNatanMergeMap D R a b hst hc hs).toLinearMap :=
  dite_eq_left hs

@[simp] theorem barNatanEdgeMap_eq_split {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) (ht : #(D.circlesAt t c) = 2) :
    barNatanEdgeMap D R a b hst hc h = barNatanSplitMap D R a b hst hc ht := by
  have hs := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj ↦ (hst j hj).symm)
    hc.symm ht
  exact dite_eq_right (by omega)

private theorem forall_card_circlesAt_eq_one_of_eq_of_ne' {t t' : Fin n → Bool} {c c' : Fin n}
    (hc : #(D.circlesAt t' c) = 1) (hc' : #(D.circlesAt t' c') = 1)
    (h : ∀ j, j ≠ c → j ≠ c' → t j = t' j) (j : Fin n) (hj : t j ≠ t' j) :
    #(D.circlesAt t' j) = 1 := by
  by_cases hjc : j = c; · exact hjc ▸ hc
  by_cases hjc' : j = c'; · exact hjc' ▸ hc'
  exact absurd (h j hjc hjc') hj

private theorem barNatanSplit_comp_merge_comm {s t₁ t₂ u : Fin n → Bool} {c c' : Fin n}
    (hst₁ : ∀ j, j ≠ c → s j = t₁ j) (hc₁ : s c ≠ t₁ c)
    (ht₁u : ∀ j, j ≠ c' → t₁ j = u j) (hc₁' : t₁ c' ≠ u c')
    (hst₂ : ∀ j, j ≠ c' → s j = t₂ j) (hc₂ : s c' ≠ t₂ c')
    (ht₂u : ∀ j, j ≠ c → t₂ j = u j) (hc₂' : t₂ c ≠ u c)
    (a₁ : #(D.circlesAt s c) = 2) (a₁' : #(D.circlesAt u c') = 2)
    (a₂ : #(D.circlesAt t₂ c') = 2) (a₂' : #(D.circlesAt t₂ c) = 2) :
    barNatanSplitMap D R a b ht₁u hc₁' a₁' ∘ₗ (barNatanMergeMap D R a b hst₁ hc₁ a₁).toLinearMap =
      (barNatanMergeMap D R a b ht₂u hc₂' a₂').toLinearMap ∘ₗ
        barNatanSplitMap D R a b hst₂ hc₂ a₂ := by
  have hone : barNatanMergeMap D R a b ht₂u hc₂' a₂' (barNatanSplitMap D R a b hst₂ hc₂ a₂ 1) =
      barNatanSplitMap D R a b ht₁u hc₁' a₁' 1 := by
    simp only [barNatanSplitMap_one, map_sub, map_add, map_smul, map_one, barNatanMergeMap,
      fiberwiseMul_singleAlgHom, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, barNatanSplitMap, barNatanMergeMap]
    at hone ⊢
  exact barNatanFiberwiseSplit_fiberwiseMul_of_comp_eq R a b
    (D.saddleResolvedCircleMap_surjective _ _)
    (D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)) hone x

/-- Square-face commutativity of the deformed Bar-Natan / Lee cube of resolutions for arbitrary
parameters `a, b : R` across all six merge/split configurations. -/
theorem barNatanEdgeMap_comp_comm {s t₁ t₂ u : Fin n → Bool} {c c' : Fin n}
    (hst₁ : ∀ j, j ≠ c → s j = t₁ j) (hc₁ : s c ≠ t₁ c)
    (ht₁u : ∀ j, j ≠ c' → t₁ j = u j) (hc₁' : t₁ c' ≠ u c')
    (hst₂ : ∀ j, j ≠ c' → s j = t₂ j) (hc₂ : s c' ≠ t₂ c')
    (ht₂u : ∀ j, j ≠ c → t₂ j = u j) (hc₂' : t₂ c ≠ u c)
    (h₁ : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t₁ c) = 2)
    (h₁' : #(D.circlesAt t₁ c') = 2 ∨ #(D.circlesAt u c') = 2)
    (h₂ : #(D.circlesAt s c') = 2 ∨ #(D.circlesAt t₂ c') = 2)
    (h₂' : #(D.circlesAt t₂ c) = 2 ∨ #(D.circlesAt u c) = 2) :
    barNatanEdgeMap D R a b ht₁u hc₁' h₁' ∘ₗ barNatanEdgeMap D R a b hst₁ hc₁ h₁ =
      barNatanEdgeMap D R a b ht₂u hc₂' h₂' ∘ₗ barNatanEdgeMap D R a b hst₂ hc₂ h₂ := by
  rcases D.card_resolvedCircle_of_saddle hst₁ hc₁ h₁ with ⟨a₁, n₁⟩ | ⟨a₁, n₁⟩ <;>
    rcases D.card_resolvedCircle_of_saddle ht₁u hc₁' h₁' with ⟨a₁', n₁'⟩ | ⟨a₁', n₁'⟩ <;>
    rcases D.card_resolvedCircle_of_saddle hst₂ hc₂ h₂ with ⟨a₂, n₂⟩ | ⟨a₂, n₂⟩ <;>
    rcases D.card_resolvedCircle_of_saddle ht₂u hc₂' h₂' with ⟨a₂', n₂'⟩ | ⟨a₂', n₂'⟩ <;>
    try omega
  · rw [barNatanEdgeMap_eq_merge D R a b _ _ _ a₁, barNatanEdgeMap_eq_merge D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_merge D R a b _ _ _ a₂, barNatanEdgeMap_eq_merge D R a b _ _ _ a₂',
      ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap]
    congr 1; simp only [barNatanMergeMap, fiberwiseMul_comp]; congr 1
    exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)
  · rw [barNatanEdgeMap_eq_merge D R a b _ _ _ a₁, barNatanEdgeMap_eq_split D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_merge D R a b _ _ _ a₂, barNatanEdgeMap_eq_split D R a b _ _ _ a₂']
    have ht₁c := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ a₁
    have ht₁c' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
      (fun j hj ↦ (ht₁u j hj).symm) hc₁'.symm a₁'
    have ht₂c' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ a₂
    have ht₂c := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
      (fun j hj ↦ (ht₂u j hj).symm) hc₂'.symm a₂'
    have h₁₂ := forall_card_circlesAt_eq_one_of_eq_of_ne' D (t := t₁) ht₂c ht₂c'
      fun j hjc hjc' ↦ by rw [← hst₁ j hjc, hst₂ j hjc']
    have h₂₁ := forall_card_circlesAt_eq_one_of_eq_of_ne' D (t := t₂) ht₁c ht₁c'
      fun j hjc hjc' ↦ by rw [← hst₂ j hjc', hst₁ j hjc]
    let e : D.ResolvedCircle t₁ ≃ D.ResolvedCircle t₂ :=
      { toFun := D.coarseningResolvedCircleMap h₁₂
        invFun := D.coarseningResolvedCircleMap h₂₁
        left_inv := fun C ↦ congrFun (D.resolvedCircle_funext (φ := _ ∘ _) (ψ := id)
          (by simp) (by simp) (by simp) (by simp)) C
        right_inv := fun C ↦ congrFun (D.resolvedCircle_funext (φ := _ ∘ _) (ψ := id)
          (by simp) (by simp) (by simp) (by simp)) C }
    simp only [barNatanSplitMap, barNatanMergeMap]
    rw [← barNatanFiberwiseSplit_comp_fiberwiseMul_equiv_comp R a b e]
    congr 2
    · exact D.resolvedCircle_funext (by simp [e]) (by simp) (by simp [e]) (by simp)
    · congr 1; exact D.resolvedCircle_funext (by simp [e]) (by simp) (by simp [e]) (by simp)
  · rw [barNatanEdgeMap_eq_merge D R a b _ _ _ a₁, barNatanEdgeMap_eq_split D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_split D R a b _ _ _ a₂, barNatanEdgeMap_eq_merge D R a b _ _ _ a₂']
    exact barNatanSplit_comp_merge_comm D R a b hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂' a₁ a₁' a₂ a₂'
  · rw [barNatanEdgeMap_eq_split D R a b _ _ _ a₁, barNatanEdgeMap_eq_merge D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_merge D R a b _ _ _ a₂, barNatanEdgeMap_eq_split D R a b _ _ _ a₂']
    exact (barNatanSplit_comp_merge_comm D R a b hst₂ hc₂ ht₂u hc₂' hst₁ hc₁ ht₁u hc₁'
      a₂ a₂' a₁ a₁').symm
  · rw [barNatanEdgeMap_eq_split D R a b _ _ _ a₁, barNatanEdgeMap_eq_merge D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_split D R a b _ _ _ a₂, barNatanEdgeMap_eq_merge D R a b _ _ _ a₂']
    have huc := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two ht₂u hc₂' a₂'
    have huc' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two ht₁u hc₁' a₁'
    have hsu := forall_card_circlesAt_eq_one_of_eq_of_ne' D (t := s) huc huc'
      fun j hjc hjc' ↦ (hst₁ j hjc).trans (ht₁u j hjc')
    have hcc' : (⟦D.crossing c 0⟧ : D.CrossingCircle u) = ⟦D.crossing c' 0⟧ := by
      have h := (D.saddleResolvedCircleMap_eq_iff ht₁u huc' (.inl ⟦D.crossing c 0⟧)
        (.inl ⟦D.crossing c 2⟧)).mp (by
          simp only [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk, Sum.inl.injEq]
          exact (D.card_circlesAt_eq_one_iff u c).mp huc)
      rcases h with h | ⟨h | h, -⟩
      · exact absurd (Sum.inl.inj h) ((D.card_circlesAt_eq_two_iff t₁ c).mp a₁)
      · simpa only [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
          Sum.inl.injEq] using congrArg (D.saddleResolvedCircleMap ht₁u huc') h
      · have h' := congrArg (D.saddleResolvedCircleMap ht₁u huc') h
        simp only [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
          Sum.inl.injEq] at h'
        rwa [((D.card_circlesAt_eq_one_iff u c').mp huc').symm] at h'
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, barNatanSplitMap, barNatanMergeMap]
    rw [barNatanFiberwiseMul_fiberwiseSplit R a b (D.saddleResolvedCircleMap_surjective _ _)
        (h := D.coarseningResolvedCircleMap hsu)
        (D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)) x,
      barNatanFiberwiseMul_fiberwiseSplit R a b (D.saddleResolvedCircleMap_surjective _ _)
        (h := D.coarseningResolvedCircleMap hsu)
        (D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)) x]
    congr 1
    change barNatanMergeMap D R a b ht₁u hc₁' a₁' (barNatanSplitMap D R a b hst₁ hc₁ a₁ 1) =
      barNatanMergeMap D R a b ht₂u hc₂' a₂' (barNatanSplitMap D R a b hst₂ hc₂ a₂ 1)
    simp only [barNatanSplitMap_one, map_sub, map_add, map_smul, map_one, barNatanMergeMap,
      fiberwiseMul_singleAlgHom, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
      ((D.card_circlesAt_eq_one_iff u c).mp huc).symm,
      ((D.card_circlesAt_eq_one_iff u c').mp huc').symm, hcc']
  · rw [barNatanEdgeMap_eq_split D R a b _ _ _ a₁, barNatanEdgeMap_eq_split D R a b _ _ _ a₁',
      barNatanEdgeMap_eq_split D R a b _ _ _ a₂, barNatanEdgeMap_eq_split D R a b _ _ _ a₂']
    simp only [barNatanSplitMap, barNatanFiberwiseSplit_comp]
    congr 1
    exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)

private noncomputable def covByCrossing {S T : Finset (Fin n)} (h : S ⋖ T) : Fin n :=
  h.exists_finset_insert.choose
private theorem covByCrossing_notMem {S T : Finset (Fin n)} (h : S ⋖ T) : covByCrossing h ∉ S :=
  h.exists_finset_insert.choose_spec.1
private theorem insert_covByCrossing {S T : Finset (Fin n)} (h : S ⋖ T) :
    insert (covByCrossing h) S = T := h.exists_finset_insert.choose_spec.2
private theorem covByCrossing_mem {S T : Finset (Fin n)} (h : S ⋖ T) : covByCrossing h ∈ T :=
  (insert_covByCrossing h).subset (mem_insert_self _ _)
private theorem covByCrossing_eq {S T : Finset (Fin n)} (h : S ⋖ T) {c : Fin n}
    (hcS : c ∉ S) (hcT : c ∈ T) : covByCrossing h = c := by
  rw [← insert_covByCrossing h] at hcT; exact ((mem_insert.mp hcT).resolve_right hcS).symm

private noncomputable def barNatanCubeEdgeMap (hD : D.IsPlanar) {S T : Finset (Fin n)}
    (h : S ⋖ T) :
    BarNatanCircleTensor R a b (D.ResolvedCircle (PDCode.cubeState S)) →ₗ[R]
      BarNatanCircleTensor R a b (D.ResolvedCircle (PDCode.cubeState T)) :=
  barNatanEdgeMap D R a b
    (PDCode.cubeState_eq_of_covBy h (covByCrossing_notMem h) (covByCrossing_mem h))
    (PDCode.cubeState_ne_of_notMem_of_mem (covByCrossing_notMem h) (covByCrossing_mem h))
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
      (PDCode.cubeState_eq_of_covBy h (covByCrossing_notMem h) (covByCrossing_mem h))
      (PDCode.cubeState_ne_of_notMem_of_mem (covByCrossing_notMem h) (covByCrossing_mem h)))

private theorem barNatanCubeEdgeMap_eq (hD : D.IsPlanar) {S T : Finset (Fin n)} (h : S ⋖ T)
    {c : Fin n} (hcS : c ∉ S) (hcT : c ∈ T) :
    barNatanCubeEdgeMap D R a b hD h =
      barNatanEdgeMap D R a b
        (PDCode.cubeState_eq_of_covBy h hcS hcT)
        (PDCode.cubeState_ne_of_notMem_of_mem hcS hcT)
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (PDCode.cubeState_eq_of_covBy h hcS hcT)
          (PDCode.cubeState_ne_of_notMem_of_mem hcS hcT)) := by
  obtain rfl := covByCrossing_eq h hcS hcT; rfl

private theorem barNatanCubeEdge_comp (hD : D.IsPlanar) {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U) :
    ModuleCat.ofHom (barNatanCubeEdgeMap D R a b hD h₁) ≫
        ModuleCat.ofHom (barNatanCubeEdgeMap D R a b hD h₁') =
      ModuleCat.ofHom (barNatanCubeEdgeMap D R a b hD h₂) ≫
        ModuleCat.ofHom (barNatanCubeEdgeMap D R a b hD h₂') := by
  obtain rfl | hT := eq_or_ne T₁ T₂; · rfl
  have hcc' : covByCrossing h₁ ≠ covByCrossing h₂ := fun h ↦
    hT (by rw [← insert_covByCrossing h₁, ← insert_covByCrossing h₂, h])
  have hcT₂ : covByCrossing h₁ ∉ T₂ := by
    rw [← insert_covByCrossing h₂, mem_insert, not_or]; exact ⟨hcc', covByCrossing_notMem h₁⟩
  have hc'T₁ : covByCrossing h₂ ∉ T₁ := by
    rw [← insert_covByCrossing h₁, mem_insert, not_or]; exact ⟨hcc'.symm, covByCrossing_notMem h₂⟩
  rw [barNatanCubeEdgeMap_eq D R a b hD h₁' hc'T₁ (h₂'.le (covByCrossing_mem h₂)),
    barNatanCubeEdgeMap_eq D R a b hD h₂' hcT₂ (h₁'.le (covByCrossing_mem h₁)),
    ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  congr 1
  exact barNatanEdgeMap_comp_comm D R a b _ _ _ _ _ _ _ _ _ _ _ _

/-- Total deformed Bar-Natan cube functor `Finset (Fin n) ⥤ ModuleCat.{u} R` of a planar diagram
`D` over `QuadraticAlgebra R a b`. -/
noncomputable def barNatanResolutionCube (hD : D.IsPlanar) : Finset (Fin n) ⥤ ModuleCat.{u} R :=
  Functor.ofCubeEdges
    (X := fun S ↦
      ModuleCat.of R (BarNatanCircleTensor R a b (D.ResolvedCircle (PDCode.cubeState S))))
    (fun _ _ h ↦ ModuleCat.ofHom (barNatanCubeEdgeMap D R a b hD h))
    (fun _ _ _ _ h₁ h₁' h₂ h₂' ↦ barNatanCubeEdge_comp D R a b hD h₁ h₁' h₂ h₂')

private noncomputable def piTensorAlgHom {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : A →ₐ[R] B) :
    PiTensorProduct R (fun _ : ι ↦ A) →ₐ[R] PiTensorProduct R (fun _ : ι ↦ B) :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι _).compLinearMap
      fun i ↦ ((singleAlgHom (A := fun _ ↦ B) i).comp e).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun _ _ ↦ by simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])

private theorem piTensorAlgHom_single {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : A →ₐ[R] B) (i : ι) (x : A) :
    piTensorAlgHom R e (singleAlgHom i x) = singleAlgHom i (e x) := by
  unfold piTensorAlgHom; rw [singleAlgHom_apply]
  change PiTensorProduct.lift _ (tprod R _) = _; rw [PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans (by simp)
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one, map_one]

/-- Algebra equivalence `BarNatanCircleTensor R 0 0 ι ≃ₐ[R] Khovanov.CircleTensor R ι`. -/
noncomputable def barNatanCircleZeroAlgEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BarNatanCircleTensor R 0 0 ι ≃ₐ[R] Khovanov.CircleTensor R ι :=
  AlgEquiv.ofAlgHom
    (piTensorAlgHom R QuadraticAlgebra.algEquivDualNumber.toAlgHom)
    (piTensorAlgHom R QuadraticAlgebra.algEquivDualNumber.symm.toAlgHom)
    (algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [piTensorAlgHom_single, piTensorAlgHom_single]
      exact congrArg (singleAlgHom i) (QuadraticAlgebra.algEquivDualNumber.apply_symm_apply x))
    (algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [piTensorAlgHom_single, piTensorAlgHom_single]
      exact congrArg (singleAlgHom i) (QuadraticAlgebra.algEquivDualNumber.symm_apply_apply x))

end DeformedCube

section OrientedComplexes

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- Normalized Bar-Natan `(a, b)`-deformed cochain complex `CK_{a,b}^•(D; R)` of a planar oriented
link diagram `D`, shifted so that cohomological degree `i` corresponds to `|S| = i + n_-(D)`. -/
noncomputable def barNatanComplex (a b : R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} R) D.negativeCrossingCount).obj
    (barNatanResolutionCube D.toPDCode R a b hD).cubeComplex

/-- Bar-Natan `(a, b)`-deformed link cohomology `H^i_{a,b}(D; R)` in cohomological degree `i`. -/
noncomputable abbrev barNatanHomology (a b : R) (i : ℤ) : ModuleCat.{u} R :=
  (barNatanComplex D hD R a b).homology i
/-- Lee's deformed cochain complex `CK_Lee^•(D; R)` (`a = 1, b = 0`, over `R[ω] / (ω² - 1)`). -/
noncomputable abbrev leeComplex : CochainComplex (ModuleCat.{u} R) ℤ := barNatanComplex D hD R 1 0
/-- Lee link cohomology `H^i_Lee(D; R)` in cohomological degree `i`. -/
noncomputable abbrev leeHomology (i : ℤ) : ModuleCat.{u} R := barNatanHomology D hD R 1 0 i
/-- Equivariant Bar-Natan cochain complex `CK_{0,h}^•(D; R)` (`ω² = h ω`). -/
noncomputable abbrev equivariantBarNatanComplex (h : R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  barNatanComplex D hD R 0 h
/-- Equivariant Bar-Natan cohomology `H^i_{0,h}(D; R)`. -/
noncomputable abbrev equivariantBarNatanHomology (h : R) (i : ℤ) : ModuleCat.{u} R :=
  barNatanHomology D hD R 0 h i

theorem isZero_barNatanComplex_X_of_notMem_Icc (a b : R) {i : ℤ}
    (hi : i ∉ Set.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount) :
    Limits.IsZero ((barNatanComplex D hD R a b).X i) := by
  change Limits.IsZero ((barNatanResolutionCube D.toPDCode R a b hD).cubeComplex.X
    (i + D.negativeCrossingCount))
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · exact Functor.isZero_cubeComplex_X_of_neg _ (by omega)
  · apply Functor.isZero_cubeComplex_X_of_card_lt
    have hsum := D.positiveCrossingCount_add_negativeCrossingCount
    simp only [Fintype.card_fin]; omega

theorem isZero_barNatanHomology_of_notMem_Icc (a b : R) {i : ℤ}
    (hi : i ∉ Set.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount) :
    Limits.IsZero (barNatanHomology D hD R a b i) :=
  (HomologicalComplex.ExactAt.of_isZero
    (isZero_barNatanComplex_X_of_notMem_Icc D hD R a b hi)).isZero_homology

end OrientedComplexes

/-! ### 3. Ascending Quantum Filtration and Rasmussen's `s`-Invariant -/

section QuantumFiltration

variable (R : Type u) [CommRing R] (a b : R)

/-- Ascending quantum filtration submodule `F^q` on `BarNatanCircleTensor R a b ι`, spanned by
circle labellings `l : ι → Bool` of quantum degree `Khovanov.labelingQuantumDegree ι l ≥ q`. -/
noncomputable def barNatanCircleFiltration (ι : Type*) [Fintype ι] (q : ℤ) :
    Submodule R (BarNatanCircleTensor R a b ι) :=
  Submodule.span R
    ((barNatanCircleBasis R a b ι) ''
      {l : ι → Bool | q ≤ Khovanov.labelingQuantumDegree ι l})

theorem barNatanCircleFiltration_antitone (ι : Type*) [Fintype ι] :
    Antitone (barNatanCircleFiltration R a b ι) :=
  fun _ _ hq ↦ Submodule.span_mono (Set.image_mono fun _ hl ↦ le_trans hq hl)

theorem mem_barNatanCircleFiltration_iff {ι : Type*} [Fintype ι] {q : ℤ}
    (x : BarNatanCircleTensor R a b ι) :
    x ∈ barNatanCircleFiltration R a b ι q ↔
      ∀ l : ι → Bool, (barNatanCircleBasis R a b ι).repr x l ≠ 0 →
        q ≤ Khovanov.labelingQuantumDegree ι l := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ hk =>
      rcases hk with ⟨k, hk, rfl⟩
      intro l hl; rw [Module.Basis.repr_self, Finsupp.single_apply] at hl
      by_cases hkl : k = l; · exact hkl ▸ hk
      · simp [hkl] at hl
    | zero => intro l hl; simp at hl
    | add y z _ _ ihy ihz =>
      intro l hl; rw [map_add, Finsupp.add_apply] at hl
      by_cases hy : (barNatanCircleBasis R a b ι).repr y l = 0
      · rw [hy, zero_add] at hl; exact ihz l hl
      · exact ihy l hy
    | smul r y _ ihy =>
      intro l hl; rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hl
      exact ihy l (right_ne_zero_of_mul hl)
  · rw [← (barNatanCircleBasis R a b ι).sum_equivFun x]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [Module.Basis.equivFun_apply]
    by_cases hl : (barNatanCircleBasis R a b ι).repr x l = 0
    · simp [hl]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hx l hl, rfl⟩)

theorem barNatanCircleFiltration_eq_top_of_le {ι : Type*} [Fintype ι] {q : ℤ}
    (hq : q ≤ -(Fintype.card ι : ℤ)) :
    barNatanCircleFiltration R a b ι q = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_barNatanCircleFiltration_iff]; intro l _
  linarith [neg_le_of_abs_le (Khovanov.abs_labelingQuantumDegree_le l)]

theorem barNatanCircleFiltration_eq_bot_of_lt {ι : Type*} [Fintype ι] {q : ℤ}
    (hq : (Fintype.card ι : ℤ) < q) :
    barNatanCircleFiltration R a b ι q = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [mem_barNatanCircleFiltration_iff] at hx
  apply (barNatanCircleBasis R a b ι).repr.injective; ext l
  simp only [map_zero, Finsupp.zero_apply]
  by_contra hne
  linarith [hx l hne, le_of_abs_le (Khovanov.abs_labelingQuantumDegree_le l)]

private lemma labelingQuantumDegree_fiber_bound {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : σ → τ) (l : σ → Bool) (m : τ → Bool)
    (hm : ∀ j : τ, m j = true → ∃ i : σ, f i = j ∧ l i = true) :
    Khovanov.labelingQuantumDegree σ l + ((Fintype.card τ : ℤ) - Fintype.card σ) ≤
      Khovanov.labelingQuantumDegree τ m := by
  classical
  rw [Khovanov.labelingQuantumDegree_eq, Khovanov.labelingQuantumDegree_eq]
  suffices hcard : #{j : τ | m j = true} ≤ #{i : σ | l i = true} by omega
  calc #{j : τ | m j = true}
      ≤ ((Finset.univ.filter (fun i : σ ↦ l i = true)).image f).card :=
        Finset.card_le_card fun j hj ↦ by
          obtain ⟨i, rfl, hli⟩ := hm j (Finset.mem_filter.mp hj).2
          exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hli⟩)
    _ ≤ #{i : σ | l i = true} := Finset.card_image_le

/-- Multiplying along `f : σ → τ` shifts quantum filtration degree by at least `|τ| - |σ|`. -/
theorem barNatanFiberwiseMul_mem_filtration {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) {q : ℤ} {x : BarNatanCircleTensor R a b σ}
    (hx : x ∈ barNatanCircleFiltration R a b σ q) :
    fiberwiseMul (R := R) (A := fun _ ↦ QuadraticAlgebra R a b) f x ∈
      barNatanCircleFiltration R a b τ (q + ((Fintype.card τ : ℤ) - Fintype.card σ)) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  | mem _ hl =>
    rcases hl with ⟨l, hl, rfl⟩
    have hl' : q ≤ Khovanov.labelingQuantumDegree σ l := hl
    rw [barNatanCircleBasis_apply, fiberwiseMul_tprod_eq_tprod_prod,
      mem_barNatanCircleFiltration_iff]
    intro m hm; rw [barNatanCircleBasis_repr_tprod] at hm
    have hfb : Khovanov.labelingQuantumDegree σ l + ((Fintype.card τ : ℤ) - Fintype.card σ) ≤
        Khovanov.labelingQuantumDegree τ m :=
      labelingQuantumDegree_fiber_bound f l m fun j hmj ↦ by
        by_contra hall; push Not at hall
        have hprod_one :
            (∏ i ∈ Finset.univ.filter (fun i ↦ f i = j), barNatanLabelBasis R a b (l i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp [Bool.eq_false_iff.mpr (hall i (Finset.mem_filter.mp hi).2)]
        have hcoord : (barNatanLabelBasis R a b).repr
            (∏ i ∈ Finset.univ.filter (fun i ↦ f i = j), barNatanLabelBasis R a b (l i)) (m j) =
            0 := by
          rw [hprod_one, hmj, barNatanLabelBasis_repr_true, QuadraticAlgebra.im_one]
        exact hm (Finset.prod_eq_zero (Finset.mem_univ j) hcoord)
    omega

/-- Splitting along `f : σ → τ` shifts quantum filtration degree by at least `|τ| - |σ|`. -/
theorem barNatanFiberwiseSplit_mem_filtration {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) {q : ℤ} {x : BarNatanCircleTensor R a b τ}
    (hx : x ∈ barNatanCircleFiltration R a b τ q) :
    barNatanFiberwiseSplit R a b f x ∈
      barNatanCircleFiltration R a b σ (q + ((Fintype.card τ : ℤ) - Fintype.card σ)) := by
  classical
  rw [mem_barNatanCircleFiltration_iff]
  intro m hm
  have hpair : barNatanCircleDuality R a b σ (barNatanFiberwiseSplit R a b f x)
      (barNatanDualCircleBasis R a b σ m) =
        (barNatanCircleBasis R a b σ).repr (barNatanFiberwiseSplit R a b f x) m := by
    conv_lhs =>
      rw [barNatanCircleDuality_comm R a b,
        ← (barNatanCircleBasis R a b σ).sum_equivFun (barNatanFiberwiseSplit R a b f x), map_sum]
    simp_rw [Module.Basis.equivFun_apply, map_smul, smul_eq_mul,
      barNatanCircleDuality_dualBasis_basis]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hpair, barNatanCircleDuality_fiberwiseSplit, barNatanCircleDuality_apply,
    barNatanDualCircleBasis_apply, fiberwiseMul_tprod_eq_tprod_prod,
    ← (barNatanCircleBasis R a b τ).sum_equivFun x] at hm
  have hexists : ∃ l : τ → Bool, (barNatanCircleBasis R a b τ).repr x l ≠ 0 ∧
      barNatanCircleCounit R a b τ (barNatanCircleBasis R a b τ l *
        tprod R (fun j ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ f i = j),
          barNatanDualLabelBasis R a b (m i))) ≠ 0 := by
    by_contra hall; push Not at hall; apply hm
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Module.Basis.equivFun_apply, smul_mul_assoc, map_smul, smul_eq_mul]
    by_cases hxl : (barNatanCircleBasis R a b τ).repr x l = 0
    · rw [hxl, zero_mul]
    · rw [hall l hxl, mul_zero]
  obtain ⟨l, hxl, hcounit⟩ := hexists
  have hlq : q ≤ Khovanov.labelingQuantumDegree τ l :=
    (mem_barNatanCircleFiltration_iff R a b x).mp hx l hxl
  rw [barNatanCircleBasis_apply, tprod_mul_tprod, barNatanCircleCounit_tprod] at hcounit
  have hfib_bound (j : τ) :
      1 ≤ (if l j then (1 : ℕ) else 0) +
        (Finset.univ.filter (fun i : σ ↦ f i = j ∧ m i = false)).card := by
    by_contra hlt
    have hlj : l j = false := by cases h : l j <;> simp_all
    have hcard0 : (Finset.univ.filter (fun i : σ ↦ f i = j ∧ m i = false)).card = 0 := by
      simpa [hlj] using hlt
    have hprod_one : (∏ i ∈ Finset.univ.filter (fun i ↦ f i = j),
        barNatanDualLabelBasis R a b (m i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        cases hm_i : m i
        · exfalso
          have hmem : i ∈ Finset.univ.filter (fun x : σ ↦ f x = j ∧ m x = false) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2, hm_i⟩
          exact (Finset.card_pos.mpr ⟨i, hmem⟩).ne' hcard0
        · simp
    have hfac0 : QuadraticAlgebra.barNatanCounit a b
        (barNatanLabelBasis R a b (l j) *
          ∏ i ∈ Finset.univ.filter (fun i ↦ f i = j),
            barNatanDualLabelBasis R a b (m i)) = 0 := by
      rw [hlj, hprod_one, barNatanLabelBasis_false, one_mul, QuadraticAlgebra.barNatanCounit_one]
    exact hcounit (Finset.prod_eq_zero (Finset.mem_univ j) hfac0)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset τ)) ↦ hfib_bound j
  have hpart : (∑ j : τ, (Finset.univ.filter (fun i : σ ↦ f i = j ∧ m i = false)).card) =
      #{i : σ | m i = false} := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp
    · intro j₁ _ j₂ _ hj; exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hj ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
  have hl_cnt : (∑ j : τ, if l j then (1 : ℕ) else 0) = #{j : τ | l j = true} := by
    simp [Finset.sum_boole]
  have hm_split : #{i : σ | m i = false} + #{i : σ | m i = true} = Fintype.card σ := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ (α := σ); ext i; cases m i <;> simp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
  rw [Finset.sum_add_distrib, hl_cnt, hpart] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [Khovanov.labelingQuantumDegree_eq] at hlq ⊢
  omega

/-- Every saddle edge of a planar diagram lowers the circle quantum filtration threshold by at
most `1`. -/
theorem barNatanEdgeMap_mem_filtration {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    {q : ℤ} {x : BarNatanCircleTensor R a b (D.ResolvedCircle s)}
    (hx : x ∈ barNatanCircleFiltration R a b (D.ResolvedCircle s) q) :
    barNatanEdgeMap D R a b hst hc (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) x ∈
      barNatanCircleFiltration R a b (D.ResolvedCircle t) (q - 1) := by
  have h := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc
  by_cases hs : #(D.circlesAt s c) = 2
  · rw [barNatanEdgeMap_eq_merge D R a b hst hc h hs, AlgHom.toLinearMap_apply, barNatanMergeMap]
    obtain ⟨_, hcard⟩ := (D.card_resolvedCircle_of_saddle hst hc h).resolve_right fun ⟨ht, _⟩ ↦ by
      have := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
        (fun j hj ↦ (hst j hj).symm) hc.symm ht; omega
    rw [show q - 1 = q + ((Fintype.card (D.ResolvedCircle t) : ℤ) -
      Fintype.card (D.ResolvedCircle s)) by omega]
    exact barNatanFiberwiseMul_mem_filtration R a b (D.saddleResolvedCircleMap hst
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) hx
  · have ht := h.resolve_left hs
    rw [barNatanEdgeMap_eq_split D R a b hst hc h ht, barNatanSplitMap]
    rcases D.card_resolvedCircle_of_saddle hst hc h with ⟨hs', _⟩ | ⟨_, hcard⟩
    · exact absurd hs' hs
    · rw [show q - 1 = q + ((Fintype.card (D.ResolvedCircle s) : ℤ) -
        Fintype.card (D.ResolvedCircle t)) by omega]
      exact barNatanFiberwiseSplit_mem_filtration R a b
        (D.saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj ↦ (hst j hj).symm) hc.symm ht)) hx

end QuantumFiltration

section FilteredComplexAndRasmussen

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]

private noncomputable abbrev barNatanFilteredVertex (a b : R) (p : ℤ) (S : Finset (Fin n)) :
    ModuleCat.{u} R :=
  ModuleCat.of R
    (barNatanCircleFiltration R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState S))
      (p - D.stateQuantumShift (PDCode.cubeState S)))

private theorem barNatanCubeEdgeMap_mem_filteredVertex (a b : R) (p : ℤ) {S T : Finset (Fin n)}
    (h : S ⋖ T) (x : BarNatanCircleTensor R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState S)))
    (hx : x ∈ barNatanCircleFiltration R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState S))
      (p - D.stateQuantumShift (PDCode.cubeState S))) :
    barNatanCubeEdgeMap D.toPDCode R a b hD h x ∈
      barNatanCircleFiltration R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState T))
        (p - D.stateQuantumShift (PDCode.cubeState T)) := by
  have hT : (#T : ℤ) = #S + 1 := by
    rw [← insert_covByCrossing h, card_insert_of_notMem (covByCrossing_notMem h), Nat.cast_succ]
  rw [show p - D.stateQuantumShift (PDCode.cubeState T) =
      p - D.stateQuantumShift (PDCode.cubeState S) - 1 by
    rw [D.stateQuantumShift_cubeState S, D.stateQuantumShift_cubeState T, hT]; ring]
  exact barNatanEdgeMap_mem_filtration R a b D.toPDCode hD
    (PDCode.cubeState_eq_of_covBy h (covByCrossing_notMem h) (covByCrossing_mem h))
    (PDCode.cubeState_ne_of_notMem_of_mem (covByCrossing_notMem h) (covByCrossing_mem h)) hx
private noncomputable def barNatanFilteredEdge (a b : R) (p : ℤ) {S T : Finset (Fin n)}
    (h : S ⋖ T) : barNatanFilteredVertex D R a b p S ⟶ barNatanFilteredVertex D R a b p T :=
  ModuleCat.ofHom ((barNatanCubeEdgeMap D.toPDCode R a b hD h).restrict
    (barNatanCubeEdgeMap_mem_filteredVertex D hD R a b p h))
private theorem barNatanFilteredEdge_comp (a b : R) (p : ℤ) {S T₁ T₂ U : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U) :
    barNatanFilteredEdge D hD R a b p h₁ ≫ barNatanFilteredEdge D hD R a b p h₁' =
      barNatanFilteredEdge D hD R a b p h₂ ≫ barNatanFilteredEdge D hD R a b p h₂' := by
  ext x; simpa [barNatanFilteredEdge] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (barNatanCubeEdge_comp D.toPDCode R a b hD h₁ h₁' h₂ h₂')) x.1
/-- Quantum-filtered cube functor `F^p` of a planar oriented diagram `D` at level `p ∈ ℤ`. -/
noncomputable def barNatanFilteredCube (a b : R) (p : ℤ) : Finset (Fin n) ⥤ ModuleCat.{u} R :=
  Functor.ofCubeEdges (X := barNatanFilteredVertex D R a b p)
    (fun _ _ h ↦ barNatanFilteredEdge D hD R a b p h)
    (fun _ _ _ _ h₁ h₁' h₂ h₂' ↦ barNatanFilteredEdge_comp D hD R a b p h₁ h₁' h₂ h₂')
/-- Natural inclusion transformation `barNatanFilteredCube p ⟶ barNatanResolutionCube`. -/
noncomputable def barNatanFilteredCubeInclusion (a b : R) (p : ℤ) :
    barNatanFilteredCube D hD R a b p ⟶ barNatanResolutionCube D.toPDCode R a b hD :=
  NatTrans.ofCubeEdges
    (fun S ↦ ModuleCat.ofHom
      (barNatanCircleFiltration R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState S))
        (p - D.stateQuantumShift (PDCode.cubeState S))).subtype)
    (fun _ _ h ↦ by
      dsimp only [barNatanFilteredCube, barNatanResolutionCube]
      rw [Functor.ofCubeEdges_map_of_covBy _ _ _ h, Functor.ofCubeEdges_map_of_covBy _ _ _ h]
      ext x; rfl)
@[simp] private theorem barNatanFilteredCubeInclusion_app (a b : R) (p : ℤ) (S : Finset (Fin n)) :
    (barNatanFilteredCubeInclusion D hD R a b p).app S = ModuleCat.ofHom
      (barNatanCircleFiltration R a b (D.toPDCode.ResolvedCircle (PDCode.cubeState S))
        (p - D.stateQuantumShift (PDCode.cubeState S))).subtype := by
  unfold barNatanFilteredCubeInclusion barNatanFilteredCube barNatanResolutionCube
  exact NatTrans.ofCubeEdges_app _ _ S
/-- Quantum-filtered subcomplex `F^p CK_{a,b}^•(D; R)` in `CochainComplex (ModuleCat.{u} R) ℤ`. -/
noncomputable def barNatanFilteredComplex (a b : R) (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} R) D.negativeCrossingCount).obj
    (barNatanFilteredCube D hD R a b p).cubeComplex
/-- Canonical cochain inclusion morphism `F^p CK_{a,b}^•(D; R) ⟶ CK_{a,b}^•(D; R)`. -/
noncomputable def barNatanFilteredInclusion (a b : R) (p : ℤ) :
    barNatanFilteredComplex D hD R a b p ⟶ barNatanComplex D hD R a b :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} R) D.negativeCrossingCount).map
    (NatTrans.cubeComplexMap (barNatanFilteredCubeInclusion D hD R a b p))
/-- Induced quantum filtration submodule `F^p H^0_Lee(D; K)` on degree-zero Lee cohomology. -/
noncomputable def leeHomologyFiltration (K : Type u) [Field K] (p : ℤ) :
    Submodule K (leeHomology D hD K 0) :=
  LinearMap.range (HomologicalComplex.homologyMap (barNatanFilteredInclusion D hD K 1 0 p) 0).hom
/-- Explicit upper bound `q_max(D)` above which `F^p CK_{a,b}^0(D; R)` vanishes. -/
def leeFiltrationUpperBound : ℤ :=
  (D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + D.crossinglessComponentCount + 5 * n
/-- Explicit lower bound `q_min(D)` at and below which `F^p CK_{a,b}^•(D; R)` is the whole
complex. -/
def leeFiltrationLowerBound : ℤ :=
  (D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount - D.crossinglessComponentCount - 4 * n
private noncomputable def rasmussenFilterSet (P : ℤ → Prop) : Finset ℤ :=
  @Finset.filter ℤ P (Classical.decPred P)
    (Finset.Icc (leeFiltrationLowerBound D) (leeFiltrationUpperBound D))

/-- Rasmussen's minimum quantum filtration level `s_min(D) ∈ ℤ` on nonzero classes in
`H^0_Lee(D; ℚ)`: the largest `p` in `[q_min(D), q_max(D)]` with `F^p H^0_Lee(D; ℚ) = ⊤`. -/
noncomputable def rasmussenSMin : ℤ :=
  @ite _ (Nontrivial (leeHomology D hD ℚ 0)) (Classical.propDecidable _)
    (if h : (rasmussenFilterSet D fun p ↦ leeHomologyFiltration D hD ℚ p = ⊤).Nonempty then
      (rasmussenFilterSet D fun p ↦ leeHomologyFiltration D hD ℚ p = ⊤).max' h else 0) 0

/-- Rasmussen's maximum quantum filtration level `s_max(D) ∈ ℤ` on nonzero classes in
`H^0_Lee(D; ℚ)`: the largest `p` in `[q_min(D), q_max(D)]` with `F^p H^0_Lee(D; ℚ) ≠ ⊥`. -/
noncomputable def rasmussenSMax : ℤ :=
  @ite _ (Nontrivial (leeHomology D hD ℚ 0)) (Classical.propDecidable _)
    (if h : (rasmussenFilterSet D fun p ↦ leeHomologyFiltration D hD ℚ p ≠ ⊥).Nonempty then
      (rasmussenFilterSet D fun p ↦ leeHomologyFiltration D hD ℚ p ≠ ⊥).max' h else 0) 0

/-- Rasmussen's concordance `s`-invariant `s(D) = (s_max(D) + s_min(D)) / 2 ∈ ℤ`. -/
noncomputable def rasmussenS : ℤ := (rasmussenSMax D hD + rasmussenSMin D hD) / 2

end FilteredComplexAndRasmussen

/-! ### 4. Constructive Base Cases, Euler Characteristic Invariance, and Sharpness Witnesses -/

section ConstructiveTheorems

/-- Reidemeister invariance of the unreduced Khovanov graded Euler characteristic over any
Noetherian ring with rank-nullity, proved via Jones decategorification. -/
theorem khovanovEulerChar_eq_of_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (hD : D.toPDCode.IsPlanar)
    (hD' : D'.toPDCode.IsPlanar) (h : D.ReidemeisterEquiv D') (R : Type u) [CommRing R]
    [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.khovanovEulerChar hD R = D'.khovanovEulerChar hD' R := by
  by_cases hc : 0 < D.toPDCode.componentCount
  · rw [D.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial hD R hc,
      D'.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial hD' R (h.componentCount_eq ▸ hc),
      h.jonesPolynomial_eq]
  · have hc' : ¬ 0 < D'.toPDCode.componentCount := h.componentCount_eq ▸ hc
    obtain rfl : n = 0 := by by_contra hn0; exact hc (D.toPDCode.componentCount_pos hn0)
    obtain rfl : m = 0 := by by_contra hm0; exact hc' (D'.toPDCode.componentCount_pos hm0)
    have hc0 : D.crossinglessComponentCount = 0 := by
      rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add] at hc; omega
    have hc0' : D'.crossinglessComponentCount = 0 := by
      rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add] at hc'; omega
    rw [D.khovanovEulerChar_eq_enhancedStateSum hD R,
      D'.khovanovEulerChar_eq_enhancedStateSum hD' R, OrientedPDCode.enhancedStateSum_eq_pow,
      OrientedPDCode.enhancedStateSum_eq_pow, hc0, hc0']
/-- Reidemeister and mark invariance of the reduced Khovanov graded Euler characteristic. -/
theorem reducedKhovanovEulerChar_eq_of_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (p : D.toPDCode.Mark) (p' : D'.toPDCode.Mark)
    (hD : D.toPDCode.IsPlanar) (hD' : D'.toPDCode.IsPlanar) (h : D.ReidemeisterEquiv D')
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.reducedKhovanovEulerChar p hD R = D'.reducedKhovanovEulerChar p' hD' R := by
  rw [D.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial p hD R,
    D'.reducedKhovanovEulerChar_eq_eval₂_jonesPolynomial p' hD' R, h.jonesPolynomial_eq]
private theorem card_resolvedCircle_unknot (o : Bool) :
    Fintype.card ((OrientedPDCode.unknot o).toPDCode.ResolvedCircle (PDCode.cubeState ∅)) = 1 := by
  rw [PDCode.card_resolvedCircle_eq_crossinglessComponentCount,
    ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot,
    Multiset.card_singleton]

private noncomputable def zeroHomologyIsoOfBounded {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) {M : ModuleCat.{u} R}
    (hprev : Limits.IsZero (C.X (-1))) (hnext : Limits.IsZero (C.X 1)) (e0 : C.X 0 ≅ M) :
    C.homology 0 ≅ M :=
  (C.isoHomologyπ (-1) 0 (by simp) (hprev.eq_of_src _ _)).symm ≪≫
    C.iCyclesIso 0 1 (by simp) (hnext.eq_of_tgt _ _) ≪≫ e0

private theorem homologyπ_zeroHomologyIsoOfBounded_hom {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) {M : ModuleCat.{u} R}
    (hprev : Limits.IsZero (C.X (-1))) (hnext : Limits.IsZero (C.X 1)) (e0 : C.X 0 ≅ M) :
    C.homologyπ 0 ≫ (zeroHomologyIsoOfBounded C hprev hnext e0).hom =
      C.iCycles 0 ≫ e0.hom := by
  simp only [zeroHomologyIsoOfBounded, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.iCyclesIso_hom]

private noncomputable def shiftZeroHomologyIso {R : Type u} [CommRing R] {k : ℕ} (hk : k = 0)
    (F : Finset (Fin 0) ⥤ ModuleCat.{u} R) :
    ((CochainComplex.shiftFunctor (ModuleCat.{u} R) k).obj F.cubeComplex).homology 0 ≅
      F.obj ∅ :=
  zeroHomologyIsoOfBounded _
    (Functor.isZero_cubeComplex_X_of_neg F (by omega))
    (Functor.isZero_cubeComplex_X_of_card_lt F (by simp [hk]))
    (eqToIso (by simp [hk]) ≪≫ F.cubeComplexXZeroIso)

private theorem shift_map_f_zero {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) {k : ℕ} (hk : k = 0)
    (hK : ((CochainComplex.shiftFunctor (ModuleCat.{u} R) k).obj K).X 0 = K.X 0)
    (hL : ((CochainComplex.shiftFunctor (ModuleCat.{u} R) k).obj L).X 0 = L.X 0) :
    ((CochainComplex.shiftFunctor (ModuleCat.{u} R) k).map f).f 0 ≫ eqToHom hL =
      eqToHom hK ≫ f.f 0 := by
  subst hk; simp

private theorem shiftZeroHomologyIso_naturality {R : Type u} [CommRing R] {k : ℕ} (hk : k = 0)
    {Fp F : Finset (Fin 0) ⥤ ModuleCat.{u} R} (α : Fp ⟶ F) :
    HomologicalComplex.homologyMap
        ((CochainComplex.shiftFunctor (ModuleCat.{u} R) k).map (NatTrans.cubeComplexMap α)) 0 ≫
      (shiftZeroHomologyIso hk F).hom =
    (shiftZeroHomologyIso hk Fp).hom ≫ α.app ∅ := by
  subst hk
  rw [← cancel_epi (HomologicalComplex.homologyπ _ 0)]
  have hπ (G : Finset (Fin 0) ⥤ ModuleCat.{u} R) :
      ((CochainComplex.shiftFunctor (ModuleCat.{u} R) ((0 : ℕ) : ℤ)).obj
          G.cubeComplex).homologyπ 0 ≫ (shiftZeroHomologyIso rfl G).hom =
      ((CochainComplex.shiftFunctor (ModuleCat.{u} R) ((0 : ℕ) : ℤ)).obj
          G.cubeComplex).iCycles 0 ≫ eqToHom (by simp) ≫ G.cubeComplexXZeroIso.hom := by
    rw [shiftZeroHomologyIso, homologyπ_zeroHomologyIsoOfBounded_hom]
    simp only [Iso.trans_hom, eqToIso.hom]
  rw [HomologicalComplex.homologyπ_naturality_assoc, hπ F, reassoc_of% (hπ Fp),
    HomologicalComplex.cyclesMap_i_assoc,
    reassoc_of% (shift_map_f_zero (NatTrans.cubeComplexMap α) rfl (by simp) (by simp)),
    NatTrans.cubeComplexMap_f_zero_comp_cubeComplexXZeroIso_hom]

/-- Degree-zero Lee cohomology of a crossing-free unknot diagram `unknot o` is canonically
isomorphic as an `R`-module to `QuadraticAlgebra R 1 0`. -/
noncomputable def leeHomologyUnknotEquiv (R : Type u) [CommRing R] (o : Bool)
    (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) :
    leeHomology (OrientedPDCode.unknot o) hU R 0 ≃ₗ[R] QuadraticAlgebra R 1 0 := by
  let ι := (OrientedPDCode.unknot o).toPDCode.ResolvedCircle (PDCode.cubeState ∅)
  have hcard : Fintype.card ι = 1 := card_resolvedCircle_unknot o
  have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let i₀ : ι := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)).some
  have hneg : (OrientedPDCode.unknot o).negativeCrossingCount = 0 := by
    simp [OrientedPDCode.negativeCrossingCount_def]
  exact (shiftZeroHomologyIso hneg
    (barNatanResolutionCube (OrientedPDCode.unknot o).toPDCode R 1 0 hU)).toLinearEquiv.trans
    (PiTensorProduct.subsingletonEquiv i₀)

private theorem leeHomologyFiltration_unknot_cases (o : Bool)
    (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) (p : ℤ) :
    (p ≤ -1 ∧ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p = ⊤) ∨
      ((p = 0 ∨ p = 1) ∧ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p ≠ ⊤ ∧
        leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p ≠ ⊥) ∨
      (2 ≤ p ∧ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p = ⊥) := by
  let ι := (OrientedPDCode.unknot o).toPDCode.ResolvedCircle (PDCode.cubeState ∅)
  have hcard : Fintype.card ι = 1 := card_resolvedCircle_unknot o
  have hshift : (OrientedPDCode.unknot o).stateQuantumShift (PDCode.cubeState ∅) = 0 := by
    simp [OrientedPDCode.stateQuantumShift_cubeState, OrientedPDCode.positiveCrossingCount_def,
      OrientedPDCode.negativeCrossingCount_def]
  have hneg : (OrientedPDCode.unknot o).negativeCrossingCount = 0 := by
    simp [OrientedPDCode.negativeCrossingCount_def]
  let Fp := barNatanFilteredCube (OrientedPDCode.unknot o) hU ℚ 1 0 p
  let F := barNatanResolutionCube (OrientedPDCode.unknot o).toPDCode ℚ 1 0 hU
  let Cp := barNatanFilteredComplex (OrientedPDCode.unknot o) hU ℚ 1 0 p
  let eC : leeHomology (OrientedPDCode.unknot o) hU ℚ 0 ≅
      ModuleCat.of ℚ (BarNatanCircleTensor ℚ 1 0 ι) := shiftZeroHomologyIso hneg F
  let eCp : Cp.homology 0 ≅ ModuleCat.of ℚ (barNatanCircleFiltration ℚ 1 0 ι
      (p - (OrientedPDCode.unknot o).stateQuantumShift (PDCode.cubeState ∅))) :=
    shiftZeroHomologyIso hneg Fp
  have hcomm_iso :
      HomologicalComplex.homologyMap
        (barNatanFilteredInclusion (OrientedPDCode.unknot o) hU ℚ 1 0 p) 0 ≫ eC.hom =
      eCp.hom ≫ ModuleCat.ofHom (barNatanCircleFiltration ℚ 1 0 ι
        (p - (OrientedPDCode.unknot o).stateQuantumShift (PDCode.cubeState ∅))).subtype := by
    rw [← barNatanFilteredCubeInclusion_app (OrientedPDCode.unknot o) hU ℚ 1 0 p ∅]
    exact shiftZeroHomologyIso_naturality hneg
      (barNatanFilteredCubeInclusion (OrientedPDCode.unknot o) hU ℚ 1 0 p)
  have hmem_iff (x : leeHomology (OrientedPDCode.unknot o) hU ℚ 0) :
      x ∈ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p ↔
        eC.toLinearEquiv x ∈ barNatanCircleFiltration ℚ 1 0 ι p := by
    rw [leeHomologyFiltration, LinearMap.mem_range]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm_iso) y
      have hval : eC.toLinearEquiv ((HomologicalComplex.homologyMap
            (barNatanFilteredInclusion (OrientedPDCode.unknot o) hU ℚ 1 0 p) 0).hom y) =
          (eCp.toLinearEquiv y).1 := hy
      rw [hval]; simpa [hshift] using (eCp.toLinearEquiv y).2
    · let y := eCp.toLinearEquiv.symm ⟨eC.toLinearEquiv x, by simpa [hshift] using hx⟩
      refine ⟨y, eC.toLinearEquiv.injective ?_⟩
      have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm_iso) y
      change eC.toLinearEquiv ((HomologicalComplex.homologyMap
          (barNatanFilteredInclusion (OrientedPDCode.unknot o) hU ℚ 1 0 p) 0).hom y) =
        (eCp.toLinearEquiv y).1 at hy
      rw [hy]; simp [y]
  by_cases hp1 : p ≤ -1
  · refine Or.inl ⟨hp1, eq_top_iff.mpr fun x _ ↦ (hmem_iff x).mpr ?_⟩
    rw [barNatanCircleFiltration_eq_top_of_le ℚ 1 0 (by omega)]; trivial
  · by_cases hp2 : 2 ≤ p
    · refine Or.inr (Or.inr ⟨hp2, eq_bot_iff.mpr fun x hx ↦ eC.toLinearEquiv.injective ?_⟩)
      have hm := (hmem_iff x).mp hx
      rw [barNatanCircleFiltration_eq_bot_of_lt ℚ 1 0 (by omega), Submodule.mem_bot] at hm
      simpa using hm
    · refine Or.inr (Or.inl ⟨by omega, fun htop ↦ ?_, fun hbot ↦ ?_⟩)
      · have hall := (hmem_iff _).mp (htop ▸ Submodule.mem_top :
          eC.toLinearEquiv.symm (barNatanCircleBasis ℚ 1 0 ι (fun _ ↦ true)) ∈ _)
        simp only [LinearEquiv.apply_symm_apply] at hall
        have hdeg := (mem_barNatanCircleFiltration_iff ℚ 1 0 _).mp hall (fun _ ↦ true)
          (by rw [Module.Basis.repr_self]; simp)
        rw [Khovanov.labelingQuantumDegree_eq, hcard] at hdeg
        have hcnt : #{_i : ι | true = true} = 1 := by simp [hcard]
        omega
      · have hone_mem : barNatanCircleBasis ℚ 1 0 ι (fun _ ↦ false) ∈
            barNatanCircleFiltration ℚ 1 0 ι p := Submodule.subset_span ⟨fun _ ↦ false, by
          change p ≤ Khovanov.labelingQuantumDegree ι (fun _ ↦ false)
          rw [Khovanov.labelingQuantumDegree_eq, hcard]
          have h0 : #{_i : ι | false = true} = 0 := by simp
          rw [h0]; omega, rfl⟩
        have hm : eC.toLinearEquiv.symm (barNatanCircleBasis ℚ 1 0 ι (fun _ ↦ false)) ∈
            leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p :=
          (hmem_iff _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hone_mem)
        rw [hbot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
        have h1 : (barNatanCircleBasis ℚ 1 0 ι).repr
            (barNatanCircleBasis ℚ 1 0 ι (fun _ ↦ false)) (fun _ ↦ false) = 1 := by
          rw [Module.Basis.repr_self]; simp
        rw [hm, map_zero, Finsupp.zero_apply] at h1; exact zero_ne_one h1

private theorem unknot_filtrationBounds (o : Bool) :
    leeFiltrationLowerBound (OrientedPDCode.unknot o) = -1 ∧
      leeFiltrationUpperBound (OrientedPDCode.unknot o) = 1 := by
  have hp : (OrientedPDCode.unknot o).positiveCrossingCount = 0 := by
    simp [OrientedPDCode.positiveCrossingCount_def]
  have hn : (OrientedPDCode.unknot o).negativeCrossingCount = 0 := by
    simp [OrientedPDCode.negativeCrossingCount_def]
  have hc : (OrientedPDCode.unknot o).crossinglessComponentCount = 1 := by
    rw [← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot,
      Multiset.card_singleton]
  exact ⟨by simp [leeFiltrationLowerBound, hp, hn, hc],
    by simp [leeFiltrationUpperBound, hp, hn, hc]⟩

/-- Minimum quantum filtration level `s_min(unknot) = -1` of the unknot. -/
theorem rasmussenSMin_unknot (o : Bool) (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) :
    rasmussenSMin (OrientedPDCode.unknot o) hU = -1 := by
  have hnt : Nontrivial (leeHomology (OrientedPDCode.unknot o) hU ℚ 0) :=
    @Equiv.nontrivial _ _ (leeHomologyUnknotEquiv ℚ o hU).toEquiv
      ⟨⟨0, 1, fun h ↦ by simpa using congrArg QuadraticAlgebra.re h⟩⟩
  obtain ⟨hlow, hupp⟩ := unknot_filtrationBounds o
  have hmem_neg1 : (-1 : ℤ) ∈ rasmussenFilterSet (OrientedPDCode.unknot o)
      (fun p ↦ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p = ⊤) := by
    rw [rasmussenFilterSet, @Finset.mem_filter, hlow, hupp, Finset.mem_Icc]
    rcases leeHomologyFiltration_unknot_cases o hU (-1) with ⟨-, htop⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first | exact ⟨⟨by omega, by omega⟩, htop⟩ | omega
  unfold rasmussenSMin
  rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hnt)]
  split_ifs with hne
  · refine le_antisymm (Finset.max'_le _ hne (-1) fun p hp ↦ ?_) (Finset.le_max' _ (-1) hmem_neg1)
    rw [rasmussenFilterSet, @Finset.mem_filter, hlow, hupp, Finset.mem_Icc] at hp
    rcases leeHomologyFiltration_unknot_cases o hU p with ⟨hle, -⟩ | ⟨_, hntop, -⟩ | ⟨hp2, -⟩
    · exact hle
    · exact absurd hp.2 hntop
    · omega
  · exact absurd ⟨-1, hmem_neg1⟩ hne

/-- Maximum quantum filtration level `s_max(unknot) = 1` of the unknot. -/
theorem rasmussenSMax_unknot (o : Bool) (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) :
    rasmussenSMax (OrientedPDCode.unknot o) hU = 1 := by
  have hnt : Nontrivial (leeHomology (OrientedPDCode.unknot o) hU ℚ 0) :=
    @Equiv.nontrivial _ _ (leeHomologyUnknotEquiv ℚ o hU).toEquiv
      ⟨⟨0, 1, fun h ↦ by simpa using congrArg QuadraticAlgebra.re h⟩⟩
  obtain ⟨hlow, hupp⟩ := unknot_filtrationBounds o
  have hmem_one : (1 : ℤ) ∈ rasmussenFilterSet (OrientedPDCode.unknot o)
      (fun p ↦ leeHomologyFiltration (OrientedPDCode.unknot o) hU ℚ p ≠ ⊥) := by
    rw [rasmussenFilterSet, @Finset.mem_filter, hlow, hupp, Finset.mem_Icc]
    rcases leeHomologyFiltration_unknot_cases o hU 1 with ⟨h, -⟩ | ⟨-, -, hnbot⟩ | ⟨h, -⟩ <;>
      first | exact ⟨⟨by omega, by omega⟩, hnbot⟩ | omega
  unfold rasmussenSMax
  rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hnt)]
  split_ifs with hne
  · refine le_antisymm (Finset.max'_le _ hne 1 fun p hp ↦ ?_) (Finset.le_max' _ 1 hmem_one)
    rw [rasmussenFilterSet, @Finset.mem_filter, hlow, hupp, Finset.mem_Icc] at hp; exact hp.1.2
  · exact absurd ⟨1, hmem_one⟩ hne

/-- Rasmussen's concordance `s`-invariant vanishes on every crossing-free unknot diagram
(`s(unknot) = 0`), proved unconditionally under standard Lean axioms. -/
@[simp, grind =]
theorem rasmussenS_unknot (o : Bool) (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) :
    rasmussenS (OrientedPDCode.unknot o) hU = 0 := by
  rw [rasmussenS, rasmussenSMax_unknot o hU, rasmussenSMin_unknot o hU]; norm_num

/-- Sharpness witness for Khovanov Reidemeister invariance: dropping `ReidemeisterEquiv` fails
between the planar right-handed trefoil diagram and the planar unknot diagram over `ℚ`, whose
bigraded Khovanov cohomology groups are not bidegree-wise isomorphic. -/
theorem not_nonempty_khovanovHomology_equiv_trefoil_unknot
    (hU : (OrientedPDCode.unknot true).toPDCode.IsPlanar) :
    ¬ (∀ i j : ℤ, Nonempty
      ((TauCeti.rightHandedTrefoilPDCode.khovanovHomology
        TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ i j) ≃ₗ[ℚ]
        ((OrientedPDCode.unknot true).khovanovHomology hU ℚ i j))) := by
  intro hall
  have hc9_neg1 : (TauCeti.rightHandedTrefoilPDCode.khovanovEulerChar
      TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ).coeff 9 = -1 := by
    rw [OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode ℚ
      TauCeti.isPlanar_rightHandedTrefoilPDCode]; simp
  have hc9_zero : (TauCeti.rightHandedTrefoilPDCode.khovanovEulerChar
      TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ).coeff 9 = 0 := by
    rw [OrientedPDCode.coeff_khovanovEulerChar_eq_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : Limits.IsZero ((OrientedPDCode.unknot true).khovanovHomology hU ℚ i 9) :=
      OrientedPDCode.isZero_homology_khovanovComplex_unknot ℚ true hU
        (Or.inr ⟨by decide, by decide⟩)
    have hsub : Subsingleton ((OrientedPDCode.unknot true).khovanovHomology hU ℚ i 9) :=
      subsingleton_of_forall_eq 0 fun x ↦ by
        simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_src (𝟙 _) 0)) x
    have hfr : Module.finrank ℚ (TauCeti.rightHandedTrefoilPDCode.khovanovHomology
        TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ i 9) = 0 := by
      rw [(Classical.choice (hall i 9)).finrank_eq]
      exact @Module.finrank_zero_of_subsingleton ℚ _ _ _ _ inferInstance hsub
    simp [hfr]
  omega

/-- Sharpness witness for slice-genus bounds: dropping the diagram-presentation hypothesis fails
when pairing a nonzero value `2` with the smooth unknot `U`, since `sliceGenus unknot = 0`. -/
theorem rasmussen_sliceGenus_sharpness_drop_presents
    (o : Bool) (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) :
    rasmussenS (OrientedPDCode.unknot o) hU = 0 ∧
      TauCeti.sliceGenus TauCeti.unknot = 0 ∧
      ¬ ((2 : ℕ∞) ≤ 2 * TauCeti.sliceGenus TauCeti.unknot) :=
  ⟨rasmussenS_unknot o hU, TauCeti.sliceGenus_unknot,
    by rw [TauCeti.sliceGenus_unknot, mul_zero]; decide⟩

end ConstructiveTheorems

/-! ### 5. Khovanov Reidemeister Invariance, Rasmussen Slice-Genus Bound, and Torus Corollaries -/

section PillarsAndCorollaries
open PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot (Presents)

/-- **Khovanov's Reidemeister Invariance Theorem** (M. Khovanov, Duke Math. J. **101** (2000),
no. 3, 359–426, Theorem 1; D. Bar-Natan, Algebr. Geom. Topol. **2** (2002), 337–370, Theorem 1):
oriented Reidemeister equivalence between planar link diagrams induces `R`-linear isomorphisms on
bigraded Khovanov cohomology `Kh^{i,j}(D; R)` in every bidegree `(i, j)` over `R`. -/
theorem khovanovHomology_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (hD : D.toPDCode.IsPlanar) (hD' : D'.toPDCode.IsPlanar)
    (h : D.ReidemeisterEquiv D') (R : Type u) [CommRing R] (i j : ℤ) :
    Nonempty ((D.khovanovHomology hD R i j) ≃ₗ[R] (D'.khovanovHomology hD' R i j)) :=
  PaperLib.KhovanovReidemeister.khovanovHomology_reidemeisterEquiv hD hD' h R i j
/-- Bigraded Khovanov module ranks `finrank R Kh^{i,j}(D; R)` are Reidemeister-invariant. -/
theorem finrank_khovanovHomology_eq_of_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (hD : D.toPDCode.IsPlanar)
    (hD' : D'.toPDCode.IsPlanar) (h : D.ReidemeisterEquiv D') (R : Type u) [CommRing R] (i j : ℤ) :
    Module.finrank R (D.khovanovHomology hD R i j) =
      Module.finrank R (D'.khovanovHomology hD' R i j) :=
  (Classical.choice (khovanovHomology_reidemeisterEquiv hD hD' h R i j)).finrank_eq
/-- Bigraded vanishing `IsZero (Kh^{i,j}(D; R))` is Reidemeister-invariant. -/
theorem isZero_khovanovHomology_iff_of_reidemeisterEquiv {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (hD : D.toPDCode.IsPlanar)
    (hD' : D'.toPDCode.IsPlanar) (h : D.ReidemeisterEquiv D') (R : Type u) [CommRing R] (i j : ℤ) :
    Limits.IsZero (D.khovanovHomology hD R i j) ↔ Limits.IsZero (D'.khovanovHomology hD' R i j) :=
  (Classical.choice (khovanovHomology_reidemeisterEquiv hD hD' h R i j)).toModuleIso.isZero_iff

/-- **Rasmussen's Four-Ball Slice-Genus Bound** (J. Rasmussen, *Invent. Math.* **182** (2010),
no. 2, 419–447, Theorem 1; E. S. Lee, *Adv. Math.* **197** (2005), no. 2, 554–586, Theorem 4.2):
for every knot grid diagram `G` presenting a smooth knot `K : S¹ → S³` and planar diagram `D`
Reidemeister equivalent to `(hG.gaussCode c₀).toOrientedPDCode`, `|s(D)| ≤ 2 g_4(K)`.

Justification: published peer-reviewed theorem (`Invent. Math.` **182** (2010), 419–447,
Theorem 1; `Adv. Math.` **197** (2005), 554–586, Theorem 4.2) requiring `> 5,000` LOC of absent
Morse-theoretic smooth link-cobordism decomposition, filtered Lee cobordism maps, and canonical
Lee-generator machinery. -/
megatheorem rasmussen_sliceGenus_bound {g n : ℕ} {G : GridDiagram g} (hG : G.IsKnot) (c₀ : Fin g)
    (K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hGK : Presents hG K) {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (hG.gaussCode c₀).toOrientedPDCode.ReidemeisterEquiv D) :
    ((rasmussenS D hD).natAbs : ℕ∞) ≤ 2 * TauCeti.sliceGenus K

/-- Every smoothly slice knot `K : S¹ → S³` has vanishing Rasmussen `s`-invariant `s(D) = 0`. -/
@[megatheorem_corollary] theorem rasmussenS_eq_zero_of_isSmoothlySlice
    {g n : ℕ} {G : GridDiagram g} (hG : G.IsKnot) (c₀ : Fin g)
    {K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : Presents hG K) {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (hG.gaussCode c₀).toOrientedPDCode.ReidemeisterEquiv D)
    (hSlice : TauCeti.IsSmoothlySlice K) : rasmussenS D hD = 0 := by
  have hle := rasmussen_sliceGenus_bound hG c₀ K hGK hD hRei
  rwa [hSlice.sliceGenus_eq_zero, mul_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    Int.natAbs_eq_zero] at hle

/-- Nonvanishing of Rasmussen's `s`-invariant obstructs smooth sliceness in `D⁴`. -/
@[megatheorem_corollary] theorem not_isSmoothlySlice_of_rasmussenS_ne_zero
    {g n : ℕ} {G : GridDiagram g} (hG : G.IsKnot) (c₀ : Fin g)
    {K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : Presents hG K) {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (hG.gaussCode c₀).toOrientedPDCode.ReidemeisterEquiv D) (hs : rasmussenS D hD ≠ 0) :
    ¬ TauCeti.IsSmoothlySlice K :=
  fun hSlice ↦ hs (rasmussenS_eq_zero_of_isSmoothlySlice hG c₀ hGK hD hRei hSlice)

/-- Smooth concordance to the unknot forces `s(D) = 0`. -/
@[megatheorem_corollary] theorem rasmussenS_eq_zero_of_concordant_unknot
    {g n : ℕ} {G : GridDiagram g} (hG : G.IsKnot) (c₀ : Fin g)
    {K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : Presents hG K) {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (hG.gaussCode c₀).toOrientedPDCode.ReidemeisterEquiv D)
    (hConc : SmoothEmbedding.Concordant K TauCeti.unknot) : rasmussenS D hD = 0 :=
  rasmussenS_eq_zero_of_isSmoothlySlice hG c₀ hGK hD hRei
    (TauCeti.isSmoothlySlice_of_concordant_unknot hConc.symm)

/-- Nonzero Rasmussen `s`-invariant forces strictly positive smooth slice genus `0 < g_4(K)`. -/
@[megatheorem_corollary] theorem sliceGenus_pos_of_rasmussenS_ne_zero
    {g n : ℕ} {G : GridDiagram g} (hG : G.IsKnot) (c₀ : Fin g)
    {K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : Presents hG K) {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (hG.gaussCode c₀).toOrientedPDCode.ReidemeisterEquiv D) (hs : rasmussenS D hD ≠ 0) :
    0 < TauCeti.sliceGenus K := by
  by_contra hnp
  have hle := rasmussen_sliceGenus_bound hG c₀ K hGK hD hRei
  rw [nonpos_iff_eq_zero.mp (not_lt.mp hnp), mul_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    Int.natAbs_eq_zero] at hle
  exact hs hle

/-- Combined torus-knot Seifert/slice-genus bound and Rasmussen bound for `(p + 1, q + 1)`-torus
knots: `g_4(K) ≤ g(K) = p * q / 2` and `|s(D)| ≤ 2 * (p * q / 2)`. -/
@[megatheorem_corollary] theorem milnor_torusKnot_sliceGenus_and_rasmussen_bound {p q n : ℕ}
    (hpq : (p + 1).Coprime (q + 1)) (c₀ : Fin (p + 1 + (q + 1)))
    {K : SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : Presents ((GridDiagram.isKnot_torusLink_iff p q).mpr hpq) K)
    {D : OrientedPDCode n} (hD : D.toPDCode.IsPlanar)
    (hRei : (((GridDiagram.isKnot_torusLink_iff p q).mpr hpq).gaussCode c₀).toOrientedPDCode
      |>.ReidemeisterEquiv D) :
    TauCeti.sliceGenus K ≤ ((p * q / 2 : ℕ) : ℕ∞) ∧
      ((rasmussenS D hD).natAbs : ℕ∞) ≤ ((2 * (p * q / 2) : ℕ) : ℕ∞) := by
  have hg : TauCeti.sliceGenus K ≤ ((p * q / 2 : ℕ) : ℕ∞) :=
    TauCeti.sliceGenus_le_seifertGenus.trans_eq
      (PaperLib.KnotTheory.FloerHomology.GenusFiberedness.seifertGenus_eq_of_presents_torusLink
        hpq hK)
  refine ⟨hg, (rasmussen_sliceGenus_bound ((GridDiagram.isKnot_torusLink_iff p q).mpr hpq)
    c₀ K hK hD hRei).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]; gcongr

end PillarsAndCorollaries

end PaperLib.KhovanovLee
