/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.ComponentList
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.LinearAlgebra.Reflection.ADERootWeightLatticeInterop.RootWeightDiscriminant

import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.OrthogonalSum
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Pi
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.IntegralLattice.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
import PaperLib.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# ADE Dynkin Component Rank Additivity, Weight-Lattice Bridges, and Euclidean Span Characterizations

This module connects list-indexed ADE component root lattices (`TauCeti.DynkinType.Component` and
`TauCeti.DynkinType.componentSumLattice`) with crystallographic weight-lattice bases
(`RootPairing.Base.weightLatticeBasis`) and the canonical Euclidean root-lattice embeddings
(`Euclidean.rootLatticeA`, `typeARealEmbed`, `checkerboardRealEmbed`, and
`checkerboardRealSubmodule`), all under standard Lean axioms.

## Main declarations

### Section 1: ADE Component Rank and Weight-Lattice Basis Bridges
* `LinearAlgebra.ADERootWeightLatticeInterop.dynkinComponent_rank_eq_finrank`:
  `Module.finrank ℤ c.rootLattice = c.rank` for every ADE component `c`.
* `LinearAlgebra.ADERootWeightLatticeInterop.dynkinComponent_rank_eq_weightLattice_finrank`:
  equality between `c.rank`, `Module.finrank ℤ c.rootLattice`, and
  `Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice`.
* `LinearAlgebra.ADERootWeightLatticeInterop.component_weightLatticeBasis_rank_bridge`:
  identifies both `Module.finrank ℤ c.rootLattice` and
  `Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice` with the simple-coroot support
  cardinality `Fintype.card (c.1.rationalBase c.2.1).support` via
  `RootPairing.Base.weightLatticeBasis`.
* `LinearAlgebra.ADERootWeightLatticeInterop.componentList_weightLattice_finrank_sum`:
  sum of component rational-root-system weight-lattice ranks equals
  `Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l)`.

### Section 2: Orthogonal Direct-Sum Rank Additivity Across Finite Lists of ADE Components
* `LinearAlgebra.ADERootWeightLatticeInterop.componentListRank` and its `def`/`nil`/`cons`/`append`
  identities.
* `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumAmbient`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice`:
  exact rank `componentListRank l` for both `componentSumAmbient l` and `componentSumLattice l`.
* `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_nil`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_cons`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_append`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_eq_of_componentIsometry`:
  additivity of integral lattice rank under list concatenation and invariance under componentwise
  isometries.
* `LinearAlgebra.ADERootWeightLatticeInterop.componentSumSingletonIsometry`,
  `LinearAlgebra.ADERootWeightLatticeInterop.componentSumAppendIsometry`,
  `LinearAlgebra.ADERootWeightLatticeInterop.componentSumReindexIsometry`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_of_equiv`,
  `LinearAlgebra.ADERootWeightLatticeInterop.finrank_componentSumLattice_reverse`:
  canonical orthogonal-sum and permutation-reindexing isometries for component lists (proved via an
  internal `TauCeti.IntegralLattice.pi` product-lattice bridge).

### Section 3: Euclidean Simple-Root `ℤ`-Span Bridges and Sharpness Witnesses
* `LinearAlgebra.ADERootWeightLatticeInterop.typeARealEmbed_simpleRootBasis_apply`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeASimpleRootBasis_zeroSumHyperplane_span`:
  transports `typeASimpleRootBasis n` along `typeARealEmbed n` onto
  `Euclidean.rootLatticeASimpleRoot n`, recovering the `ℝ`-span `⊤` and exact integer zero-sum
  `ℤ`-span characterization inside `EuclideanSpace.zeroSumHyperplane (n + 1)`.
* `LinearAlgebra.ADERootWeightLatticeInterop.inner_checkerboardRealEmbed_simpleRoot`,
  `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardSimpleRootBasis_euclidean_span`:
  Cartan-matrix Gram identity, `ℝ`-span `⊤`, and exact even-sum integer `ℤ`-span characterization
  for `checkerboardSimpleRootBasis n hn` under `checkerboardRealEmbed n`.
* `LinearAlgebra.ADERootWeightLatticeInterop.adeComponentList_A2_D4_E8_rank_witness`,
  `LinearAlgebra.ADERootWeightLatticeInterop.zeroSumHalfWitness`,
  `LinearAlgebra.ADERootWeightLatticeInterop.coe_zeroSumHalfWitness_apply`,
  `LinearAlgebra.ADERootWeightLatticeInterop.zeroSumHyperplane_non_integral_witness`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeD_odd_sum_non_span_witness`:
  concrete non-vacuity and sharpness witnesses.
-/

public section

open scoped InnerProductSpace

namespace LinearAlgebra.ADERootWeightLatticeInterop

/-! ## Section 1: ADE Component Rank and Weight-Lattice Bridges -/

section ComponentRankAndWeightBridge

/-- The integral rank of the root lattice of an ADE component equals its Dynkin rank. -/
theorem dynkinComponent_rank_eq_finrank (c : TauCeti.DynkinType.Component) :
    Module.finrank ℤ c.rootLattice = c.rank := by
  rw [TauCeti.DynkinType.Component.rootLattice_eq]
  exact TauCeti.DynkinType.finrank_rootLattice c.1 c.2.2

/-- For every ADE component `c`, the weight lattice of its associated rational root system has
integral rank `c.rank`, matching the integral rank of `c.rootLattice`. -/
theorem dynkinComponent_rank_eq_weightLattice_finrank (c : TauCeti.DynkinType.Component) :
    Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice = c.rank ∧
      Module.finrank ℤ c.rootLattice =
        Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice := by
  have hfin :
      Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice = c.rank := by
    let b := c.1.rationalBase c.2.1
    have hcard : b.support.card = c.rank :=
      (c.1.hasCartanType_rationalRootSystem c.2.1).card_support
    rw [Module.finrank_eq_card_basis b.weightLatticeBasis, Fintype.card_coe, hcard]
  exact ⟨hfin, (dynkinComponent_rank_eq_finrank c).trans hfin.symm⟩

/-- For every ADE component `c`, both `c.rootLattice` and the rational weight lattice have
integral rank equal to the cardinality `Fintype.card (c.1.rationalBase c.2.1).support` of the
simple-root base support indexing `RootPairing.Base.weightLatticeBasis`. -/
theorem component_weightLatticeBasis_rank_bridge (c : TauCeti.DynkinType.Component) :
    Module.finrank ℤ c.rootLattice = Fintype.card (c.1.rationalBase c.2.1).support ∧
      Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice =
        Fintype.card (c.1.rationalBase c.2.1).support := by
  let b := c.1.rationalBase c.2.1
  have hwt :
      Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice = Fintype.card b.support :=
    Module.finrank_eq_card_basis b.weightLatticeBasis
  exact ⟨(dynkinComponent_rank_eq_weightLattice_finrank c).2.trans hwt, hwt⟩

end ComponentRankAndWeightBridge

/-! ## Section 2: Orthogonal Direct-Sum Rank Additivity Across Finite Lists of ADE Components -/

section ComponentListRankAndIsometry

/-- The total Dynkin rank of an ordered finite list of ADE components. -/
def componentListRank (l : List TauCeti.DynkinType.Component) : ℕ :=
  (l.map TauCeti.DynkinType.Component.rank).sum

/-- Definitional expansion of `componentListRank`. -/
theorem componentListRank_def (l : List TauCeti.DynkinType.Component) :
    componentListRank l = (l.map TauCeti.DynkinType.Component.rank).sum := by
  unfold componentListRank
  rfl

/-- The total rank of the empty component list is `0`. -/
@[simp]
theorem componentListRank_nil : componentListRank [] = 0 := by
  simp [componentListRank_def]

/-- Prepending a component adds its Dynkin rank to `componentListRank`. -/
@[simp]
theorem componentListRank_cons (c : TauCeti.DynkinType.Component)
    (cs : List TauCeti.DynkinType.Component) :
    componentListRank (c :: cs) = c.rank + componentListRank cs := by
  simp [componentListRank_def]

/-- `componentListRank` is additive under list concatenation. -/
@[simp]
theorem componentListRank_append (l₁ l₂ : List TauCeti.DynkinType.Component) :
    componentListRank (l₁ ++ l₂) = componentListRank l₁ + componentListRank l₂ := by
  simp [componentListRank_def]

/-- The rational dimension of `componentSumAmbient l` equals `componentListRank l`. -/
theorem finrank_componentSumAmbient (l : List TauCeti.DynkinType.Component) :
    Module.finrank ℚ (TauCeti.DynkinType.componentSumAmbient l) = componentListRank l := by
  induction l with
  | nil =>
    change Module.finrank ℚ (Fin 0 → ℚ) = 0
    exact Module.finrank_fin_fun ℚ
  | cons c cs ih =>
    have : FiniteDimensional ℚ (TauCeti.DynkinType.componentSumAmbient cs) :=
      (TauCeti.DynkinType.componentSumLattice cs).finiteDimensional
    change Module.finrank ℚ
      ((Fin c.rank → ℚ) × TauCeti.DynkinType.componentSumAmbient cs) =
      c.rank + componentListRank cs
    rw [Module.finrank_prod, Module.finrank_fin_fun, ih]

/-- The integral rank of `componentSumLattice l` equals `componentListRank l`. -/
theorem finrank_componentSumLattice (l : List TauCeti.DynkinType.Component) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l) = componentListRank l := by
  rw [TauCeti.IntegralLattice.finrank_carrier (TauCeti.DynkinType.componentSumLattice l),
    finrank_componentSumAmbient l]

/-- The integral rank of the empty component-sum lattice is `0`. -/
theorem finrank_componentSumLattice_nil :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice []) = 0 := by
  rw [finrank_componentSumLattice, componentListRank_nil]

/-- Prepending a component adds the integral rank of its root lattice to `componentSumLattice`. -/
theorem finrank_componentSumLattice_cons (c : TauCeti.DynkinType.Component)
    (cs : List TauCeti.DynkinType.Component) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice (c :: cs)) =
      Module.finrank ℤ c.rootLattice +
        Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice cs) := by
  rw [TauCeti.DynkinType.componentSumLattice_cons]
  exact TauCeti.IntegralLattice.finrank_orthogonalSum c.rootLattice
    (TauCeti.DynkinType.componentSumLattice cs)

/-- Integral rank of component sums is additive under list concatenation. -/
theorem finrank_componentSumLattice_append (l₁ l₂ : List TauCeti.DynkinType.Component) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice (l₁ ++ l₂)) =
      Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₁) +
        Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₂) := by
  simp only [finrank_componentSumLattice, componentListRank_append]

/-- The sum of integral ranks of the rational weight lattices along an ADE component list equals
the integral rank of `componentSumLattice l`. -/
theorem componentList_weightLattice_finrank_sum (l : List TauCeti.DynkinType.Component) :
    (l.map fun c ↦ Module.finrank ℤ (c.1.rationalRootSystem c.2.1).weightLattice).sum =
      Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l) := by
  rw [finrank_componentSumLattice, componentListRank_def]
  congr 1
  exact List.map_congr_left fun c _ ↦ (dynkinComponent_rank_eq_weightLattice_finrank c).1

/-- Componentwise isometric lists of ADE components yield root-lattice sums of equal integral
rank. -/
theorem finrank_componentSumLattice_eq_of_componentIsometry
    {l₁ l₂ : List TauCeti.DynkinType.Component}
    (F : TauCeti.DynkinType.ComponentIsometry l₁ l₂) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₁) =
      Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₂) :=
  (TauCeti.DynkinType.componentSumIsometry F).finrank_carrier_eq

/-- Isometry between subsingleton integral lattices. -/
private noncomputable def isometryOfSubsingleton
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [Subsingleton V] [Subsingleton W]
    (L : TauCeti.IntegralLattice V) (M : TauCeti.IntegralLattice W) :
    TauCeti.IntegralLattice.Isometry L M where
  toLinearEquiv :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  map_app' x y := by
    simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  map_carrier := by
    ext y
    rw [Subsingleton.elim y 0]
    exact ⟨fun _ ↦ M.carrier.zero_mem, fun _ ↦ ⟨0, L.carrier.zero_mem, rfl⟩⟩

/-- Canonical lattice isometry of component root lattices induced by component equality. -/
private noncomputable def componentRootLatticeIsometryOfEq
    {c d : TauCeti.DynkinType.Component} (h : c = d) :
    TauCeti.IntegralLattice.Isometry c.rootLattice d.rootLattice := by
  subst h
  exact TauCeti.IntegralLattice.Isometry.refl _

/-- An orthogonal sum of `L₀` with a `Fin n`-indexed `pi` lattice is isometric to a
`Fin (n + 1)`-indexed `pi` lattice when `L₀ ≃ L 0`. -/
private noncomputable def orthogonalSumPiConsIsometry
    {n : ℕ} {V₀ : Type*} [AddCommGroup V₀] [Module ℚ V₀]
    (L₀ : TauCeti.IntegralLattice V₀)
    {V : Fin (n + 1) → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (L : ∀ i, TauCeti.IntegralLattice (V i))
    (e₀ : TauCeti.IntegralLattice.Isometry L₀ (L 0)) :
    TauCeti.IntegralLattice.Isometry
      (L₀.orthogonalSum (TauCeti.IntegralLattice.pi fun i : Fin n ↦ L i.succ))
      (TauCeti.IntegralLattice.pi L) where
  toLinearEquiv :=
    { toFun := fun p ↦ Fin.cases (e₀ p.1) p.2
      invFun := fun y ↦ (e₀.symm (y 0), fun i ↦ y i.succ)
      map_add' := fun p q ↦ by
        ext i
        induction i using Fin.cases with
        | zero => simp [map_add]
        | succ i => simp
      map_smul' := fun r p ↦ by
        ext i
        induction i using Fin.cases with
        | zero => simp [map_smul]
        | succ i => simp
      left_inv := fun p ↦ by
        ext
        · simp [e₀.symm_apply_apply]
        · simp
      right_inv := fun y ↦ by
        ext i
        induction i using Fin.cases with
        | zero => simp [e₀.apply_symm_apply]
        | succ i => simp }
  map_app' p q := by
    change (TauCeti.IntegralLattice.pi L).form (Fin.cases (e₀ p.1) p.2)
        (Fin.cases (e₀ q.1) q.2) =
      (L₀.orthogonalSum (TauCeti.IntegralLattice.pi fun i : Fin n ↦ L i.succ)).form p q
    rw [TauCeti.IntegralLattice.pi_form, TauCeti.IntegralLattice.piForm_apply,
      Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, e₀.map_app]
    rw [TauCeti.IntegralLattice.orthogonalSum_form, LinearMap.BilinForm.prod_apply,
      TauCeti.IntegralLattice.pi_form, TauCeti.IntegralLattice.piForm_apply]
  map_carrier := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [TauCeti.IntegralLattice.mem_pi_carrier_iff]
      simp only [TauCeti.IntegralLattice.orthogonalSum_carrier, SetLike.mem_coe,
        Submodule.mem_prod, TauCeti.IntegralLattice.mem_pi_carrier_iff] at hp
      intro i
      induction i using Fin.cases with
      | zero => exact (e₀.apply_mem_carrier_iff p.1).mpr hp.1
      | succ i => exact hp.2 i
    · intro hy
      rw [TauCeti.IntegralLattice.mem_pi_carrier_iff] at hy
      refine ⟨(e₀.symm (y 0), fun i ↦ y i.succ), ?_, ?_⟩
      · simp only [TauCeti.IntegralLattice.orthogonalSum_carrier, SetLike.mem_coe,
          Submodule.mem_prod, TauCeti.IntegralLattice.mem_pi_carrier_iff]
        exact ⟨(e₀.symm.apply_mem_carrier_iff (y 0)).mpr (hy 0), fun i ↦ hy i.succ⟩
      · ext i
        induction i using Fin.cases with
        | zero => exact e₀.apply_symm_apply (y 0)
        | succ i => rfl

/-- Internal bridge: `componentSumLattice l` is isometric to the `TauCeti.IntegralLattice.pi`
product of its component root lattices. -/
private noncomputable def componentSumPiIsometry :
    (l : List TauCeti.DynkinType.Component) →
      TauCeti.IntegralLattice.Isometry
        (TauCeti.DynkinType.componentSumLattice l)
        (TauCeti.IntegralLattice.pi fun i : Fin l.length ↦ l[i].rootLattice)
  | [] =>
    let V :=
      ∀ i : Fin ([].length), Fin (([ ] : List TauCeti.DynkinType.Component)[i]).rank → ℚ
    have : Subsingleton V := ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
    isometryOfSubsingleton (TauCeti.DynkinType.componentSumLattice [])
      (TauCeti.IntegralLattice.pi fun i : Fin ([].length) ↦
        (([ ] : List TauCeti.DynkinType.Component)[i]).rootLattice)
  | c :: cs =>
    let ih := componentSumPiIsometry cs
    let eSucc :
        TauCeti.IntegralLattice.Isometry
          (TauCeti.IntegralLattice.pi fun i : Fin cs.length ↦ cs[i].rootLattice)
          (TauCeti.IntegralLattice.pi fun i : Fin cs.length ↦ (c :: cs)[i.succ].rootLattice) :=
      TauCeti.IntegralLattice.Isometry.pi fun i ↦
        componentRootLatticeIsometryOfEq (List.getElem_cons_succ c cs i _).symm
    let e₀ :
        TauCeti.IntegralLattice.Isometry c.rootLattice (c :: cs)[(0 : Fin (cs.length +
          1))].rootLattice :=
      componentRootLatticeIsometryOfEq (List.getElem_cons_zero c cs _).symm
    let step :=
      (TauCeti.IntegralLattice.Isometry.refl c.rootLattice).orthogonalSum (ih.trans eSucc)
    step.trans (orthogonalSumPiConsIsometry c.rootLattice
      (fun i : Fin (c :: cs).length ↦ (c :: cs)[i].rootLattice) e₀)

/-- Internal rank formula for finite indexed `pi` products of ADE component root lattices. -/
private theorem finrank_pi_dynkinComponents {ι : Type*} [Fintype ι]
    (f : ι → TauCeti.DynkinType.Component) :
    Module.finrank ℤ (TauCeti.IntegralLattice.pi fun i ↦ (f i).rootLattice) =
      ∑ i, (f i).rank := by
  have heq :
      (TauCeti.IntegralLattice.pi fun i ↦ (f i).rootLattice) =
        TauCeti.IntegralLattice.pi fun i ↦ (f i).1.rootLattice (f i).2.2 :=
    rfl
  rw [heq]
  exact TauCeti.DynkinType.finrank_pi_rootLattice (fun i ↦ (f i).1) (fun i ↦ (f i).2.2)

/-- Every vector in `Fin 0 → ℚ` lies in `emptyComponentSum.carrier`. -/
private theorem emptyComponentSum_mem_carrier (x : Fin 0 → ℚ) :
    x ∈ TauCeti.DynkinType.emptyComponentSum.carrier := by
  rw [TauCeti.DynkinType.emptyComponentSum_eq,
    TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_carrier_iff]
  intro i
  exact i.elim0

/-- An orthogonal sum with `emptyComponentSum` on the right is isometric to the left factor. -/
private noncomputable def orthogonalSumEmptyRightIsometry
    {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V) :
    TauCeti.IntegralLattice.Isometry
      (L.orthogonalSum TauCeti.DynkinType.emptyComponentSum) L where
  toLinearEquiv :=
    { toFun := fun p ↦ p.1
      invFun := fun x ↦ (x, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
      right_inv := fun _ ↦ rfl }
  map_app' p q := by
    rw [TauCeti.IntegralLattice.orthogonalSum_form, LinearMap.BilinForm.prod_apply]
    have hp2 : p.2 = 0 := Subsingleton.elim _ _
    have hq2 : q.2 = 0 := Subsingleton.elim _ _
    rw [hp2, hq2, map_zero, add_zero]
  map_carrier := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [TauCeti.IntegralLattice.orthogonalSum_carrier, SetLike.mem_coe,
        Submodule.mem_prod] at hp
      exact hp.1
    · intro hx
      refine ⟨(x, 0), ?_, rfl⟩
      simp only [TauCeti.IntegralLattice.orthogonalSum_carrier, SetLike.mem_coe,
        Submodule.mem_prod]
      exact ⟨hx, emptyComponentSum_mem_carrier 0⟩

/-- The component sum of a singleton list `[c]` is isometric to `c.rootLattice`. -/
noncomputable def componentSumSingletonIsometry (c : TauCeti.DynkinType.Component) :
    TauCeti.IntegralLattice.Isometry
      (TauCeti.DynkinType.componentSumLattice [c]) c.rootLattice :=
  orthogonalSumEmptyRightIsometry c.rootLattice

/-- Concatenation of ADE component lists corresponds to the orthogonal sum of their component-sum
lattices up to canonical integral-lattice isometry. -/
noncomputable def componentSumAppendIsometry :
    (l₁ l₂ : List TauCeti.DynkinType.Component) →
      TauCeti.IntegralLattice.Isometry
        (TauCeti.DynkinType.componentSumLattice (l₁ ++ l₂))
        ((TauCeti.DynkinType.componentSumLattice l₁).orthogonalSum
          (TauCeti.DynkinType.componentSumLattice l₂))
  | [], l₂ =>
    (orthogonalSumEmptyRightIsometry (TauCeti.DynkinType.componentSumLattice l₂)).symm.trans
      (TauCeti.IntegralLattice.Isometry.orthogonalSumComm
        (TauCeti.DynkinType.componentSumLattice l₂) TauCeti.DynkinType.emptyComponentSum)
  | c :: cs, l₂ =>
    let rest :=
      (TauCeti.IntegralLattice.Isometry.refl c.rootLattice).orthogonalSum
        (componentSumAppendIsometry cs l₂)
    rest.trans
      (TauCeti.IntegralLattice.Isometry.orthogonalSumAssoc c.rootLattice
        (TauCeti.DynkinType.componentSumLattice cs)
        (TauCeti.DynkinType.componentSumLattice l₂)).symm

/-- Reindexing an ADE component list along a length bijection `e : Fin l₂.length ≃ Fin l₁.length`
matching components induces an integral-lattice isometry between their component-sum lattices. -/
noncomputable def componentSumReindexIsometry
    (l₁ l₂ : List TauCeti.DynkinType.Component)
    (e : Fin l₂.length ≃ Fin l₁.length) (h : ∀ i, l₁[e i] = l₂[i]) :
    TauCeti.IntegralLattice.Isometry
      (TauCeti.DynkinType.componentSumLattice l₁)
      (TauCeti.DynkinType.componentSumLattice l₂) :=
  let step₁ := componentSumPiIsometry l₁
  let step₂ :=
    TauCeti.IntegralLattice.Isometry.piCongrLeft
      (fun i : Fin l₁.length ↦ l₁[i].rootLattice) e
  let step₃ :=
    TauCeti.IntegralLattice.Isometry.pi fun i : Fin l₂.length ↦
      componentRootLatticeIsometryOfEq (h i)
  let step₄ := (componentSumPiIsometry l₂).symm
  ((step₁.trans step₂.symm).trans step₃).trans step₄

/-- Reindexed component lists yield component-sum lattices of equal integral rank (verified via the
`TauCeti.IntegralLattice.pi` product-lattice rank formula). -/
theorem finrank_componentSumLattice_of_equiv
    {l₁ l₂ : List TauCeti.DynkinType.Component}
    (e : Fin l₂.length ≃ Fin l₁.length) (h : ∀ i, l₁[e i] = l₂[i]) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₁) =
      Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₂) := by
  have h₁ : Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₁) =
      ∑ i : Fin l₁.length, l₁[i].rank := by
    rw [(componentSumPiIsometry l₁).finrank_carrier_eq,
      finrank_pi_dynkinComponents (fun i : Fin l₁.length ↦ l₁[i])]
  have h₂ : Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l₂) =
      ∑ i : Fin l₂.length, l₂[i].rank := by
    rw [(componentSumPiIsometry l₂).finrank_carrier_eq,
      finrank_pi_dynkinComponents (fun i : Fin l₂.length ↦ l₂[i])]
  rw [h₁, h₂]
  exact (Fintype.sum_equiv e (fun j ↦ l₂[j].rank) (fun i ↦ l₁[i].rank) fun j ↦
    (congrArg TauCeti.DynkinType.Component.rank (h j)).symm).symm

/-- Reversing an ADE component list preserves the integral rank of its component sum. -/
theorem finrank_componentSumLattice_reverse (l : List TauCeti.DynkinType.Component) :
    Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l.reverse) =
      Module.finrank ℤ (TauCeti.DynkinType.componentSumLattice l) := by
  let e : Fin l.length ≃ Fin l.reverse.length :=
    Fin.revPerm.trans (finCongr l.length_reverse.symm)
  refine finrank_componentSumLattice_of_equiv e fun i ↦ ?_
  have hval : (e i : ℕ) = l.length - 1 - i.val := by
    simp [e, Fin.val_rev]
    omega
  rw [Fin.getElem_fin, List.getElem_reverse]
  congr 1
  rw [hval]
  have hi : i.val < l.length := i.isLt
  omega

end ComponentListRankAndIsometry

/-! ## Section 3: Euclidean Simple-Root `ℤ`-Span Bridges and Sharpness Witnesses -/

section TypeAEuclideanBridge

/-- Under `typeARealEmbed n`, the `i`-th simple-root `ℤ`-basis vector of `typeARootLattice n` maps
to the canonical Euclidean simple root `Euclidean.rootLatticeASimpleRoot n i`. -/
theorem typeARealEmbed_simpleRootBasis_apply (n : ℕ) (i : Fin n) :
    typeARealEmbed n (TauCeti.IntegralLattice.typeASimpleRootBasis n i : Fin n → ℚ) =
      Euclidean.rootLatticeASimpleRoot n i := by
  rw [TauCeti.IntegralLattice.coe_typeASimpleRootBasis_apply, typeARealEmbed_apply_simpleRoot]

/-- **Exact `ℤ`-span characterization of type `Aₙ` in `EuclideanSpace.zeroSumHyperplane (n+1)`**:
1. `typeARealEmbed n` maps the `ℤ`-span of `typeASimpleRootBasis n` onto the `ℤ`-span of
   `Euclidean.rootLatticeASimpleRoot n`;
2. `Euclidean.rootLatticeASimpleRoot n` spans `EuclideanSpace.zeroSumHyperplane (n + 1)` over `ℝ`;
3. A zero-sum Euclidean vector lies in the `ℤ`-span of `Euclidean.rootLatticeASimpleRoot n` if
   and only if all its coordinates are integers. -/
theorem typeASimpleRootBasis_zeroSumHyperplane_span (n : ℕ) :
    Submodule.map (typeARealEmbed n)
        (Submodule.span ℤ (Set.range fun i ↦
          (TauCeti.IntegralLattice.typeASimpleRootBasis n i : Fin n → ℚ))) =
        Submodule.span ℤ (Set.range (Euclidean.rootLatticeASimpleRoot n)) ∧
      Submodule.span ℝ (Set.range (Euclidean.rootLatticeASimpleRoot n)) = ⊤ ∧
      ∀ z : EuclideanSpace.zeroSumHyperplane (n + 1),
        z ∈ Submodule.span ℤ (Set.range (Euclidean.rootLatticeASimpleRoot n)) ↔
          ∀ j : Fin (n + 1), ∃ m : ℤ, (z : EuclideanSpace ℝ (Fin (n + 1))) j = m := by
  have hspan_carrier :
      Submodule.span ℤ (Set.range fun i ↦
        (TauCeti.IntegralLattice.typeASimpleRootBasis n i : Fin n → ℚ)) =
        (TauCeti.IntegralLattice.typeARootLattice n).carrier := by
    have hmap := congrArg
      (Submodule.map (TauCeti.IntegralLattice.typeARootLattice n).carrier.subtype)
      (TauCeti.IntegralLattice.typeASimpleRootBasis n).span_eq
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  have himg :
      Submodule.map (typeARealEmbed n)
          (Submodule.span ℤ (Set.range fun i ↦
            (TauCeti.IntegralLattice.typeASimpleRootBasis n i : Fin n → ℚ))) =
        Submodule.span ℤ (Set.range (Euclidean.rootLatticeASimpleRoot n)) := by
    rw [hspan_carrier, map_typeARealEmbed_typeARootLattice, Euclidean.rootLatticeA_def]
  have hrspan : Submodule.span ℝ (Set.range (Euclidean.rootLatticeASimpleRoot n)) = ⊤ := by
    have hrange :
        Set.range (Euclidean.rootLatticeASimpleRoot n) =
          Set.range (Euclidean.rootLatticeARealBasis n) := by
      congr 1
      exact funext fun i ↦ (Euclidean.coe_rootLatticeARealBasis_apply n i).symm
    rw [hrange]
    exact (Euclidean.rootLatticeARealBasis n).span_eq
  refine ⟨himg, hrspan, fun z ↦ ?_⟩
  rw [← Euclidean.rootLatticeA_def n]
  exact Euclidean.mem_rootLatticeA_iff

end TypeAEuclideanBridge

section TypeDEuclideanBridge

/-- Under `checkerboardRealEmbed n`, the Euclidean inner products of the Bourbaki simple roots
`TauCeti.IntegralLattice.checkerboardSimpleRoot n hn` equal the entries of `CartanMatrix.D n`. -/
theorem inner_checkerboardRealEmbed_simpleRoot (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) :
    ⟪checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i),
        checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn j)⟫_ℝ =
      ((CartanMatrix.D n i j : ℤ) : ℝ) := by
  rw [inner_checkerboardRealEmbed,
    TauCeti.IntegralLattice.checkerboardLattice_form_checkerboardSimpleRoot_checkerboardSimpleRoot
      hn i j]
  norm_cast

/-- **Exact `ℝ`-span and `ℤ`-span characterization of type `Dₙ` (`4 ≤ n`) in Euclidean space**:
1. `checkerboardRealEmbed n` maps the `ℤ`-span of `checkerboardSimpleRootBasis n hn` onto
   `checkerboardRealSubmodule n`;
2. The embedded simple roots span `EuclideanSpace ℝ (Fin n)` over `ℝ`;
3. A vector `z : EuclideanSpace ℝ (Fin n)` lies in their `ℤ`-span if and only if all its
   coordinates are integers with even integer sum. -/
theorem checkerboardSimpleRootBasis_euclidean_span (n : ℕ) (hn : 4 ≤ n) :
    Submodule.map (checkerboardRealEmbed n)
        (Submodule.span ℤ (Set.range fun i ↦
          (TauCeti.IntegralLattice.checkerboardSimpleRootBasis n hn i : Fin n → ℚ))) =
        checkerboardRealSubmodule n ∧
      Submodule.span ℝ
        (Set.range fun i ↦
          checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i)) = ⊤ ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        z ∈ Submodule.span ℤ (Set.range fun i ↦
          checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i)) ↔
          (∀ j : Fin n, ∃ m : ℤ, z j = m) ∧ ∃ k : ℤ, ∑ j : Fin n, z j = 2 * (k : ℝ) := by
  have hspan_carrier :
      Submodule.span ℤ (Set.range fun i ↦
        (TauCeti.IntegralLattice.checkerboardSimpleRootBasis n hn i : Fin n → ℚ)) =
        TauCeti.IntegralLattice.checkerboardCarrier n := by
    have hcomp :
        (fun i ↦ (TauCeti.IntegralLattice.checkerboardSimpleRootBasis n hn i : Fin n → ℚ)) =
          TauCeti.IntegralLattice.checkerboardSimpleRoot n hn :=
      funext (TauCeti.IntegralLattice.coe_checkerboardSimpleRootBasis_apply hn)
    rw [hcomp, TauCeti.IntegralLattice.span_range_checkerboardSimpleRoot hn]
  have himg :
      Submodule.map (checkerboardRealEmbed n)
          (Submodule.span ℤ (Set.range fun i ↦
            (TauCeti.IntegralLattice.checkerboardSimpleRootBasis n hn i : Fin n → ℚ))) =
        checkerboardRealSubmodule n := by
    rw [hspan_carrier, checkerboardRealSubmodule_def]
  have hspan_emb :
      Submodule.span ℤ
          (Set.range fun i ↦
            checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i)) =
        checkerboardRealSubmodule n := by
    have hcomp :
        (fun i ↦
          checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i)) =
          ⇑(checkerboardRealEmbed n) ∘ TauCeti.IntegralLattice.checkerboardSimpleRoot n hn :=
      rfl
    rw [hcomp, Set.range_comp, ← Submodule.map_span,
      TauCeti.IntegralLattice.span_range_checkerboardSimpleRoot hn, checkerboardRealSubmodule_def]
  have hrspan :
      Submodule.span ℝ
        (Set.range fun i ↦
          checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardSimpleRoot n hn i)) =
        ⊤ := by
    have heven := checkerboardRealSubmodule_isEvenRootLattice (n := n) (by omega)
    rw [eq_top_iff, ← heven.span_real_eq_top, ← hspan_emb, Submodule.span_le]
    intro x hx
    change x ∈ ((Submodule.span ℝ _).restrictScalars ℤ : Submodule ℤ _)
    refine Submodule.span_le.mpr (fun w hw ↦ ?_) (SetLike.mem_coe.mp hx)
    exact Submodule.subset_span hw
  refine ⟨himg, hrspan, fun z ↦ ?_⟩
  rw [hspan_emb, mem_checkerboardRealSubmodule_iff]

end TypeDEuclideanBridge

section Witnesses

/-- Concrete rank witness: the orthogonal sum of ADE components `A₂ ⊕ D₄ ⊕ E₈` has integral
rank `2 + 4 + 8 = 14`. -/
theorem adeComponentList_A2_D4_E8_rank_witness :
    Module.finrank ℤ
      (TauCeti.DynkinType.componentSumLattice
        [⟨.A 2, TauCeti.DynkinType.valid_A.mpr (by decide),
            TauCeti.DynkinType.isSimplyLaced_A 2⟩,
          ⟨.D 4, TauCeti.DynkinType.valid_D.mpr (by decide),
            TauCeti.DynkinType.isSimplyLaced_D 4⟩,
          ⟨.E8, TauCeti.DynkinType.valid_E8,
            TauCeti.DynkinType.isSimplyLaced_E8⟩]) = 14 := by
  rw [finrank_componentSumLattice]
  simp only [componentListRank_cons, componentListRank_nil]
  decide

/-- Concrete zero-sum half-integer vector `(1/2, -1/2, 0)` in
`EuclideanSpace.zeroSumHyperplane 3`. -/
noncomputable def zeroSumHalfWitness : EuclideanSpace.zeroSumHyperplane 3 :=
  ⟨WithLp.toLp 2 ![1 / 2, -(1 / 2), 0], by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff, Fin.sum_univ_three]
    norm_num⟩

/-- Coordinate evaluation of `zeroSumHalfWitness`. -/
@[simp]
theorem coe_zeroSumHalfWitness_apply (j : Fin 3) :
    (zeroSumHalfWitness : EuclideanSpace ℝ (Fin 3)) j = ![1 / 2, -(1 / 2), 0] j := by
  unfold zeroSumHalfWitness
  rfl

/-- Sharpness witness: `(1/2, -1/2, 0) ∈ zeroSumHyperplane 3` lies outside the `ℤ`-span of the
canonical type `A₂` simple roots `Euclidean.rootLatticeASimpleRoot 2`. -/
theorem zeroSumHyperplane_non_integral_witness :
    zeroSumHalfWitness ∉
      Submodule.span ℤ (Set.range (Euclidean.rootLatticeASimpleRoot 2)) := by
  rw [(typeASimpleRootBasis_zeroSumHyperplane_span 2).2.2]
  intro h
  obtain ⟨m, hm⟩ := h 0
  have hm' : (1 / 2 : ℝ) = (m : ℝ) := by
    simpa [coe_zeroSumHalfWitness_apply] using hm
  have h2 : (2 : ℤ) * m = 1 := by
    have hr : ((2 * m : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    exact_mod_cast hr
  omega

/-- Sharpness witness for `D₄`: the unit vector `e₀ ∈ ℤ⁴` has odd coordinate sum `1`, so it lies
outside the `ℤ`-span of the embedded Bourbaki simple roots of `D₄`, whereas `e₀ + e₁` lies inside
`checkerboardRealSubmodule 4`. -/
theorem typeD_odd_sum_non_span_witness :
    EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∉
        Submodule.span ℤ (Set.range fun i ↦
          checkerboardRealEmbed 4
            (TauCeti.IntegralLattice.checkerboardSimpleRoot 4 (by decide) i)) ∧
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈
        checkerboardRealSubmodule 4 := by
  constructor
  · intro h
    obtain ⟨-, k, hk⟩ :=
      (checkerboardSimpleRootBasis_euclidean_span 4 (by decide)).2.2 _ |>.mp h
    have hsum :
        ∑ j : Fin 4, (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) j = 1 := by
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hsum] at hk
    have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast hk.symm
    omega
  · rw [mem_checkerboardRealSubmodule_iff]
    refine ⟨fun j ↦ ?_, 1, ?_⟩
    · fin_cases j
      · exact ⟨1, by simp [EuclideanSpace.single]⟩
      · exact ⟨1, by simp [EuclideanSpace.single]⟩
      · exact ⟨0, by simp [EuclideanSpace.single]⟩
      · exact ⟨0, by simp [EuclideanSpace.single]⟩
    · rw [Fin.sum_univ_four]
      simp [EuclideanSpace.single]
      norm_num

end Witnesses

end LinearAlgebra.ADERootWeightLatticeInterop
