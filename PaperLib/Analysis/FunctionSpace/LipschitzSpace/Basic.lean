module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Banach Spaces of Globally Lipschitz Functions

This module constructs the Banach spaces of real-valued globally Lipschitz functions on metric and
normed spaces, built atop the global predicate `Metric.IsLipschitz` and optimal real seminorm
`Metric.lipschitzSeminorm`.

We first package `PaperLib.LipschitzFun X` on an arbitrary pseudometric space `X` as a vector
lattice under pointwise operations and characterize the kernel of `Metric.lipschitzSeminorm` on
differences as the subspace of constant functions. Fixing a basepoint `x₀ : X` on a metric space
`X`, we define the pointed Lipschitz Banach space `PaperLib.PointedLipschitzFun X x₀` of Lipschitz
functions vanishing at `x₀` normed by `Metric.lipschitzSeminorm`, and the full Lipschitz Banach
space `PaperLib.LipschitzFunAt X x₀` normed by `|f x₀| + Metric.lipschitzSeminorm f`. Completeness
is established for every metric space `X` without assuming completeness of `X`, and norm
convergence is shown to imply both pointwise convergence and uniform convergence on every bounded
subset.

For real normed spaces `X`, we construct the basepoint-shift equivalence between
`PaperLib.LipschitzFun X` and `PaperLib.PointedLipschitzFun X 0 × ℝ` (together with its order
isomorphism at fixed basepoint value), as well as the canonical linear isometric embedding
`PaperLib.StrongDual.toPointedLipschitzFun` from the continuous dual `StrongDual ℝ X` into
`PaperLib.PointedLipschitzFun X 0`. Concrete positive and negative witnesses on `ℝ` demonstrate
norm-`1` functions, non-Lipschitz polynomials, and convergence in Lipschitz norm failing global
uniform convergence on `Set.univ`.

## Main definitions

* `PaperLib.LipschitzFun`, `PaperLib.LipschitzFun.const`,
  `PaperLib.LipschitzFun.toContinuousMap`: bundled real-valued globally Lipschitz maps on a
  pseudometric space with `FunLike`, `ContinuousMapClass`, `AddCommGroup`, `Module ℝ`, and
  `Lattice` structures.
* `PaperLib.PointedLipschitzFun`, `PaperLib.PointedLipschitzFun.toLipschitzFun`: pointed
  Lipschitz Banach space $\mathcal{L}_{x_0}(X, \mathbb{R})$ of functions vanishing at `x₀`, normed
  by `Metric.lipschitzSeminorm`.
* `PaperLib.LipschitzFunAt`, `PaperLib.LipschitzFunAt.const`,
  `PaperLib.LipschitzFunAt.toPointed`, `PaperLib.LipschitzFunAt.toLipschitzFun`,
  `PaperLib.LipschitzFunAt.equivLipschitzFun`: full Lipschitz Banach space
  $\mathcal{L}(X, \mathbb{R})$ normed by `|f x₀| + Metric.lipschitzSeminorm f`.
* `PaperLib.LipschitzFun.equivPointedProd`, `PaperLib.LipschitzFun.equivPointedAt`,
  `PaperLib.StrongDual.toPointedLipschitzFun`: normed-space basepoint-shift equivalences and
  canonical linear isometric embedding of `StrongDual ℝ X`.
* `PaperLib.PointedLipschitzFun.idReal`: identity function on `ℝ` in
  `PaperLib.PointedLipschitzFun ℝ 0`.

## Main results

* `PaperLib.LipschitzFun.dist_le_lipschitzSeminorm_mul_dist`,
  `PaperLib.LipschitzFun.lipschitzWith_lipschitzSeminorm`,
  `PaperLib.LipschitzFun.lipschitzSeminorm_sub_eq_zero_iff_const`: optimal Lipschitz constant
  attainment and constant-kernel characterization on metric spaces.
* `PaperLib.PointedLipschitzFun.instCompleteSpace`,
  `PaperLib.PointedLipschitzFun.abs_apply_le_norm_mul_dist`,
  `PaperLib.PointedLipschitzFun.norm_le_iff_lipschitzWith`,
  `PaperLib.PointedLipschitzFun.tendsto_apply_of_tendsto`,
  `PaperLib.PointedLipschitzFun.tendstoUniformlyOn_of_tendsto_of_isBounded`: completeness and
  pointwise/bounded-uniform convergence in `PaperLib.PointedLipschitzFun X x₀`.
* `PaperLib.LipschitzFunAt.instCompleteSpace`,
  `PaperLib.LipschitzFunAt.tendsto_apply_of_tendsto`,
  `PaperLib.LipschitzFunAt.tendstoUniformlyOn_of_tendsto_of_isBounded`: completeness and
  convergence modes in `PaperLib.LipschitzFunAt X x₀`.
* `PaperLib.StrongDual.norm_toPointedLipschitzFun`: isometric preservation of the operator norm
  under `PaperLib.StrongDual.toPointedLipschitzFun`.
* `PaperLib.PointedLipschitzFun.norm_idReal`, `PaperLib.LipschitzFun.not_exists_sq`,
  `PaperLib.PointedLipschitzFun.tendsto_inv_succ_smul_idReal`,
  `PaperLib.PointedLipschitzFun.tendstoUniformlyOn_inv_succ_smul_idReal`,
  `PaperLib.PointedLipschitzFun.not_tendstoUniformlyOn_univ_inv_succ_smul_idReal`: concrete
  witnesses on `ℝ`.

## References

* K. de Leeuw, *Banach spaces of Lipschitz functions*, Studia Mathematica 21(1), 55--66, 1961.
  DOI: `10.4064/sm-21-1-55-66`.
* D. R. Sherbert, *Banach algebras of Lipschitz functions*, Pacific Journal of Mathematics 13(4),
  1387--1399, 1963. DOI: `10.2140/pjm.1963.13.1387`.
* D. R. Sherbert, *The structure of ideals and point derivations in Banach algebras of Lipschitz
  functions*, Transactions of the American Mathematical Society 111(2), 1964.
  DOI: `10.1090/s0002-9947-1964-0161177-1`.
* J. A. Johnson, *Banach spaces of Lipschitz functions and vector-valued Lipschitz functions*,
  Transactions of the American Mathematical Society 148(1), 1970.
  DOI: `10.1090/s0002-9947-1970-0415289-8`.
* Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, American
  Mathematical Society, 1999. DOI: `10.1090/coll/048`.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer International
  Publishing, 2019. DOI: `10.1007/978-3-030-16489-8`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Bundled Real-Valued Globally Lipschitz Functions -/

/-- A bundled real-valued globally Lipschitz function on a pseudometric space `X`. -/
@[ext]
structure LipschitzFun (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Proof that `toFun` is globally Lipschitz. -/
  isLipschitz : Metric.IsLipschitz toFun

namespace LipschitzFun

section Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- Coercion of a `LipschitzFun` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (LipschitzFun X) X ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `LipschitzFun` is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzFun X) X ℝ where
  map_continuous f := f.isLipschitz.continuous

@[simp]
theorem toFun_eq_coe {f : LipschitzFun X} : f.toFun = f := rfl

theorem coe_mk (f : X → ℝ) (hf : Metric.IsLipschitz f) : ⇑(LipschitzFun.mk f hf) = f := rfl

@[simp, grind =]
theorem mk_apply (f : X → ℝ) (hf : Metric.IsLipschitz f) (x : X) :
    LipschitzFun.mk f hf x = f x := rfl

/-- Every bundled Lipschitz function is continuous. -/
protected theorem continuous (f : LipschitzFun X) : Continuous f :=
  f.isLipschitz.continuous

/-- Every bundled Lipschitz function attains its optimal `LipschitzWith` constant. -/
protected theorem lipschitzWith_lipschitzSeminorm (f : LipschitzFun X) :
    LipschitzWith ⟨Metric.lipschitzSeminorm f, Metric.lipschitzSeminorm_nonneg f⟩ f :=
  f.isLipschitz.lipschitzWith_lipschitzSeminorm

/-- Pointwise distance bound for a bundled Lipschitz function in terms of
`Metric.lipschitzSeminorm`. -/
theorem dist_le_lipschitzSeminorm_mul_dist (f : LipschitzFun X) (x y : X) :
    dist (f x) (f y) ≤ Metric.lipschitzSeminorm f * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- View a bundled Lipschitz function as a continuous map `C(X, ℝ)`. -/
def toContinuousMap (f : LipschitzFun X) : C(X, ℝ) :=
  ⟨f, f.continuous⟩

theorem toContinuousMap_def (f : LipschitzFun X) :
    f.toContinuousMap = ⟨f, f.continuous⟩ := by rfl

@[simp, grind =]
theorem toContinuousMap_apply (f : LipschitzFun X) (x : X) :
    f.toContinuousMap x = f x := by rfl

/-- Constant real-valued function as a `LipschitzFun`. -/
@[expose]
def const (c : ℝ) : LipschitzFun X where
  toFun _ := c
  isLipschitz := Metric.isLipschitz_const c

theorem const_def (c : ℝ) :
    (const c : LipschitzFun X) = ⟨fun _ ↦ c, Metric.isLipschitz_const c⟩ := rfl

@[simp, grind =]
theorem const_apply (c : ℝ) (x : X) : (const c : LipschitzFun X) x = c := rfl

instance instZero : Zero (LipschitzFun X) := ⟨const 0⟩

instance instIsZeroApply : IsZeroApply (LipschitzFun X) where

instance instInhabited : Inhabited (LipschitzFun X) := ⟨0⟩

instance instAdd : Add (LipschitzFun X) := ⟨fun f g ↦ ⟨f + g, f.isLipschitz.add g.isLipschitz⟩⟩

instance instIsAddApply : IsAddApply (LipschitzFun X) where

instance instNeg : Neg (LipschitzFun X) := ⟨fun f ↦ ⟨-f, f.isLipschitz.neg⟩⟩

instance instIsNegApply : IsNegApply (LipschitzFun X) where

instance instSub : Sub (LipschitzFun X) := ⟨fun f g ↦ ⟨f - g, f.isLipschitz.sub g.isLipschitz⟩⟩

instance instIsSubApply : IsSubApply (LipschitzFun X) where

instance instSMulNat : SMul ℕ (LipschitzFun X) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : X → ℝ) = (n : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (n : ℝ)⟩

instance instIsSMulApplyNat : IsSMulApply ℕ (LipschitzFun X) where

instance instSMulInt : SMul ℤ (LipschitzFun X) where
  smul z f := ⟨z • ⇑f, by
    have h : (z • ⇑f : X → ℝ) = (z : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (z : ℝ)⟩

instance instIsSMulApplyInt : IsSMulApply ℤ (LipschitzFun X) where

instance instSMulReal : SMul ℝ (LipschitzFun X) := ⟨fun c f ↦ ⟨c • ⇑f, f.isLipschitz.smul c⟩⟩

instance instIsSMulApplyReal : IsSMulApply ℝ (LipschitzFun X) where

instance instAddCommGroup : AddCommGroup (LipschitzFun X) := fast_instance% FunLike.addCommGroup

instance instModule : Module ℝ (LipschitzFun X) := fast_instance% FunLike.module

/-- Pointwise partial order on `LipschitzFun X`. -/
instance instPartialOrder : PartialOrder (LipschitzFun X) :=
  fast_instance% PartialOrder.lift (fun f ↦ (f : X → ℝ)) DFunLike.coe_injective

/-- Definitional pointwise characterization of `≤` on `LipschitzFun X`. -/
theorem le_def {f g : LipschitzFun X} : f ≤ g ↔ ∀ x, f x ≤ g x := Pi.le_def

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LipschitzFun X) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instPosSMulMono : PosSMulMono ℝ (LipschitzFun X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

instance instSMulPosMono : SMulPosMono ℝ (LipschitzFun X) where
  smul_le_smul_of_nonneg_right _ hf _ _ h x := mul_le_mul_of_nonneg_right h (hf x)

instance instMax : Max (LipschitzFun X) :=
  ⟨fun f g ↦ ⟨fun x ↦ max (f x) (g x), f.isLipschitz.max g.isLipschitz⟩⟩

@[simp, norm_cast] theorem coe_sup (f g : LipschitzFun X) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

@[simp, grind =]
theorem sup_apply (f g : LipschitzFun X) (x : X) : (f ⊔ g) x = max (f x) (g x) := rfl

instance instSemilatticeSup : SemilatticeSup (LipschitzFun X) :=
  fast_instance% DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance instMin : Min (LipschitzFun X) :=
  ⟨fun f g ↦ ⟨fun x ↦ min (f x) (g x), f.isLipschitz.min g.isLipschitz⟩⟩

@[simp, norm_cast] theorem coe_inf (f g : LipschitzFun X) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

@[simp, grind =]
theorem inf_apply (f g : LipschitzFun X) (x : X) : (f ⊓ g) x = min (f x) (g x) := rfl

instance instSemilatticeInf : SemilatticeInf (LipschitzFun X) :=
  fast_instance% DFunLike.coe_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

instance instLattice : Lattice (LipschitzFun X) where

end Basic

section Kernel

/-- Kernel characterization on a metric space: two globally Lipschitz functions have zero Lipschitz
seminorm on their difference if and only if their difference is constant. -/
theorem lipschitzSeminorm_sub_eq_zero_iff_const {X : Type*} [MetricSpace X]
    (f g : LipschitzFun X) :
    Metric.lipschitzSeminorm (f - g) = 0 ↔ ∃ c : ℝ, ∀ x, f x - g x = c := by
  have hlip : Metric.IsLipschitz ⇑(f - g) := (f - g).isLipschitz
  rw [Metric.lipschitzSeminorm_eq_zero_iff_const (f := ⇑(f - g)) hlip]
  constructor
  · intro h
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      exact ⟨f x₀ - g x₀, fun x ↦ h x x₀⟩
    · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩
  · rintro ⟨c, hc⟩ x y
    change f x - g x = f y - g y
    rw [hc x, hc y]

end Kernel

end LipschitzFun

/-! ### Pointed Lipschitz Banach Space $\mathcal{L}_{x_0}(X, \mathbb{R})$ -/

/-- The pointed Banach space $\mathcal{L}_{x_0}(X, \mathbb{R})$ of real-valued globally Lipschitz
functions on a metric space `X` vanishing at a basepoint `x₀ : X`, normed by
`Metric.lipschitzSeminorm`. -/
@[ext]
structure PointedLipschitzFun (X : Type*) [MetricSpace X] (x₀ : X) where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Proof that `toFun` is globally Lipschitz. -/
  isLipschitz : Metric.IsLipschitz toFun
  /-- Basepoint vanishing condition `toFun x₀ = 0`. -/
  map_basepoint' : toFun x₀ = 0

namespace PointedLipschitzFun

section Basic

variable {X : Type*} [MetricSpace X] {x₀ : X}

/-- Coercion of a `PointedLipschitzFun` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (PointedLipschitzFun X x₀) X ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every pointed Lipschitz function is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (PointedLipschitzFun X x₀) X ℝ where
  map_continuous f := f.isLipschitz.continuous

@[simp]
theorem toFun_eq_coe {f : PointedLipschitzFun X x₀} : f.toFun = f := rfl

theorem coe_mk (x₀ : X) (f : X → ℝ) (hf : Metric.IsLipschitz f) (hf₀ : f x₀ = 0) :
    ⇑(PointedLipschitzFun.mk f hf hf₀) = f := rfl

@[simp, grind =]
theorem mk_apply (x₀ : X) (f : X → ℝ) (hf : Metric.IsLipschitz f) (hf₀ : f x₀ = 0) (x : X) :
    PointedLipschitzFun.mk f hf hf₀ x = f x := rfl

/-- Basepoint evaluation vanishes for every element of `PointedLipschitzFun X x₀`. -/
@[simp]
theorem map_basepoint (f : PointedLipschitzFun X x₀) : f x₀ = 0 :=
  f.map_basepoint'

/-- Every pointed Lipschitz function is continuous. -/
protected theorem continuous (f : PointedLipschitzFun X x₀) : Continuous f :=
  f.isLipschitz.continuous

/-- Every pointed Lipschitz function attains its optimal `LipschitzWith` constant. -/
protected theorem lipschitzWith_lipschitzSeminorm (f : PointedLipschitzFun X x₀) :
    LipschitzWith ⟨Metric.lipschitzSeminorm f, Metric.lipschitzSeminorm_nonneg f⟩ f :=
  f.isLipschitz.lipschitzWith_lipschitzSeminorm

/-- Pointwise distance bound for a pointed Lipschitz function. -/
theorem dist_le_lipschitzSeminorm_mul_dist (f : PointedLipschitzFun X x₀) (x y : X) :
    dist (f x) (f y) ≤ Metric.lipschitzSeminorm f * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Embed `PointedLipschitzFun X x₀` into `LipschitzFun X`. -/
def toLipschitzFun (f : PointedLipschitzFun X x₀) : LipschitzFun X :=
  ⟨f, f.isLipschitz⟩

theorem toLipschitzFun_def (f : PointedLipschitzFun X x₀) :
    f.toLipschitzFun = ⟨f, f.isLipschitz⟩ := by rfl

@[simp, grind =]
theorem toLipschitzFun_apply (f : PointedLipschitzFun X x₀) (x : X) :
    f.toLipschitzFun x = f x := by rfl

instance instZero : Zero (PointedLipschitzFun X x₀) := ⟨⟨0, Metric.isLipschitz_zero, rfl⟩⟩

instance instIsZeroApply : IsZeroApply (PointedLipschitzFun X x₀) where

instance instInhabited : Inhabited (PointedLipschitzFun X x₀) := ⟨0⟩

instance instAdd : Add (PointedLipschitzFun X x₀) :=
  ⟨fun f g ↦ ⟨f + g, f.isLipschitz.add g.isLipschitz, by simp⟩⟩

instance instIsAddApply : IsAddApply (PointedLipschitzFun X x₀) where

instance instNeg : Neg (PointedLipschitzFun X x₀) := ⟨fun f ↦ ⟨-f, f.isLipschitz.neg, by simp⟩⟩

instance instIsNegApply : IsNegApply (PointedLipschitzFun X x₀) where

instance instSub : Sub (PointedLipschitzFun X x₀) :=
  ⟨fun f g ↦ ⟨f - g, f.isLipschitz.sub g.isLipschitz, by simp⟩⟩

instance instIsSubApply : IsSubApply (PointedLipschitzFun X x₀) where

instance instSMulNat : SMul ℕ (PointedLipschitzFun X x₀) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : X → ℝ) = (n : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (n : ℝ), by simp⟩

instance instIsSMulApplyNat : IsSMulApply ℕ (PointedLipschitzFun X x₀) where

instance instSMulInt : SMul ℤ (PointedLipschitzFun X x₀) where
  smul z f := ⟨z • ⇑f, by
    have h : (z • ⇑f : X → ℝ) = (z : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (z : ℝ), by simp⟩

instance instIsSMulApplyInt : IsSMulApply ℤ (PointedLipschitzFun X x₀) where

instance instSMulReal : SMul ℝ (PointedLipschitzFun X x₀) :=
  ⟨fun c f ↦ ⟨c • ⇑f, f.isLipschitz.smul c, by simp⟩⟩

instance instIsSMulApplyReal : IsSMulApply ℝ (PointedLipschitzFun X x₀) where

instance instAddCommGroup : AddCommGroup (PointedLipschitzFun X x₀) :=
  fast_instance% FunLike.addCommGroup

instance instModule : Module ℝ (PointedLipschitzFun X x₀) :=
  fast_instance% FunLike.module

/-- Pointwise partial order on `PointedLipschitzFun X x₀`. -/
instance instPartialOrder : PartialOrder (PointedLipschitzFun X x₀) :=
  fast_instance% PartialOrder.lift (fun f ↦ (f : X → ℝ)) DFunLike.coe_injective

/-- Definitional pointwise characterization of `≤` on `PointedLipschitzFun X x₀`. -/
theorem le_def {f g : PointedLipschitzFun X x₀} : f ≤ g ↔ ∀ x, f x ≤ g x := Pi.le_def

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (PointedLipschitzFun X x₀) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instPosSMulMono : PosSMulMono ℝ (PointedLipschitzFun X x₀) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

instance instSMulPosMono : SMulPosMono ℝ (PointedLipschitzFun X x₀) where
  smul_le_smul_of_nonneg_right _ hf _ _ h x := mul_le_mul_of_nonneg_right h (hf x)

instance instMax : Max (PointedLipschitzFun X x₀) :=
  ⟨fun f g ↦ ⟨fun x ↦ max (f x) (g x), f.isLipschitz.max g.isLipschitz, by simp⟩⟩

@[simp, norm_cast] theorem coe_sup (f g : PointedLipschitzFun X x₀) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

@[simp, grind =]
theorem sup_apply (f g : PointedLipschitzFun X x₀) (x : X) : (f ⊔ g) x = max (f x) (g x) := rfl

instance instSemilatticeSup : SemilatticeSup (PointedLipschitzFun X x₀) :=
  fast_instance% DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance instMin : Min (PointedLipschitzFun X x₀) :=
  ⟨fun f g ↦ ⟨fun x ↦ min (f x) (g x), f.isLipschitz.min g.isLipschitz, by simp⟩⟩

@[simp, norm_cast] theorem coe_inf (f g : PointedLipschitzFun X x₀) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

@[simp, grind =]
theorem inf_apply (f g : PointedLipschitzFun X x₀) (x : X) : (f ⊓ g) x = min (f x) (g x) := rfl

instance instSemilatticeInf : SemilatticeInf (PointedLipschitzFun X x₀) :=
  fast_instance% DFunLike.coe_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

instance instLattice : Lattice (PointedLipschitzFun X x₀) where

/-- The Lipschitz norm on `PointedLipschitzFun X x₀`, defined as `Metric.lipschitzSeminorm f`. -/
noncomputable instance instNorm : Norm (PointedLipschitzFun X x₀) :=
  ⟨fun f ↦ Metric.lipschitzSeminorm f⟩

theorem norm_def (f : PointedLipschitzFun X x₀) : ‖f‖ = Metric.lipschitzSeminorm f := rfl

theorem normedSpaceCore : NormedSpace.Core ℝ (PointedLipschitzFun X x₀) where
  norm_nonneg f := Metric.lipschitzSeminorm_nonneg f
  norm_smul c f := Metric.lipschitzSeminorm_smul c f
  norm_triangle f g := Metric.lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz
  norm_eq_zero_iff f := by
    constructor
    · intro hf
      ext x
      have hdist := f.dist_le_lipschitzSeminorm_mul_dist x x₀
      rw [norm_def] at hf
      rw [hf, zero_mul, f.map_basepoint, Real.dist_eq, sub_zero] at hdist
      exact abs_nonpos_iff.mp hdist
    · rintro rfl
      exact Metric.lipschitzSeminorm_zero

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PointedLipschitzFun X x₀) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpace : NormedSpace ℝ (PointedLipschitzFun X x₀) :=
  NormedSpace.ofCore normedSpaceCore

/-- Pointwise evaluation bound in `PointedLipschitzFun X x₀`: `|f x| ≤ ‖f‖ * dist x x₀`. -/
theorem abs_apply_le_norm_mul_dist (f : PointedLipschitzFun X x₀) (x : X) :
    |f x| ≤ ‖f‖ * dist x x₀ := by
  have h := f.dist_le_lipschitzSeminorm_mul_dist x x₀
  simpa only [Real.dist_eq, map_basepoint, sub_zero, norm_def] using h

/-- Pointwise distance between two elements of `PointedLipschitzFun X x₀` in terms of their
norm distance. -/
theorem abs_sub_apply_le_dist_mul_dist (f g : PointedLipschitzFun X x₀) (x : X) :
    |f x - g x| ≤ dist f g * dist x x₀ := by
  rw [dist_eq_norm]
  exact (f - g).abs_apply_le_norm_mul_dist x

/-- Characterization of the pointed Lipschitz norm by `LipschitzWith` constants. -/
theorem norm_le_iff_lipschitzWith {f : PointedLipschitzFun X x₀} {K : ℝ≥0} :
    ‖f‖ ≤ (K : ℝ) ↔ LipschitzWith K f := by
  rw [norm_def, Metric.lipschitzSeminorm_le_iff (f := ⇑f) f.isLipschitz K.coe_nonneg]
  exact lipschitzWith_iff_dist_le_mul.symm

/-- Characterization of the pointed Lipschitz norm by nonnegative real Lipschitz constants. -/
theorem norm_le_iff {f : PointedLipschitzFun X x₀} {L : ℝ} (hL : 0 ≤ L) :
    ‖f‖ ≤ L ↔ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y :=
  Metric.lipschitzSeminorm_le_iff f.isLipschitz hL

/-- Completeness of `PointedLipschitzFun X x₀` for an arbitrary metric space `X` (without
requiring `X` itself to be complete). -/
instance instCompleteSpace : CompleteSpace (PointedLipschitzFun X x₀) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    rcases cauchySeq_iff_le_tendsto_0.1 hu with ⟨b, hb0, hb_bound, hb_lim⟩
    have h_cau : ∀ x : X, CauchySeq fun n ↦ u n x := fun x ↦ by
      refine cauchySeq_iff_le_tendsto_0.2 ⟨fun N ↦ b N * dist x x₀,
        fun N ↦ mul_nonneg (hb0 N) dist_nonneg, fun n m N hn hm ↦ ?_, ?_⟩
      · exact (abs_sub_apply_le_dist_mul_dist (u n) (u m) x).trans
          (mul_le_mul_of_nonneg_right (hb_bound n m N hn hm) dist_nonneg)
      · simpa using hb_lim.mul tendsto_const_nhds
    choose F hF using fun x ↦ cauchySeq_tendsto_of_complete (h_cau x)
    have hF₀ : F x₀ = 0 := by
      have h0 : Tendsto (fun n ↦ u n x₀) atTop (𝓝 (0 : ℝ)) := by simp
      exact tendsto_nhds_unique (hF x₀) h0
    have hpt_bound : ∀ x y N,
        dist (u N x - F x) (u N y - F y) ≤ b N * dist x y := fun x y N ↦ by
      have ht : Tendsto (fun m ↦ dist ((u N - u m) x) ((u N - u m) y)) atTop
          (𝓝 (dist (u N x - F x) (u N y - F y))) := by
        simpa [sub_apply] using ((tendsto_const_nhds.sub (hF x)).dist
          (tendsto_const_nhds.sub (hF y)))
      refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
      have hlip := (u N - u m).dist_le_lipschitzSeminorm_mul_dist x y
      have hnorm : Metric.lipschitzSeminorm (u N - u m) ≤ b N := by
        rw [← norm_def, ← dist_eq_norm]
        exact hb_bound N m N le_rfl hm
      exact hlip.trans (mul_le_mul_of_nonneg_right hnorm dist_nonneg)
    have hF_lip : Metric.IsLipschitz F := by
      refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖u 0‖ + b 0,
        add_nonneg (norm_nonneg (u 0)) (hb0 0), fun x y ↦ ?_⟩
      have h0 := hpt_bound x y 0
      have hu0 := (u 0).dist_le_lipschitzSeminorm_mul_dist x y
      rw [← norm_def] at hu0
      have htri : dist (F x) (F y) ≤ dist (u 0 x) (u 0 y) + dist (u 0 x - F x) (u 0 y - F y) := by
        simp only [Real.dist_eq]
        have hEq : F x - F y = (u 0 x - u 0 y) - ((u 0 x - F x) - (u 0 y - F y)) := by ring
        rw [hEq]
        exact abs_sub _ _
      calc dist (F x) (F y)
        _ ≤ dist (u 0 x) (u 0 y) + dist (u 0 x - F x) (u 0 y - F y) := htri
        _ ≤ ‖u 0‖ * dist x y + b 0 * dist x y := add_le_add hu0 h0
        _ = (‖u 0‖ + b 0) * dist x y := (add_mul _ _ _).symm
    let Flim : PointedLipschitzFun X x₀ := ⟨F, hF_lip, hF₀⟩
    refine ⟨Flim, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hb_lim)⟩
    intro N
    rw [dist_eq_norm, norm_def]
    exact Metric.lipschitzSeminorm_le_of_forall (hb0 N) fun x y ↦ hpt_bound x y N

/-- Norm convergence in `PointedLipschitzFun X x₀` implies pointwise convergence everywhere. -/
theorem tendsto_apply_of_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → PointedLipschitzFun X x₀} {g : PointedLipschitzFun X x₀}
    (h : Tendsto f l (𝓝 g)) (x : X) :
    Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  have heval : Continuous fun φ : PointedLipschitzFun X x₀ ↦ φ x := by
    refine LipschitzWith.continuous (K := (dist x x₀).toNNReal) ?_
    refine lipschitzWith_iff_dist_le_mul.mpr fun φ ψ ↦ ?_
    simpa [Real.coe_toNNReal, dist_nonneg, Real.dist_eq, mul_comm] using
      abs_sub_apply_le_dist_mul_dist φ ψ x
  exact (heval.tendsto g).comp h

/-- Norm convergence in `PointedLipschitzFun X x₀` implies uniform convergence on every bounded
subset `s : Set X`. -/
theorem tendstoUniformlyOn_of_tendsto_of_isBounded {ι : Type*} {l : Filter ι}
    {f : ι → PointedLipschitzFun X x₀} {g : PointedLipschitzFun X x₀}
    (h : Tendsto f l (𝓝 g)) {s : Set X} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun i x ↦ f i x) g l s := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hs
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hdist : Tendsto (fun i ↦ dist (f i) g) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h
  filter_upwards [(tendsto_order.1 hdist).2 (ε / M) (div_pos hε hM)] with i hi x hx
  have hxd : dist x x₀ ≤ M := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 1)
  rw [dist_comm]
  calc dist (f i x) (g x)
    _ = |(f i x - g x)| := Real.dist_eq _ _
    _ ≤ dist (f i) g * dist x x₀ := abs_sub_apply_le_dist_mul_dist (f i) g x
    _ ≤ dist (f i) g * M := mul_le_mul_of_nonneg_left hxd dist_nonneg
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hi hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

end Basic

end PointedLipschitzFun

/-! ### Full Lipschitz Banach Space $\mathcal{L}(X, \mathbb{R})$ at a Basepoint -/

/-- The full space $\mathcal{L}(X, \mathbb{R})$ of real-valued globally Lipschitz functions on a
metric space `X`, equipped with the basepoint norm `‖f‖ = |f x₀| + Metric.lipschitzSeminorm f`. -/
@[ext]
structure LipschitzFunAt (X : Type*) [MetricSpace X] (x₀ : X) where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Proof that `toFun` is globally Lipschitz. -/
  isLipschitz : Metric.IsLipschitz toFun

namespace LipschitzFunAt

section Basic

variable {X : Type*} [MetricSpace X] {x₀ : X}

/-- Coercion of a `LipschitzFunAt` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (LipschitzFunAt X x₀) X ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `LipschitzFunAt X x₀` is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzFunAt X x₀) X ℝ where
  map_continuous f := f.isLipschitz.continuous

@[simp]
theorem toFun_eq_coe {f : LipschitzFunAt X x₀} : f.toFun = f := rfl

theorem coe_mk (x₀ : X) (f : X → ℝ) (hf : Metric.IsLipschitz f) :
    ⇑(LipschitzFunAt.mk (x₀ := x₀) f hf) = f := rfl

@[simp, grind =]
theorem mk_apply (x₀ : X) (f : X → ℝ) (hf : Metric.IsLipschitz f) (x : X) :
    LipschitzFunAt.mk (x₀ := x₀) f hf x = f x := rfl

/-- Pointwise distance bound for an element of `LipschitzFunAt X x₀`. -/
theorem dist_le_lipschitzSeminorm_mul_dist (f : LipschitzFunAt X x₀) (x y : X) :
    dist (f x) (f y) ≤ Metric.lipschitzSeminorm f * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Constant real-valued function as an element of `LipschitzFunAt X x₀`. -/
@[expose]
def const (x₀ : X) (c : ℝ) : LipschitzFunAt X x₀ where
  toFun _ := c
  isLipschitz := Metric.isLipschitz_const c

theorem const_def (x₀ : X) (c : ℝ) :
    (const x₀ c : LipschitzFunAt X x₀) = ⟨fun _ ↦ c, Metric.isLipschitz_const c⟩ := rfl

@[simp, grind =]
theorem const_apply (x₀ : X) (c : ℝ) (x : X) : (const x₀ c : LipschitzFunAt X x₀) x = c := rfl

instance instZero : Zero (LipschitzFunAt X x₀) := ⟨const x₀ 0⟩

instance instIsZeroApply : IsZeroApply (LipschitzFunAt X x₀) where

instance instInhabited : Inhabited (LipschitzFunAt X x₀) := ⟨0⟩

instance instAdd : Add (LipschitzFunAt X x₀) := ⟨fun f g ↦ ⟨f + g, f.isLipschitz.add g.isLipschitz⟩⟩

instance instIsAddApply : IsAddApply (LipschitzFunAt X x₀) where

instance instNeg : Neg (LipschitzFunAt X x₀) := ⟨fun f ↦ ⟨-f, f.isLipschitz.neg⟩⟩

instance instIsNegApply : IsNegApply (LipschitzFunAt X x₀) where

instance instSub : Sub (LipschitzFunAt X x₀) := ⟨fun f g ↦ ⟨f - g, f.isLipschitz.sub g.isLipschitz⟩⟩

instance instIsSubApply : IsSubApply (LipschitzFunAt X x₀) where

instance instSMulNat : SMul ℕ (LipschitzFunAt X x₀) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : X → ℝ) = (n : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (n : ℝ)⟩

instance instIsSMulApplyNat : IsSMulApply ℕ (LipschitzFunAt X x₀) where

instance instSMulInt : SMul ℤ (LipschitzFunAt X x₀) where
  smul z f := ⟨z • ⇑f, by
    have h : (z • ⇑f : X → ℝ) = (z : ℝ) • ⇑f := by ext x; simp
    rw [h]; exact f.isLipschitz.smul (z : ℝ)⟩

instance instIsSMulApplyInt : IsSMulApply ℤ (LipschitzFunAt X x₀) where

instance instSMulReal : SMul ℝ (LipschitzFunAt X x₀) := ⟨fun c f ↦ ⟨c • ⇑f, f.isLipschitz.smul c⟩⟩

instance instIsSMulApplyReal : IsSMulApply ℝ (LipschitzFunAt X x₀) where

instance instAddCommGroup : AddCommGroup (LipschitzFunAt X x₀) :=
  fast_instance% FunLike.addCommGroup

instance instModule : Module ℝ (LipschitzFunAt X x₀) := fast_instance% FunLike.module

/-- Pointwise partial order on `LipschitzFunAt X x₀`. -/
instance instPartialOrder : PartialOrder (LipschitzFunAt X x₀) :=
  fast_instance% PartialOrder.lift (fun f ↦ (f : X → ℝ)) DFunLike.coe_injective

/-- Definitional pointwise characterization of `≤` on `LipschitzFunAt X x₀`. -/
theorem le_def {f g : LipschitzFunAt X x₀} : f ≤ g ↔ ∀ x, f x ≤ g x := Pi.le_def

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LipschitzFunAt X x₀) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instPosSMulMono : PosSMulMono ℝ (LipschitzFunAt X x₀) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

instance instSMulPosMono : SMulPosMono ℝ (LipschitzFunAt X x₀) where
  smul_le_smul_of_nonneg_right _ hf _ _ h x := mul_le_mul_of_nonneg_right h (hf x)

instance instMax : Max (LipschitzFunAt X x₀) :=
  ⟨fun f g ↦ ⟨fun x ↦ max (f x) (g x), f.isLipschitz.max g.isLipschitz⟩⟩

@[simp, norm_cast] theorem coe_sup (f g : LipschitzFunAt X x₀) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

@[simp, grind =]
theorem sup_apply (f g : LipschitzFunAt X x₀) (x : X) : (f ⊔ g) x = max (f x) (g x) := rfl

instance instSemilatticeSup : SemilatticeSup (LipschitzFunAt X x₀) :=
  fast_instance% DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance instMin : Min (LipschitzFunAt X x₀) :=
  ⟨fun f g ↦ ⟨fun x ↦ min (f x) (g x), f.isLipschitz.min g.isLipschitz⟩⟩

@[simp, norm_cast] theorem coe_inf (f g : LipschitzFunAt X x₀) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

@[simp, grind =]
theorem inf_apply (f g : LipschitzFunAt X x₀) (x : X) : (f ⊓ g) x = min (f x) (g x) := rfl

instance instSemilatticeInf : SemilatticeInf (LipschitzFunAt X x₀) :=
  fast_instance% DFunLike.coe_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

instance instLattice : Lattice (LipschitzFunAt X x₀) where

/-- The basepoint Lipschitz norm `‖f‖ := |f x₀| + Metric.lipschitzSeminorm f` on
`LipschitzFunAt X x₀`. -/
noncomputable instance instNorm : Norm (LipschitzFunAt X x₀) :=
  ⟨fun f ↦ |f x₀| + Metric.lipschitzSeminorm f⟩

theorem norm_def (f : LipschitzFunAt X x₀) : ‖f‖ = |f x₀| + Metric.lipschitzSeminorm f := rfl

theorem normedSpaceCore : NormedSpace.Core ℝ (LipschitzFunAt X x₀) where
  norm_nonneg f := add_nonneg (abs_nonneg _) (Metric.lipschitzSeminorm_nonneg f)
  norm_smul c f := by
    change |c * f x₀| + Metric.lipschitzSeminorm (c • ⇑f) =
      |c| * (|f x₀| + Metric.lipschitzSeminorm f)
    rw [abs_mul, Metric.lipschitzSeminorm_smul, mul_add]
  norm_triangle f g := by
    change |f x₀ + g x₀| + Metric.lipschitzSeminorm (⇑f + ⇑g) ≤
      (|f x₀| + Metric.lipschitzSeminorm f) + (|g x₀| + Metric.lipschitzSeminorm g)
    have h1 : |f x₀ + g x₀| ≤ |f x₀| + |g x₀| := abs_add_le _ _
    have h2 : Metric.lipschitzSeminorm (⇑f + ⇑g) ≤
        Metric.lipschitzSeminorm f + Metric.lipschitzSeminorm g :=
      Metric.lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz
    linarith
  norm_eq_zero_iff f := by
    constructor
    · intro hf
      rw [norm_def] at hf
      have h0 : |f x₀| = 0 :=
        le_antisymm (by linarith [Metric.lipschitzSeminorm_nonneg f]) (abs_nonneg _)
      have hlip : Metric.lipschitzSeminorm f = 0 :=
        le_antisymm (by linarith [abs_nonneg (f x₀)]) (Metric.lipschitzSeminorm_nonneg f)
      ext x
      have hdist := f.dist_le_lipschitzSeminorm_mul_dist x x₀
      rw [hlip, zero_mul, abs_eq_zero.mp h0, Real.dist_eq, sub_zero] at hdist
      exact abs_nonpos_iff.mp hdist
    · rintro rfl
      simp [norm_def]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LipschitzFunAt X x₀) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpace : NormedSpace ℝ (LipschitzFunAt X x₀) :=
  NormedSpace.ofCore normedSpaceCore

/-- Basepoint evaluation magnitude is bounded by the `LipschitzFunAt` norm. -/
theorem abs_basepoint_le_norm (f : LipschitzFunAt X x₀) : |f x₀| ≤ ‖f‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_right (Metric.lipschitzSeminorm_nonneg f)

/-- Optimal Lipschitz seminorm is bounded by the `LipschitzFunAt` norm. -/
theorem lipschitzSeminorm_le_norm (f : LipschitzFunAt X x₀) :
    Metric.lipschitzSeminorm f ≤ ‖f‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_left (abs_nonneg _)

/-- Pointwise evaluation bound in `LipschitzFunAt X x₀`:
`|f x| ≤ ‖f‖ * max 1 (dist x x₀)`. -/
theorem abs_apply_le_norm_mul_max (f : LipschitzFunAt X x₀) (x : X) :
    |f x| ≤ ‖f‖ * max 1 (dist x x₀) := by
  have h1 : |f x - f x₀| ≤ Metric.lipschitzSeminorm f * dist x x₀ := by
    simpa only [Real.dist_eq] using f.dist_le_lipschitzSeminorm_mul_dist x x₀
  calc |f x|
    _ ≤ |f x₀| + |f x - f x₀| := by
      simpa only [add_sub_cancel] using abs_add_le (f x₀) (f x - f x₀)
    _ ≤ |f x₀| + Metric.lipschitzSeminorm f * dist x x₀ := add_le_add_right h1 _
    _ ≤ |f x₀| * max 1 (dist x x₀) + Metric.lipschitzSeminorm f * max 1 (dist x x₀) := by
      refine add_le_add ?_ ?_
      · exact le_mul_of_one_le_right (abs_nonneg _) (le_max_left 1 _)
      · exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (Metric.lipschitzSeminorm_nonneg f)
    _ = ‖f‖ * max 1 (dist x x₀) := by
      rw [norm_def, add_mul]

/-- Pointwise distance bound between two elements of `LipschitzFunAt X x₀`. -/
theorem abs_sub_apply_le_dist_mul_max (f g : LipschitzFunAt X x₀) (x : X) :
    |f x - g x| ≤ dist f g * max 1 (dist x x₀) := by
  rw [dist_eq_norm]
  exact (f - g).abs_apply_le_norm_mul_max x

/-- The pointed component `x ↦ f x - f x₀` of `f : LipschitzFunAt X x₀`. -/
def toPointed (f : LipschitzFunAt X x₀) : PointedLipschitzFun X x₀ where
  toFun x := f x - f x₀
  isLipschitz := f.isLipschitz.sub (Metric.isLipschitz_const _)
  map_basepoint' := sub_self (f x₀)

theorem toPointed_def (f : LipschitzFunAt X x₀) :
    f.toPointed =
      ⟨fun x ↦ f x - f x₀, f.isLipschitz.sub (Metric.isLipschitz_const _), sub_self (f x₀)⟩ := by
  rfl

@[simp, grind =]
theorem toPointed_apply (f : LipschitzFunAt X x₀) (x : X) :
    f.toPointed x = f x - f x₀ := by rfl

private lemma lipschitzSeminorm_toPointed (f : LipschitzFunAt X x₀) :
    ‖f.toPointed‖ = Metric.lipschitzSeminorm f := by
  rw [PointedLipschitzFun.norm_def]
  simp only [Metric.lipschitzSeminorm_def, toPointed_apply, Real.dist_eq, sub_sub_sub_cancel_right]

/-- Completeness of `LipschitzFunAt X x₀` for any metric space `X`. -/
instance instCompleteSpace : CompleteSpace (LipschitzFunAt X x₀) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu_base : CauchySeq fun n ↦ u n x₀ := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist
      calc dist (u m x₀) (u n x₀)
        _ = |(u m - u n) x₀| := Real.dist_eq _ _
        _ ≤ ‖u m - u n‖ := abs_basepoint_le_norm (u m - u n)
        _ < ε := hdist
    have hu_pt : CauchySeq fun n ↦ (u n).toPointed := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist
      have hsub : (u m).toPointed - (u n).toPointed = (u m - u n).toPointed := by
        ext x; simp [toPointed_apply]; ring
      rw [dist_eq_norm, hsub, lipschitzSeminorm_toPointed]
      exact (lipschitzSeminorm_le_norm (u m - u n)).trans_lt hdist
    obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hu_base
    obtain ⟨l₀, hl₀⟩ := cauchySeq_tendsto_of_complete hu_pt
    let F : LipschitzFunAt X x₀ :=
      ⟨fun x ↦ l₀ x + c₀, l₀.isLipschitz.add (Metric.isLipschitz_const c₀)⟩
    refine ⟨F, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have hnorm_eq : ∀ n : ℕ,
        dist (u n) F = dist (u n x₀) c₀ + dist (u n).toPointed l₀ := fun n ↦ by
      rw [dist_eq_norm, norm_def, dist_eq_norm (a := (u n).toPointed), Real.dist_eq]
      have hsub : (u n).toPointed - l₀ = (u n - F).toPointed := by
        ext x; simp [F, toPointed_apply]; ring
      rw [hsub, lipschitzSeminorm_toPointed]
      simp [F]
    simpa [hnorm_eq] using
      (tendsto_iff_dist_tendsto_zero.mp hc₀).add (tendsto_iff_dist_tendsto_zero.mp hl₀)

/-- Forget the basepoint norm on `LipschitzFunAt X x₀` to obtain `LipschitzFun X`. -/
def toLipschitzFun (f : LipschitzFunAt X x₀) : LipschitzFun X :=
  ⟨f, f.isLipschitz⟩

theorem toLipschitzFun_def (f : LipschitzFunAt X x₀) :
    f.toLipschitzFun = ⟨f, f.isLipschitz⟩ := by rfl

@[simp, grind =]
theorem toLipschitzFun_apply (f : LipschitzFunAt X x₀) (x : X) :
    f.toLipschitzFun x = f x := by rfl

/-- Canonical `ℝ`-linear equivalence between `LipschitzFunAt X x₀` and `LipschitzFun X`. -/
def equivLipschitzFun : LipschitzFunAt X x₀ ≃ₗ[ℝ] LipschitzFun X where
  toFun f := f.toLipschitzFun
  invFun f := ⟨f, f.isLipschitz⟩
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equivLipschitzFun_apply (f : LipschitzFunAt X x₀) :
    equivLipschitzFun f = f.toLipschitzFun := by rfl

@[simp]
theorem equivLipschitzFun_symm_apply (x₀ : X) (f : LipschitzFun X) (x : X) :
    (equivLipschitzFun (X := X) (x₀ := x₀)).symm f x = f x := by rfl

/-- Norm convergence in `LipschitzFunAt X x₀` implies pointwise convergence everywhere. -/
theorem tendsto_apply_of_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → LipschitzFunAt X x₀} {g : LipschitzFunAt X x₀}
    (h : Tendsto f l (𝓝 g)) (x : X) :
    Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  have heval : Continuous fun φ : LipschitzFunAt X x₀ ↦ φ x := by
    refine LipschitzWith.continuous (K := (max 1 (dist x x₀)).toNNReal) ?_
    refine lipschitzWith_iff_dist_le_mul.mpr fun φ ψ ↦ ?_
    simpa [Real.coe_toNNReal, le_trans zero_le_one (le_max_left 1 _), Real.dist_eq,
      mul_comm] using abs_sub_apply_le_dist_mul_max φ ψ x
  exact (heval.tendsto g).comp h

/-- Norm convergence in `LipschitzFunAt X x₀` implies uniform convergence on every bounded subset
`s : Set X`. -/
theorem tendstoUniformlyOn_of_tendsto_of_isBounded {ι : Type*} {l : Filter ι}
    {f : ι → LipschitzFunAt X x₀} {g : LipschitzFunAt X x₀}
    (h : Tendsto f l (𝓝 g)) {s : Set X} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun i x ↦ f i x) g l s := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hs
  let M : ℝ := max 1 R
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hdist : Tendsto (fun i ↦ dist (f i) g) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h
  filter_upwards [(tendsto_order.1 hdist).2 (ε / M) (div_pos hε hM)] with i hi x hx
  have hxd : max 1 (dist x x₀) ≤ M := max_le (le_max_left 1 R)
    ((Metric.mem_closedBall.mp (hR hx)).trans (le_max_right 1 R))
  rw [dist_comm]
  calc dist (f i x) (g x)
    _ = |(f i x - g x)| := Real.dist_eq _ _
    _ ≤ dist (f i) g * max 1 (dist x x₀) := abs_sub_apply_le_dist_mul_max (f i) g x
    _ ≤ dist (f i) g * M := mul_le_mul_of_nonneg_left hxd dist_nonneg
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hi hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

end Basic

end LipschitzFunAt

/-! ### Normed-Space Affine-Shift Equivalence and Dual Embedding -/

section NormedShift

variable {X : Type*} [NormedAddCommGroup X]

/-- Basepoint-shift equivalence on a normed group between `LipschitzFun X` and
`PointedLipschitzFun X 0 × ℝ`, sending `f` to `(x ↦ f (x + x₀) - f x₀, f x₀)`. -/
@[expose]
def LipschitzFun.equivPointedProd (x₀ : X) :
    LipschitzFun X ≃ (PointedLipschitzFun X 0 × ℝ) where
  toFun f :=
    (⟨fun x ↦ f (x + x₀) - f x₀, by
      obtain ⟨K, hK⟩ := f.isLipschitz
      refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (x + x₀) (y + x₀), by simp⟩,
      f x₀)
  invFun p :=
    ⟨fun x ↦ p.1 (x - x₀) + p.2, by
      obtain ⟨K, hK⟩ := p.1.isLipschitz
      refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
        hK.dist_le_mul (x - x₀) (y - x₀)⟩
  left_inv f := by
    ext x
    simp
  right_inv p := by
    ext x
    · simp
    · simp

theorem LipschitzFun.equivPointedProd_def (x₀ : X) (f : LipschitzFun X) :
    LipschitzFun.equivPointedProd x₀ f =
      (⟨fun x ↦ f (x + x₀) - f x₀,
        (LipschitzFun.equivPointedProd x₀ f).1.isLipschitz, by simp⟩, f x₀) := rfl

@[simp]
theorem LipschitzFun.equivPointedProd_apply_fst (x₀ : X) (f : LipschitzFun X) (x : X) :
    (LipschitzFun.equivPointedProd x₀ f).1 x = f (x + x₀) - f x₀ := rfl

@[simp]
theorem LipschitzFun.equivPointedProd_apply_snd (x₀ : X) (f : LipschitzFun X) :
    (LipschitzFun.equivPointedProd x₀ f).2 = f x₀ := rfl

@[simp]
theorem LipschitzFun.equivPointedProd_symm_apply (x₀ : X)
    (p : PointedLipschitzFun X 0 × ℝ) (x : X) :
    (LipschitzFun.equivPointedProd x₀).symm p x = p.1 (x - x₀) + p.2 := rfl

/-- Fixing both the basepoint `x₀ : X` and value `c : ℝ` at `x₀`, the affine-shift map gives an
order isomorphism between `{f : LipschitzFun X // f x₀ = c}` and `PointedLipschitzFun X 0`. -/
def LipschitzFun.equivPointedAt (x₀ : X) (c : ℝ) :
    {f : LipschitzFun X // f x₀ = c} ≃o PointedLipschitzFun X 0 where
  toFun f := (LipschitzFun.equivPointedProd x₀ f.1).1
  invFun l := ⟨(LipschitzFun.equivPointedProd x₀).symm (l, c), by simp⟩
  left_inv f := by
    ext x
    simp [f.2]
  right_inv l := by
    ext x
    simp
  map_rel_iff' {f g} := by
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · have hx : (LipschitzFun.equivPointedProd x₀ f.1).1 (x - x₀) ≤
          (LipschitzFun.equivPointedProd x₀ g.1).1 (x - x₀) := h (x - x₀)
      simp only [equivPointedProd_apply_fst, sub_add_cancel] at hx
      change f.1 x ≤ g.1 x
      linarith [f.2, g.2]
    · change (LipschitzFun.equivPointedProd x₀ f.1).1 x ≤
          (LipschitzFun.equivPointedProd x₀ g.1).1 x
      simp only [equivPointedProd_apply_fst, f.2, g.2]
      exact sub_le_sub_right (h (x + x₀)) c

@[simp]
theorem LipschitzFun.equivPointedAt_apply (x₀ : X) (c : ℝ)
    (f : {f : LipschitzFun X // f x₀ = c}) (x : X) :
    LipschitzFun.equivPointedAt x₀ c f x = f.1 (x + x₀) - f.1 x₀ := by rfl

@[simp]
theorem LipschitzFun.equivPointedAt_symm_apply (x₀ : X) (c : ℝ)
    (l : PointedLipschitzFun X 0) (x : X) :
    ((LipschitzFun.equivPointedAt x₀ c).symm l).1 x = l (x - x₀) + c := by rfl

/-- Order preservation of `LipschitzFun.equivPointedProd` on functions sharing the same value at
`x₀`. -/
theorem LipschitzFun.equivPointedProd_fst_le_iff {x₀ : X} {f g : LipschitzFun X}
    (hfg : f x₀ = g x₀) :
    (LipschitzFun.equivPointedProd x₀ f).1 ≤ (LipschitzFun.equivPointedProd x₀ g).1 ↔ f ≤ g :=
  (LipschitzFun.equivPointedAt x₀ (g x₀)).map_rel_iff (a := ⟨f, hfg⟩) (b := ⟨g, rfl⟩)

/-- Order preservation of `(LipschitzFun.equivPointedProd x₀).symm` at a fixed constant offset `c`.
-/
theorem LipschitzFun.equivPointedProd_symm_le_iff (x₀ : X) (c : ℝ)
    (l₁ l₂ : PointedLipschitzFun X 0) :
    (LipschitzFun.equivPointedProd x₀).symm (l₁, c) ≤
      (LipschitzFun.equivPointedProd x₀).symm (l₂, c) ↔ l₁ ≤ l₂ :=
  (LipschitzFun.equivPointedAt x₀ c).symm.map_rel_iff (a := l₁) (b := l₂)

variable [NormedSpace ℝ X]

/-- Canonical linear isometric embedding of the continuous dual `StrongDual ℝ X` into the pointed
Lipschitz Banach space `PointedLipschitzFun X 0`. -/
noncomputable def StrongDual.toPointedLipschitzFun :
    StrongDual ℝ X →ₗᵢ[ℝ] PointedLipschitzFun X 0 where
  toFun ℓ := ⟨ℓ, ℓ.lipschitzWith.isLipschitz, map_zero ℓ⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  norm_map' ℓ := by
    refine le_antisymm ?_ ?_
    · rw [PointedLipschitzFun.norm_le_iff (norm_nonneg ℓ)]
      intro x y
      exact ℓ.lipschitzWith.dist_le_mul x y
    · refine ContinuousLinearMap.opNorm_le_bound ℓ (norm_nonneg _) fun x ↦ ?_
      change ‖ℓ x‖ ≤ ‖(⟨ℓ, ℓ.lipschitzWith.isLipschitz, map_zero ℓ⟩ :
        PointedLipschitzFun X 0)‖ * ‖x‖
      have h := PointedLipschitzFun.abs_apply_le_norm_mul_dist
        ⟨ℓ, ℓ.lipschitzWith.isLipschitz, map_zero ℓ⟩ x
      simpa only [Real.norm_eq_abs, dist_zero_right, PointedLipschitzFun.mk_apply] using h

theorem StrongDual.toPointedLipschitzFun_def (ℓ : StrongDual ℝ X) :
    StrongDual.toPointedLipschitzFun ℓ = ⟨ℓ, ℓ.lipschitzWith.isLipschitz, map_zero ℓ⟩ := by rfl

@[simp, grind =]
theorem StrongDual.toPointedLipschitzFun_apply (ℓ : StrongDual ℝ X) (x : X) :
    StrongDual.toPointedLipschitzFun ℓ x = ℓ x := by rfl

/-- The linear embedding `StrongDual.toPointedLipschitzFun` preserves the operator norm. -/
theorem StrongDual.norm_toPointedLipschitzFun (ℓ : StrongDual ℝ X) :
    ‖StrongDual.toPointedLipschitzFun ℓ‖ = ‖ℓ‖ :=
  LinearIsometry.norm_map _ ℓ

end NormedShift

/-! ### Nontrivial Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The identity function on `ℝ` as an element of `PointedLipschitzFun ℝ 0`. -/
def PointedLipschitzFun.idReal : PointedLipschitzFun ℝ 0 where
  toFun := id
  isLipschitz := Metric.isLipschitz_id
  map_basepoint' := rfl

@[simp]
theorem PointedLipschitzFun.idReal_apply (x : ℝ) : PointedLipschitzFun.idReal x = x := by rfl

/-- The identity map on `ℝ` has unit norm in `PointedLipschitzFun ℝ 0`. -/
theorem PointedLipschitzFun.norm_idReal : ‖PointedLipschitzFun.idReal‖ = 1 := by
  rw [PointedLipschitzFun.norm_def]
  exact Metric.lipschitzSeminorm_id_eq_one

/-- Negative witness on `ℝ`: the squaring map `x ↦ x ^ 2` does not belong to `LipschitzFun ℝ`. -/
theorem LipschitzFun.not_exists_sq :
    ¬ ∃ f : LipschitzFun ℝ, (f : ℝ → ℝ) = fun x : ℝ ↦ x ^ 2 := by
  rintro ⟨f, hf⟩
  exact Metric.not_isLipschitz_sq (hf ▸ f.isLipschitz)

/-- The sequence `n ↦ (1 / (n + 1)) • id` converges to `0` in `PointedLipschitzFun ℝ 0`. -/
theorem PointedLipschitzFun.tendsto_inv_succ_smul_idReal :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • PointedLipschitzFun.idReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun n : ℕ ↦ ‖(1 / ((n : ℝ) + 1)) • PointedLipschitzFun.idReal - 0‖) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    ext n
    rw [sub_zero, norm_smul, Real.norm_eq_abs, PointedLipschitzFun.norm_idReal, mul_one,
      abs_of_pos (by positivity)]
  change Tendsto (fun n : ℕ ↦ ‖(1 / ((n : ℝ) + 1)) • PointedLipschitzFun.idReal - 0‖) atTop (𝓝 0)
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Consequently, `n ↦ (1 / (n + 1)) • id` converges uniformly to `0` on every bounded subset of
`ℝ`. -/
theorem PointedLipschitzFun.tendstoUniformlyOn_inv_succ_smul_idReal
    (s : Set ℝ) (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun x : ℝ ↦ ((1 / ((n : ℝ) + 1)) • PointedLipschitzFun.idReal) x)
      (0 : PointedLipschitzFun ℝ 0) atTop s :=
  PointedLipschitzFun.tendstoUniformlyOn_of_tendsto_of_isBounded
    PointedLipschitzFun.tendsto_inv_succ_smul_idReal hs

/-- Negative global-uniformity witness: `n ↦ (1 / (n + 1)) • id` fails to converge uniformly on
`Set.univ` even though it converges to `0` in `PointedLipschitzFun ℝ 0`. -/
theorem PointedLipschitzFun.not_tendstoUniformlyOn_univ_inv_succ_smul_idReal :
    ¬ TendstoUniformlyOn
      (fun n : ℕ ↦ fun x : ℝ ↦ ((1 / ((n : ℝ) + 1)) • PointedLipschitzFun.idReal) x)
      (0 : PointedLipschitzFun ℝ 0) atTop Set.univ := by
  intro hunif
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2 : ℝ) (by norm_num))
  have hval := hN N le_rfl ((N : ℝ) + 1) (Set.mem_univ _)
  have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [zero_apply, smul_apply, idReal_apply, smul_eq_mul, one_div,
    inv_mul_cancel₀ hpos, dist_zero_left, norm_one] at hval
  norm_num at hval

end Witnesses

end PaperLib
