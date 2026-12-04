module

public import PaperLib.Algebra.Order.DimensionGroup
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Spaces of $C^n$ Functions on Compact Intervals with Pointwise Order

This module defines the real Banach space `ContDiffIcc a b n` of $n$-times continuously
differentiable real-valued functions on a compact interval `[a, b] ⊆ ℝ`, equipped with its
canonical $C^n$-norm and pointwise partial order.

Values are stored strictly on the subtype `Set.Icc a b` (avoiding junk values outside `[a, b]`),
while $C^n$ regularity and iterated derivatives are expressed through the canonical zero-extension
`ContDiffIcc.extend : ℝ → ℝ`.

We establish Banach completeness of `ContDiffIcc a b n` for all `a b : ℝ` and `n : ℕ`, closedness
and generating property of the positive cone, the order-unit property of `1`, and the sharp
dichotomy between `n = 0` and `1 ≤ n ∧ a < b`:
- For `n = 0`, `ContDiffIcc a b 0` is a Banach lattice with solid norm (`IsNormalCone`) linearly
  isometric and order-isomorphic to `C(Set.Icc a b, ℝ)`, and satisfies `ru`-completeness.
- For `1 ≤ n` and `a < b`, the positive cone fails normality (`¬ IsNormalCone`), order-bounded
  sequences can be norm-unbounded (disproving norm-vs-relative-uniform equivalence without
  normality), and `t ↦ √((t - (a + b) / 2)² + (m + 1)⁻²)` is sup-norm and `1`-ru-Cauchy yet
  admits no limit in `ContDiffIcc a b n` under either the sup-norm or any relative-uniform
  regulator `w`.

## Main declarations

* `NormedSpace.ContDiffIcc`: bundled `C^n([a, b], ℝ)` functions on `Set.Icc a b`.
* `NormedSpace.ContDiffIcc.extend`, `NormedSpace.ContDiffIcc.ofContDiffOn`,
  `NormedSpace.ContDiffIcc.ofContDiff`, `NormedSpace.ContDiffIcc.const`:
  zero-extension and canonical constructors.
* `NormedSpace.ContDiffIcc.derivBound`, `NormedSpace.ContDiffIcc.instNormedAddCommGroup`,
  `NormedSpace.ContDiffIcc.instNormedSpace`, `NormedSpace.ContDiffIcc.instCompleteSpace`:
  canonical $C^n$-norm and Banach completeness.
* `NormedSpace.ContDiffIcc.instPartialOrder`, `NormedSpace.ContDiffIcc.instIsOrderedAddMonoid`,
  `NormedSpace.ContDiffIcc.instPosSMulMono`, `NormedSpace.ContDiffIcc.instOrderClosedTopology`,
  `NormedSpace.ContDiffIcc.isGeneratingCone`, `NormedSpace.ContDiffIcc.isOrderUnit_one`:
  pointwise order, closed generating cone, and order unit `1`.
* `NormedSpace.ContDiffIcc.instLatticeZero`, `NormedSpace.ContDiffIcc.instHasSolidNormZero`,
  `NormedSpace.ContDiffIcc.equivContinuousMapZero`, `NormedSpace.ContDiffIcc.isNormalCone_zero`,
  `NormedSpace.ContDiffIcc.completeSpace_zero`,
  `NormedSpace.ContDiffIcc.exists_limit_of_ruCauchy_zero`: `n = 0` Banach-lattice identification
  and `ru`-completeness.
* `NormedSpace.ContDiffIcc.not_isNormalCone`, `NormedSpace.ContDiffIcc.not_normtoru_witness`,
  `NormedSpace.ContDiffIcc.absApprox`, `NormedSpace.ContDiffIcc.absApprox_sub_bound`,
  `NormedSpace.ContDiffIcc.absApprox_ruCauchy`,
  `NormedSpace.ContDiffIcc.not_exists_ruLimit_absApprox`,
  `NormedSpace.ContDiffIcc.not_exists_supLimit_absApprox`:
  `1 ≤ n ∧ a < b` non-normality and incompleteness witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace NormedSpace

/-- The real Banach space of `C^n` functions on the compact interval `Set.Icc a b`. Values are
stored strictly on `Set.Icc a b` so equality involves no junk values outside the interval, while
differentiability is witnessed by the canonical zero-extension to `ℝ`. -/
structure ContDiffIcc (a b : ℝ) (n : ℕ) where
  /-- The underlying function on `Set.Icc a b`. Use coercion instead. -/
  protected toFun : Set.Icc a b → ℝ
  /-- `C^n` regularity of the zero-extension of `toFun` on `Set.Icc a b`. -/
  protected contDiffOn' :
    ContDiffOn ℝ n (Function.extend Subtype.val toFun (0 : ℝ → ℝ)) (Set.Icc a b)

namespace ContDiffIcc

section Basic

variable {a b : ℝ} {n : ℕ}

/-- `FunLike` instance viewing `f : ContDiffIcc a b n` as a function `Set.Icc a b → ℝ`. -/
instance instFunLike : FunLike (ContDiffIcc a b n) (Set.Icc a b) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ContDiffIcc a b n} (h : ∀ t : Set.Icc a b, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- The canonical zero-extension of `f : ContDiffIcc a b n` to `ℝ`, agreeing with `f` on
`Set.Icc a b` and taking value `0` outside `Set.Icc a b`. -/
noncomputable def extend (f : ContDiffIcc a b n) : ℝ → ℝ :=
  Function.extend Subtype.val f.toFun (0 : ℝ → ℝ)

theorem extend_def (f : ContDiffIcc a b n) :
    f.extend = Function.extend Subtype.val f.toFun (0 : ℝ → ℝ) :=
  rfl

@[simp, grind =]
theorem extend_apply_of_mem (f : ContDiffIcc a b n) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f.extend t = f ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply f.toFun (0 : ℝ → ℝ) ⟨t, ht⟩

theorem extend_coe (f : ContDiffIcc a b n) (t : Set.Icc a b) : f.extend t.1 = f t :=
  f.extend_apply_of_mem t.2

@[simp, grind =]
theorem extend_apply_of_notMem (f : ContDiffIcc a b n) {t : ℝ} (ht : t ∉ Set.Icc a b) :
    f.extend t = 0 := by
  refine Function.extend_apply' f.toFun (0 : ℝ → ℝ) t ?_
  rintro ⟨y, rfl⟩
  exact ht y.2

/-- If `u : Set.Icc a b → ℝ` agrees on `Set.Icc a b` with a function `g : ℝ → ℝ` satisfying
`ContDiffOn ℝ n g (Set.Icc a b)`, then the zero-extension of `u` is `C^n` on `Set.Icc a b`. -/
theorem contDiffOn_extend_of_eqOn {u : Set.Icc a b → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Set.Icc a b)) (h : ∀ t : Set.Icc a b, u t = g t.1) :
    ContDiffOn ℝ n (Function.extend Subtype.val u (0 : ℝ → ℝ)) (Set.Icc a b) :=
  hg.congr fun t ht ↦ by
    rw [Subtype.val_injective.extend_apply u (0 : ℝ → ℝ) ⟨t, ht⟩, h ⟨t, ht⟩]

/-- The zero-extension `f.extend` is `C^n` on `Set.Icc a b`. -/
theorem contDiffOn_extend (f : ContDiffIcc a b n) : ContDiffOn ℝ n f.extend (Set.Icc a b) :=
  f.contDiffOn'

/-- Every `f : ContDiffIcc a b n` is continuous on `Set.Icc a b`. -/
@[continuity, fun_prop]
protected theorem continuous (f : ContDiffIcc a b n) : Continuous f := by
  have hcont : Continuous (fun t : Set.Icc a b ↦ f.extend t.1) :=
    f.contDiffOn_extend.continuousOn.comp_continuous continuous_subtype_val (fun t ↦ t.2)
  exact hcont.congr fun t ↦ f.extend_coe t

/-- `ContinuousMapClass` instance for `ContDiffIcc a b n`. -/
instance instContinuousMapClass : ContinuousMapClass (ContDiffIcc a b n) (Set.Icc a b) ℝ where
  map_continuous := ContDiffIcc.continuous

/-- View `f : ContDiffIcc a b n` as a bundled continuous map on `Set.Icc a b`. -/
def toContinuousMap (f : ContDiffIcc a b n) : C(Set.Icc a b, ℝ) :=
  ⟨f, f.continuous⟩

@[simp, grind =]
theorem toContinuousMap_apply (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    f.toContinuousMap t = f t :=
  rfl

/-- If `g : ℝ → ℝ` agrees with `f : ContDiffIcc a b n` on `Set.Icc a b`, then their iterated
derivatives within `Set.Icc a b` coincide on `Set.Icc a b`. -/
theorem iteratedDerivWithin_extend_eq_of_eqOn (f : ContDiffIcc a b n) {g : ℝ → ℝ}
    (hg : ∀ t : Set.Icc a b, g t.1 = f t) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin j f.extend (Set.Icc a b) t = iteratedDerivWithin j g (Set.Icc a b) t :=
  iteratedDerivWithin_congr (fun y hy ↦ by rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩]) ht

/-! ### Constructors -/

/-- Construct a `ContDiffIcc a b n` from a function `g : ℝ → ℝ` satisfying `ContDiffOn ℝ n g
(Set.Icc a b)`. -/
def ofContDiffOn (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) : ContDiffIcc a b n where
  toFun t := g t.1
  contDiffOn' := contDiffOn_extend_of_eqOn hg fun _ ↦ rfl

@[simp, grind =]
theorem ofContDiffOn_apply (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) (t : Set.Icc a b) :
    ofContDiffOn g hg t = g t.1 :=
  rfl

/-- The zero-extension of `ofContDiffOn g hg` agrees with `g` on `Set.Icc a b`. -/
theorem extend_ofContDiffOn_eqOn (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) :
    Set.EqOn (ofContDiffOn g hg).extend g (Set.Icc a b) := fun t ht ↦ by
  rw [extend_apply_of_mem _ ht, ofContDiffOn_apply]

/-- Construct a `ContDiffIcc a b n` by restricting a globally `C^n` function `g : ℝ → ℝ`. -/
def ofContDiff (g : ℝ → ℝ) (hg : ContDiff ℝ n g) : ContDiffIcc a b n :=
  ofContDiffOn g hg.contDiffOn

@[simp, grind =]
theorem ofContDiff_apply (g : ℝ → ℝ) (hg : ContDiff ℝ n g) (t : Set.Icc a b) :
    ofContDiff g hg t = g t.1 :=
  rfl

/-- The constant function on `Set.Icc a b` with value `c : ℝ`. -/
def const (c : ℝ) : ContDiffIcc a b n :=
  ofContDiff (fun _ ↦ c) contDiff_const

@[simp, grind =]
theorem const_apply (c : ℝ) (t : Set.Icc a b) : (const c : ContDiffIcc a b n) t = c :=
  rfl

/-! ### Algebraic structure -/

/-- The identically zero function in `ContDiffIcc a b n`. -/
instance instZero : Zero (ContDiffIcc a b n) where
  zero := const 0

/-- `ContDiffIcc a b n` is inhabited by `0`. -/
instance instInhabited : Inhabited (ContDiffIcc a b n) :=
  ⟨0⟩

/-- Pointwise evaluation of `0 : ContDiffIcc a b n`. -/
instance instIsZeroApply : IsZeroApply (ContDiffIcc a b n) where

/-- Pointwise addition on `ContDiffIcc a b n`. -/
instance instAdd : Add (ContDiffIcc a b n) where
  add f g := ⟨f + g, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.add g.contDiffOn_extend) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f + g`. -/
instance instIsAddApply : IsAddApply (ContDiffIcc a b n) where

/-- Pointwise negation on `ContDiffIcc a b n`. -/
instance instNeg : Neg (ContDiffIcc a b n) where
  neg f := ⟨-f, contDiffOn_extend_of_eqOn f.contDiffOn_extend.neg fun _ ↦ by simp⟩

/-- Pointwise evaluation of `-f`. -/
instance instIsNegApply : IsNegApply (ContDiffIcc a b n) where

/-- Pointwise subtraction on `ContDiffIcc a b n`. -/
instance instSub : Sub (ContDiffIcc a b n) where
  sub f g := ⟨f - g, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.sub g.contDiffOn_extend) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f - g`. -/
instance instIsSubApply : IsSubApply (ContDiffIcc a b n) where

/-- Pointwise `ℕ`-scalar multiplication on `ContDiffIcc a b n`. -/
instance instNSMul : SMul ℕ (ContDiffIcc a b n) where
  smul k f := ⟨k • (f : Set.Icc a b → ℝ), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul k) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `k • f` for `k : ℕ`. -/
instance instIsNSMulApply : IsSMulApply ℕ (ContDiffIcc a b n) where

/-- Pointwise `ℤ`-scalar multiplication on `ContDiffIcc a b n`. -/
instance instZSMul : SMul ℤ (ContDiffIcc a b n) where
  smul k f := ⟨k • (f : Set.Icc a b → ℝ), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul k) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `k • f` for `k : ℤ`. -/
instance instIsZSMulApply : IsSMulApply ℤ (ContDiffIcc a b n) where

/-- Additive commutative group structure on `ContDiffIcc a b n`. -/
instance instAddCommGroup : AddCommGroup (ContDiffIcc a b n) :=
  fast_instance% FunLike.addCommGroup

theorem extend_zero : (0 : ContDiffIcc a b n).extend = 0 := by
  ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

theorem extend_add (f g : ContDiffIcc a b n) : (f + g).extend = f.extend + g.extend := by
  ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

theorem extend_neg (f : ContDiffIcc a b n) : (-f).extend = -f.extend := by
  ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

theorem extend_sub (f g : ContDiffIcc a b n) : (f - g).extend = f.extend - g.extend := by
  ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

/-- Pointwise `ℝ`-scalar multiplication on `ContDiffIcc a b n`. -/
instance instSMul : SMul ℝ (ContDiffIcc a b n) where
  smul c f := ⟨c • (f : Set.Icc a b → ℝ), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul c) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `c • f` for `c : ℝ`. -/
instance instIsSMulApply : IsSMulApply ℝ (ContDiffIcc a b n) where

/-- Real vector space structure on `ContDiffIcc a b n`. -/
instance instModule : Module ℝ (ContDiffIcc a b n) :=
  fast_instance% FunLike.module

theorem extend_smul (c : ℝ) (f : ContDiffIcc a b n) : (c • f).extend = c • f.extend := by
  ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

/-- Constant function `1 : ContDiffIcc a b n`. -/
instance instOne : One (ContDiffIcc a b n) where
  one := const 1

/-- Pointwise evaluation of `1 : ContDiffIcc a b n`. -/
instance instIsOneApply : IsOneApply (ContDiffIcc a b n) where

/-- Pointwise multiplication on `ContDiffIcc a b n`. -/
instance instMul : Mul (ContDiffIcc a b n) where
  mul f g := ⟨f * g, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.mul g.contDiffOn_extend) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f * g`. -/
instance instIsMulApply : IsMulApply (ContDiffIcc a b n) where

/-- Pointwise natural powers on `ContDiffIcc a b n`. -/
instance instNPow : Pow (ContDiffIcc a b n) ℕ where
  pow f k := ⟨fun t ↦ f t ^ k, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.pow k) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f ^ k`. -/
@[simp, grind =]
theorem pow_apply (f : ContDiffIcc a b n) (k : ℕ) (t : Set.Icc a b) : (f ^ k) t = f t ^ k :=
  rfl

/-- Natural number cast into `ContDiffIcc a b n` via constant functions. -/
instance instNatCast : NatCast (ContDiffIcc a b n) where
  natCast k := const (k : ℝ)

/-- Integer cast into `ContDiffIcc a b n` via constant functions. -/
instance instIntCast : IntCast (ContDiffIcc a b n) where
  intCast k := const (k : ℝ)

/-! ### Pointwise order structure -/

/-- Pointwise partial order on `ContDiffIcc a b n`. -/
instance instPartialOrder : PartialOrder (ContDiffIcc a b n) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise characterization of `≤` on `ContDiffIcc a b n`. -/
@[simp, grind =]
theorem le_def {f g : ContDiffIcc a b n} : f ≤ g ↔ ∀ t : Set.Icc a b, f t ≤ g t :=
  Pi.le_def

/-- Pointwise characterization of `<` on `ContDiffIcc a b n`. -/
theorem lt_def {f g : ContDiffIcc a b n} :
    f < g ↔ (∀ t : Set.Icc a b, f t ≤ g t) ∧ ∃ t, f t < g t :=
  Pi.lt_def

/-- Translation-invariant ordered additive monoid structure on `ContDiffIcc a b n`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ContDiffIcc a b n) where
  add_le_add_left _ _ hfg c t := add_le_add_left (hfg t) (c t)

/-- Pointwise `PosSMulMono` instance on `ContDiffIcc a b n`. -/
instance instPosSMulMono : PosSMulMono ℝ (ContDiffIcc a b n) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg t := mul_le_mul_of_nonneg_left (hfg t) hc

/-- Pointwise `SMulPosMono` instance on `ContDiffIcc a b n`. -/
instance instSMulPosMono : SMulPosMono ℝ (ContDiffIcc a b n) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd t := mul_le_mul_of_nonneg_right hcd (hf t)

/-- Nonnegativity of `1 : ContDiffIcc a b n`. -/
instance instZeroLEOneClass : ZeroLEOneClass (ContDiffIcc a b n) where
  zero_le_one _ := zero_le_one

end Basic

/-! ### Canonical $C^n$-norm and Banach completeness -/

section NormedSpace

variable {a b : ℝ} {n : ℕ}

/-- The supremum norm of the `j`-th within-interval derivative of `f : ContDiffIcc a b n` on
`Set.Icc a b` (returning `sSup {‖f t‖}` for `j = 0` and `0` for `j > 0` when `b ≤ a`). -/
noncomputable def derivBound (j : ℕ) (f : ContDiffIcc a b n) : ℝ :=
  if a < b then
    sSup ((fun t : Set.Icc a b ↦ ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖) '' Set.univ)
  else if j = 0 then
    sSup ((fun t : Set.Icc a b ↦ ‖f t‖) '' Set.univ)
  else 0

theorem derivBound_def (j : ℕ) (f : ContDiffIcc a b n) :
    derivBound j f =
      if a < b then
        sSup ((fun t : Set.Icc a b ↦ ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖) ''
          Set.univ)
      else if j = 0 then
        sSup ((fun t : Set.Icc a b ↦ ‖f t‖) '' Set.univ)
      else 0 :=
  rfl

private theorem bddAbove_norm_iteratedDerivWithin (hab : a < b) {j : ℕ} (hj : j ≤ n)
    (f : ContDiffIcc a b n) :
    BddAbove
      ((fun t : Set.Icc a b ↦ ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖) '' Set.univ) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous
      (fun t : Set.Icc a b ↦ ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖) :=
    ((f.contDiffOn_extend.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
      (uniqueDiffOn_Icc hab)).norm).comp_continuous continuous_subtype_val (fun t ↦ t.2)
  exact (isCompact_univ.image hcont).bddAbove

private theorem bddAbove_norm_apply (f : ContDiffIcc a b n) :
    BddAbove ((fun t : Set.Icc a b ↦ ‖f t‖) '' Set.univ) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_univ.image f.continuous.norm).bddAbove

/-- Nonnegativity of `ContDiffIcc.derivBound j f` for every `j : ℕ`. -/
theorem derivBound_nonneg (j : ℕ) (f : ContDiffIcc a b n) : 0 ≤ derivBound j f := by
  rw [derivBound_def]
  split_ifs with hab hj0
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨t, -, rfl⟩
    exact norm_nonneg _
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨t, -, rfl⟩
    exact norm_nonneg _
  · exact le_rfl

/-- On a nondegenerate interval `a < b`, `derivBound j f` bounds `‖iteratedDerivWithin j f.extend
(Set.Icc a b) t‖` at every point `t ∈ Set.Icc a b` for `j ≤ n`. -/
theorem norm_iteratedDerivWithin_le_derivBound (hab : a < b) {j : ℕ} (hj : j ≤ n)
    (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖ ≤ derivBound j f := by
  simp only [derivBound_def, hab, ↓reduceIte]
  exact le_csSup (bddAbove_norm_iteratedDerivWithin hab hj f) ⟨t, Set.mem_univ _, rfl⟩

/-- The zero-order bound `derivBound 0 f` controls `‖f t‖` at every `t : Set.Icc a b`. -/
theorem norm_apply_le_derivBound (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    ‖f t‖ ≤ derivBound 0 f := by
  rw [derivBound_def]
  simp only [↓reduceIte]
  split_ifs with hab
  · have h := le_csSup (bddAbove_norm_iteratedDerivWithin hab (Nat.zero_le n) f)
      ⟨t, Set.mem_univ _, rfl⟩
    simpa [iteratedDerivWithin_zero] using h
  · exact le_csSup (bddAbove_norm_apply f) ⟨t, Set.mem_univ _, rfl⟩

/-- Upper bound criterion for `derivBound j f` when `a < b`. -/
theorem derivBound_le_of_forall_iteratedDerivWithin_le (hab : a < b) (j : ℕ)
    (f : ContDiffIcc a b n) {M : ℝ} (hM : ∀ t : Set.Icc a b,
      ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖ ≤ M) :
    derivBound j f ≤ M := by
  simp only [derivBound_def, hab, ↓reduceIte]
  have hne : ((fun t : Set.Icc a b ↦ ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖) ''
      Set.univ).Nonempty :=
    ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, -, rfl⟩
  exact hM t

/-- Upper bound criterion for `derivBound 0 f` valid for all `a, b : ℝ`. -/
theorem derivBound_zero_le_of_forall_le (f : ContDiffIcc a b n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t : Set.Icc a b, ‖f t‖ ≤ M) : derivBound 0 f ≤ M := by
  rw [derivBound_def]
  simp only [↓reduceIte]
  split_ifs with hab
  · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    simpa [iteratedDerivWithin_zero] using hM t
  · by_cases hle : a ≤ b
    · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hle⟩, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨t, -, rfl⟩
      exact hM t
    · have hempty : ((fun t : Set.Icc a b ↦ ‖f t‖) '' Set.univ) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨t, _⟩ ↦ hle (t.2.1.trans t.2.2)
      rw [hempty, Real.sSup_empty]
      exact hM0

private theorem derivBound_zero_eq_sSup (f : ContDiffIcc a b n) :
    derivBound 0 f = sSup ((fun t : Set.Icc a b ↦ ‖f t‖) '' Set.univ) := by
  rw [derivBound_def]
  simp only [↓reduceIte]
  split_ifs with hab
  · simp [iteratedDerivWithin_zero]
  · rfl

private theorem derivBound_zero_val (j : ℕ) : derivBound j (0 : ContDiffIcc a b n) = 0 := by
  rw [derivBound_def]
  split_ifs with hab hj0
  · refine le_antisymm ?_ (Real.sSup_nonneg ?_)
    · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      rw [extend_zero]
      simp [iteratedDerivWithin_eq_iteratedFDerivWithin]
    · rintro _ ⟨t, -, rfl⟩
      exact norm_nonneg _
  · by_cases hle : a ≤ b
    · refine le_antisymm ?_ (Real.sSup_nonneg ?_)
      · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hle⟩, Set.mem_univ _, rfl⟩⟩ ?_
        rintro _ ⟨t, -, rfl⟩
        simp
      · rintro _ ⟨t, -, rfl⟩
        exact norm_nonneg _
    · have hempty : ((fun t : Set.Icc a b ↦ ‖(0 : ContDiffIcc a b n) t‖) '' Set.univ) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨t, _⟩ ↦ hle (t.2.1.trans t.2.2)
      rw [hempty, Real.sSup_empty]
  · rfl

private theorem derivBound_add_le {j : ℕ} (hj : j ≤ n) (f g : ContDiffIcc a b n) :
    derivBound j (f + g) ≤ derivBound j f + derivBound j g := by
  rw [derivBound_def]
  split_ifs with hab hj0
  · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    dsimp only
    have hjle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
    have hf : ContDiffWithinAt ℝ j f.extend (Set.Icc a b) t.1 :=
      (f.contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
    have hg : ContDiffWithinAt ℝ j g.extend (Set.Icc a b) t.1 :=
      (g.contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
    rw [extend_add, iteratedDerivWithin_add t.2 (uniqueDiffOn_Icc hab) hf hg]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_iteratedDerivWithin_le_derivBound hab hj f t)
      (norm_iteratedDerivWithin_le_derivBound hab hj g t))
  · subst hj0
    rw [← derivBound_zero_eq_sSup]
    exact derivBound_zero_le_of_forall_le (f + g)
      (add_nonneg (derivBound_nonneg 0 f) (derivBound_nonneg 0 g)) fun t ↦
      (norm_add_le (f t) (g t)).trans (add_le_add (norm_apply_le_derivBound f t)
        (norm_apply_le_derivBound g t))
  · exact add_nonneg (derivBound_nonneg j f) (derivBound_nonneg j g)

private theorem derivBound_smul_le {j : ℕ} (hj : j ≤ n) (c : ℝ) (f : ContDiffIcc a b n) :
    derivBound j (c • f) ≤ ‖c‖ * derivBound j f := by
  rw [derivBound_def]
  split_ifs with hab hj0
  · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    dsimp only
    rw [extend_smul, iteratedDerivWithin_const_smul_field, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (norm_iteratedDerivWithin_le_derivBound hab hj f t) (norm_nonneg c)
  · subst hj0
    rw [← derivBound_zero_eq_sSup]
    exact derivBound_zero_le_of_forall_le (c • f)
      (mul_nonneg (norm_nonneg c) (derivBound_nonneg 0 f)) fun t ↦ by
      change ‖c * f t‖ ≤ ‖c‖ * derivBound 0 f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_derivBound f t) (norm_nonneg c)
  · exact mul_nonneg (norm_nonneg c) (derivBound_nonneg j f)

private theorem derivBound_smul {j : ℕ} (hj : j ≤ n) (c : ℝ) (f : ContDiffIcc a b n) :
    derivBound j (c • f) = ‖c‖ * derivBound j f := by
  by_cases hc : c = 0
  · subst hc
    simp [derivBound_zero_val]
  · refine le_antisymm (derivBound_smul_le hj c f) ?_
    have hinv := derivBound_smul_le hj c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- The canonical $C^n$-norm `∑ j ≤ n, sup_{t ∈ [a, b]} ‖D^j f(t)‖` on `ContDiffIcc a b n`. -/
noncomputable instance instNorm : Norm (ContDiffIcc a b n) where
  norm f := ∑ j : Fin (n + 1), derivBound j.1 f

/-- Definitional formula for the $C^n$-norm on `ContDiffIcc a b n`. -/
theorem norm_def (f : ContDiffIcc a b n) :
    ‖f‖ = ∑ j : Fin (n + 1), derivBound j.1 f :=
  rfl

/-- `NormedSpace.Core` witness for the canonical $C^n$-norm on `ContDiffIcc a b n`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (ContDiffIcc a b n) where
  norm_nonneg f := Finset.sum_nonneg fun j _ ↦ derivBound_nonneg j.1 f
  norm_smul c f := by
    simp only [norm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ derivBound_smul (Nat.le_of_lt_succ j.2) c f
  norm_triangle f g := by
    simp only [norm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ derivBound_add_le (Nat.le_of_lt_succ j.2) f g
  norm_eq_zero_iff f := by
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · ext t
      have hle : ‖f t‖ ≤ ∑ j : Fin (n + 1), derivBound j.1 f :=
        (norm_apply_le_derivBound f t).trans
          (Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ derivBound j.1 f)
            (fun j _ ↦ derivBound_nonneg j.1 f) (Finset.mem_univ (0 : Fin (n + 1))))
      rw [← norm_def, hf] at hle
      exact norm_le_zero_iff.mp hle
    · subst hf
      exact Finset.sum_eq_zero fun j _ ↦ derivBound_zero_val j.1

/-- Normed additive commutative group structure on `ContDiffIcc a b n` induced by the canonical
$C^n$-norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffIcc a b n) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed vector space structure on `ContDiffIcc a b n`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ContDiffIcc a b n) :=
  NormedSpace.ofCore normedSpaceCore

/-- Commutative ring structure on `ContDiffIcc a b n`, sharing `instAddCommGroup`. -/
instance instCommRing : CommRing (ContDiffIcc a b n) :=
  { DFunLike.coe_injective.commRing DFunLike.coe rfl rfl (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) with
    toAddCommGroup := instAddCommGroup }

/-- Real algebra structure on `ContDiffIcc a b n` via constant functions. -/
instance instAlgebra : Algebra ℝ (ContDiffIcc a b n) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext t; rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext t; rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext t; rfl

@[simp, grind =]
theorem algebraMap_apply (c : ℝ) (t : Set.Icc a b) :
    (algebraMap ℝ (ContDiffIcc a b n) c) t = c :=
  rfl

/-- Each derivative bound `derivBound j f` (`j ≤ n`) is controlled by `‖f‖`. -/
theorem derivBound_le_norm (f : ContDiffIcc a b n) {j : ℕ} (hj : j ≤ n) :
    derivBound j f ≤ ‖f‖ := by
  rw [norm_def]
  exact Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ derivBound k.1 f)
    (fun k _ ↦ derivBound_nonneg k.1 f) (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj⟩)

/-- Pointwise evaluation is bounded by the $C^n$-norm: `‖f t‖ ≤ ‖f‖` for every
`t : Set.Icc a b`. -/
theorem norm_apply_le_norm (f : ContDiffIcc a b n) (t : Set.Icc a b) : ‖f t‖ ≤ ‖f‖ :=
  (norm_apply_le_derivBound f t).trans (derivBound_le_norm f (Nat.zero_le n))

/-- On `a < b`, the $C^n$-norm bounds every derivative order `j ≤ n` at every `t : Set.Icc a b`. -/
theorem norm_iteratedDerivWithin_le_norm (hab : a < b) (f : ContDiffIcc a b n) {j : ℕ}
    (hj : j ≤ n) (t : Set.Icc a b) :
    ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.1‖ ≤ ‖f‖ :=
  (norm_iteratedDerivWithin_le_derivBound hab hj f t).trans (derivBound_le_norm f hj)

/-- Norm of a constant function in `ContDiffIcc a b n`: `‖c‖` when `a ≤ b` and `0` when `b < a`.
-/
theorem norm_const (c : ℝ) :
    ‖(const c : ContDiffIcc a b n)‖ = if a ≤ b then ‖c‖ else 0 := by
  have h0 : derivBound 0 (const c : ContDiffIcc a b n) = if a ≤ b then ‖c‖ else 0 := by
    rw [derivBound_zero_eq_sSup]
    split_ifs with hle
    · refine le_antisymm (csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hle⟩, Set.mem_univ _, rfl⟩⟩ ?_)
        (le_csSup (bddAbove_norm_apply (const c))
          ⟨⟨a, Set.left_mem_Icc.mpr hle⟩, Set.mem_univ _, by simp⟩)
      rintro _ ⟨t, -, rfl⟩
      simp
    · have hempty : ((fun t : Set.Icc a b ↦ ‖(const c : ContDiffIcc a b n) t‖) ''
          Set.univ) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨t, _⟩ ↦ hle (t.2.1.trans t.2.2)
      rw [hempty, Real.sSup_empty]
  have hpos : ∀ j : ℕ, 0 < j → derivBound j (const c : ContDiffIcc a b n) = 0 := by
    intro j hj
    rw [derivBound_def]
    split_ifs with hab hj0
    · refine le_antisymm ?_ (Real.sSup_nonneg ?_)
      · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
        rintro _ ⟨t, -, rfl⟩
        dsimp only
        have heq : iteratedDerivWithin j (const c : ContDiffIcc a b n).extend (Set.Icc a b) t.1 =
            iteratedDerivWithin j (fun _ : ℝ ↦ c) (Set.Icc a b) t.1 :=
          iteratedDerivWithin_extend_eq_of_eqOn _ (fun _ ↦ rfl) j t.2
        have hconst0 : iteratedDerivWithin j (fun _ : ℝ ↦ c) (Set.Icc a b) t.1 = 0 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
          have hadd := iteratedDerivWithin_const_add (n := k + 1) (f := (0 : ℝ → ℝ))
            (s := Set.Icc a b) (x := t.1) (Nat.succ_pos k) c
          have hfun : (fun z : ℝ ↦ c + (0 : ℝ → ℝ) z) = fun _ : ℝ ↦ c :=
            funext fun _ ↦ add_zero c
          rw [← hfun, hadd, iteratedDerivWithin_eq_iteratedFDerivWithin]
          change (iteratedFDerivWithin ℝ (k + 1) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc a b) t.1)
            (fun _ ↦ 1) = 0
          rw [iteratedFDerivWithin_succ_const]
          rfl
        rw [heq, hconst0, norm_zero]
      · rintro _ ⟨t, -, rfl⟩
        exact norm_nonneg _
    · omega
    · rfl
  rw [norm_def, Fin.sum_univ_succ, Fin.val_zero, h0]
  have hrest : ∑ j : Fin n, derivBound j.succ.1 (const c : ContDiffIcc a b n) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hpos j.succ.1 (Nat.succ_pos j.1)
  simpa using hrest

/-- When `n = 0` or `b ≤ a`, the $C^n$-norm reduces to the sup-norm `derivBound 0 f`. -/
theorem norm_of_le_zero (h : n = 0 ∨ b ≤ a) (f : ContDiffIcc a b n) :
    ‖f‖ = derivBound 0 f := by
  rw [norm_def, Fin.sum_univ_succ, Fin.val_zero]
  rcases h with rfl | hba
  · simp
  · have hrest : ∑ j : Fin n, derivBound j.succ.1 f = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [derivBound_def, not_lt.mpr hba]
    rw [hrest, add_zero]

/-! ### Lattice and solid-norm structure for `n = 0` -/

/-- Pointwise binary supremum on `ContDiffIcc a b 0`. -/
instance instSupZero : Max (ContDiffIcc a b 0) where
  max f g :=
    { toFun := ⇑f ⊔ ⇑g
      contDiffOn' := by
        refine contDiffOn_extend_of_eqOn (g := f.extend ⊔ g.extend) ?_ fun t ↦ by simp
        rw [Nat.cast_zero, contDiffOn_zero]
        exact (f.contDiffOn_extend.continuousOn).sup (g.contDiffOn_extend.continuousOn) }

@[simp, grind =]
theorem sup_apply_zero (f g : ContDiffIcc a b 0) (t : Set.Icc a b) : (f ⊔ g) t = f t ⊔ g t :=
  rfl

/-- Pointwise binary infimum on `ContDiffIcc a b 0`. -/
instance instInfZero : Min (ContDiffIcc a b 0) where
  min f g :=
    { toFun := ⇑f ⊓ ⇑g
      contDiffOn' := by
        refine contDiffOn_extend_of_eqOn (g := f.extend ⊓ g.extend) ?_ fun t ↦ by simp
        rw [Nat.cast_zero, contDiffOn_zero]
        exact (f.contDiffOn_extend.continuousOn).inf (g.contDiffOn_extend.continuousOn) }

@[simp, grind =]
theorem inf_apply_zero (f g : ContDiffIcc a b 0) (t : Set.Icc a b) : (f ⊓ g) t = f t ⊓ g t :=
  rfl

/-- Pointwise lattice structure on `ContDiffIcc a b 0`. -/
instance instLatticeZero : Lattice (ContDiffIcc a b 0) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise distributive lattice structure on `ContDiffIcc a b 0`. -/
instance instDistribLatticeZero : DistribLattice (ContDiffIcc a b 0) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem abs_apply_zero (f : ContDiffIcc a b 0) (t : Set.Icc a b) : |f| t = |f t| := by
  change (f ⊔ -f) t = |f t|
  simp [abs_eq_max_neg]

/-- Solid-norm instance on `ContDiffIcc a b 0`: `|f| ≤ |g|` implies `‖f‖ ≤ ‖g‖`. -/
instance instHasSolidNormZero : HasSolidNorm (ContDiffIcc a b 0) where
  solid {f g} hfg := by
    rw [norm_of_le_zero (Or.inl rfl) f]
    refine derivBound_zero_le_of_forall_le f (norm_nonneg g) fun t ↦ ?_
    have ht : |f t| ≤ |g t| := by
      simpa only [abs_apply_zero] using le_def.mp hfg t
    exact ht.trans (by simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t)

/-! ### Degenerate-interval equivalence and Banach completeness -/

/-- When `a = b`, evaluation at `a` gives a linear isometric equivalence
`ContDiffIcc a b n ≃ₗᵢ[ℝ] ℝ`. -/
noncomputable def equivRealOfEq (hab : a = b) : ContDiffIcc a b n ≃ₗᵢ[ℝ] ℝ where
  toFun f := f ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  invFun r := const r
  left_inv f := by
    ext t
    have ht : t = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
      Subtype.ext (le_antisymm (t.2.2.trans_eq hab.symm) t.2.1)
    rw [ht, const_apply]
  right_inv r := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖f ⟨a, Set.left_mem_Icc.mpr hab.le⟩‖ = ‖f‖
    rw [norm_of_le_zero (Or.inr hab.ge) f, derivBound_zero_eq_sSup]
    refine le_antisymm ?_ ?_
    · exact le_csSup (bddAbove_norm_apply f)
        ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩
    · refine csSup_le ⟨_, ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      have ht : t = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
        Subtype.ext (le_antisymm (t.2.2.trans_eq hab.symm) t.2.1)
      rw [ht]

@[simp, grind =]
theorem equivRealOfEq_apply (hab : a = b) (f : ContDiffIcc a b n) :
    equivRealOfEq hab f = f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
  rfl

@[simp, grind =]
theorem equivRealOfEq_symm_apply (hab : a = b) (n : ℕ) (r : ℝ) :
    ((equivRealOfEq (n := n) hab).symm r) = const r :=
  rfl

/-- Banach completeness of `ContDiffIcc a b n` for all `a, b : ℝ` and `n : ℕ`. -/
noncomputable instance instCompleteSpace : CompleteSpace (ContDiffIcc a b n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  rcases lt_trichotomy a b with hab | rfl | hba
  · have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let φ : ℕ → Fin (n + 1) → (Set.Icc a b →ᵇ ℝ) := fun m j ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t ↦ iteratedDerivWithin j.1 (f m).extend (Set.Icc a b) t.1,
          ((f m).contDiffOn_extend.continuousOn_iteratedDerivWithin
            (by exact_mod_cast Nat.le_of_lt_succ j.2)
            (uniqueDiffOn_Icc hab)).comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩
    have hφ_cauchy : ∀ j : Fin (n + 1), CauchySeq (fun m ↦ φ m j) := fun j ↦ by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      rw [dist_eq_norm]
      have hle : ‖φ m₁ j - φ m₂ j‖ ≤ ‖f m₁ - f m₂‖ := by
        refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t ↦ ?_
        have hjle : (j.1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.2
        have hm₁_cd : ContDiffWithinAt ℝ j.1 (f m₁).extend (Set.Icc a b) t.1 :=
          ((f m₁).contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
        have hm₂_cd : ContDiffWithinAt ℝ j.1 (f m₂).extend (Set.Icc a b) t.1 :=
          ((f m₂).contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
        change ‖iteratedDerivWithin j.1 (f m₁).extend (Set.Icc a b) t.1 -
          iteratedDerivWithin j.1 (f m₂).extend (Set.Icc a b) t.1‖ ≤ ‖f m₁ - f m₂‖
        rw [← iteratedDerivWithin_sub t.2 (uniqueDiffOn_Icc hab) hm₁_cd hm₂_cd, ← extend_sub]
        exact norm_iteratedDerivWithin_le_norm hab (f m₁ - f m₂) (Nat.le_of_lt_succ j.2) t
      exact hle.trans_lt (by simpa [dist_eq_norm] using hN m₁ hm₁ m₂ hm₂)
    choose J hJ using fun j : Fin (n + 1) ↦ CompleteSpace.complete (hφ_cauchy j)
    have hJ_deriv : ∀ (j : ℕ) (hj : j < n) (t : Set.Icc a b),
        HasDerivWithinAt (fun s : ℝ ↦ J ⟨j, Nat.lt_succ_of_lt hj⟩ (Set.projIcc a b hab.le s))
          (J ⟨j + 1, Nat.succ_lt_succ hj⟩ t) (Set.Icc a b) t.1 := fun j hj ↦ by
      have hpair_lim : Tendsto
          (fun m ↦ (φ m ⟨j, Nat.lt_succ_of_lt hj⟩, φ m ⟨j + 1, Nat.succ_lt_succ hj⟩))
          atTop (𝓝 (J ⟨j, Nat.lt_succ_of_lt hj⟩, J ⟨j + 1, Nat.succ_lt_succ hj⟩)) :=
        Tendsto.prodMk_nhds (hJ ⟨j, Nat.lt_succ_of_lt hj⟩) (hJ ⟨j + 1, Nat.succ_lt_succ hj⟩)
      have hmem : ∀ m : ℕ, (φ m ⟨j, Nat.lt_succ_of_lt hj⟩, φ m ⟨j + 1, Nat.succ_lt_succ hj⟩) ∈
          {P : (Set.Icc a b →ᵇ ℝ) × (Set.Icc a b →ᵇ ℝ) |
            ∀ t : Set.Icc a b,
              HasDerivWithinAt (fun s : ℝ ↦ P.1 (Set.projIcc a b hab.le s)) (P.2 t)
                (Set.Icc a b) t.1} := fun m t ↦ by
        have hc0 : ContinuousOn (iteratedDerivWithin j (f m).extend (Set.Icc a b))
            (Set.Icc a b) :=
          (f m).contDiffOn_extend.continuousOn_iteratedDerivWithin (by exact_mod_cast hj.le)
            (uniqueDiffOn_Icc hab)
        have hc1 : ContinuousOn (iteratedDerivWithin (j + 1) (f m).extend (Set.Icc a b))
            (Set.Icc a b) :=
          (f m).contDiffOn_extend.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
            (uniqueDiffOn_Icc hab)
        have hd_int : ∀ x ∈ Set.Ioo a b,
            HasDerivAt (iteratedDerivWithin j (f m).extend (Set.Icc a b))
              (iteratedDerivWithin (j + 1) (f m).extend (Set.Icc a b) x) x := fun x hx ↦
          (f m).contDiffOn_extend.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj)
            (Icc_mem_nhds hx.1 hx.2)
        have hdw := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hc0 hc1 hd_int t.2
        refine hdw.congr (fun s hs ↦ ?_) ?_
        · change iteratedDerivWithin j (f m).extend (Set.Icc a b) (Set.projIcc a b hab.le s).1 =
            iteratedDerivWithin j (f m).extend (Set.Icc a b) s
          simp [Set.projIcc_of_mem hab.le hs]
        · change iteratedDerivWithin j (f m).extend (Set.Icc a b)
              (Set.projIcc a b hab.le t.1).1 =
            iteratedDerivWithin j (f m).extend (Set.Icc a b) t.1
          simp
      exact (TauCeti.isClosed_setOf_hasDerivWithinAt_Icc hab).mem_of_tendsto hpair_lim
        (Eventually.of_forall hmem)
    let Jfun : ℕ → ℝ → ℝ := fun j s ↦
      if hj : j ≤ n then J ⟨j, Nat.lt_succ_of_le hj⟩ (Set.projIcc a b hab.le s) else 0
    have hJc : ∀ j ≤ n, ContinuousOn (Jfun j) (Set.Icc a b) := fun j hj ↦ by
      have hcont : Continuous (fun s : ℝ ↦
          J ⟨j, Nat.lt_succ_of_le hj⟩ (Set.projIcc a b hab.le s)) :=
        (J ⟨j, Nat.lt_succ_of_le hj⟩).continuous.comp continuous_projIcc
      exact hcont.continuousOn.congr fun s _ ↦ by simp [Jfun, hj]
    have hJd : ∀ j < n, ∀ x ∈ Set.Ioo a b, HasDerivAt (Jfun j) (Jfun (j + 1) x) x :=
      fun j hj x hx ↦ by
        have hdw := hJ_deriv j hj ⟨x, Set.Ioo_subset_Icc_self hx⟩
        have hda := hdw.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
        have hcongr : Jfun j = fun s ↦ J ⟨j, Nat.lt_succ_of_lt hj⟩ (Set.projIcc a b hab.le s) := by
          ext s; simp [Jfun, hj.le]
        have hval : Jfun (j + 1) x = J ⟨j + 1, Nat.succ_lt_succ hj⟩
            ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
          simp [Jfun, hj, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)]
        rw [hcongr, hval]
        exact hda
    have hg_cd : ContDiffOn ℝ n (Jfun 0) (Set.Icc a b) :=
      TauCeti.contDiffOn_Icc_of_continuous_jet (eqOn_refl _ _) hJc hJd
    let g : ContDiffIcc a b n := ofContDiffOn (Jfun 0) hg_cd
    have hg_eq : ∀ j : Fin (n + 1), ∀ t : Set.Icc a b,
        iteratedDerivWithin j.1 g.extend (Set.Icc a b) t.1 = J j t := fun j t ↦ by
      have hzero : Set.EqOn (Jfun 0) g.extend (Set.Icc a b) :=
        (extend_ofContDiffOn_eqOn (Jfun 0) hg_cd).symm
      have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab hzero hJc hJd
        (Nat.le_of_lt_succ j.2) t.2
      simpa [Jfun, Nat.le_of_lt_succ j.2] using heq
    refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hbound : ∀ m : ℕ, ‖f m - g‖ ≤ ∑ j : Fin (n + 1), ‖φ m j - J j‖ := fun m ↦ by
      rw [norm_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine derivBound_le_of_forall_iteratedDerivWithin_le hab j.1 (f m - g) fun t ↦ ?_
      have hjle : (j.1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hm_cd : ContDiffWithinAt ℝ j.1 (f m).extend (Set.Icc a b) t.1 :=
        ((f m).contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
      have hg_cd_at : ContDiffWithinAt ℝ j.1 g.extend (Set.Icc a b) t.1 :=
        (g.contDiffOn_extend.of_le hjle).contDiffWithinAt t.2
      rw [extend_sub, iteratedDerivWithin_sub t.2 (uniqueDiffOn_Icc hab) hm_cd hg_cd_at,
        hg_eq j t]
      exact BoundedContinuousFunction.norm_coe_le_norm (φ m j - J j) t
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ j : Fin (n + 1), ‖φ m j - J j‖) atTop (𝓝 0) := by
      have heach : ∀ j : Fin (n + 1), Tendsto (fun m ↦ ‖φ m j - J j‖) atTop (𝓝 0) := fun j ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hJ j))
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ heach j
    exact squeeze_zero (fun m ↦ norm_nonneg _) hbound hsum_lim
  · let e := equivRealOfEq (a := a) (b := a) (n := n) rfl
    have he_cauchy : CauchySeq (fun m ↦ e (f m)) :=
      e.isometry.uniformContinuous.comp_cauchySeq hf
    obtain ⟨r, hr⟩ := CompleteSpace.complete he_cauchy
    refine ⟨e.symm r, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hnorm_eq : ∀ m : ℕ, ‖f m - e.symm r‖ = ‖e (f m) - r‖ := fun m ↦ by
      rw [← LinearIsometryEquiv.norm_map e (f m - e.symm r), map_sub, e.apply_symm_apply]
    simp_rw [hnorm_eq]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hr)
  · have : Subsingleton (ContDiffIcc a b n) := ⟨fun u v ↦ by
      ext t
      exact False.elim (hba.not_ge (t.2.1.trans t.2.2))⟩
    refine ⟨f 0, tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ Subsingleton.elim _ _⟩

end NormedSpace

/-! ### Order closedness, generating cone, order unit, and `n = 0` vs `1 ≤ n` -/

section OrderAndCones

variable {a b : ℝ} {n : ℕ}

/-- Point evaluation `f ↦ f t` is continuous on `ContDiffIcc a b n`. -/
@[continuity, fun_prop]
theorem continuous_eval (t : Set.Icc a b) : Continuous (fun f : ContDiffIcc a b n ↦ f t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using norm_apply_le_norm (f - g) t).continuous

/-- `ContDiffIcc a b n` has an order-closed topology (`0 ≤ f` is closed). -/
instance instOrderClosedTopology : OrderClosedTopology (ContDiffIcc a b n) := by
  refine orderClosedTopology_iff_isClosed_nonneg.mpr ?_
  have heq : {f : ContDiffIcc a b n | 0 ≤ f} =
      ⋂ t : Set.Icc a b, (fun f : ContDiffIcc a b n ↦ f t) ⁻¹' Set.Ici 0 := by
    ext f
    simp [le_def]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_Ici.preimage (continuous_eval t)

/-- The positive cone of `ContDiffIcc a b n` is generating via `f = (1 + f²) - (1 + f² - f)`. -/
theorem isGeneratingCone : IsGeneratingCone (ContDiffIcc a b n) := fun f ↦ by
  refine ⟨1 + f ^ 2, 1 + f ^ 2 - f, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · change 0 ≤ 1 + f t ^ 2
    positivity
  · change 0 ≤ 1 + f t ^ 2 - f t
    nlinarith [sq_nonneg (f t - 1 / 2)]
  · ring

/-- The constant function `1` is an order unit on `ContDiffIcc a b n`. -/
theorem isOrderUnit_one : Order.IsOrderUnit (1 : ContDiffIcc a b n) := by
  refine ⟨zero_le_one, fun g ↦ ⟨Nat.ceil ‖g‖, fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have h1 : |g t| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t
    have hle : |g t| ≤ (Nat.ceil ‖g‖ : ℝ) := h1.trans (Nat.le_ceil ‖g‖)
    change -(Nat.ceil ‖g‖ • (1 : ℝ)) ≤ g t
    rw [nsmul_one]
    exact (abs_le.mp hle).1
  · have h1 : |g t| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t
    have hle : |g t| ≤ (Nat.ceil ‖g‖ : ℝ) := h1.trans (Nat.le_ceil ‖g‖)
    change g t ≤ Nat.ceil ‖g‖ • (1 : ℝ)
    rw [nsmul_one]
    exact (abs_le.mp hle).2

/-! #### The `n = 0` case: Banach lattice identification and `ru`-completeness -/

/-- Canonical linear isometric equivalence `ContDiffIcc a b 0 ≃ₗᵢ[ℝ] C(Set.Icc a b, ℝ)`. -/
noncomputable def equivContinuousMapZero : ContDiffIcc a b 0 ≃ₗᵢ[ℝ] C(Set.Icc a b, ℝ) where
  toFun := toContinuousMap
  invFun f :=
    { toFun := f
      contDiffOn' := by
        by_cases hab : a ≤ b
        · refine contDiffOn_extend_of_eqOn (g := fun t ↦ f (Set.projIcc a b hab t))
            ?_ fun t ↦ by simp
          rw [Nat.cast_zero, contDiffOn_zero]
          exact (f.continuous.comp continuous_projIcc).continuousOn
        · refine contDiffOn_extend_of_eqOn (g := 0) contDiffOn_const fun t ↦ ?_
          exact False.elim (hab (t.2.1.trans t.2.2)) }
  left_inv f := by ext t; rfl
  right_inv f := by ext t; rfl
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  norm_map' f := by
    have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    change ‖f.toContinuousMap‖ = ‖f‖
    rw [norm_of_le_zero (Or.inl rfl) f]
    refine le_antisymm ?_ ?_
    · exact (f.toContinuousMap.norm_le (derivBound_nonneg 0 f)).mpr fun t ↦
        norm_apply_le_derivBound f t
    · exact derivBound_zero_le_of_forall_le f (norm_nonneg f.toContinuousMap) fun t ↦
        ContinuousMap.norm_coe_le_norm f.toContinuousMap t

@[simp, grind =]
theorem equivContinuousMapZero_apply (f : ContDiffIcc a b 0) :
    equivContinuousMapZero f = f.toContinuousMap :=
  rfl

@[simp, grind =]
theorem equivContinuousMapZero_symm_apply (f : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    equivContinuousMapZero.symm f t = f t :=
  rfl

/-- `ContDiffIcc.equivContinuousMapZero` preserves and reflects the pointwise order. -/
theorem equivContinuousMapZero_le_iff {f g : ContDiffIcc a b 0} :
    equivContinuousMapZero f ≤ equivContinuousMapZero g ↔ f ≤ g :=
  Iff.rfl

/-- When `n = 0`, the positive cone of `ContDiffIcc a b 0` is normal. -/
theorem isNormalCone_zero : IsNormalCone (ContDiffIcc a b 0) :=
  IsNormalCone.of_hasSolidNorm (ContDiffIcc a b 0)

/-- When `n = 0`, `ContDiffIcc a b 0` is a complete normed space. -/
theorem completeSpace_zero : CompleteSpace (ContDiffIcc a b 0) :=
  inferInstance

/-- When `n = 0`, every `u`-relatively-uniformly Cauchy sequence in `ContDiffIcc a b 0` converges
relatively uniformly (with regulator `w = u`). -/
theorem exists_limit_of_ruCauchy_zero (f : ℕ → ContDiffIcc a b 0) (u : ContDiffIcc a b 0)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u) :
    ∃ g w : ContDiffIcc a b 0, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      -(ε • w) ≤ f m - g ∧ f m - g ≤ ε • w := by
  have hca : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 * (‖u‖ + 1))
    obtain ⟨N, hN⟩ := hf ε (by positivity)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN m hm l hl
    rw [dist_eq_norm, norm_of_le_zero (Or.inl rfl)]
    have hle : derivBound 0 (f m - f l) ≤ ε * ‖u‖ := by
      refine derivBound_zero_le_of_forall_le (f m - f l)
        (mul_nonneg (by positivity) (norm_nonneg u)) fun t ↦ ?_
      have hlo_t : -(ε * u t) ≤ (f m - f l) t := by simpa using hlo t
      have hhi_t : (f m - f l) t ≤ ε * u t := by simpa using hhi t
      have hu0 : 0 ≤ u t := by
        have h2 : -(ε * u t) ≤ ε * u t := hlo_t.trans hhi_t
        have hε : 0 < ε := by positivity
        nlinarith
      have habs : |(f m - f l) t| ≤ ε * u t := abs_le.mpr ⟨hlo_t, hhi_t⟩
      have hu_norm : u t ≤ ‖u‖ :=
        (le_abs_self (u t)).trans (by simpa only [Real.norm_eq_abs] using norm_apply_le_norm u t)
      calc ‖(f m - f l) t‖ = |(f m - f l) t| := Real.norm_eq_abs _
        _ ≤ ε * u t := habs
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left hu_norm (by positivity)
    have hlt : ε * ‖u‖ < δ := by
      have h1 : ‖u‖ / (‖u‖ + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg u])
      have hmul : ε * ‖u‖ = (δ / 2) * (‖u‖ / (‖u‖ + 1)) := by
        dsimp [ε]
        field_simp
      rw [hmul]
      calc (δ / 2) * (‖u‖ / (‖u‖ + 1)) < (δ / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hδ)
        _ < δ := by linarith
    exact hle.trans_lt hlt
  obtain ⟨g, hg⟩ := CompleteSpace.complete hca
  refine ⟨g, u, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlim : Tendsto (fun l ↦ f m - f l) atTop (𝓝 (f m - g)) :=
    tendsto_const_nhds.sub hg
  refine ⟨(isClosed_Ici (a := -(ε • u))).mem_of_tendsto hlim ?_,
    (isClosed_Iic (a := ε • u)).mem_of_tendsto hlim ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).1⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).2⟩

/-! #### The `1 ≤ n ∧ a < b` counterexamples -/

private lemma abs_sqrt_sq_add_sq_sub_le (A r s : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |√(A + r ^ 2) - √(A + s ^ 2)| ≤ max r s := by
  have hle_r : √(A + r ^ 2) ≤ √A + r := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hr)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_r : √A ≤ √(A + r ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hle_s : √(A + s ^ 2) ≤ √A + s := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hs)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_s : √A ≤ √(A + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  rw [abs_le]
  exact ⟨by linarith [le_max_right r s], by linarith [le_max_left r s]⟩

private lemma iteratedDerivWithin_one_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) (hg : HasDerivAt g g' t) :
    iteratedDerivWithin 1 g (Set.Icc a b) t = g' := by
  rw [iteratedDerivWithin_one]
  exact hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- For `1 ≤ n` and `a < b`, the positive cone of `ContDiffIcc a b n` is not normal. -/
theorem not_isNormalCone (hn : 1 ≤ n) (hab : a < b) : ¬ IsNormalCone (ContDiffIcc a b n) := by
  rintro ⟨C, _, hnorm⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let gFun : ℝ → ℝ := fun t ↦ 1 + Real.sin ((m : ℝ) * (t - a))
  have hg_cd : ContDiff ℝ n gFun := contDiff_const.add
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let h : ContDiffIcc a b n := ofContDiff gFun hg_cd
  have h0 : 0 ≤ h := fun t ↦ by
    change 0 ≤ 1 + Real.sin ((m : ℝ) * (t.1 - a))
    linarith [Real.neg_one_le_sin ((m : ℝ) * (t.1 - a))]
  have h2 : h ≤ const 2 := fun t ↦ by
    change 1 + Real.sin ((m : ℝ) * (t.1 - a)) ≤ 2
    linarith [Real.sin_le_one ((m : ℝ) * (t.1 - a))]
  have hbound := hnorm h (const 2) h0 h2
  have hconst2 : ‖(const 2 : ContDiffIcc a b n)‖ = 2 := by
    simp [norm_const, hab.le]
  rw [hconst2] at hbound
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hderiv : HasDerivAt gFun (m : ℝ) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * (t - a)) (m : ℝ) a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_mul (m : ℝ)
    have hsin := (Real.hasDerivAt_sin ((m : ℝ) * (a - a))).comp a hlin
    simpa [gFun] using hsin.const_add 1
  have hidw : iteratedDerivWithin 1 h.extend (Set.Icc a b) a = (m : ℝ) := by
    rw [iteratedDerivWithin_extend_eq_of_eqOn h
      (fun t ↦ (ofContDiff_apply gFun hg_cd t).symm) 1 ha]
    exact iteratedDerivWithin_one_of_hasDerivAt hab ha hderiv
  have hm_le : (m : ℝ) ≤ ‖h‖ := by
    have h1 := norm_iteratedDerivWithin_le_norm hab h hn ⟨a, ha⟩
    rw [hidw, Real.norm_of_nonneg (Nat.cast_nonneg m)] at h1
    exact h1
  linarith

/-- For `1 ≤ n` and `a < b`, the sequence `x_m(t) = (m + 1)⁻¹ sin((m + 1)² (t - a))` satisfies
`-(m + 1)⁻¹ • 1 ≤ x_m ≤ (m + 1)⁻¹ • 1` yet `m + 1 ≤ ‖x_m‖`, witnessing that order convergence /
`ru`-boundedness does not imply norm boundedness without cone normality. -/
theorem not_normtoru_witness (hn : 1 ≤ n) (hab : a < b) :
    ∃ x : ℕ → ContDiffIcc a b n,
      (∀ m : ℕ, -(((m + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc a b n)) ≤ x m ∧
        x m ≤ (((m + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc a b n))) ∧
      ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ ‖x m‖ := by
  let gFun : ℕ → ℝ → ℝ := fun m t ↦
    ((m + 1 : ℕ) : ℝ)⁻¹ * Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t - a))
  have hg_cd : ∀ m : ℕ, ContDiff ℝ n (gFun m) := fun m ↦
    contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let x : ℕ → ContDiffIcc a b n := fun m ↦ ofContDiff (gFun m) (hg_cd m)
  refine ⟨x, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hm_pos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change -(((m + 1 : ℕ) : ℝ)⁻¹ * 1) ≤ gFun m t.1
      rw [mul_one]
      have hsin : -1 ≤ Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t.1 - a)) := Real.neg_one_le_sin _
      nlinarith
    · change gFun m t.1 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * 1
      rw [mul_one]
      have hsin : Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t.1 - a)) ≤ 1 := Real.sin_le_one _
      nlinarith
  · have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
    have hderiv : HasDerivAt (gFun m) ((m + 1 : ℕ) : ℝ) a := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (t - a))
          (((m + 1 : ℕ) : ℝ) ^ 2) a := by
        simpa using ((hasDerivAt_id a).sub_const a).const_mul (((m + 1 : ℕ) : ℝ) ^ 2)
      have hsin := ((Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) ^ 2 * (a - a))).comp a hlin).const_mul
        ((m + 1 : ℕ) : ℝ)⁻¹
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hval : ((m + 1 : ℕ) : ℝ)⁻¹ * (Real.cos (((m + 1 : ℕ) : ℝ) ^ 2 * (a - a)) *
          ((m + 1 : ℕ) : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) := by
        rw [sub_self, mul_zero, Real.cos_zero, one_mul, sq]
        field_simp
      rw [hval] at hsin
      exact hsin
    have hidw : iteratedDerivWithin 1 (x m).extend (Set.Icc a b) a = ((m + 1 : ℕ) : ℝ) := by
      rw [iteratedDerivWithin_extend_eq_of_eqOn (x m)
        (fun t ↦ (ofContDiff_apply (gFun m) (hg_cd m) t).symm) 1 ha]
      exact iteratedDerivWithin_one_of_hasDerivAt hab ha hderiv
    have h1 := norm_iteratedDerivWithin_le_norm hab (x m) hn ⟨a, ha⟩
    rw [hidw, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    exact h1

/-- Smooth approximation `t ↦ √((t - (a + b) / 2)² + (m + 1)⁻²)` to `|t - (a + b) / 2|` in
`ContDiffIcc a b n`. -/
noncomputable def absApprox (a b : ℝ) (n m : ℕ) : ContDiffIcc a b n :=
  ofContDiff (fun t : ℝ ↦ √((t - (a + b) / 2) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2))
    (by
      exact ContDiff.sqrt (n := n)
        (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const) fun t ↦ by positivity)

@[simp, grind =]
theorem absApprox_apply (a b : ℝ) (n m : ℕ) (t : Set.Icc a b) :
    absApprox a b n m t = √((t.1 - (a + b) / 2) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
  rfl

/-- Quantitative order-unit bound on differences of `ContDiffIcc.absApprox`. -/
theorem absApprox_sub_bound (a b : ℝ) (n m l : ℕ) :
    -(max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) • (1 : ContDiffIcc a b n)) ≤
        absApprox a b n m - absApprox a b n l ∧
      absApprox a b n m - absApprox a b n l ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) • (1 : ContDiffIcc a b n) := by
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hl0 : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hle : ∀ t : Set.Icc a b,
      |absApprox a b n m t - absApprox a b n l t| ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) := fun t ↦
    abs_sqrt_sq_add_sq_sub_le _ _ _ (sq_nonneg _) hm0 hl0
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using (abs_le.mp (hle t)).1
  · simpa using (abs_le.mp (hle t)).2

/-- `ContDiffIcc.absApprox` is `1`-relatively-uniformly Cauchy in `ContDiffIcc a b n`. -/
theorem absApprox_ruCauchy (a b : ℝ) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • (1 : ContDiffIcc a b n)) ≤ absApprox a b n m - absApprox a b n l ∧
        absApprox a b n m - absApprox a b n l ≤ ε • (1 : ContDiffIcc a b n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm l hl ↦ ?_⟩
  have hmax : max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) ≤ ε := by
    refine max_le ?_ ?_
    · have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      exact ((inv_anti₀ (by positivity) hm1).trans (by simpa [one_div] using hN.le))
    · have hl1 : (N : ℝ) + 1 ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hl
      exact ((inv_anti₀ (by positivity) hl1).trans (by simpa [one_div] using hN.le))
  obtain ⟨hlo, hhi⟩ := absApprox_sub_bound a b n m l
  refine ⟨?_, ?_⟩
  · exact (neg_le_neg (smul_le_smul_of_nonneg_right hmax zero_le_one)).trans hlo
  · exact hhi.trans (smul_le_smul_of_nonneg_right hmax zero_le_one)

/-- For `1 ≤ n` and `a < b`, `ContDiffIcc.absApprox` has no relative-uniform limit in
`ContDiffIcc a b n` with respect to any regulator `w`. -/
theorem not_exists_ruLimit_absApprox (hn : 1 ≤ n) (hab : a < b) :
    ¬ ∃ g w : ContDiffIcc a b n, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      -(ε • w) ≤ absApprox a b n m - g ∧ absApprox a b n m - g ≤ ε • w := by
  rintro ⟨g, w, hlim⟩
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Set.Icc a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc_ioo : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hpt : ∀ t : Set.Icc a b, g t = |t.1 - c| := fun t ↦ by
    have h1 : Tendsto (fun m ↦ absApprox a b n m t) atTop (𝓝 (g t)) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      let ε : ℝ := δ / (2 * (|w t| + 1))
      obtain ⟨N, hN⟩ := hlim ε (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hN m hm
      have hlo_t : -(ε * w t) ≤ absApprox a b n m t - g t := by simpa using hlo t
      have hhi_t : absApprox a b n m t - g t ≤ ε * w t := by simpa using hhi t
      have hw0 : 0 ≤ w t := by
        have h2 : -(ε * w t) ≤ ε * w t := hlo_t.trans hhi_t
        have hε : 0 < ε := by positivity
        nlinarith
      have habs : |absApprox a b n m t - g t| ≤ ε * |w t| := by
        rw [abs_of_nonneg hw0]
        exact abs_le.mpr ⟨hlo_t, hhi_t⟩
      have hlt : ε * |w t| < δ := by
        have hdiv : |w t| / (|w t| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hmul : ε * |w t| = (δ / 2) * (|w t| / (|w t| + 1)) := by
          dsimp [ε]
          field_simp
        rw [hmul]
        calc (δ / 2) * (|w t| / (|w t| + 1)) < (δ / 2) * 1 :=
              mul_lt_mul_of_pos_left hdiv (half_pos hδ)
          _ < δ := by linarith
      simpa [Real.dist_eq] using habs.trans_lt hlt
    have h2 : Tendsto (fun m ↦ absApprox a b n m t) atTop (𝓝 |t.1 - c|) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      have hdiff : |absApprox a b n m t - (|t.1 - c|)| ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hle := abs_sqrt_sq_add_sq_sub_le ((t.1 - c) ^ 2) (((m + 1 : ℕ) : ℝ)⁻¹) 0
          (sq_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          max_eq_left (inv_nonneg.mpr (Nat.cast_nonneg _))] at hle
        simpa [absApprox_apply, c] using hle
      have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < δ :=
        (inv_anti₀ (by positivity) hm1).trans_lt (by simpa [one_div] using hN)
      simpa [Real.dist_eq] using hdiff.trans_lt hlt
    exact tendsto_nhds_unique h1 h2
  have hdiff_g : DifferentiableAt ℝ g.extend (0 + c) := by
    rw [zero_add]
    exact (g.contDiffOn_extend.contDiffAt (Icc_mem_nhds hc_ioo.1 hc_ioo.2)).differentiableAt
      (by exact_mod_cast (Nat.succ_le_iff.mp hn).ne')
  have hev : (fun t : ℝ ↦ g.extend (t + c)) =ᶠ[𝓝 0] abs := by
    have hnhds : (fun t : ℝ ↦ t + c) ⁻¹' Set.Icc a b ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using Icc_mem_nhds hc_ioo.1 hc_ioo.2)
    filter_upwards [hnhds] with t ht
    rw [g.extend_apply_of_mem ht, hpt ⟨t + c, ht⟩]
    simp [c]
  have hdiff_abs : DifferentiableAt ℝ abs (0 : ℝ) :=
    (hdiff_g.comp (0 : ℝ) ((hasDerivAt_id 0).add_const c).differentiableAt).congr_of_eventuallyEq
      hev.symm
  exact not_differentiableAt_abs_zero hdiff_abs

/-- For `1 ≤ n` and `a < b`, `ContDiffIcc.absApprox` is sup-norm Cauchy (`derivBound 0`) yet has
no sup-norm limit in `ContDiffIcc a b n`. -/
theorem not_exists_supLimit_absApprox (hn : 1 ≤ n) (hab : a < b) :
    ¬ ∃ g : ContDiffIcc a b n,
      Tendsto (fun m ↦ derivBound 0 (absApprox a b n m - g)) atTop (𝓝 0) := by
  rintro ⟨g, hlim⟩
  refine not_exists_ruLimit_absApprox hn hab ⟨g, 1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm_lt : derivBound 0 (absApprox a b n m - g) < ε := by
    have h1 := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (derivBound_nonneg 0 _)] at h1
  have hbound : ∀ t : Set.Icc a b, |absApprox a b n m t - g t| ≤ ε := fun t ↦ by
    have h1 : |absApprox a b n m t - g t| ≤ derivBound 0 (absApprox a b n m - g) := by
      simpa only [Real.norm_eq_abs, sub_apply] using
        norm_apply_le_derivBound (absApprox a b n m - g) t
    exact h1.trans hm_lt.le
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using (abs_le.mp (hbound t)).1
  · simpa using (abs_le.mp (hbound t)).2

end OrderAndCones

end ContDiffIcc

end NormedSpace
