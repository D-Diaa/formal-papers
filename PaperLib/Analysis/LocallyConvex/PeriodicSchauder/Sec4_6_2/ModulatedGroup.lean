/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Units

/-!
# Modulated Locally Compact Abelian Groups and Haar Disintegration

This module develops the topological, algebraic, and Haar-measure API of a **modulated group**: a
commutative topological group `G` equipped with a continuous norm homomorphism
`norm : G →ₜ* ℝ≥0ˣ`, a continuous homomorphic right-inverse section `sec : ℝ≥0ˣ →ₜ* G`, and
compact kernel `ker norm`.

Such groups split canonically as topological groups `G ≃ₜ* ker norm × ℝ≥0ˣ` and
`G ≃ₜ* ker norm × Multiplicative ℝ`, and homeomorphically as `G ≃ₜ ker norm × ℝ` via the
logarithmic norm. Consequently, `norm` is a proper surjective homomorphism, `G` is locally compact,
Haar integration splits along `logNorm` against Lebesgue measure on `ℝ` (giving quadratic
log-decay `L¹` criteria), logarithmic bands `{g | a ≤ logNorm g ≤ b}` are compact kernel-invariant
subsets, and any compact set can be translated into the open unit norm ball `0 < normReal g < 1` by
a positive power of `sec t` whenever `t < 1`.

## Main definitions

- `PaperLib.LocallyConvex.posExpHomeomorph`: the exponential homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`.
- `PaperLib.LocallyConvex.expNNRealPos`: the topological group isomorphism
  `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`.
- `PaperLib.LocallyConvex.ModulatedGroup`: commutative topological group with a continuous
  `ℝ≥0ˣ`-valued norm homomorphism, continuous homomorphic section, and compact kernel.
- `PaperLib.LocallyConvex.ModulatedGroup.kerSubgroup`, `ModulatedGroup.normReal`,
  `ModulatedGroup.logNorm`, `ModulatedGroup.expSec`, `ModulatedGroup.expSection`,
  `ModulatedGroup.kerPart`, `ModulatedGroup.splittingEquiv`,
  `ModulatedGroup.logSplittingHomeomorph`, `ModulatedGroup.kerProdRealEquiv`,
  `ModulatedGroup.ofIsProperMap`.
- `PaperLib.LocallyConvex.ModulatedGroup.IsKerInvariant`,
  `ModulatedGroup.leftTranslateCompact`, `ModulatedGroup.bandCompact`.
- `PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits`,
  `ModulatedGroup.circleProd`, `ModulatedGroup.ideleClassGroup`.

## Main results

- `PaperLib.LocallyConvex.ModulatedGroup.isProperMap_norm`,
  `PaperLib.LocallyConvex.ModulatedGroup.norm_surjective`,
  `PaperLib.LocallyConvex.ModulatedGroup.locallyCompactSpace`.
- `PaperLib.LocallyConvex.ModulatedGroup.exists_translate_normReal_subset_Ioo`: contraction of
  arbitrary compact sets into `(0, 1)` by powers of `sec t`.
- `PaperLib.LocallyConvex.ModulatedGroup.exists_haar_logNorm_integral_real_eq`,
  `PaperLib.LocallyConvex.ModulatedGroup.exists_haar_logNorm_integral_eq`,
  `PaperLib.LocallyConvex.ModulatedGroup.integrable_inv_one_add_abs_logNorm_sq`,
  `PaperLib.LocallyConvex.ModulatedGroup.integrable_of_one_add_abs_logNorm_sq_mul_le`: Haar
  measure disintegration along `logNorm` and quadratic log-decay integrability.

## References

- M. S. Osborne, *On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally compact
  abelian groups*, J. Functional Analysis **19** (1975), 40–49, doi:10.1016/0022-1236(75)90005-1.
- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. **127** (2005), no. 3, 519–595, doi:10.1215/s0012-7094-04-12734-4.
- S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, LMS
  Lecture Note Series **29**, Cambridge University Press (1977), doi:10.1017/cbo9780511600722.
- N. Bourbaki, *Topological Vector Spaces*, Springer (2003), doi:10.1007/978-3-642-61715-7.

## Tags

modulated group, locally compact abelian group, Haar measure, logarithmic norm, Schwartz-Bruhat
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal Pointwise

namespace PaperLib.LocallyConvex

/-! ### Exponential isomorphisms between `ℝ` and `ℝ≥0ˣ` -/

section ExpIsomorphisms

/-- The exponential homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`, sending `x` to `exp x` as a unit in `ℝ≥0` and
`t : ℝ≥0ˣ` back to `Real.log ((t : ℝ≥0) : ℝ)`. -/
@[expose]
noncomputable def posExpHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun x := Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0) <| by
    intro h
    have h0 : Real.exp x = 0 := congrArg NNReal.toReal h
    exact (Real.exp_pos x).ne' h0
  invFun t := Real.log ((t : ℝ≥0) : ℝ)
  left_inv x := by
    change Real.log (Real.exp x) = x
    exact Real.log_exp x
  right_inv t := by
    ext
    have hpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
    exact Real.exp_log hpos
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨Real.continuous_exp.subtype_mk _, ?_⟩
    have hinv : (fun x : ℝ ↦
        (((Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0) (by
          intro h
          exact (Real.exp_pos x).ne' (congrArg NNReal.toReal h)))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
        fun x : ℝ ↦ ⟨Real.exp (-x), (Real.exp_pos (-x)).le⟩ := by
      funext x
      apply NNReal.eq
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      change (Real.exp x)⁻¹ = Real.exp (-x)
      exact (Real.exp_neg x).symm
    rw [hinv]
    exact (Real.continuous_exp.comp continuous_neg).subtype_mk _
  continuous_invFun := by
    have hval : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp Units.continuous_val
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : ((t : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t.ne_zero
    exact ContinuousAt.comp (f := fun s : ℝ≥0ˣ ↦ ((s : ℝ≥0) : ℝ)) (g := Real.log)
      (Real.continuousAt_log hne) hval.continuousAt

@[simp]
theorem coe_posExpHomeomorph (x : ℝ) : ((posExpHomeomorph x : ℝ≥0) : ℝ) = Real.exp x :=
  rfl

@[simp]
theorem posExpHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    posExpHomeomorph.symm t = Real.log ((t : ℝ≥0) : ℝ) :=
  rfl

@[simp]
theorem posExpHomeomorph_zero : posExpHomeomorph 0 = 1 := by
  ext
  simp

@[simp]
theorem posExpHomeomorph_add (x y : ℝ) :
    posExpHomeomorph (x + y) = posExpHomeomorph x * posExpHomeomorph y := by
  ext
  simp [Real.exp_add]

@[simp]
theorem posExpHomeomorph_neg (x : ℝ) :
    posExpHomeomorph (-x) = (posExpHomeomorph x)⁻¹ := by
  ext
  simp [Real.exp_neg]

/-- The topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` sending `ofAdd t` to `exp t` and
whose inverse sends `r` to `ofAdd (log r)`. -/
@[expose]
noncomputable def expNNRealPos : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x :=
    Units.mk0 (G₀ := ℝ≥0) ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
      (fun h ↦ (Real.exp_pos _).ne' (congrArg Subtype.val h))
  invFun r := Multiplicative.ofAdd (Real.log ((r : ℝ≥0) : ℝ))
  left_inv x := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
    rw [Real.log_exp, ofAdd_toAdd]
  right_inv r := Units.ext <| NNReal.coe_injective <|
    Real.exp_log (NNReal.coe_pos.mpr r.ne_zero.bot_lt)
  map_mul' x y := Units.ext <| NNReal.coe_injective <| Real.exp_add _ _
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨(Real.continuous_exp.comp Homeomorph.ofAdd.symm.continuous).subtype_mk _, ?_⟩
    have hinv :
        (fun x : Multiplicative ℝ ↦
          (((Units.mk0 (G₀ := ℝ≥0) ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
            (fun h ↦ (Real.exp_pos _).ne' (congrArg Subtype.val h)))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
          fun x ↦ (⟨Real.exp (-Multiplicative.toAdd x), (Real.exp_pos _).le⟩ : ℝ≥0) :=
      funext fun x ↦ NNReal.coe_injective (Real.exp_neg _).symm
    rw [hinv]
    exact (Real.continuous_exp.comp Homeomorph.ofAdd.symm.continuous.neg).subtype_mk _
  continuous_invFun := Homeomorph.ofAdd.continuous.comp <|
    (NNReal.continuous_coe.comp Units.continuous_val).log
      fun r ↦ (NNReal.coe_pos.mpr r.ne_zero.bot_lt).ne'

theorem expNNRealPos_def (x : Multiplicative ℝ) :
    expNNRealPos x =
      Units.mk0 (G₀ := ℝ≥0) ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
        (fun h ↦ (Real.exp_pos _).ne' (congrArg Subtype.val h)) :=
  rfl

@[simp]
theorem coe_expNNRealPos_apply (x : Multiplicative ℝ) :
    ((expNNRealPos x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  rfl

@[simp]
theorem expNNRealPos_symm_apply (r : ℝ≥0ˣ) :
    expNNRealPos.symm r = Multiplicative.ofAdd (Real.log ((r : ℝ≥0) : ℝ)) :=
  rfl

end ExpIsomorphisms

/-! ### Modulated groups -/

/-- A **modulated group** is a commutative topological group `G` equipped with a continuous norm
homomorphism `norm : G →ₜ* ℝ≥0ˣ`, a continuous homomorphic right inverse `sec : ℝ≥0ˣ →ₜ* G`,
and a compact kernel `norm.toMonoidHom.ker`. -/
@[ext]
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- The continuous norm homomorphism `G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The continuous homomorphic section `ℝ≥0ˣ →ₜ* G`. -/
  sec : ℝ≥0ˣ →ₜ* G
  /-- The section is a right inverse to the norm homomorphism. -/
  norm_sec : ∀ t : ℝ≥0ˣ, norm (sec t) = t
  /-- The kernel of the norm homomorphism is compact. -/
  compactSpace_ker : CompactSpace norm.toMonoidHom.ker

attribute [simp] ModulatedGroup.norm_sec

namespace ModulatedGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Constructs a `ModulatedGroup` when the norm homomorphism is known to be proper (so its
kernel fiber `norm ⁻¹' {1}` is compact). -/
@[expose]
def ofIsProperMap (norm : G →ₜ* ℝ≥0ˣ) (sec : ℝ≥0ˣ →ₜ* G)
    (norm_sec : ∀ t : ℝ≥0ˣ, norm (sec t) = t) (hproper : IsProperMap norm) :
    ModulatedGroup G where
  norm := norm
  sec := sec
  norm_sec := norm_sec
  compactSpace_ker := isCompact_iff_compactSpace.mp (hproper.isCompact_preimage isCompact_singleton)

variable (M : ModulatedGroup G)

/-- The kernel subgroup of the norm homomorphism of `M`. -/
@[expose]
def kerSubgroup : Subgroup G :=
  M.norm.toMonoidHom.ker

theorem kerSubgroup_def : M.kerSubgroup = M.norm.toMonoidHom.ker :=
  rfl

@[simp]
theorem mem_kerSubgroup_iff {g : G} : g ∈ M.kerSubgroup ↔ M.norm g = 1 :=
  MonoidHom.mem_ker

/-- The kernel subgroup of a modulated group is compact. -/
instance instCompactSpaceKerSubgroup : CompactSpace M.kerSubgroup :=
  M.compactSpace_ker

/-- The kernel subgroup of a modulated group is closed in `G`. -/
theorem isClosed_kerSubgroup : IsClosed (M.kerSubgroup : Set G) := by
  have hEq : (M.kerSubgroup : Set G) = M.norm ⁻¹' {1} := rfl
  rw [hEq]
  exact isClosed_singleton.preimage M.norm.continuous

/-- The kernel subgroup of a modulated group is compact as a subset of `G`. -/
theorem isCompact_kerSubgroup : IsCompact (M.kerSubgroup : Set G) :=
  isCompact_iff_compactSpace.mpr M.instCompactSpaceKerSubgroup

/-! ### Real-valued norm and logarithmic norm -/

/-- The positive real value of the norm homomorphism `M.norm g`. -/
@[expose]
def normReal (g : G) : ℝ :=
  ((M.norm g : ℝ≥0) : ℝ)

theorem normReal_def (g : G) : M.normReal g = ((M.norm g : ℝ≥0) : ℝ) :=
  rfl

/-- The real-valued norm `M.normReal g` is strictly positive for every `g : G`. -/
@[simp]
theorem normReal_pos (g : G) : 0 < M.normReal g :=
  NNReal.coe_pos.mpr (M.norm g).ne_zero.bot_lt

/-- The real-valued norm `M.normReal g` is nonnegative for every `g : G`. -/
@[simp]
theorem normReal_nonneg (g : G) : 0 ≤ M.normReal g :=
  (M.normReal_pos g).le

/-- The real-valued norm `M.normReal g` is nonzero for every `g : G`. -/
@[simp]
theorem normReal_ne_zero (g : G) : M.normReal g ≠ 0 :=
  (M.normReal_pos g).ne'

@[simp]
theorem normReal_one : M.normReal 1 = 1 := by
  simp [normReal]

@[simp]
theorem normReal_mul (g h : G) : M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

@[simp]
theorem normReal_inv (g : G) : M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

@[simp]
theorem normReal_pow (g : G) (n : ℕ) : M.normReal (g ^ n) = M.normReal g ^ n := by
  simp [normReal]

@[simp]
theorem normReal_zpow (g : G) (n : ℤ) : M.normReal (g ^ n) = M.normReal g ^ n := by
  simp [normReal]

@[simp]
theorem normReal_sec (t : ℝ≥0ˣ) : M.normReal (M.sec t) = ((t : ℝ≥0) : ℝ) := by
  simp [normReal, M.norm_sec]

/-- The real-valued norm `M.normReal` is continuous on `G`. -/
@[continuity, fun_prop]
theorem continuous_normReal : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

@[simp]
theorem normReal_coe_ker (h : M.kerSubgroup) : M.normReal h = 1 := by
  have hker : M.norm h = 1 := h.2
  simp [normReal, hker]

/-- The real-valued logarithmic norm `log (M.normReal g)` on `G`. -/
@[expose]
noncomputable def logNorm (g : G) : ℝ :=
  Real.log (M.normReal g)

theorem logNorm_eq_log (g : G) : M.logNorm g = Real.log (M.normReal g) :=
  rfl

@[simp]
theorem logNorm_one : M.logNorm 1 = 0 := by
  simp [logNorm]

@[simp]
theorem logNorm_mul (g h : G) : M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  simp only [logNorm, normReal_mul]
  exact Real.log_mul (M.normReal_pos g).ne' (M.normReal_pos h).ne'

@[simp]
theorem logNorm_inv (g : G) : M.logNorm g⁻¹ = -M.logNorm g := by
  simp [logNorm]

@[simp]
theorem logNorm_pow (g : G) (n : ℕ) : M.logNorm (g ^ n) = n * M.logNorm g := by
  simp [logNorm]

@[simp]
theorem logNorm_zpow (g : G) (n : ℤ) : M.logNorm (g ^ n) = n * M.logNorm g := by
  simp [logNorm]

@[simp]
theorem exp_logNorm (g : G) : Real.exp (M.logNorm g) = M.normReal g :=
  Real.exp_log (M.normReal_pos g)

@[simp]
theorem logNorm_sec (t : ℝ≥0ˣ) : M.logNorm (M.sec t) = Real.log ((t : ℝ≥0) : ℝ) := by
  simp [logNorm]

/-- The logarithmic norm `M.logNorm` is continuous on `G`. -/
@[continuity, fun_prop]
theorem continuous_logNorm : Continuous M.logNorm :=
  continuous_iff_continuousAt.mpr fun g ↦
    (Real.continuousAt_log (M.normReal_pos g).ne').comp M.continuous_normReal.continuousAt

/-- The logarithmic norm of `g` is positive if and only if its real-valued norm exceeds `1`. -/
theorem logNorm_pos_iff (g : G) : 0 < M.logNorm g ↔ 1 < M.normReal g :=
  Real.log_pos_iff (M.normReal_pos g).le

@[simp]
theorem logNorm_coe_ker (h : M.kerSubgroup) : M.logNorm h = 0 := by
  simp [logNorm]

/-- The norm homomorphism `M.norm : G →ₜ* ℝ≥0ˣ` is surjective. -/
theorem norm_surjective : Function.Surjective M.norm :=
  Function.RightInverse.surjective M.norm_sec

/-! ### Exponential sections -/

/-- The exponential section `x ↦ M.sec (posExpHomeomorph x)` from `ℝ` into `G`. -/
@[expose]
noncomputable def expSec (x : ℝ) : G :=
  M.sec (posExpHomeomorph x)

@[simp]
theorem expSec_zero : M.expSec 0 = 1 := by
  simp [expSec]

@[simp]
theorem expSec_add (x y : ℝ) : M.expSec (x + y) = M.expSec x * M.expSec y := by
  simp [expSec]

@[simp]
theorem expSec_neg (x : ℝ) : M.expSec (-x) = (M.expSec x)⁻¹ := by
  simp [expSec]

@[simp]
theorem norm_expSec (x : ℝ) : M.norm (M.expSec x) = posExpHomeomorph x :=
  M.norm_sec (posExpHomeomorph x)

@[simp]
theorem normReal_expSec (x : ℝ) : M.normReal (M.expSec x) = Real.exp x := by
  simp [expSec]

@[simp]
theorem logNorm_expSec (x : ℝ) : M.logNorm (M.expSec x) = x := by
  simp [logNorm]

/-- The exponential section `M.expSec` is continuous on `ℝ`. -/
theorem continuous_expSec : Continuous M.expSec :=
  M.sec.continuous.comp posExpHomeomorph.continuous

/-- The exponential section `Multiplicative ℝ →ₜ* G` obtained by composing `M.sec` with
`expNNRealPos`. -/
@[expose]
noncomputable def expSection : Multiplicative ℝ →ₜ* G :=
  M.sec.comp (ContinuousMonoidHom.toContinuousMonoidHom expNNRealPos)

theorem expSection_def (x : Multiplicative ℝ) :
    M.expSection x = M.sec (expNNRealPos x) :=
  rfl

@[simp]
theorem norm_expSection (x : Multiplicative ℝ) : M.norm (M.expSection x) = expNNRealPos x := by
  rw [expSection_def, M.norm_sec]

@[simp]
theorem normReal_expSection (x : Multiplicative ℝ) :
    M.normReal (M.expSection x) = Real.exp (Multiplicative.toAdd x) := by
  rw [expSection_def, M.normReal_sec, coe_expNNRealPos_apply]

@[simp]
theorem logNorm_expSection (x : Multiplicative ℝ) :
    M.logNorm (M.expSection x) = Multiplicative.toAdd x := by
  rw [logNorm_eq_log, normReal_expSection, Real.log_exp]

/-- The kernel component `g * (M.sec (M.norm g))⁻¹` of an element `g : G`. -/
@[expose]
def kerPart (g : G) : M.kerSubgroup :=
  ⟨g * (M.sec (M.norm g))⁻¹, by
    change M.norm (g * (M.sec (M.norm g))⁻¹) = 1
    rw [map_mul, map_inv, M.norm_sec, mul_inv_cancel]⟩

@[simp]
theorem coe_kerPart (g : G) : (M.kerPart g : G) = g * (M.sec (M.norm g))⁻¹ :=
  rfl

theorem kerPart_mul_sec (g : G) : (M.kerPart g : G) * M.sec (M.norm g) = g := by
  simp

theorem kerPart_mul_expSec (g : G) : (M.kerPart g : G) * M.expSec (M.logNorm g) = g := by
  have hExp : posExpHomeomorph (M.logNorm g) = M.norm g := by
    ext
    change Real.exp (Real.log (M.normReal g)) = M.normReal g
    exact Real.exp_log (M.normReal_pos g)
  rw [expSec, hExp, kerPart_mul_sec]

@[simp]
theorem kerPart_one : M.kerPart 1 = 1 := by
  ext
  simp

@[simp]
theorem kerPart_mul (g h : G) : M.kerPart (g * h) = M.kerPart g * M.kerPart h := by
  ext
  simp only [coe_kerPart, Subgroup.coe_mul, map_mul, mul_inv]
  exact mul_mul_mul_comm g h _ _

@[simp]
theorem kerPart_inv (g : G) : M.kerPart g⁻¹ = (M.kerPart g)⁻¹ := by
  ext
  simp [mul_comm]

@[simp]
theorem kerPart_sec (t : ℝ≥0ˣ) : M.kerPart (M.sec t) = 1 := by
  ext
  simp [M.norm_sec]

@[simp]
theorem kerPart_expSec (x : ℝ) : M.kerPart (M.expSec x) = 1 := by
  simp [expSec]

@[simp]
theorem kerPart_coe (h : M.kerSubgroup) : M.kerPart h = h := by
  ext
  have hker : M.norm h = 1 := h.2
  simp [hker]

end Basic

/-! ### Kernel projection continuity, topological splittings, and properness -/

section Splitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The kernel projection `M.kerPart : G → M.kerSubgroup` is continuous. -/
theorem continuous_kerPart : Continuous M.kerPart :=
  (continuous_id.mul (M.sec.continuous.comp M.norm.continuous).inv).subtype_mk _

/-- The topological group splitting `G ≃ₜ* M.kerSubgroup × ℝ≥0ˣ` determined by `M.norm` and
`M.sec`. -/
def splittingEquiv : G ≃ₜ* M.kerSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sec M.norm_sec (fun _ ↦ M.mem_kerSubgroup_iff)

@[simp]
theorem splittingEquiv_apply_fst (g : G) : (M.splittingEquiv g).1 = M.kerPart g := by
  ext
  exact ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sec M.norm_sec
    (fun _ ↦ M.mem_kerSubgroup_iff) g

theorem coe_splittingEquiv_fst (g : G) :
    ((M.splittingEquiv g).1 : G) = g * (M.sec (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sec M.norm_sec
    (fun _ ↦ M.mem_kerSubgroup_iff) g

@[simp]
theorem splittingEquiv_apply_snd (g : G) : (M.splittingEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.norm M.sec M.norm_sec
    (fun _ ↦ M.mem_kerSubgroup_iff) g

@[simp]
theorem splittingEquiv_symm_apply (p : M.kerSubgroup × ℝ≥0ˣ) :
    M.splittingEquiv.symm p = (p.1 : G) * M.sec p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.norm M.sec M.norm_sec
    (fun _ ↦ M.mem_kerSubgroup_iff) p

/-- The logarithmic splitting homeomorphism `G ≃ₜ M.kerSubgroup × ℝ`. -/
noncomputable def logSplittingHomeomorph : G ≃ₜ M.kerSubgroup × ℝ :=
  M.splittingEquiv.toHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl _) posExpHomeomorph.symm)

@[simp]
theorem logSplittingHomeomorph_apply (g : G) :
    M.logSplittingHomeomorph g = (M.kerPart g, M.logNorm g) := by
  ext
  · change ((M.splittingEquiv g).1 : G) = (M.kerPart g : G)
    rw [splittingEquiv_apply_fst]
  · change posExpHomeomorph.symm (M.splittingEquiv g).2 = M.logNorm g
    rw [splittingEquiv_apply_snd, posExpHomeomorph_symm_apply]
    rfl

@[simp]
theorem logSplittingHomeomorph_symm_apply (p : M.kerSubgroup × ℝ) :
    M.logSplittingHomeomorph.symm p = (p.1 : G) * M.expSec p.2 := by
  change M.splittingEquiv.symm (p.1, posExpHomeomorph p.2) = (p.1 : G) * M.expSec p.2
  rw [splittingEquiv_symm_apply]
  rfl

/-- The topological group splitting `G ≃ₜ* M.kerSubgroup × Multiplicative ℝ` obtained by composing
`M.splittingEquiv` with `expNNRealPos.symm` on the second factor. -/
noncomputable def kerProdRealEquiv : G ≃ₜ* M.kerSubgroup × Multiplicative ℝ :=
  M.splittingEquiv.trans
    { toFun := fun p ↦ (p.1, expNNRealPos.symm p.2)
      invFun := fun p ↦ (p.1, expNNRealPos p.2)
      left_inv := fun p ↦ Prod.ext rfl (expNNRealPos.apply_symm_apply p.2)
      right_inv := fun p ↦ Prod.ext rfl (expNNRealPos.symm_apply_apply p.2)
      map_mul' := fun p q ↦ Prod.ext rfl (map_mul expNNRealPos.symm p.2 q.2)
      continuous_toFun := continuous_fst.prodMk (expNNRealPos.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (expNNRealPos.continuous.comp continuous_snd) }

@[simp]
theorem coe_kerProdRealEquiv_fst (g : G) :
    ((M.kerProdRealEquiv g).1 : G) = g * (M.sec (M.norm g))⁻¹ :=
  M.coe_splittingEquiv_fst g

@[simp]
theorem kerProdRealEquiv_snd (g : G) :
    (M.kerProdRealEquiv g).2 = Multiplicative.ofAdd (M.logNorm g) := by
  change expNNRealPos.symm (M.splittingEquiv g).2 = _
  rw [M.splittingEquiv_apply_snd, expNNRealPos_symm_apply]
  rfl

@[simp]
theorem kerProdRealEquiv_symm_apply (p : M.kerSubgroup × Multiplicative ℝ) :
    M.kerProdRealEquiv.symm p = (p.1 : G) * M.expSection p.2 := by
  change M.splittingEquiv.symm (p.1, expNNRealPos p.2) = _
  rw [M.splittingEquiv_symm_apply, expSection_def]

/-- Homeomorphism `M.kerSubgroup × ℝ ≃ₜ G` underlying `M.kerProdRealEquiv.symm`. -/
private noncomputable def prodRealHomeomorph : M.kerSubgroup × ℝ ≃ₜ G :=
  ((Homeomorph.refl M.kerSubgroup).prodCongr Homeomorph.ofAdd).trans
    M.kerProdRealEquiv.symm.toHomeomorph

private lemma prodRealHomeomorph_apply (p : M.kerSubgroup × ℝ) :
    M.prodRealHomeomorph p = (p.1 : G) * M.expSection (Multiplicative.ofAdd p.2) :=
  M.kerProdRealEquiv_symm_apply (p.1, Multiplicative.ofAdd p.2)

private lemma prodRealHomeomorph_symm_snd (g : G) :
    (M.prodRealHomeomorph.symm g).2 = M.logNorm g := by
  change Multiplicative.toAdd (M.kerProdRealEquiv g).2 = M.logNorm g
  rw [M.kerProdRealEquiv_snd, toAdd_ofAdd]

private lemma prodRealHomeomorph_mul (p q : M.kerSubgroup × ℝ) :
    M.prodRealHomeomorph (p.1 * q.1, p.2 + q.2) =
      M.prodRealHomeomorph p * M.prodRealHomeomorph q := by
  rw [M.prodRealHomeomorph_apply, M.prodRealHomeomorph_apply, M.prodRealHomeomorph_apply]
  have hsec :
      M.expSection (Multiplicative.ofAdd (p.2 + q.2)) =
        M.expSection (Multiplicative.ofAdd p.2) * M.expSection (Multiplicative.ofAdd q.2) := by
    rw [ofAdd_add, map_mul]
  rw [Subgroup.coe_mul, hsec]
  exact mul_mul_mul_comm _ _ _ _

/-! ### Properness and local compactness -/

/-- The norm homomorphism of a modulated group is a proper map. -/
theorem isProperMap_norm : IsProperMap M.norm := by
  have hComp : (M.norm : G → ℝ≥0ˣ) = Prod.snd ∘ M.splittingEquiv := by
    ext g
    simp
  rw [hComp]
  exact isProperMap_snd_of_compactSpace.comp M.splittingEquiv.toHomeomorph.isProperMap

/-- Every modulated group is locally compact, as it is homeomorphic to `M.kerSubgroup × ℝ`. -/
theorem locallyCompactSpace (M : ModulatedGroup G) : LocallyCompactSpace G := by
  have hClosed : IsClosed (Set.range M.logSplittingHomeomorph) := by
    rw [M.logSplittingHomeomorph.range_coe]
    exact isClosed_univ
  exact M.logSplittingHomeomorph.isInducing.locallyCompactSpace hClosed.isLocallyClosed

end Splitting

/-! ### Kernel-invariant subsets and compact bands -/

section KerInvariant

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

/-- A subset `s` of `G` is **kernel-invariant** if `(M.kerSubgroup : Set G) * s = s`. -/
@[expose]
def IsKerInvariant (s : Set G) : Prop :=
  (M.kerSubgroup : Set G) * s = s

/-- A subset `s` of `G` is kernel-invariant iff it is closed under left multiplication by
elements of `M.kerSubgroup`. -/
theorem isKerInvariant_iff (s : Set G) :
    M.IsKerInvariant s ↔ ∀ (h : M.kerSubgroup) (g : G), g ∈ s → (h : G) * g ∈ s := by
  constructor
  · intro hs h g hg
    rw [← hs]
    exact Set.mul_mem_mul h.2 hg
  · intro hs
    ext x
    constructor
    · rintro ⟨h, hh, g, hg, rfl⟩
      exact hs ⟨h, hh⟩ g hg
    · intro hx
      refine ⟨1, M.kerSubgroup.one_mem, x, hx, one_mul x⟩

/-- The union of two kernel-invariant subsets of `G` is kernel-invariant. -/
theorem isKerInvariant_union {s t : Set G} (hs : M.IsKerInvariant s) (ht : M.IsKerInvariant t) :
    M.IsKerInvariant (s ∪ t) := by
  rw [isKerInvariant_iff] at hs ht ⊢
  intro h g hg
  rcases hg with hg | hg
  · exact Or.inl (hs h g hg)
  · exact Or.inr (ht h g hg)

/-- The empty subset of `G` is kernel-invariant. -/
theorem isKerInvariant_empty : M.IsKerInvariant (∅ : Set G) := by
  simp [IsKerInvariant]

end KerInvariant

section CompactBands

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The left translate `(a * ·) '' K` of a compact subset `K` of `G`. -/
@[expose]
def leftTranslateCompact (_ : ModulatedGroup G) (a : G) (K : TopologicalSpace.Compacts G) :
    TopologicalSpace.Compacts G where
  carrier := (a * ·) '' (K : Set G)
  isCompact' := K.isCompact.image (continuous_const.mul continuous_id)

@[simp]
theorem mem_leftTranslateCompact_iff (a : G) (K : TopologicalSpace.Compacts G) (g : G) :
    g ∈ M.leftTranslateCompact a K ↔ a⁻¹ * g ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hg
    exact ⟨a⁻¹ * g, hg, mul_inv_cancel_left a g⟩

@[simp]
theorem leftTranslateCompact_one (K : TopologicalSpace.Compacts G) :
    M.leftTranslateCompact 1 K = K := by
  ext g
  simp

/-- Left translation of compact sets is associative with respect to multiplication in `G`. -/
theorem leftTranslateCompact_mul (a b : G) (K : TopologicalSpace.Compacts G) :
    M.leftTranslateCompact (a * b) K =
      M.leftTranslateCompact a (M.leftTranslateCompact b K) := by
  ext g
  simp [mul_assoc]

/-- Left translation preserves kernel-invariance of compact subsets of `G`. -/
theorem isKerInvariant_leftTranslateCompact (a : G) {K : TopologicalSpace.Compacts G}
    (hK : M.IsKerInvariant (K : Set G)) :
    M.IsKerInvariant (M.leftTranslateCompact a K : Set G) := by
  rw [isKerInvariant_iff] at hK ⊢
  intro h g hg
  rw [SetLike.mem_coe, mem_leftTranslateCompact_iff] at hg ⊢
  have hmul : a⁻¹ * ((h : G) * g) = (h : G) * (a⁻¹ * g) := by
    rw [mul_left_comm]
  rw [hmul]
  exact hK h (a⁻¹ * g) hg

/-- The compact logarithmic band `{g : G | a ≤ M.logNorm g ∧ M.logNorm g ≤ b}`. -/
@[expose]
noncomputable def bandCompact (a b : ℝ) : TopologicalSpace.Compacts G where
  carrier := {g : G | a ≤ M.logNorm g ∧ M.logNorm g ≤ b}
  isCompact' := by
    have hEq : {g : G | a ≤ M.logNorm g ∧ M.logNorm g ≤ b} =
        M.logSplittingHomeomorph.symm '' (Set.univ ×ˢ Set.Icc a b) := by
      ext g
      constructor
      · intro hg
        refine ⟨M.logSplittingHomeomorph g, ?_, M.logSplittingHomeomorph.symm_apply_apply g⟩
        simp [hg.1, hg.2]
      · rintro ⟨⟨k, x⟩, ⟨-, hxa, hxb⟩, rfl⟩
        simp [hxa, hxb]
    rw [hEq]
    exact (isCompact_univ.prod isCompact_Icc).image M.logSplittingHomeomorph.symm.continuous

@[simp]
theorem mem_bandCompact_iff (a b : ℝ) (g : G) :
    g ∈ M.bandCompact a b ↔ a ≤ M.logNorm g ∧ M.logNorm g ≤ b :=
  Iff.rfl

/-- Every logarithmic band `M.bandCompact a b` is kernel-invariant. -/
theorem isKerInvariant_bandCompact (a b : ℝ) :
    M.IsKerInvariant (M.bandCompact a b : Set G) := by
  rw [isKerInvariant_iff]
  intro h g hg
  simp only [SetLike.mem_coe, mem_bandCompact_iff, logNorm_mul, logNorm_coe_ker, zero_add] at hg ⊢
  exact hg

/-- The image of the logarithmic band `M.bandCompact a b` under `M.logNorm` is `Set.Icc a b`. -/
theorem logNorm_image_bandCompact (a b : ℝ) :
    M.logNorm '' (M.bandCompact a b : Set G) = Set.Icc a b := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hx
    refine ⟨M.expSec x, ?_, M.logNorm_expSec x⟩
    simp [hx.1, hx.2]

/-- Any compact subset `K` of `G` can be translated into the open unit norm ball
`0 < M.normReal g < 1` by a positive power `(M.sec t) ^ m` for any `t : ℝ≥0ˣ` with `t < 1`. -/
theorem exists_translate_normReal_subset_Ioo (K : TopologicalSpace.Compacts G) {t : ℝ≥0ˣ}
    (ht : ((t : ℝ≥0) : ℝ) < 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      M.normReal '' (M.leftTranslateCompact ((M.sec t) ^ m) K : Set G) ⊆ Set.Ioo (0 : ℝ) 1 := by
  have htPos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  by_cases hK : (K : Set G).Nonempty
  · obtain ⟨B, hB⟩ := (K.isCompact.image M.continuous_normReal).bddAbove
    have hTendsto :
        Tendsto (fun n : ℕ ↦ ((t : ℝ≥0) : ℝ) ^ n * B) atTop (𝓝 (0 * B)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one htPos.le ht).mul_const B
    rw [zero_mul] at hTendsto
    have hEv := (tendsto_order.mp hTendsto).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N, hN⟩ := hEv
    refine ⟨max N 1, le_max_right N 1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_leftTranslateCompact_iff] at hg
    refine ⟨M.normReal_pos g, ?_⟩
    have hmul : g = (M.sec t) ^ max N 1 * (((M.sec t) ^ max N 1)⁻¹ * g) := by
      simp
    rw [hmul, normReal_mul, normReal_pow, normReal_sec]
    have hle : M.normReal (((M.sec t) ^ max N 1)⁻¹ * g) ≤ B :=
      hB ⟨((M.sec t) ^ max N 1)⁻¹ * g, hg, rfl⟩
    have hpowPos : 0 ≤ ((t : ℝ≥0) : ℝ) ^ max N 1 := pow_nonneg htPos.le _
    calc
      ((t : ℝ≥0) : ℝ) ^ max N 1 * M.normReal (((M.sec t) ^ max N 1)⁻¹ * g)
          ≤ ((t : ℝ≥0) : ℝ) ^ max N 1 * B := mul_le_mul_of_nonneg_left hle hpowPos
      _ < 1 := hN (max N 1) (le_max_left N 1)
  · refine ⟨1, le_rfl, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_leftTranslateCompact_iff] at hg
    exact (hK ⟨((M.sec t) ^ 1)⁻¹ * g, hg⟩).elim

end CompactBands

/-! ### Haar measure splitting and quadratic log-decay integrability -/

section HaarSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Product Haar measure transported to `G` along `M.prodRealHomeomorph`. -/
private lemma isHaarMeasure_map_prodRealHomeomorph (M : ModulatedGroup G)
    (μ₁ : Measure M.kerSubgroup) [μ₁.IsHaarMeasure] :
    (Measure.map M.prodRealHomeomorph (μ₁.prod (volume : Measure ℝ))).IsHaarMeasure := by
  let ψ := M.prodRealHomeomorph
  let e : M.kerSubgroup × ℝ ≃ᵐ G := ψ.toMeasurableEquiv
  let ν : Measure (M.kerSubgroup × ℝ) := μ₁.prod (volume : Measure ℝ)
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    have hK_sub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp ↦
      ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    calc
      ν K ≤ ν ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hK_sub
      _ = μ₁ (Prod.fst '' K) * volume (Prod.snd '' K) := Measure.prod_prod _ _
      _ < ∞ := ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
          (hK.image continuous_snd).measure_lt_top
  have hν_open : Measure.IsOpenPosMeasure ν := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    obtain ⟨⟨k, u⟩, hku⟩ := hUne
    obtain ⟨V, W, hV, hW, hkV, huW, hVW⟩ := isOpen_prod_iff.mp hU k u hku
    have hpos : 0 < μ₁ V * volume W :=
      ENNReal.mul_pos (hV.measure_pos μ₁ ⟨k, hkV⟩).ne' (hW.measure_pos volume ⟨u, huW⟩).ne'
    have hle : μ₁ V * volume W ≤ ν U := by
      rw [← Measure.prod_prod]
      exact measure_mono hVW
    exact (hpos.trans_le hle).ne'
  have hleft : Measure.IsMulLeftInvariant (Measure.map ψ ν) := ⟨fun g ↦ by
    obtain ⟨⟨k₀, u₀⟩, rfl⟩ := ψ.surjective g
    have hmul : (fun x : G ↦ ψ (k₀, u₀) * x) ∘ ψ =
        ψ ∘ Prod.map (k₀ * ·) (u₀ + ·) := by
      funext ⟨k, u⟩
      exact (M.prodRealHomeomorph_mul (k₀, u₀) (k, u)).symm
    rw [Measure.map_map (continuous_const_mul _).measurable ψ.continuous.measurable, hmul,
      ← Measure.map_map ψ.continuous.measurable
        ((continuous_const_mul k₀).prodMap (continuous_const_add u₀)).measurable]
    have hprod : Measure.map (Prod.map (k₀ * ·) (u₀ + ·)) ν = ν := by
      dsimp only [ν]
      rw [← Measure.map_prod_map μ₁ (volume : Measure ℝ)
        (continuous_const_mul k₀).measurable (continuous_const_add u₀).measurable,
        map_mul_left_eq_self μ₁ k₀, map_add_left_eq_self (volume : Measure ℝ) u₀]
    rw [hprod]⟩
  have hfin : IsFiniteMeasureOnCompacts (Measure.map ψ ν) := ⟨fun K hK ↦ by
    change Measure.map e ν K < ∞
    rw [e.map_apply K]
    exact (ψ.isCompact_preimage.mpr hK).measure_lt_top⟩
  have hopen : Measure.IsOpenPosMeasure (Measure.map ψ ν) :=
    ψ.continuous.isOpenPosMeasure_map ψ.surjective
  exact {}

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Generic Haar disintegration along `M.logNorm` for functions valued in any real normed space. -/
private lemma exists_haar_logNorm_integral_smul_eq (M : ModulatedGroup G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → E,
      (Integrable (fun g : G ↦ f (M.logNorm g)) μ ↔ Integrable f volume) ∧
      ∫ g, f (M.logNorm g) ∂μ = c • ∫ u : ℝ, f u := by
  let μ₁ : Measure M.kerSubgroup :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts M.kerSubgroup)
  have hμ₁_univ : μ₁ univ = 1 := by
    rw [← TopologicalSpace.PositiveCompacts.coe_top (α := M.kerSubgroup), Measure.haarMeasure_self]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have hμ₁_ne : μ₁ ≠ 0 := IsProbabilityMeasure.ne_zero μ₁
  let ψ := M.prodRealHomeomorph
  let e : M.kerSubgroup × ℝ ≃ᵐ G := ψ.toMeasurableEquiv
  let ν : Measure G := Measure.map ψ (μ₁.prod (volume : Measure ℝ))
  have hν_haar : ν.IsHaarMeasure := M.isHaarMeasure_map_prodRealHomeomorph μ₁
  let c₀ : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hc₀_pos : 0 < c₀ := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hμ_eq : μ = (c₀ : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  refine ⟨(c₀ : ℝ), NNReal.coe_pos.mpr hc₀_pos, fun f ↦ ?_⟩
  have hcomp : (fun g : G ↦ f (M.logNorm g)) ∘ e = fun p : M.kerSubgroup × ℝ ↦ f p.2 := by
    funext p
    change f (M.logNorm (ψ p)) = f p.2
    rw [← M.prodRealHomeomorph_symm_snd (ψ p), ψ.symm_apply_apply]
  have hmeas_eq : ν = Measure.map e (μ₁.prod (volume : Measure ℝ)) := rfl
  constructor
  · rw [hμ_eq, integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc₀_pos.ne') ENNReal.coe_ne_top,
      hmeas_eq, e.measurableEmbedding.integrable_map_iff, hcomp]
    exact Integrable.comp_snd_iff (μ := μ₁) (ν := (volume : Measure ℝ)) hμ₁_ne
  · rw [hμ_eq, integral_smul_measure, ENNReal.coe_toReal, hmeas_eq, integral_map_equiv]
    change (c₀ : ℝ) • ∫ p : M.kerSubgroup × ℝ,
        ((fun g : G ↦ f (M.logNorm g)) ∘ e) p ∂(μ₁.prod volume)
      = (c₀ : ℝ) • ∫ u : ℝ, f u
    rw [hcomp, integral_fun_snd, measureReal_def, hμ₁_univ, ENNReal.toReal_one, one_smul]

/-- **Haar measure splitting along `M.logNorm` (real-valued version).** There exists `c > 0`
(depending only on `M` and `μ`) such that for every `f : ℝ → ℝ`, `g ↦ f (M.logNorm g)` is
`μ`-integrable iff `f` is Lebesgue-integrable, and `∫ g, f (M.logNorm g) ∂μ = c * ∫ u, f u`. -/
theorem exists_haar_logNorm_integral_real_eq (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ,
      (Integrable (fun g : G ↦ f (M.logNorm g)) μ ↔ Integrable f volume) ∧
      ∫ g, f (M.logNorm g) ∂μ = c * ∫ u : ℝ, f u := by
  obtain ⟨c, hc, h⟩ := M.exists_haar_logNorm_integral_smul_eq (E := ℝ) μ
  exact ⟨c, hc, fun f ↦ by simpa [smul_eq_mul] using h f⟩

/-- **Haar measure splitting along `M.logNorm` (complex-valued version).** There exists `c > 0`
(depending only on `M` and `μ`) such that for every `f : ℝ → ℂ`, `g ↦ f (M.logNorm g)` is
`μ`-integrable iff `f` is Lebesgue-integrable, and
`∫ g, f (M.logNorm g) ∂μ = (c : ℂ) * ∫ u, f u`. -/
theorem exists_haar_logNorm_integral_eq (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℂ,
      (Integrable (fun g : G ↦ f (M.logNorm g)) μ ↔ Integrable f volume) ∧
      ∫ g, f (M.logNorm g) ∂μ = (c : ℂ) * ∫ u : ℝ, f u := by
  obtain ⟨c, hc, h⟩ := M.exists_haar_logNorm_integral_smul_eq (E := ℂ) μ
  exact ⟨c, hc, fun f ↦ by simpa [Complex.real_smul] using h f⟩

private lemma integrable_inv_one_add_abs_sq_real :
    Integrable (fun u : ℝ ↦ (1 + |u|)⁻¹ ^ 2) (volume : Measure ℝ) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).pow 2 |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), inv_pow]
    have h1 : 0 < 1 + u ^ 2 := by positivity
    have h2 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      nlinarith [abs_nonneg u]
    exact inv_anti₀ h1 h2

/-- The quadratic logarithmic decay weight `g ↦ (1 + |M.logNorm g|)⁻¹ ^ 2` is Haar-integrable
on `G`. -/
theorem integrable_inv_one_add_abs_logNorm_sq (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsHaarMeasure] :
    Integrable (fun g : G ↦ (1 + |M.logNorm g|)⁻¹ ^ 2) μ := by
  obtain ⟨_, _, h⟩ := M.exists_haar_logNorm_integral_real_eq μ
  exact (h (fun u : ℝ ↦ (1 + |u|)⁻¹ ^ 2)).1.mpr integrable_inv_one_add_abs_sq_real

/-- **Quadratic log-decay integrability criterion.** Any `AEStronglyMeasurable` function `f : G → ℂ`
satisfying `(1 + |M.logNorm g|) ^ 2 * ‖f g‖ ≤ C` for all `g : G` (with `0 ≤ C`) is `μ`-integrable
and obeys `∫ g, ‖f g‖ ∂μ ≤ C * ∫ g, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ`. -/
theorem integrable_of_one_add_abs_logNorm_sq_mul_le (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsHaarMeasure] {f : G → ℂ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hC : 0 ≤ C)
    (hbound : ∀ g : G, (1 + |M.logNorm g|) ^ 2 * ‖f g‖ ≤ C) :
    Integrable f μ ∧ ∫ g, ‖f g‖ ∂μ ≤ C * ∫ g, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ := by
  have hle : ∀ g : G, ‖f g‖ ≤ C * (1 + |M.logNorm g|)⁻¹ ^ 2 := fun g ↦ by
    have hpos : 0 < (1 + |M.logNorm g|) ^ 2 := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hbound g
  have hdom : Integrable (fun g : G ↦ C * (1 + |M.logNorm g|)⁻¹ ^ 2) μ :=
    (M.integrable_inv_one_add_abs_logNorm_sq μ).const_mul C
  have hf_int : Integrable f μ :=
    hdom.mono hf (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hC (by positivity))]
      exact hle g)
  refine ⟨hf_int, ?_⟩
  calc
    ∫ g, ‖f g‖ ∂μ ≤ ∫ g, C * (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ :=
      integral_mono hf_int.norm hdom hle
    _ = C * ∫ g, (1 + |M.logNorm g|)⁻¹ ^ 2 ∂μ := integral_const_mul C _

end HaarSplitting

/-! ### Concrete modulated group instances -/

section Instances

/-- The multiplicative group `ℝ≥0ˣ` of positive reals is a modulated group with trivial kernel. -/
@[expose]
def nnrealUnits : ModulatedGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  sec := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sec _ := rfl
  compactSpace_ker := by
    have hSub : Subsingleton (ContinuousMonoidHom.id ℝ≥0ˣ).toMonoidHom.ker := by
      refine ⟨fun x y ↦ ?_⟩
      ext
      have hx : (x : ℝ≥0ˣ) = 1 := x.2
      have hy : (y : ℝ≥0ˣ) = 1 := y.2
      rw [hx, hy]
    infer_instance

@[simp]
theorem nnrealUnits_norm (t : ℝ≥0ˣ) : nnrealUnits.norm t = t :=
  rfl

@[simp]
theorem nnrealUnits_sec (t : ℝ≥0ˣ) : nnrealUnits.sec t = t :=
  rfl

@[simp]
theorem nnrealUnits_normReal (t : ℝ≥0ˣ) : nnrealUnits.normReal t = ((t : ℝ≥0) : ℝ) :=
  rfl

@[simp]
theorem nnrealUnits_logNorm (t : ℝ≥0ˣ) : nnrealUnits.logNorm t = Real.log ((t : ℝ≥0) : ℝ) :=
  rfl

/-- The product `Circle × ℝ≥0ˣ` is a modulated group with norm `Prod.snd` and compact kernel
homeomorphic to `Circle`. -/
@[expose]
noncomputable def circleProd : ModulatedGroup (Circle × ℝ≥0ˣ) :=
  ofIsProperMap (ContinuousMonoidHom.snd Circle ℝ≥0ˣ) (ContinuousMonoidHom.inr Circle ℝ≥0ˣ)
    (fun _ ↦ rfl) isProperMap_snd_of_compactSpace

@[simp]
theorem circleProd_norm (p : Circle × ℝ≥0ˣ) : circleProd.norm p = p.2 :=
  rfl

@[simp]
theorem circleProd_sec (t : ℝ≥0ˣ) : circleProd.sec t = (1, t) :=
  rfl

@[simp]
theorem circleProd_normReal (p : Circle × ℝ≥0ˣ) :
    circleProd.normReal p = ((p.2 : ℝ≥0) : ℝ) :=
  rfl

@[simp]
theorem circleProd_logNorm (p : Circle × ℝ≥0ˣ) :
    circleProd.logNorm p = Real.log ((p.2 : ℝ≥0) : ℝ) :=
  rfl

/-- The idele class group `C_K` of a number field `K` is a modulated group for any choice of
infinite place `w : NumberField.InfinitePlace K`. -/
@[expose]
noncomputable def ideleClassGroup (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  norm := ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
    TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  sec := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  norm_sec t := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w t
  compactSpace_ker := by
    have hker :
        (TauCeti.GlobalNumberFields.ideleClassNorm (K := K)).ker =
          TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :=
      Subgroup.ext fun _ ↦ (TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff).symm
    rw [hker]
    exact TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne K

@[simp]
theorem ideleClassGroup_norm (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ideleClassGroup K w).norm c = TauCeti.GlobalNumberFields.ideleClassNorm c := rfl

@[simp]
theorem ideleClassGroup_sec (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (t : ℝ≥0ˣ) :
    (ideleClassGroup K w).sec t = TauCeti.GlobalNumberFields.ideleClassNormSection K w t := rfl

@[simp]
theorem ideleClassGroup_normReal (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ideleClassGroup K w).normReal c =
      ((TauCeti.GlobalNumberFields.ideleClassNorm c : ℝ≥0) : ℝ) := rfl

@[simp]
theorem ideleClassGroup_logNorm (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ideleClassGroup K w).logNorm c =
      Real.log ((TauCeti.GlobalNumberFields.ideleClassNorm c : ℝ≥0) : ℝ) := rfl

end Instances

end ModulatedGroup

end PaperLib.LocallyConvex
