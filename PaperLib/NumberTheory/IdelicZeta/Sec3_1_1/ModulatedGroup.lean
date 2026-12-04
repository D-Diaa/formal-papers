module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Topology.CompactOpen

/-!
# Quasi-Characters and Modulated Topological Groups

This module sets up the foundational objects for continuous quasi-characters and modulated
topological groups (extending to general topological monoids and groups without separation or
countability hypotheses):

1. `IdelicZeta.QuasiCharacter G`: the commutative topological group `ContinuousMonoidHom G ℂˣ`
   equipped with the compact-open topology, together with the closed embedding
   `PontryaginDual.toQuasiCharacter : PontryaginDual G →ₜ* IdelicZeta.QuasiCharacter G` onto
   unitary quasi-characters (`‖(c g : ℂ)‖ = 1`), and the identification
   `PontryaginDual.quasiCharacterEquivOfCompact : PontryaginDual K ≃ₜ* QuasiCharacter K` for a
   compact topological monoid `K` (yielding `DiscreteTopology (QuasiCharacter K)`).
2. `IdelicZeta.nnrealUnitsEquivMultReal : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` and
   `IdelicZeta.nnrealUnitsHomeomorphReal : ℝ≥0ˣ ≃ₜ ℝ`, together with triviality of continuous
   homomorphisms from a compact monoid into `ℝ≥0ˣ`.
3. `IdelicZeta.IsModuleHom m` (`IsProperMap m ∧ m ≠ 1`), its compact kernel
   `IdelicZeta.moduleKernel m`, the dichotomy `IdelicZeta.modulated_dichotomy`
   (`IsRealModulated m` vs. `IsDiscreteModulated m` with unique generator
   `IdelicZeta.discreteBase hd > 1`), the quotient topological group isomorphisms
   `(G ⧸ moduleKernel m) ≃ₜ* ℝ≥0ˣ` and `(G ⧸ moduleKernel m) ≃ₜ* Multiplicative ℤ`, and the
   product splitting `G ≃ₜ* moduleKernel m × Multiplicative ℤ` in the discretely modulated case.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `IdelicZeta.QuasiCharacter`, `Circle.toUnitsCont`, `PontryaginDual.toQuasiCharacter`,
  `PontryaginDual.isClosedEmbedding_toQuasiCharacter`, `PontryaginDual.range_toQuasiCharacter`,
  `PontryaginDual.quasiCharacterEquivOfCompact`,
  `IdelicZeta.discreteTopology_quasiCharacter_of_compactSpace`.
* `IdelicZeta.nnrealUnitsEquivMultReal`, `IdelicZeta.nnrealUnitsHomeomorphReal`,
  `IdelicZeta.eq_one_of_compact_to_nnrealUnits`.
* `IdelicZeta.IsModuleHom`, `IdelicZeta.moduleKernel`, `IdelicZeta.isCompact_moduleKernel`,
  `IdelicZeta.IsRealModulated`, `IdelicZeta.IsDiscreteModulated`, `IdelicZeta.discreteBase`,
  `IdelicZeta.modulated_dichotomy`.
* `IdelicZeta.quotientModuleKernelEquivRange`, `IdelicZeta.quotientModuleKernelEquivReal`,
  `IdelicZeta.quotientModuleKernelEquivInt`,
  `IdelicZeta.isOpen_moduleKernel_of_isDiscreteModulated`,
  `IdelicZeta.groupEquivProdIntOfIsDiscreteModulated`.

## Source correspondence

* Companion blueprint `ModulatedGroup`: `def:idelic-zeta-modulated-quasi-char`,
  `prop:idelic-zeta-modulated-unitary-embedding`, `lem:idelic-zeta-modulated-nnreal-units`,
  `def:idelic-zeta-modulated-types`, `prop:idelic-zeta-modulated-kernel-and-base`,
  `thm:idelic-zeta-modulated-dichotomy`, and `thm:idelic-zeta-modulated-quotients`.
* Literature: J. T. Tate, *Fourier Analysis in Number Fields and Hecke's Zeta-Functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press (1967),
  Ch. XV; A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Ch. I–VII.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise

namespace IdelicZeta

/-- The group `Ω(G)` of continuous quasi-characters `G →ₜ* ℂˣ`, endowed with the compact-open
topology. -/
abbrev QuasiCharacter (G : Type*) [Monoid G] [TopologicalSpace G] :=
  ContinuousMonoidHom G ℂˣ

end IdelicZeta

namespace Circle

/-- The inclusion `Circle → ℂˣ` as a continuous monoid homomorphism. -/
def toUnitsCont : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun :=
    have hval : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
    Units.continuous_iff.mpr ⟨hval, hval.inv₀ Circle.coe_ne_zero⟩

/-- Underlying monoid homomorphism of `Circle.toUnitsCont`. -/
@[simp]
theorem coe_toUnitsCont : (Circle.toUnitsCont : Circle →* ℂˣ) = Circle.toUnits := by
  unfold toUnitsCont
  rfl

/-- Evaluation of `Circle.toUnitsCont` agrees with `Circle.toUnits`. -/
@[simp]
theorem toUnitsCont_apply (z : Circle) : Circle.toUnitsCont z = Circle.toUnits z := by
  unfold toUnitsCont
  rfl

/-- Injectivity of `Circle.toUnitsCont`. -/
theorem toUnitsCont_injective : Function.Injective Circle.toUnitsCont := by
  intro z w h
  exact Circle.ext (by simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) h)

/-- `Circle.toUnitsCont` is a closed embedding of `Circle` into `ℂˣ`. -/
theorem isClosedEmbedding_toUnitsCont : IsClosedEmbedding Circle.toUnitsCont :=
  Circle.toUnitsCont.continuous.isClosedEmbedding toUnitsCont_injective

end Circle

namespace PontryaginDual

open IdelicZeta

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The canonical continuous homomorphism embedding unitary characters `PontryaginDual G` into
`IdelicZeta.QuasiCharacter G`. -/
def toQuasiCharacter : PontryaginDual G →ₜ* QuasiCharacter G :=
  ContinuousMonoidHom.compRight G Circle.toUnitsCont

/-- Evaluating `PontryaginDual.toQuasiCharacter χ` at `g` embeds `χ g : Circle` in `ℂˣ`. -/
@[simp]
theorem toQuasiCharacter_apply (χ : PontryaginDual G) (g : G) :
    χ.toQuasiCharacter g = Circle.toUnits (χ g) := by
  let χ' : G →ₜ* Circle := χ
  unfold toQuasiCharacter
  rw [ContinuousMonoidHom.compRight]
  change (Circle.toUnitsCont.comp χ') g = Circle.toUnits (χ' g)
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, Circle.toUnitsCont_apply]

/-- Complex value of `PontryaginDual.toQuasiCharacter χ` at `g`. -/
theorem coe_toQuasiCharacter_apply (χ : PontryaginDual G) (g : G) :
    ((χ.toQuasiCharacter g : ℂˣ) : ℂ) = (χ g : ℂ) := by
  rw [toQuasiCharacter_apply]
  rfl

/-- Injectivity of `PontryaginDual.toQuasiCharacter`. -/
theorem toQuasiCharacter_injective : Function.Injective (toQuasiCharacter (G := G)) := by
  intro χ₁ χ₂ h
  ext g
  have hg := DFunLike.congr_fun h g
  rw [toQuasiCharacter_apply, toQuasiCharacter_apply] at hg
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) hg

/-- `PontryaginDual.toQuasiCharacter` is a closed embedding for the compact-open topologies. -/
theorem isClosedEmbedding_toQuasiCharacter :
    IsClosedEmbedding (toQuasiCharacter (G := G)) := by
  have hcomp :
      (ContinuousMonoidHom.toContinuousMap : QuasiCharacter G → C(G, ℂˣ)) ∘
        (toQuasiCharacter (G := G)) =
      (ContinuousMap.comp Circle.toUnitsCont.toContinuousMap : C(G, Circle) → C(G, ℂˣ)) ∘
        (ContinuousMonoidHom.toContinuousMap : PontryaginDual G → C(G, Circle)) := by
    funext χ
    ext g
    rfl
  have hce :
      IsClosedEmbedding
        ((ContinuousMonoidHom.toContinuousMap : QuasiCharacter G → C(G, ℂˣ)) ∘
          (toQuasiCharacter (G := G))) := by
    rw [hcomp]
    exact (ContinuousMap.isClosedEmbedding_postcomp Circle.toUnitsCont.toContinuousMap
      Circle.isClosedEmbedding_toUnitsCont).comp
      (ContinuousMonoidHom.isClosedEmbedding_toContinuousMap G Circle)
  have hemb : IsEmbedding (toQuasiCharacter (G := G)) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G ℂˣ).of_comp_iff.mp hce.isEmbedding
  refine ⟨hemb, ?_⟩
  have hcl : IsClosed (Set.range (ContinuousMonoidHom.toContinuousMap ∘
      (toQuasiCharacter (G := G)))) := hce.isClosed_range
  rw [Set.range_comp] at hcl
  exact (ContinuousMonoidHom.isClosedEmbedding_toContinuousMap G ℂˣ).isClosed_iff_image_isClosed.mpr
    hcl

/-- A quasi-character lies in the image of `PontryaginDual.toQuasiCharacter` if and only if all
its values have norm `1`. -/
theorem range_toQuasiCharacter :
    Set.range (toQuasiCharacter (G := G)) =
      {c : QuasiCharacter G | ∀ g : G, ‖(c g : ℂ)‖ = 1} := by
  ext c
  constructor
  · rintro ⟨χ, rfl⟩ g
    rw [coe_toQuasiCharacter_apply, Circle.norm_coe]
  · intro hc
    let f : G → Circle := fun g ↦ ⟨(c g : ℂ), mem_sphere_zero_iff_norm.mpr (hc g)⟩
    have hcont : Continuous f := (Units.continuous_val.comp c.continuous).subtype_mk _
    have hf_one : f 1 = 1 := Circle.ext (congrArg Units.val (_root_.map_one c))
    have hf_mul : ∀ x y : G, f (x * y) = f x * f y := fun x y ↦
      Circle.ext ((congrArg Units.val (_root_.map_mul c x y)).trans
        (Circle.coe_mul (f x) (f y)).symm)
    let χ : PontryaginDual G :=
      ({ toFun := f
         map_one' := hf_one
         map_mul' := hf_mul
         continuous_toFun := hcont } : G →ₜ* Circle)
    refine ⟨χ, ContinuousMonoidHom.ext fun g ↦ Units.ext ?_⟩
    exact (coe_toQuasiCharacter_apply χ g)

/-- Every continuous quasi-character of a compact topological monoid is unitary, so
`PontryaginDual.toQuasiCharacter` is surjective when `[CompactSpace K]`. -/
theorem toQuasiCharacter_surjective_of_compactSpace {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] : Function.Surjective (toQuasiCharacter (G := K)) := by
  intro c
  have hc : c ∈ Set.range (toQuasiCharacter (G := K)) := by
    rw [range_toQuasiCharacter]
    intro k
    exact ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace c k
  exact hc

/-- For a compact topological monoid `K`, `PontryaginDual K ≃ₜ* QuasiCharacter K`. -/
def quasiCharacterEquivOfCompact (K : Type*) [Monoid K] [TopologicalSpace K] [CompactSpace K] :
    PontryaginDual K ≃ₜ* QuasiCharacter K :=
  let e : PontryaginDual K ≃* QuasiCharacter K :=
    MulEquiv.ofBijective (toQuasiCharacter (G := K))
      ⟨toQuasiCharacter_injective, toQuasiCharacter_surjective_of_compactSpace⟩
  have hemb := (isClosedEmbedding_toQuasiCharacter (G := K)).isEmbedding
  { toMulEquiv := e
    continuous_toFun := (toQuasiCharacter (G := K)).continuous
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      obtain ⟨V, hV, rfl⟩ := hemb.isInducing.isOpen_iff.mp hU
      convert hV using 1
      ext c
      change toQuasiCharacter (e.symm c) ∈ V ↔ c ∈ V
      have h : toQuasiCharacter (e.symm c) = c := e.apply_symm_apply c
      rw [h] }

/-- Forward evaluation of `PontryaginDual.quasiCharacterEquivOfCompact`. -/
@[simp]
theorem quasiCharacterEquivOfCompact_apply {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] (χ : PontryaginDual K) :
    quasiCharacterEquivOfCompact K χ = χ.toQuasiCharacter := by
  unfold quasiCharacterEquivOfCompact
  rfl

/-- Inverse evaluation of `PontryaginDual.quasiCharacterEquivOfCompact` at `g : K`. -/
@[simp]
theorem coe_quasiCharacterEquivOfCompact_symm_apply {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] (c : QuasiCharacter K) (g : K) :
    (((quasiCharacterEquivOfCompact K).symm c g : Circle) : ℂ) = (c g : ℂ) := by
  have h : (quasiCharacterEquivOfCompact K ((quasiCharacterEquivOfCompact K).symm c) g : ℂˣ) =
      c g := by
    simp
  rw [quasiCharacterEquivOfCompact_apply, toQuasiCharacter_apply] at h
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) h

end PontryaginDual

namespace IdelicZeta

/-- The space `QuasiCharacter K` of a compact topological monoid `K` is discrete. -/
theorem discreteTopology_quasiCharacter_of_compactSpace {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] : DiscreteTopology (QuasiCharacter K) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let e := (PontryaginDual.quasiCharacterEquivOfCompact K).toHomeomorph
  have hopen : IsOpen (e '' {(1 : PontryaginDual K)}) :=
    e.isOpenMap _ (isOpen_discrete _)
  have him : e '' {(1 : PontryaginDual K)} = {(1 : QuasiCharacter K)} := by
    ext c
    simp [e]
  rwa [him] at hopen

section PositiveReals

private theorem coe_nnrealUnits_pos (x : ℝ≥0ˣ) : (0 : ℝ) < ((x : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr x.ne_zero.bot_lt

/-- The topological group isomorphism `ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` via `Real.log` and `Real.exp`.
-/
def nnrealUnitsEquivMultReal : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log ((x : ℝ≥0) : ℝ))
  invFun y := Units.mk0 ⟨Real.exp y.toAdd, (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  left_inv x := Units.ext <| NNReal.coe_injective <| Real.exp_log (coe_nnrealUnits_pos x)
  right_inv y := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd y))) = y
    rw [Real.log_exp]
    exact ofAdd_toAdd y
  map_mul' x y := by
    simp only [Units.val_mul, NNReal.coe_mul, ← ofAdd_add]
    congr 1
    exact Real.log_mul (coe_nnrealUnits_pos x).ne' (coe_nnrealUnits_pos y).ne'
  continuous_toFun :=
    continuous_ofAdd.comp <| Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp Units.continuous_val) fun x ↦ (coe_nnrealUnits_pos x).ne'
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd) _,
     Continuous.subtype_mk
      ((Real.continuous_exp.comp continuous_toAdd.neg).congr fun y ↦ by
        simp [Real.exp_neg]; rfl) _⟩

/-- Forward evaluation of `IdelicZeta.nnrealUnitsEquivMultReal`. -/
@[simp]
theorem nnrealUnitsEquivMultReal_apply (x : ℝ≥0ˣ) :
    nnrealUnitsEquivMultReal x = Multiplicative.ofAdd (Real.log ((x : ℝ≥0) : ℝ)) := by
  unfold nnrealUnitsEquivMultReal
  rfl

/-- Inverse evaluation of `IdelicZeta.nnrealUnitsEquivMultReal` coerced to `ℝ`. -/
@[simp]
theorem coe_nnrealUnitsEquivMultReal_symm_apply (y : Multiplicative ℝ) :
    (((nnrealUnitsEquivMultReal.symm y : ℝ≥0ˣ) : ℝ≥0) : ℝ) = Real.exp y.toAdd := by
  unfold nnrealUnitsEquivMultReal
  rfl

/-- The homeomorphism `ℝ≥0ˣ ≃ₜ ℝ` given by the natural logarithm and exponential. -/
def nnrealUnitsHomeomorphReal : ℝ≥0ˣ ≃ₜ ℝ where
  toFun x := Real.log ((x : ℝ≥0) : ℝ)
  invFun r := Units.mk0 ⟨Real.exp r, (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  left_inv x := Units.ext <| NNReal.coe_injective <| Real.exp_log (coe_nnrealUnits_pos x)
  right_inv r := Real.log_exp r
  continuous_toFun := Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp Units.continuous_val) fun x ↦ (coe_nnrealUnits_pos x).ne'
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Continuous.subtype_mk Real.continuous_exp _,
     Continuous.subtype_mk
      ((Real.continuous_exp.comp continuous_neg).congr fun r ↦ Real.exp_neg r) _⟩

/-- Forward evaluation of `IdelicZeta.nnrealUnitsHomeomorphReal`. -/
@[simp]
theorem nnrealUnitsHomeomorphReal_apply (x : ℝ≥0ˣ) :
    nnrealUnitsHomeomorphReal x = Real.log ((x : ℝ≥0) : ℝ) := by
  unfold nnrealUnitsHomeomorphReal
  rfl

/-- Inverse evaluation of `IdelicZeta.nnrealUnitsHomeomorphReal` coerced to `ℝ`. -/
@[simp]
theorem coe_nnrealUnitsHomeomorphReal_symm_apply (r : ℝ) :
    (((nnrealUnitsHomeomorphReal.symm r : ℝ≥0ˣ) : ℝ≥0) : ℝ) = Real.exp r := by
  unfold nnrealUnitsHomeomorphReal
  rfl

/-- `IdelicZeta.nnrealUnitsHomeomorphReal` carries multiplication to addition. -/
theorem nnrealUnitsHomeomorphReal_mul (x y : ℝ≥0ˣ) :
    nnrealUnitsHomeomorphReal (x * y) =
      nnrealUnitsHomeomorphReal x + nnrealUnitsHomeomorphReal y := by
  rw [nnrealUnitsHomeomorphReal_apply, nnrealUnitsHomeomorphReal_apply,
    nnrealUnitsHomeomorphReal_apply]
  exact Real.log_mul (coe_nnrealUnits_pos x).ne' (coe_nnrealUnits_pos y).ne'

/-- `IdelicZeta.nnrealUnitsHomeomorphReal` carries `1` to `0`. -/
theorem nnrealUnitsHomeomorphReal_one : nnrealUnitsHomeomorphReal 1 = 0 := by
  simp

/-- `IdelicZeta.nnrealUnitsHomeomorphReal` carries `x⁻¹` to `-nnrealUnitsHomeomorphReal x`. -/
theorem nnrealUnitsHomeomorphReal_inv (x : ℝ≥0ˣ) :
    nnrealUnitsHomeomorphReal x⁻¹ = -nnrealUnitsHomeomorphReal x := by
  simp

/-- `IdelicZeta.nnrealUnitsHomeomorphReal` carries integer powers to scalar multiples. -/
theorem nnrealUnitsHomeomorphReal_zpow (x : ℝ≥0ˣ) (k : ℤ) :
    nnrealUnitsHomeomorphReal (x ^ k) = (k : ℝ) * nnrealUnitsHomeomorphReal x := by
  rw [nnrealUnitsHomeomorphReal_apply, nnrealUnitsHomeomorphReal_apply]
  have hcoe : (((x ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((x : ℝ≥0) : ℝ) ^ k := by
    simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
  rw [hcoe, Real.log_zpow]

/-- `IdelicZeta.nnrealUnitsHomeomorphReal` is strictly monotone. -/
theorem nnrealUnitsHomeomorphReal_lt_iff {x y : ℝ≥0ˣ} :
    nnrealUnitsHomeomorphReal x < nnrealUnitsHomeomorphReal y ↔ x < y := by
  rw [nnrealUnitsHomeomorphReal_apply, nnrealUnitsHomeomorphReal_apply,
    Real.log_lt_log_iff (coe_nnrealUnits_pos x) (coe_nnrealUnits_pos y)]
  exact Iff.rfl

/-- Positivity of `nnrealUnitsHomeomorphReal x` corresponds to `1 < x`. -/
theorem nnrealUnitsHomeomorphReal_pos_iff {x : ℝ≥0ˣ} :
    0 < nnrealUnitsHomeomorphReal x ↔ 1 < x := by
  simpa using nnrealUnitsHomeomorphReal_lt_iff (x := 1) (y := x)

private lemma zpow_inj_of_one_lt {γ : ℝ≥0ˣ} (hγ : 1 < γ) {a b : ℤ}
    (h : γ ^ a = γ ^ b) : a = b := by
  have hlog : (a : ℝ) * nnrealUnitsHomeomorphReal γ = (b : ℝ) * nnrealUnitsHomeomorphReal γ := by
    simpa [nnrealUnitsHomeomorphReal_zpow] using congrArg nnrealUnitsHomeomorphReal h
  have hpos : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
  exact Int.cast_injective (mul_right_cancel₀ hpos.ne' hlog)

/-- `ℝ≥0ˣ` is connected, being homeomorphic to `ℝ`. -/
scoped instance instConnectedSpaceNNRealUnits : ConnectedSpace ℝ≥0ˣ :=
  nnrealUnitsHomeomorphReal.symm.connectedSpace_iff.mp inferInstance

/-- `ℝ≥0ˣ` is path-connected, being homeomorphic to `ℝ`. -/
scoped instance instPathConnectedSpaceNNRealUnits : PathConnectedSpace ℝ≥0ˣ :=
  nnrealUnitsHomeomorphReal.symm.pathConnectedSpace

/-- `ℝ≥0ˣ` is locally compact, being homeomorphic to `ℝ`. -/
scoped instance instLocallyCompactSpaceNNRealUnits : LocallyCompactSpace ℝ≥0ˣ :=
  nnrealUnitsHomeomorphReal.isClosedEmbedding.locallyCompactSpace

private lemma nnrealUnitsHomeomorphReal_pow {K : Type*} [Monoid K] [TopologicalSpace K]
    (f : K →ₜ* ℝ≥0ˣ) (k : K) (n : ℕ) :
    nnrealUnitsHomeomorphReal (f (k ^ n)) = (n : ℝ) * nnrealUnitsHomeomorphReal (f k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, nnrealUnitsHomeomorphReal_mul, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]

/-- Any continuous monoid homomorphism from a compact monoid into `ℝ≥0ˣ` is trivial. -/
theorem eq_one_of_compact_to_nnrealUnits {K : Type*} [Monoid K] [TopologicalSpace K]
    [CompactSpace K] (f : K →ₜ* ℝ≥0ˣ) : f = 1 := by
  refine ContinuousMonoidHom.ext fun k ↦ ?_
  have hcomp : IsCompact (Set.range fun x : K ↦ nnrealUnitsHomeomorphReal (f x)) :=
    isCompact_range (nnrealUnitsHomeomorphReal.continuous.comp f.continuous)
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  obtain ⟨m, hm⟩ := hcomp.bddBelow
  have hle0 : nnrealUnitsHomeomorphReal (f k) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (M / nnrealUnitsHomeomorphReal (f k))
    have hkn : (n : ℝ) * nnrealUnitsHomeomorphReal (f k) ≤ M := by
      rw [← nnrealUnitsHomeomorphReal_pow f k n]
      exact hM ⟨k ^ n, rfl⟩
    have hlt := (div_lt_iff₀ hpos).mp hn
    linarith
  have hge0 : 0 ≤ nnrealUnitsHomeomorphReal (f k) := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -nnrealUnitsHomeomorphReal (f k) := neg_pos.mpr hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((-m) / (-nnrealUnitsHomeomorphReal (f k)))
    have hkn : m ≤ (n : ℝ) * nnrealUnitsHomeomorphReal (f k) := by
      rw [← nnrealUnitsHomeomorphReal_pow f k n]
      exact hm ⟨k ^ n, rfl⟩
    have hlt := (div_lt_iff₀ hpos).mp hn
    linarith
  have h0 : nnrealUnitsHomeomorphReal (f k) = 0 := le_antisymm hle0 hge0
  rw [← nnrealUnitsHomeomorphReal_one] at h0
  exact nnrealUnitsHomeomorphReal.injective h0

end PositiveReals

section ModulatedGroups

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A continuous proper nontrivial homomorphism `m : G →ₜ* ℝ≥0ˣ` ("module"). -/
def IsModuleHom (m : G →ₜ* ℝ≥0ˣ) : Prop :=
  IsProperMap m ∧ m ≠ 1

/-- Definitional characterization of `IdelicZeta.IsModuleHom`. -/
theorem isModuleHom_def (m : G →ₜ* ℝ≥0ˣ) :
    IsModuleHom m ↔ IsProperMap m ∧ m ≠ 1 :=
  Iff.rfl

/-- A module homomorphism is proper. -/
theorem IsModuleHom.isProperMap {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) : IsProperMap m :=
  hm.1

/-- A module homomorphism is nontrivial. -/
theorem IsModuleHom.ne_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) : m ≠ 1 :=
  hm.2

/-- A module homomorphism is a closed map. -/
theorem IsModuleHom.isClosedMap {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) : IsClosedMap m :=
  hm.isProperMap.isClosedMap

/-- The range of a module homomorphism is closed in `ℝ≥0ˣ`. -/
theorem IsModuleHom.isClosed_range {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    IsClosed (Set.range m) :=
  hm.isProperMap.isClosed_range

/-- A module homomorphism assumes a value strictly greater than `1`. -/
theorem IsModuleHom.exists_one_lt {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    ∃ g : G, 1 < m g := by
  have hne : ∃ g : G, m g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hm.ne_one (ContinuousMonoidHom.ext hall)
  obtain ⟨g, hg⟩ := hne
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · refine ⟨g⁻¹, ?_⟩
    rw [map_inv, ← nnrealUnitsHomeomorphReal_lt_iff, nnrealUnitsHomeomorphReal_one,
      nnrealUnitsHomeomorphReal_inv]
    have hlt' := nnrealUnitsHomeomorphReal_lt_iff.mpr hlt
    rw [nnrealUnitsHomeomorphReal_one] at hlt'
    linarith
  · exact ⟨g, hgt⟩

/-- The kernel `G¹ = ker(|·|_G)` of a continuous homomorphism `m : G →ₜ* ℝ≥0ˣ`. -/
def moduleKernel (m : G →ₜ* ℝ≥0ˣ) : Subgroup G :=
  (m : G →* ℝ≥0ˣ).ker

/-- Definitional characterization of `IdelicZeta.moduleKernel`. -/
theorem moduleKernel_def (m : G →ₜ* ℝ≥0ˣ) : moduleKernel m = (m : G →* ℝ≥0ˣ).ker := by
  unfold moduleKernel
  rfl

/-- Membership in `IdelicZeta.moduleKernel m` is characterized by `m g = 1`. -/
@[simp]
theorem mem_moduleKernel_iff (m : G →ₜ* ℝ≥0ˣ) (g : G) :
    g ∈ moduleKernel m ↔ m g = 1 := by
  rw [moduleKernel_def, MonoidHom.mem_ker]
  rfl

/-- `IdelicZeta.moduleKernel m` is a normal subgroup of `G`. -/
instance normal_moduleKernel (m : G →ₜ* ℝ≥0ˣ) : (moduleKernel m).Normal := by
  rw [moduleKernel_def]
  exact MonoidHom.normal_ker (m : G →* ℝ≥0ˣ)

/-- `IdelicZeta.moduleKernel m` is a closed subgroup of `G`. -/
theorem isClosed_moduleKernel (m : G →ₜ* ℝ≥0ˣ) : IsClosed (moduleKernel m : Set G) := by
  have heq : (moduleKernel m : Set G) = m ⁻¹' {1} := by
    ext g
    simp
  rw [heq]
  exact isClosed_singleton.preimage m.continuous

/-- The kernel of a module homomorphism is compact. -/
theorem isCompact_moduleKernel {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    IsCompact (moduleKernel m : Set G) := by
  have heq : (moduleKernel m : Set G) = m ⁻¹' {1} := by
    ext g
    simp
  rw [heq]
  exact hm.isProperMap.isCompact_preimage isCompact_singleton

/-- `IdelicZeta.moduleKernel m` is a compact space when `hm : IsModuleHom m`. -/
theorem compactSpace_moduleKernel {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    CompactSpace (moduleKernel m) :=
  isCompact_iff_compactSpace.mp (isCompact_moduleKernel hm)

/-- A modulated group `(G, m)` is `ℝ>0`-modulated when `m : G →ₜ* ℝ≥0ˣ` is surjective. -/
def IsRealModulated (m : G →ₜ* ℝ≥0ˣ) : Prop :=
  IsModuleHom m ∧ Function.Surjective m

/-- Definitional characterization of `IdelicZeta.IsRealModulated`. -/
theorem isRealModulated_iff (m : G →ₜ* ℝ≥0ˣ) :
    IsRealModulated m ↔ IsModuleHom m ∧ Function.Surjective m :=
  Iff.rfl

/-- A modulated group `(G, m)` is discretely modulated when the image of `m` equals `γ^ℤ` for
some `γ > 1` in `ℝ≥0ˣ`. -/
def IsDiscreteModulated (m : G →ₜ* ℝ≥0ˣ) : Prop :=
  IsModuleHom m ∧ ∃ γ : ℝ≥0ˣ, 1 < γ ∧ (m : G →* ℝ≥0ˣ).range = Subgroup.zpowers γ

/-- Definitional characterization of `IdelicZeta.IsDiscreteModulated`. -/
theorem isDiscreteModulated_iff (m : G →ₜ* ℝ≥0ˣ) :
    IsDiscreteModulated m ↔
      IsModuleHom m ∧ ∃ γ : ℝ≥0ˣ, 1 < γ ∧ (m : G →* ℝ≥0ˣ).range = Subgroup.zpowers γ :=
  Iff.rfl

/-- A real-modulated homomorphism is a module homomorphism. -/
theorem IsRealModulated.isModuleHom {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) :
    IsModuleHom m :=
  hr.1

/-- A real-modulated homomorphism is surjective onto `ℝ≥0ˣ`. -/
theorem IsRealModulated.surjective {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) :
    Function.Surjective m :=
  hr.2

/-- A discretely modulated homomorphism is a module homomorphism. -/
theorem IsDiscreteModulated.isModuleHom {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    IsModuleHom m :=
  hd.1

/-- The unique generator `γ > 1` of the value group `m(G) = γ^ℤ` of a discretely modulated
group. -/
def discreteBase {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) : ℝ≥0ˣ :=
  Classical.choose hd.2

/-- The discrete base `discreteBase hd` satisfies `1 < discreteBase hd`. -/
theorem one_lt_discreteBase {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    1 < discreteBase hd :=
  (Classical.choose_spec hd.2).1

/-- The real value of `discreteBase hd` is strictly greater than `1`. -/
theorem one_lt_coe_discreteBase {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    (1 : ℝ) < ((discreteBase hd : ℝ≥0) : ℝ) :=
  one_lt_discreteBase hd

/-- The logarithm of `discreteBase hd` is strictly positive. -/
theorem log_coe_discreteBase_pos {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    0 < Real.log ((discreteBase hd : ℝ≥0) : ℝ) :=
  Real.log_pos (one_lt_coe_discreteBase hd)

/-- The image subgroup of `m` equals `Subgroup.zpowers (discreteBase hd)`. -/
theorem range_eq_zpowers_discreteBase {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    (m : G →* ℝ≥0ˣ).range = Subgroup.zpowers (discreteBase hd) :=
  (Classical.choose_spec hd.2).2

/-- Uniqueness of the generator `γ > 1` with `m(G) = Subgroup.zpowers γ`. -/
theorem discreteBase_unique {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) {γ : ℝ≥0ˣ}
    (hγ : 1 < γ) (hr : (m : G →* ℝ≥0ˣ).range = Subgroup.zpowers γ) : γ = discreteBase hd := by
  set γ₀ := discreteBase hd
  have hγ₀ : 1 < γ₀ := one_lt_discreteBase hd
  have heq : Subgroup.zpowers γ = Subgroup.zpowers γ₀ := by
    rw [← hr, range_eq_zpowers_discreteBase hd]
  have hmem1 : γ ∈ Subgroup.zpowers γ₀ := heq ▸ Subgroup.mem_zpowers γ
  have hmem2 : γ₀ ∈ Subgroup.zpowers γ := heq.symm ▸ Subgroup.mem_zpowers γ₀
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hmem1
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hmem2
  have hpow : γ₀ ^ (a * b) = γ₀ ^ (1 : ℤ) := by
    rw [zpow_mul, ha, hb, zpow_one]
  have hab_int : a * b = 1 := zpow_inj_of_one_lt hγ₀ hpow
  have ha_pos : 0 < a := by
    have h1 : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
    rw [← ha, nnrealUnitsHomeomorphReal_zpow] at h1
    have hγ₀_pos : 0 < nnrealUnitsHomeomorphReal γ₀ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ₀
    exact Int.cast_pos (R := ℝ).mp (pos_of_mul_pos_left h1 hγ₀_pos.le)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab_int with ⟨rfl, _⟩ | ⟨ha_neg, _⟩
  · simpa using ha.symm
  · omega

/-- **Modulated Group Dichotomy**: every modulated group `(G, m)` is either `ℝ>0`-modulated
(`m` surjective onto `ℝ≥0ˣ`) or discretely modulated (`m(G) = γ^ℤ` for a unique `γ > 1`),
and the two cases are mutually exclusive. -/
theorem modulated_dichotomy {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Xor (IsRealModulated m) (IsDiscreteModulated m) := by
  let φ : ℝ≥0ˣ →* Multiplicative ℝ := nnrealUnitsEquivMultReal.toMonoidHom
  let H : AddSubgroup ℝ := ((m : G →* ℝ≥0ˣ).range.map φ).toAddSubgroup
  have hmem_H : ∀ r : ℝ, r ∈ H ↔ nnrealUnitsHomeomorphReal.symm r ∈ (m : G →* ℝ≥0ˣ).range := by
    intro r
    change Multiplicative.ofAdd r ∈ (m : G →* ℝ≥0ˣ).range.map φ ↔ _
    simp only [Subgroup.mem_map, φ]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have heq : nnrealUnitsHomeomorphReal x = r := by
        have hfx' : nnrealUnitsEquivMultReal x = Multiplicative.ofAdd r := hfx
        rw [nnrealUnitsEquivMultReal_apply] at hfx'
        exact (nnrealUnitsHomeomorphReal_apply x).trans (congrArg Multiplicative.toAdd hfx')
      rw [← heq, nnrealUnitsHomeomorphReal.symm_apply_apply]
      exact hx
    · intro hr
      refine ⟨nnrealUnitsHomeomorphReal.symm r, hr, ?_⟩
      apply Multiplicative.toAdd.injective
      change Real.log (((nnrealUnitsHomeomorphReal.symm r : ℝ≥0ˣ) : ℝ≥0) : ℝ) = r
      rw [coe_nnrealUnitsHomeomorphReal_symm_apply, Real.log_exp]
  rcases H.dense_or_isCyclic with hdense | hcyc
  · refine Or.inl ⟨⟨hm, fun y ↦ ?_⟩, ?_⟩
    · have hrange_dense : Dense (Set.range m) := by
        have hpre : nnrealUnitsHomeomorphReal ⁻¹' (H : Set ℝ) = Set.range m := by
          ext x
          simpa [Set.mem_preimage, hmem_H] using
            congrArg (· ∈ (m : G →* ℝ≥0ˣ).range) (nnrealUnitsHomeomorphReal.symm_apply_apply x)
        rw [← hpre]
        exact nnrealUnitsHomeomorphReal.isOpenQuotientMap.dense_preimage_iff.mpr hdense
      have huniv : Set.range m = Set.univ := by
        rw [← hm.isClosed_range.closure_eq, hrange_dense.closure_eq]
      change y ∈ Set.range m
      rw [huniv]
      trivial
    · rintro ⟨_, γ, hγ, hr⟩
      have hsub : (Set.univ : Set ℝ≥0ˣ) = (Subgroup.zpowers γ : Set ℝ≥0ˣ) := by
        ext x
        simp only [Set.mem_univ, SetLike.mem_coe, true_iff]
        have hx : x ∈ (m : G →* ℝ≥0ˣ).range := by
          obtain ⟨g, rfl⟩ := hm.isClosed_range.closure_eq ▸ (by
            have hrange_dense : Dense (Set.range m) := by
              have hpre : nnrealUnitsHomeomorphReal ⁻¹' (H : Set ℝ) = Set.range m := by
                ext z
                simpa [Set.mem_preimage, hmem_H] using
                  congrArg (· ∈ (m : G →* ℝ≥0ˣ).range)
                    (nnrealUnitsHomeomorphReal.symm_apply_apply z)
              rw [← hpre]
              exact nnrealUnitsHomeomorphReal.isOpenQuotientMap.dense_preimage_iff.mpr hdense
            rw [hrange_dense.closure_eq]
            exact Set.mem_univ x : x ∈ closure (Set.range m))
          exact ⟨g, rfl⟩
        rwa [hr] at hx
      let t : ℝ := nnrealUnitsHomeomorphReal γ / 2
      have hx : nnrealUnitsHomeomorphReal.symm t ∈ Subgroup.zpowers γ := by
        change nnrealUnitsHomeomorphReal.symm t ∈ (Subgroup.zpowers γ : Set ℝ≥0ˣ)
        rw [← hsub]
        trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hlog : (k : ℝ) * nnrealUnitsHomeomorphReal γ = nnrealUnitsHomeomorphReal γ / 2 := by
        have := congrArg nnrealUnitsHomeomorphReal hk
        rw [nnrealUnitsHomeomorphReal_zpow, nnrealUnitsHomeomorphReal.apply_symm_apply] at this
        exact this
      have hγ_pos : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
      have hk_half : (k : ℝ) = 1 / 2 := mul_right_cancel₀ hγ_pos.ne' (by linarith)
      have hk0 : 0 < k := Int.cast_pos (R := ℝ).mp (by linarith)
      have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).mp (by norm_num; linarith)
      omega
  · obtain ⟨α, hα⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hcyc
    have hα_ne : α ≠ 0 := by
      rintro rfl
      have hbot : H = ⊥ := by simpa using hα.symm
      obtain ⟨g, hg⟩ := hm.exists_one_lt
      have hmem : nnrealUnitsHomeomorphReal (m g) ∈ H := by
        rw [hmem_H, nnrealUnitsHomeomorphReal.symm_apply_apply]
        exact ⟨g, rfl⟩
      rw [hbot, AddSubgroup.mem_bot] at hmem
      have hpos : 0 < nnrealUnitsHomeomorphReal (m g) := nnrealUnitsHomeomorphReal_pos_iff.mpr hg
      linarith
    let α' : ℝ := |α|
    have hα'_pos : 0 < α' := abs_pos.mpr hα_ne
    have hα' : AddSubgroup.zmultiples α' = H := by
      rcases le_or_gt 0 α with h0 | h0
      · simpa [α', abs_of_nonneg h0] using hα
      · simpa [α', abs_of_neg h0, AddSubgroup.zmultiples_neg] using hα
    let γ : ℝ≥0ˣ := nnrealUnitsHomeomorphReal.symm α'
    have hγ_gt : 1 < γ := by
      rw [← nnrealUnitsHomeomorphReal_pos_iff]
      simpa [γ] using hα'_pos
    have hrange : (m : G →* ℝ≥0ˣ).range = Subgroup.zpowers γ := by
      ext x
      have hx_eq : x ∈ (m : G →* ℝ≥0ˣ).range ↔ nnrealUnitsHomeomorphReal x ∈ H := by
        simpa [hmem_H] using
          (congrArg (· ∈ (m : G →* ℝ≥0ˣ).range) (nnrealUnitsHomeomorphReal.symm_apply_apply x)).symm
      rw [hx_eq, ← hα', AddSubgroup.mem_zmultiples_iff, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, nnrealUnitsHomeomorphReal.injective ?_⟩
        rw [nnrealUnitsHomeomorphReal_zpow]
        simpa [γ, zsmul_eq_mul] using hk
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have := congrArg nnrealUnitsHomeomorphReal hk
        rw [nnrealUnitsHomeomorphReal_zpow] at this
        simpa [γ, zsmul_eq_mul] using this
    refine Or.inr ⟨⟨hm, γ, hγ_gt, hrange⟩, ?_⟩
    intro hr
    have hx_sub : nnrealUnitsHomeomorphReal.symm (α' / 2) ∈ (m : G →* ℝ≥0ˣ).range :=
      hr.surjective (nnrealUnitsHomeomorphReal.symm (α' / 2))
    rw [← hmem_H, ← hα', AddSubgroup.mem_zmultiples_iff] at hx_sub
    obtain ⟨k, hk⟩ := hx_sub
    have hk' : (k : ℝ) * α' = (1 / 2 : ℝ) * α' := by
      simpa [zsmul_eq_mul, div_eq_mul_inv, mul_comm] using hk
    have hk_half : (k : ℝ) = 1 / 2 := mul_right_cancel₀ hα'_pos.ne' hk'
    have hk0 : 0 < k := Int.cast_pos (R := ℝ).mp (by linarith)
    have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).mp (by norm_num; linarith)
    omega

section Quotients

private def moduleRangeHom {m : G →ₜ* ℝ≥0ˣ} : G →ₜ* (m : G →* ℝ≥0ˣ).range where
  toFun g := ⟨m g, ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one m)
  map_mul' x y := Subtype.ext (map_mul m x y)
  continuous_toFun := m.continuous.subtype_mk _

@[simp]
private theorem coe_moduleRangeHom {m : G →ₜ* ℝ≥0ˣ} (g : G) :
    (moduleRangeHom (m := m) g : ℝ≥0ˣ) = m g :=
  rfl

/-- Topological group isomorphism `(G ⧸ moduleKernel m) ≃ₜ* m.range` induced by a module
homomorphism `m : G →ₜ* ℝ≥0ˣ`. -/
def quotientModuleKernelEquivRange {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    (G ⧸ moduleKernel m) ≃ₜ* (m : G →* ℝ≥0ˣ).range :=
  have hmRange_closed : IsClosedMap (moduleRangeHom (m := m)) := by
    intro F hF
    have heq : (Subtype.val : (m : G →* ℝ≥0ˣ).range → ℝ≥0ˣ) ⁻¹' (m '' F) =
        moduleRangeHom (m := m) '' F := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image, coe_moduleRangeHom, Subtype.ext_iff]
    rw [← heq]
    exact (hm.isClosedMap F hF).preimage continuous_subtype_val
  have hmRange_surj : Function.Surjective (moduleRangeHom (m := m)) :=
    fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩
  have hmKer : (moduleKernel m).map (ContinuousMulEquiv.refl G).toMonoidHom =
      (moduleRangeHom (m := m) : G →* (m : G →* ℝ≥0ˣ).range).ker := by
    ext g
    simp [Subtype.ext_iff]
  ((ContinuousMulEquiv.refl G).quotientCongr (moduleKernel m)
    (moduleRangeHom (m := m) : G →* (m : G →* ℝ≥0ˣ).range).ker hmKer).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective
      (moduleRangeHom (m := m) : G →* (m : G →* ℝ≥0ˣ).range)
      (hmRange_closed.isStrictMap (moduleRangeHom (m := m)).continuous) hmRange_surj

/-- Evaluation of `IdelicZeta.quotientModuleKernelEquivRange` on coset classes. -/
@[simp]
theorem coe_quotientModuleKernelEquivRange_mk {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (g : G) :
    ((quotientModuleKernelEquivRange hm (g : G ⧸ moduleKernel m) :
      (m : G →* ℝ≥0ˣ).range) : ℝ≥0ˣ) = m g := by
  have h : quotientModuleKernelEquivRange hm (g : G ⧸ moduleKernel m) =
      moduleRangeHom (m := m) g := by
    rw [quotientModuleKernelEquivRange, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.refl_apply]
    exact ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk _ _ _ g
  exact congrArg (fun z : (m : G →* ℝ≥0ˣ).range ↦ (z : ℝ≥0ˣ)) h

/-- Inverse evaluation of `IdelicZeta.quotientModuleKernelEquivRange`. -/
@[simp]
theorem quotientModuleKernelEquivRange_symm_mk {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (g : G) :
    (quotientModuleKernelEquivRange hm).symm ⟨m g, ⟨g, rfl⟩⟩ = (g : G ⧸ moduleKernel m) := by
  refine (quotientModuleKernelEquivRange hm).injective ?_
  ext1
  simp

/-- In the `ℝ>0`-modulated case, `m : G →ₜ* ℝ≥0ˣ` is an open quotient map. -/
theorem isOpenQuotientMap_of_isRealModulated [ContinuousMul G] {m : G →ₜ* ℝ≥0ˣ}
    (hr : IsRealModulated m) : IsOpenQuotientMap m :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hr.isModuleHom.isClosedMap.isQuotientMap m.continuous hr.surjective)

/-- In the `ℝ>0`-modulated case, `(G ⧸ moduleKernel m) ≃ₜ* ℝ≥0ˣ`. -/
def quotientModuleKernelEquivReal {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) :
    (G ⧸ moduleKernel m) ≃ₜ* ℝ≥0ˣ :=
  let hker : (moduleKernel m).map (ContinuousMulEquiv.refl G).toMonoidHom =
      (m : G →* ℝ≥0ˣ).ker := by
    ext g
    simp
  ((ContinuousMulEquiv.refl G).quotientCongr (moduleKernel m)
    (m : G →* ℝ≥0ˣ).ker hker).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (m : G →* ℝ≥0ˣ)
      (hr.isModuleHom.isClosedMap.isStrictMap m.continuous) hr.surjective

/-- Evaluation of `IdelicZeta.quotientModuleKernelEquivReal` on coset classes. -/
@[simp]
theorem quotientModuleKernelEquivReal_mk {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) (g : G) :
    quotientModuleKernelEquivReal hr (g : G ⧸ moduleKernel m) = m g := by
  rw [quotientModuleKernelEquivReal, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.refl_apply,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Inverse evaluation of `IdelicZeta.quotientModuleKernelEquivReal` on `m g`. -/
@[simp]
theorem quotientModuleKernelEquivReal_symm_apply_coe {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    (g : G) :
    (quotientModuleKernelEquivReal hr).symm (m g) = (g : G ⧸ moduleKernel m) := by
  rw [← quotientModuleKernelEquivReal_mk hr g, ContinuousMulEquiv.symm_apply_apply]

/-- In the discretely modulated case, the image `(m : G →* ℝ≥0ˣ).range` has the discrete
topology. -/
theorem discreteTopology_range_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) : DiscreteTopology (m : G →* ℝ≥0ˣ).range := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  set γ := discreteBase hd
  have hγ : 1 < γ := one_lt_discreteBase hd
  let toReal : ℝ≥0ˣ → ℝ := fun x ↦ ((x : ℝ≥0) : ℝ)
  have hcont : Continuous toReal := NNReal.continuous_coe.comp Units.continuous_val
  refine ⟨toReal ⁻¹' Set.Ioo (toReal γ⁻¹) (toReal γ), isOpen_Ioo.preimage hcont, ?_⟩
  ext ⟨y, hy⟩
  have hy' : y ∈ Subgroup.zpowers γ := (range_eq_zpowers_discreteBase hd) ▸ hy
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy'
  simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff,
    OneMemClass.coe_one]
  change (toReal γ⁻¹ < toReal y ∧ toReal y < toReal γ) ↔ y = 1
  have hlt_iff : ∀ u v : ℝ≥0ˣ, toReal u < toReal v ↔ u < v := fun _ _ ↦ Iff.rfl
  rw [hlt_iff γ⁻¹ y, hlt_iff y γ]
  constructor
  · rintro ⟨hk1, hk2⟩
    have h1 := nnrealUnitsHomeomorphReal_lt_iff.mpr hk1
    have h2 := nnrealUnitsHomeomorphReal_lt_iff.mpr hk2
    rw [← hk, nnrealUnitsHomeomorphReal_inv, nnrealUnitsHomeomorphReal_zpow] at h1
    rw [← hk, nnrealUnitsHomeomorphReal_zpow] at h2
    have hγ_pos : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
    have hk_gt : (-1 : ℝ) < (k : ℝ) :=
      lt_of_mul_lt_mul_right (by simpa using h1) hγ_pos.le
    have hk_lt : (k : ℝ) < (1 : ℝ) :=
      lt_of_mul_lt_mul_right (by simpa using h2) hγ_pos.le
    have hk0 : k = 0 := by
      have hki1 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by simpa using hk_gt)
      have hki2 : k < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by simpa using hk_lt)
      omega
    rw [← hk, hk0, zpow_zero]
  · intro hy1
    subst hy1
    refine ⟨?_, hγ⟩
    change toReal γ⁻¹ < toReal 1
    simp only [toReal, Units.val_inv_eq_inv_val, NNReal.coe_inv, Units.val_one, NNReal.coe_one]
    exact inv_lt_one_of_one_lt₀ (one_lt_coe_discreteBase hd)

/-- In the discretely modulated case, the kernel `IdelicZeta.moduleKernel m` is open (and
compact). -/
theorem isOpen_moduleKernel_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) : IsOpen (moduleKernel m : Set G) := by
  have hd_top := discreteTopology_range_of_isDiscreteModulated hd
  let mRange : G →ₜ* (m : G →* ℝ≥0ˣ).range :=
    { toFun := fun g ↦ ⟨m g, ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one m)
      map_mul' := fun x y ↦ Subtype.ext (map_mul m x y)
      continuous_toFun := m.continuous.subtype_mk _ }
  have heq : (moduleKernel m : Set G) = mRange ⁻¹' {1} := by
    ext g
    simp [mRange, Subtype.ext_iff]
  rw [heq]
  exact (@isOpen_discrete _ _ hd_top {1}).preimage mRange.continuous

private theorem mem_zpowers_discreteBase {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    (y : (m : G →* ℝ≥0ˣ).range) : (y : ℝ≥0ˣ) ∈ Subgroup.zpowers (discreteBase hd) :=
  Eq.mp (congrArg ((y : ℝ≥0ˣ) ∈ ·) (range_eq_zpowers_discreteBase hd)) y.2

private noncomputable def discreteExponent {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    (y : (m : G →* ℝ≥0ˣ).range) : ℤ :=
  Classical.choose (Subgroup.mem_zpowers_iff.mp (mem_zpowers_discreteBase hd y))

private theorem discreteBase_zpow_discreteExponent {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    (y : (m : G →* ℝ≥0ˣ).range) : discreteBase hd ^ discreteExponent hd y = y :=
  Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (mem_zpowers_discreteBase hd y))

/-- Topological group isomorphism `(G ⧸ moduleKernel m) ≃ₜ* Multiplicative ℤ` in the discretely
modulated case, sending `[g]` to the exponent `k` with `m g = (discreteBase hd) ^ k`. -/
def quotientModuleKernelEquivInt {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    (G ⧸ moduleKernel m) ≃ₜ* Multiplicative ℤ :=
  let _ := discreteTopology_range_of_isDiscreteModulated hd
  let isoZ : Multiplicative ℤ ≃ₜ* (m : G →* ℝ≥0ˣ).range :=
    { toFun := fun z ↦ ⟨discreteBase hd ^ z.toAdd,
        Eq.mp (congrArg (discreteBase hd ^ z.toAdd ∈ ·)
          (range_eq_zpowers_discreteBase hd).symm) (Subgroup.mem_zpowers_iff.mpr ⟨z.toAdd, rfl⟩)⟩
      invFun := fun y ↦ Multiplicative.ofAdd (discreteExponent hd y)
      left_inv := fun z ↦ by
        apply Multiplicative.toAdd.injective
        set y : (m : G →* ℝ≥0ˣ).range := ⟨discreteBase hd ^ z.toAdd,
          Eq.mp (congrArg (discreteBase hd ^ z.toAdd ∈ ·)
            (range_eq_zpowers_discreteBase hd).symm)
            (Subgroup.mem_zpowers_iff.mpr ⟨z.toAdd, rfl⟩)⟩
        exact zpow_inj_of_one_lt (one_lt_discreteBase hd) (discreteBase_zpow_discreteExponent hd y)
      right_inv := fun y ↦ Subtype.ext (discreteBase_zpow_discreteExponent hd y)
      map_mul' := fun x y ↦ Subtype.ext <| by simp [zpow_add]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  (quotientModuleKernelEquivRange hd.isModuleHom).trans isoZ.symm

/-- For a discretely modulated group, `m g` equals `(discreteBase hd) ^ k` where `k` is the
integer assigned to `[g]` by `IdelicZeta.quotientModuleKernelEquivInt hd`. -/
@[simp]
theorem discreteBase_zpow_toAdd_quotientModuleKernelEquivInt_mk {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) (g : G) :
    discreteBase hd ^ (quotientModuleKernelEquivInt hd (g : G ⧸ moduleKernel m)).toAdd = m g := by
  unfold quotientModuleKernelEquivInt
  set y : (m : G →* ℝ≥0ˣ).range :=
    quotientModuleKernelEquivRange hd.isModuleHom (g : G ⧸ moduleKernel m)
  have hy : (y : ℝ≥0ˣ) = m g := coe_quotientModuleKernelEquivRange_mk hd.isModuleHom g
  have hspec := discreteBase_zpow_discreteExponent hd y
  exact hspec.trans hy

/-- Characterization of `IdelicZeta.quotientModuleKernelEquivInt` when
`m g = (discreteBase hd) ^ k`. -/
theorem quotientModuleKernelEquivInt_mk_of_eq_zpow {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g : G} {k : ℤ} (hg : m g = discreteBase hd ^ k) :
    quotientModuleKernelEquivInt hd (g : G ⧸ moduleKernel m) = Multiplicative.ofAdd k := by
  apply Multiplicative.toAdd.injective
  exact zpow_inj_of_one_lt (one_lt_discreteBase hd)
    ((discreteBase_zpow_toAdd_quotientModuleKernelEquivInt_mk hd g).trans hg)

/-- In the discretely modulated case, the discrete exponent homomorphism `G →ₜ* Multiplicative ℤ`
mapping `g` to `k` with `m g = (discreteBase hd) ^ k`. -/
def discreteValuationHom {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    G →ₜ* Multiplicative ℤ where
  toMonoidHom := (quotientModuleKernelEquivInt hd).toMulEquiv.toMonoidHom.comp
    (QuotientGroup.mk' (moduleKernel m))
  continuous_toFun := (quotientModuleKernelEquivInt hd).continuous.comp continuous_quot_mk

/-- Evaluating `IdelicZeta.discreteValuationHom` passes through
`IdelicZeta.quotientModuleKernelEquivInt`. -/
@[simp]
theorem discreteValuationHom_apply {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) (g : G) :
    discreteValuationHom hd g = quotientModuleKernelEquivInt hd (g : G ⧸ moduleKernel m) := by
  unfold discreteValuationHom
  rfl

/-- Evaluation of `IdelicZeta.discreteValuationHom` satisfies
`(discreteBase hd) ^ (discreteValuationHom hd g).toAdd = m g`. -/
theorem discreteBase_zpow_discreteValuationHom {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m)
    (g : G) : discreteBase hd ^ (discreteValuationHom hd g).toAdd = m g := by
  rw [discreteValuationHom_apply]
  exact discreteBase_zpow_toAdd_quotientModuleKernelEquivInt_mk hd g

/-- Kernel of `IdelicZeta.discreteValuationHom` is `IdelicZeta.moduleKernel m`. -/
@[simp]
theorem ker_discreteValuationHom {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) :
    (discreteValuationHom hd : G →* Multiplicative ℤ).ker = moduleKernel m := by
  ext g
  simp only [MonoidHom.mem_ker, mem_moduleKernel_iff]
  change discreteValuationHom hd g = 1 ↔ m g = 1
  constructor
  · intro hg
    have hpow := discreteBase_zpow_discreteValuationHom hd g
    rw [hg, toAdd_one, zpow_zero] at hpow
    exact hpow.symm
  · intro hm1
    have hpow : discreteBase hd ^ (discreteValuationHom hd g).toAdd = discreteBase hd ^ (0 : ℤ) :=
      by simp [hm1]
    exact Multiplicative.toAdd.injective (by
      simpa using zpow_inj_of_one_lt (one_lt_discreteBase hd) hpow)

/-- Characterization of when `IdelicZeta.discreteValuationHom hd g = 1`. -/
theorem discreteValuationHom_eq_one_iff {m : G →ₜ* ℝ≥0ˣ} (hd : IsDiscreteModulated m) (g : G) :
    discreteValuationHom hd g = 1 ↔ g ∈ moduleKernel m := by
  have h : (discreteValuationHom hd : G →* Multiplicative ℤ) g = 1 ↔ g ∈ moduleKernel m := by
    rw [← MonoidHom.mem_ker, ker_discreteValuationHom hd]
  exact h

end Quotients

end ModulatedGroups

section DiscreteSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In the discretely modulated case, any choice of `g₀ : G` with `m g₀ = discreteBase hd` splits
`G` topologically and algebraically as `moduleKernel m × Multiplicative ℤ`. -/
def groupEquivProdIntOfIsDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd) :
    G ≃ₜ* moduleKernel m × Multiplicative ℤ :=
  let sec : Multiplicative ℤ →ₜ* G :=
    { toFun := fun n ↦ g₀ ^ n.toAdd
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [zpow_add]
      continuous_toFun := continuous_of_discreteTopology }
  have hsec : Function.RightInverse sec (discreteValuationHom hd) := by
    intro n
    apply Multiplicative.toAdd.injective
    have hpow : discreteBase hd ^ (discreteValuationHom hd (sec n)).toAdd =
        discreteBase hd ^ n.toAdd := by
      rw [discreteBase_zpow_discreteValuationHom]
      simp [sec, map_zpow, hg₀]
    exact zpow_inj_of_one_lt (one_lt_discreteBase hd) hpow
  let f : G →ₜ* Multiplicative ℤ := discreteValuationHom hd
  have hN (g : G) : g ∈ moduleKernel m ↔ f g = 1 :=
    (discreteValuationHom_eq_one_iff hd g).symm
  ContinuousMulEquiv.kerProdOfRightInverse (G := G) (H := Multiplicative ℤ) f sec hsec hN

/-- First component of `IdelicZeta.groupEquivProdIntOfIsDiscreteModulated`. -/
@[simp]
theorem coe_groupEquivProdIntOfIsDiscreteModulated_fst {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (g : G) :
    ((groupEquivProdIntOfIsDiscreteModulated hd hg₀ g).1 : G) =
      g * (g₀ ^ (discreteValuationHom hd g).toAdd)⁻¹ := by
  rw [groupEquivProdIntOfIsDiscreteModulated]
  exact ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

/-- Second component of `IdelicZeta.groupEquivProdIntOfIsDiscreteModulated`. -/
@[simp]
theorem groupEquivProdIntOfIsDiscreteModulated_snd {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd) (g : G) :
    (groupEquivProdIntOfIsDiscreteModulated hd hg₀ g).2 = discreteValuationHom hd g := by
  rw [groupEquivProdIntOfIsDiscreteModulated]
  exact ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

/-- Inverse evaluation of `IdelicZeta.groupEquivProdIntOfIsDiscreteModulated`. -/
@[simp]
theorem groupEquivProdIntOfIsDiscreteModulated_symm_apply {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {g₀ : G} (hg₀ : m g₀ = discreteBase hd)
    (p : moduleKernel m × Multiplicative ℤ) :
    (groupEquivProdIntOfIsDiscreteModulated hd hg₀).symm p = (p.1 : G) * g₀ ^ p.2.toAdd := by
  rw [groupEquivProdIntOfIsDiscreteModulated]
  exact ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- Existence of a continuous product splitting `G ≃ₜ* moduleKernel m × Multiplicative ℤ` for
every discretely modulated topological group. -/
theorem exists_equivProdInt_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) :
    Nonempty (G ≃ₜ* moduleKernel m × Multiplicative ℤ) := by
  have hmem : discreteBase hd ∈ (m : G →* ℝ≥0ˣ).range := by
    rw [range_eq_zpowers_discreteBase hd]
    exact Subgroup.mem_zpowers (discreteBase hd)
  obtain ⟨g₀, hg₀⟩ := hmem
  exact ⟨groupEquivProdIntOfIsDiscreteModulated hd hg₀⟩

end DiscreteSplitting

end IdelicZeta
