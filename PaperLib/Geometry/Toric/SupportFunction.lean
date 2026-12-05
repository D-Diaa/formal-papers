module

public import PaperLib.Geometry.Toric.WeilDivisor
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine
public import TauCeti.Geometry.Toric.Delzant.Basic

import PaperLib.Geometry.Toric.CartierDivisor
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Cone.Dual
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Integral Support Functions, Divisorial Polyhedra, and Convexity Criteria on Toric Fans

For a finite fan `Φ` in an integral lattice `i : N →+ V` (`TauCeti.Toric.Fan i`), Cartier divisors
correspond to piecewise-linear integral support functions on `Φ.support`, while global sections
correspond to lattice points in a dual polyhedron cut out by primitive ray generators:

- **Support functions & polyhedra**: `SupportFun`, `maxCones`, `SupportFun.eval`,
  convexity predicates, `divisorGlobalSections`, `continuousCharacter`, and `divisorPolyhedron`.
- **Cartier–support isomorphism**: `cartierEquivSupportFunction` and principal translation rules.
- **Convexity, compactness & vertices**: `IsComplete.iUnion_maxCones_eq_univ`, `maxConeCharacter`,
  `isUpperConvex_iff_isCharUpperConvex`, `isCompact_divisorPolyhedron`, minima, and vertices.
- **Projective line**: `p1PosRay`, `p1NegRay`, `p1DegreeHom`, class/Picard isomorphisms to `ℤ`,
  degree criteria for upper convexity, and section counts of `d • D_-`.

## Main declarations

- `TauCeti.Toric.Fan.SupportFun`, `TauCeti.Toric.Fan.maxCones`,
  `TauCeti.Toric.Fan.SupportFun.eval`, `TauCeti.Toric.Fan.SupportFun.IsUpperConvex`,
  `TauCeti.Toric.Fan.SupportFun.IsCharUpperConvex`, `TauCeti.Toric.continuousCharacter`,
  `TauCeti.Toric.Fan.SupportFun.IsStrictlyUpperConvex`, `TauCeti.Toric.Fan.divisorPolyhedron`,
  `TauCeti.Toric.Fan.divisorGlobalSections`, `TauCeti.Toric.Fan.cartierEquivSupportFunction`,
  `TauCeti.Toric.Fan.divisorGlobalSections_add_characterDivisorHom`,
  `TauCeti.Toric.Fan.divisorPolyhedron_add_characterDivisorHom`.
- `TauCeti.Toric.Fan.IsComplete.iUnion_maxCones_eq_univ`,
  `TauCeti.Toric.Fan.isCompact_divisorPolyhedron`,
  `TauCeti.Toric.Fan.SupportFun.maxConeCharacter`,
  `TauCeti.Toric.Fan.SupportFun.isUpperConvex_iff_isCharUpperConvex`,
  `TauCeti.Toric.Fan.isLeast_image_divisorPolyhedron_of_isUpperConvex`,
  `TauCeti.Toric.Fan.isLeast_image_divisorGlobalSections_of_isUpperConvex`,
  `TauCeti.Toric.Fan.SupportFun.maxConeCharacter_injective_of_isStrictlyUpperConvex`,
  `TauCeti.Toric.Fan.SupportFun.IsStrictlyUpperConvex.mem_extremePoints_divisorPolyhedron`.
- `TauCeti.Toric.Fan.p1PosRay`, `TauCeti.Toric.Fan.p1NegRay`, `TauCeti.Toric.Fan.p1DegreeHom`,
  `TauCeti.Toric.Fan.p1ClassGroupEquivInt`, `TauCeti.Toric.Fan.p1PicardGroupEquivInt`,
  `TauCeti.Toric.Fan.isUpperConvex_projectiveLineFan_iff`,
  `TauCeti.Toric.Fan.isStrictlyUpperConvex_projectiveLineFan_iff`,
  `TauCeti.Toric.Fan.ncard_divisorGlobalSections_p1NegRay`,
  `TauCeti.Toric.Fan.divisorGlobalSections_p1NegRay_eq_empty_of_neg`.
-/

public section
open scoped Pointwise
namespace TauCeti.Toric
section ContinuousCharacter
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
/-- The continuous real-linear extension `ℓ_m ∈ V*` (`StrongDual ℝ V`) of `m : N →+ ℤ`. -/
noncomputable def continuousCharacter (hi : IsIntegralLattice i) (m : N →+ ℤ) : StrongDual ℝ V :=
  let _ := hi.finiteDimensional; (hi.realCharacter m).toContinuousLinearMap

/-- Definitional unfolding of `continuousCharacter` via `realCharacter.toContinuousLinearMap`. -/
theorem continuousCharacter_def (hi : IsIntegralLattice i) (m : N →+ ℤ) : continuousCharacter hi m =
    (let _ := hi.finiteDimensional; (hi.realCharacter m).toContinuousLinearMap) := (rfl)

/-- Evaluating `continuousCharacter hi m` at `v` agrees with `hi.realCharacter m v`. -/
@[simp, grind =] theorem continuousCharacter_apply (hi : IsIntegralLattice i) (m : N →+ ℤ) (v : V) :
    continuousCharacter hi m v = hi.realCharacter m v := (rfl)

/-- The zero integral character extends to the zero continuous linear functional. -/
@[simp] theorem continuousCharacter_zero (hi : IsIntegralLattice i) :
    continuousCharacter hi 0 = 0 := by ext v; simp

/-- `continuousCharacter` preserves addition of integral characters. -/
@[simp] theorem continuousCharacter_add (hi : IsIntegralLattice i) (m₁ m₂ : N →+ ℤ) :
    continuousCharacter hi (m₁ + m₂) = continuousCharacter hi m₁ + continuousCharacter hi m₂ := by
  ext v; simp

/-- `continuousCharacter` preserves negation of integral characters. -/
@[simp] theorem continuousCharacter_neg (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    continuousCharacter hi (-m) = -continuousCharacter hi m := by ext v; simp

/-- `continuousCharacter` preserves subtraction of integral characters. -/
@[simp] theorem continuousCharacter_sub (hi : IsIntegralLattice i) (m₁ m₂ : N →+ ℤ) :
    continuousCharacter hi (m₁ - m₂) = continuousCharacter hi m₁ - continuousCharacter hi m₂ := by
  ext v; simp

/-- Continuous real extension of integral characters is injective. -/
theorem continuousCharacter_injective (hi : IsIntegralLattice i) :
    Function.Injective (continuousCharacter hi) := fun _ _ h ↦
  hi.realCharacter_injective (LinearMap.ext fun v ↦ DFunLike.congr_fun h v)
end ContinuousCharacter

namespace Fan
/-! ### 1. Integral support functions, upper convexity, and global sections -/
section SupportFunctionAlgebraic
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
/-- An *integral support function* on `Φ` agrees on each `σ ∈ Φ.cones` with `realCharacter m`. -/
structure SupportFun (Φ : Fan i) where
  /-- Underlying function on the fan support `Φ.support`. -/
  toFun : Φ.support → ℝ
  /-- Cone-wise representation by an integral character. -/
  exists_character' : ∀ σ (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
    ∀ x (hx : x ∈ σ), toFun ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x
namespace SupportFun
/-- `SupportFun`s coerce injectively to functions `Φ.support → ℝ`. -/
instance instFunLike (Φ : Fan i) : FunLike Φ.SupportFun Φ.support ℝ :=
  ⟨SupportFun.toFun, fun φ ψ h ↦ by cases φ; cases ψ; congr⟩

/-- Coercion of an integral support function to `Φ.support → ℝ`. -/
instance instCoeFun (Φ : Fan i) : CoeFun Φ.SupportFun (fun _ ↦ Φ.support → ℝ) := ⟨DFunLike.coe⟩

/-- The underlying `toFun` field of an integral support function equals its coercion. -/
@[simp] theorem toFun_eq_coe {Φ : Fan i} (φ : Φ.SupportFun) : φ.toFun = ⇑φ := (rfl)

/-- Coercing `SupportFun.mk f hf` back to `Φ.support → ℝ` recovers `f`. -/
@[simp] theorem coe_mk {Φ : Fan i} (f : Φ.support → ℝ) (hf : ∀ σ (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
    ∀ x (hx : x ∈ σ), f ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) :
    ⇑(SupportFun.mk (Φ := Φ) f hf) = f := (rfl)

/-- Two integral support functions are equal iff they agree at every point of `Φ.support`. -/
@[ext] protected theorem ext {Φ : Fan i} {φ ψ : Φ.SupportFun} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- On each `σ ∈ Φ.cones`, `φ` agrees with `realCharacter m` for some `m : N →+ ℤ`. -/
theorem exists_character {Φ : Fan i} (φ : Φ.SupportFun) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) : ∃ m : N →+ ℤ, ∀ x (hx : x ∈ σ),
      φ ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x := φ.exists_character' σ hσ

/-- Zero integral support function on `Φ`. -/
instance instZero (Φ : Fan i) : Zero Φ.SupportFun := ⟨⟨0, fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise sum of two integral support functions on `Φ`. -/
instance instAdd (Φ : Fan i) : Add Φ.SupportFun := ⟨fun φ ψ ↦ ⟨φ + ψ, fun _ hσ ↦
  let ⟨m₁, hm₁⟩ := φ.exists_character hσ; let ⟨m₂, hm₂⟩ := ψ.exists_character hσ
  ⟨m₁ + m₂, fun x hx ↦ by simp [hm₁ x hx, hm₂ x hx]⟩⟩⟩

/-- Pointwise negation of an integral support function on `Φ`. -/
instance instNeg (Φ : Fan i) : Neg Φ.SupportFun := ⟨fun φ ↦ ⟨-φ, fun _ hσ ↦
  let ⟨m, hm⟩ := φ.exists_character hσ; ⟨-m, fun x hx ↦ by simp [hm x hx]⟩⟩⟩

/-- Pointwise difference of two integral support functions on `Φ`. -/
instance instSub (Φ : Fan i) : Sub Φ.SupportFun := ⟨fun φ ψ ↦ ⟨φ - ψ, fun _ hσ ↦
  let ⟨m₁, hm₁⟩ := φ.exists_character hσ; let ⟨m₂, hm₂⟩ := ψ.exists_character hσ
  ⟨m₁ - m₂, fun x hx ↦ by simp [hm₁ x hx, hm₂ x hx]⟩⟩⟩

/-- Pointwise natural-number scalar multiple of an integral support function on `Φ`. -/
instance instSMulNat (Φ : Fan i) : SMul ℕ Φ.SupportFun := ⟨fun k φ ↦ ⟨k • ⇑φ, fun _ hσ ↦
  let ⟨m, hm⟩ := φ.exists_character hσ; ⟨k • m, fun x hx ↦ by simp [hm x hx]⟩⟩⟩

/-- Pointwise integer scalar multiple of an integral support function on `Φ`. -/
instance instSMulInt (Φ : Fan i) : SMul ℤ Φ.SupportFun := ⟨fun k φ ↦ ⟨k • ⇑φ, fun _ hσ ↦
  let ⟨m, hm⟩ := φ.exists_character hσ; ⟨k • m, fun x hx ↦ by simp [hm x hx]⟩⟩⟩

/-- Evaluating the zero support function at `x : Φ.support` yields `0`. -/
@[simp, grind =] theorem zero_apply {Φ : Fan i} (x : Φ.support) :
    (0 : Φ.SupportFun) x = 0 := (rfl)

/-- Pointwise evaluation of a sum of integral support functions. -/
@[simp, grind =] theorem add_apply {Φ : Fan i} (φ ψ : Φ.SupportFun) (x : Φ.support) :
    (φ + ψ) x = φ x + ψ x := (rfl)

/-- Pointwise evaluation of the negation of an integral support function. -/
@[simp, grind =] theorem neg_apply {Φ : Fan i} (φ : Φ.SupportFun) (x : Φ.support) :
    (-φ) x = -φ x := (rfl)

/-- Pointwise evaluation of the difference of two integral support functions. -/
@[simp, grind =] theorem sub_apply {Φ : Fan i} (φ ψ : Φ.SupportFun) (x : Φ.support) :
    (φ - ψ) x = φ x - ψ x := (rfl)

/-- Pointwise evaluation of a natural-number multiple of an integral support function. -/
@[simp, grind =] theorem nsmul_apply {Φ : Fan i} (k : ℕ) (φ : Φ.SupportFun) (x : Φ.support) :
    (k • φ) x = k • φ x := (rfl)

/-- Pointwise evaluation of an integer multiple of an integral support function. -/
@[simp, grind =] theorem zsmul_apply {Φ : Fan i} (k : ℤ) (φ : Φ.SupportFun) (x : Φ.support) :
    (k • φ) x = k • φ x := (rfl)

/-- Integral support functions on `Φ` form an additive commutative group. -/
instance instAddCommGroup (Φ : Fan i) : AddCommGroup Φ.SupportFun :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The support of a fan is closed under nonnegative real scaling. -/
theorem smul_mem_support_of_nonneg {Φ : Fan i} {c : ℝ} (hc : 0 ≤ c) {x : V} (hx : x ∈ Φ.support) :
    c • x ∈ Φ.support :=
  let ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx; Φ.subset_support hσ (σ.smul_mem hc hxσ)

/-- Positive homogeneity of an integral support function along nonnegative real scaling. -/
theorem smul_apply_of_nonneg {Φ : Fan i} (φ : Φ.SupportFun) {c : ℝ} (hc : 0 ≤ c) {x : V}
    (hx : x ∈ Φ.support) : φ ⟨c • x, smul_mem_support_of_nonneg hc hx⟩ = c * φ ⟨x, hx⟩ := by
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx; obtain ⟨m, hm⟩ := φ.exists_character hσ
  rw [hm (c • x) (σ.smul_mem hc hxσ), map_smul, smul_eq_mul, hm x hxσ]

/-- Every integral support function vanishes at `0` whenever `0 ∈ Φ.support`. -/
@[simp] theorem apply_zero {Φ : Fan i} (φ : Φ.SupportFun) (h0 : (0 : V) ∈ Φ.support) :
    φ ⟨0, h0⟩ = 0 := by simpa using φ.smul_apply_of_nonneg (le_refl (0 : ℝ)) h0
end SupportFun
/-- The set `Φ_max` of full-dimensional cones of `Φ` (`Submodule.span ℝ σ = ⊤`). -/
def maxCones (Φ : Fan i) : Set (PointedCone ℝ V) := {σ ∈ Φ.cones | Submodule.span ℝ (σ : Set V) = ⊤}

/-- Definitional unfolding of `Fan.maxCones`. -/
theorem maxCones_def (Φ : Fan i) :
    Φ.maxCones = {σ ∈ Φ.cones | Submodule.span ℝ (σ : Set V) = ⊤} := (rfl)

/-- A cone lies in `Φ.maxCones` iff it belongs to `Φ.cones` and spans `V`. -/
@[simp, grind =] theorem mem_maxCones {Φ : Fan i} {σ : PointedCone ℝ V} :
    σ ∈ Φ.maxCones ↔ σ ∈ Φ.cones ∧ Submodule.span ℝ (σ : Set V) = ⊤ := (Iff.rfl)
namespace SupportFun
/-- Total evaluation `V → ℝ` of an integral support function on a complete fan `Φ`. -/
def eval {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) (v : V) : ℝ :=
  φ ⟨v, hΦ.mem_support v⟩

/-- Definitional unfolding of `SupportFun.eval` via evaluation on `Φ.support`. -/
theorem eval_def {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) (v : V) :
    φ.eval hΦ v = φ ⟨v, hΦ.mem_support v⟩ := (rfl)

/-- Total evaluation `φ.eval hΦ` at `x.1` agrees with `φ x` for `x : Φ.support`. -/
@[simp, grind =] theorem eval_coe {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun)
    (x : Φ.support) : φ.eval hΦ x.1 = φ x := (rfl)

/-- Total evaluation of the zero support function is identically `0`. -/
@[simp, grind =] theorem eval_zero_fun {Φ : Fan i} (hΦ : Φ.IsComplete) (v : V) :
    (0 : Φ.SupportFun).eval hΦ v = 0 := (rfl)

/-- Total evaluation of a sum of support functions is the sum of their evaluations. -/
@[simp, grind =] theorem eval_add {Φ : Fan i} (hΦ : Φ.IsComplete) (φ ψ : Φ.SupportFun)
    (v : V) : (φ + ψ).eval hΦ v = φ.eval hΦ v + ψ.eval hΦ v := (rfl)

/-- Total evaluation of `-φ` is the negation of the total evaluation of `φ`. -/
@[simp, grind =] theorem eval_neg {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) (v : V) :
    (-φ).eval hΦ v = -φ.eval hΦ v := (rfl)

/-- Total evaluation of a difference of support functions is the difference of evaluations. -/
@[simp, grind =] theorem eval_sub {Φ : Fan i} (hΦ : Φ.IsComplete) (φ ψ : Φ.SupportFun)
    (v : V) : (φ - ψ).eval hΦ v = φ.eval hΦ v - ψ.eval hΦ v := (rfl)

/-- Total evaluation commutes with integer scalar multiplication of support functions. -/
@[simp, grind =] theorem eval_zsmul {Φ : Fan i} (hΦ : Φ.IsComplete) (k : ℤ)
    (φ : Φ.SupportFun) (v : V) : (k • φ).eval hΦ v = k • φ.eval hΦ v := (rfl)

/-- Total evaluation of any integral support function vanishes at `0 : V`. -/
@[simp] theorem eval_at_zero {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) :
    φ.eval hΦ 0 = 0 := φ.apply_zero (hΦ.mem_support 0)

/-- Positive homogeneity of `SupportFun.eval` on a complete fan. -/
theorem eval_smul_of_nonneg {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) {c : ℝ}
    (hc : 0 ≤ c) (v : V) : φ.eval hΦ (c • v) = c * φ.eval hΦ v :=
  φ.smul_apply_of_nonneg hc (hΦ.mem_support v)

/-- Two support functions on a complete fan agree iff their total evaluations agree on `V`. -/
theorem ext_eval {Φ : Fan i} (hΦ : Φ.IsComplete) {φ ψ : Φ.SupportFun}
    (h : ∀ v : V, φ.eval hΦ v = ψ.eval hΦ v) : φ = ψ := SupportFun.ext fun x ↦ h x.1

/-- `φ` is *upper convex* (superadditive) when `φ(v) + φ(w) ≤ φ(v + w)` for all `v, w : V`. -/
def IsUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) : Prop :=
  ∀ v w : V, φ.eval hΦ v + φ.eval hΦ w ≤ φ.eval hΦ (v + w)

/-- Unfolding characterization of `SupportFun.IsUpperConvex`. -/
@[grind =] theorem isUpperConvex_iff {Φ : Fan i} {hΦ : Φ.IsComplete} {φ : Φ.SupportFun} :
    φ.IsUpperConvex hΦ ↔ ∀ v w : V, φ.eval hΦ v + φ.eval hΦ w ≤ φ.eval hΦ (v + w) := (Iff.rfl)

/-- `φ` is *character upper convex* when characters on `Φ.maxCones` majorize `φ` on `V`. -/
def IsCharUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) : Prop :=
  ∀ σ ∈ Φ.maxCones, ∀ m : N →+ ℤ, (∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v) →
    ∀ v : V, φ.eval hΦ v ≤ Φ.lattice.realCharacter m v

/-- Unfolding characterization of `SupportFun.IsCharUpperConvex`. -/
@[grind =] theorem isCharUpperConvex_iff {Φ : Fan i} {hΦ : Φ.IsComplete}
    {φ : Φ.SupportFun} : φ.IsCharUpperConvex hΦ ↔ ∀ σ ∈ Φ.maxCones, ∀ m : N →+ ℤ,
      (∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v) →
        ∀ v : V, φ.eval hΦ v ≤ Φ.lattice.realCharacter m v := (Iff.rfl)

/-- `φ` is *strictly upper convex* across `Φ.maxCones` when upper convex and characters on
`σ ∈ Φ.maxCones` strictly dominate `φ` outside `σ`. -/
def IsStrictlyUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun) : Prop :=
  φ.IsUpperConvex hΦ ∧ ∀ σ ∈ Φ.maxCones, ∀ m : N →+ ℤ,
    (∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v) →
      ∀ v ∉ σ, φ.eval hΦ v < Φ.lattice.realCharacter m v

/-- Unfolding characterization of `SupportFun.IsStrictlyUpperConvex`. -/
@[grind =] theorem isStrictlyUpperConvex_iff {Φ : Fan i} {hΦ : Φ.IsComplete}
    {φ : Φ.SupportFun} : φ.IsStrictlyUpperConvex hΦ ↔
      (∀ v w : V, φ.eval hΦ v + φ.eval hΦ w ≤ φ.eval hΦ (v + w)) ∧
        ∀ σ ∈ Φ.maxCones, ∀ m : N →+ ℤ, (∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v) →
          ∀ v ∉ σ, φ.eval hΦ v < Φ.lattice.realCharacter m v := (Iff.rfl)

/-- Strict upper convexity implies upper convexity. -/
theorem IsStrictlyUpperConvex.isUpperConvex {Φ : Fan i} {hΦ : Φ.IsComplete} {φ : Φ.SupportFun}
    (h : φ.IsStrictlyUpperConvex hΦ) : φ.IsUpperConvex hΦ := h.1
end SupportFun
/-- The lattice global-section set `Γ_M(D) = {m : N →+ ℤ | div(χ^m) + D ≥ 0}` of `D`. -/
def divisorGlobalSections (Φ : Fan i) (D : Φ.ToricWeilDivisor) : Set (N →+ ℤ) :=
  {m | Φ.IsEffectiveWeilDivisor (Φ.characterDivisorHom m + D)}

/-- Definitional unfolding of `Fan.divisorGlobalSections`. -/
theorem divisorGlobalSections_def (Φ : Fan i) (D : Φ.ToricWeilDivisor) : Φ.divisorGlobalSections D =
    {m | Φ.IsEffectiveWeilDivisor (Φ.characterDivisorHom m + D)} := (rfl)

/-- `m ∈ Γ_M(D)` iff `-D ρ ≤ m (u_ρ)` for every ray `ρ : Φ.Ray`. -/
@[simp, grind =] theorem mem_divisorGlobalSections {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    {m : N →+ ℤ} : m ∈ Φ.divisorGlobalSections D ↔ ∀ ρ : Φ.Ray, -D ρ ≤ m (Φ.rayGenerator ρ) := by
  rw [divisorGlobalSections_def, Set.mem_ofPred_eq, isEffectiveWeilDivisor_def]
  exact forall_congr' fun ρ ↦ by rw [Pi.add_apply, characterDivisorHom_apply]; omega
end SupportFunctionAlgebraic
section DivisorPolyhedron
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
/-- The divisorial polyhedron `P_D = {x ∈ V* | ∀ ρ, -(D ρ : ℝ) ≤ x (i (u_ρ))}` of `D`. -/
noncomputable def divisorPolyhedron (Φ : Fan i) (D : Φ.ToricWeilDivisor) : Set (StrongDual ℝ V) :=
  facetPolyhedron i Φ.rayGenerator (fun ρ ↦ -(D ρ : ℝ))

/-- Definitional unfolding of `Fan.divisorPolyhedron` as a `facetPolyhedron`. -/
theorem divisorPolyhedron_def (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    Φ.divisorPolyhedron D = facetPolyhedron i Φ.rayGenerator (fun ρ ↦ -(D ρ : ℝ)) := (rfl)

/-- `x ∈ P_D` iff `-(D ρ : ℝ) ≤ x (i (u_ρ))` for every ray `ρ : Φ.Ray`. -/
@[simp, grind =] theorem mem_divisorPolyhedron {Φ : Fan i} {D : Φ.ToricWeilDivisor}
    {x : StrongDual ℝ V} : x ∈ Φ.divisorPolyhedron D ↔ ∀ ρ, -(D ρ : ℝ) ≤ x (i (Φ.rayGenerator ρ)) :=
  divisorPolyhedron_def Φ D ▸ mem_facetPolyhedron

/-- The divisorial polyhedron `P_D` is closed in `V*`. -/
theorem isClosed_divisorPolyhedron (Φ : Fan i) (D : Φ.ToricWeilDivisor) :
    IsClosed (Φ.divisorPolyhedron D) := divisorPolyhedron_def Φ D ▸ isClosed_facetPolyhedron

/-- An integral character `m` belongs to `Γ_M(D)` iff `continuousCharacter Φ.lattice m ∈ P_D`. -/
@[grind =] theorem continuousCharacter_mem_divisorPolyhedron_iff (Φ : Fan i)
    (D : Φ.ToricWeilDivisor) (m : N →+ ℤ) :
    continuousCharacter Φ.lattice m ∈ Φ.divisorPolyhedron D ↔ m ∈ Φ.divisorGlobalSections D := by
  rw [mem_divisorPolyhedron, mem_divisorGlobalSections]; exact forall_congr' fun _ ↦ by
    rw [continuousCharacter_apply, Φ.lattice.realCharacter_apply, ← Int.cast_neg, Int.cast_le]
end DivisorPolyhedron

/-! ### 2. Cartier–support function isomorphism and principal translation rules -/
section CartierBijection
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
private lemma cartier_character_eq_on_inter (Φ : Fan i) {D : Φ.ToricWeilDivisor}
    {σ τ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) {m₁ m₂ : N →+ ℤ}
    (hm₁ : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m₁ (Φ.rayGenerator ρ) = -D ρ)
    (hm₂ : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ τ → m₂ (Φ.rayGenerator ρ) = -D ρ) {v : V} (hvσ : v ∈ σ)
    (hvτ : v ∈ τ) : Φ.lattice.realCharacter m₁ v = Φ.lattice.realCharacter m₂ v := by
  let η : Φ.cones := ⟨σ ⊓ τ, Φ.inf_mem hσ hτ⟩
  have hv' : v ∈ PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ η}) := by
    rw [Φ.hull_rayGenerator_eq_cone η]; exact ⟨hvσ, hvτ⟩
  have hker : (i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ η} ⊆
      LinearMap.ker (Φ.lattice.realCharacter (m₁ - m₂)) := by
    rintro _ ⟨ρ, hρ : ρ.toCone.1 ≤ σ ⊓ τ, rfl⟩
    simp [LinearMap.mem_ker, hm₁ ρ (hρ.trans inf_le_left), hm₂ ρ (hρ.trans inf_le_right)]
  simpa [sub_eq_zero] using (Submodule.span_le.2 hker) (PointedCone.hull_le_span ℝ _ hv')

private lemma cartier_spec (Φ : Fan i) (D : Φ.cartierSubgroup) {σ} (hσ : σ ∈ Φ.cones) :
    ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D.1 ρ :=
  (isCartierDivisor_iff.1 (mem_cartierSubgroup.1 D.2)) σ hσ

private noncomputable def supportFunctionOfCartier (Φ : Fan i) (D : Φ.cartierSubgroup) :
    Φ.SupportFun :=
  ⟨fun x ↦
    Φ.lattice.realCharacter (cartier_spec Φ D (Φ.mem_support.1 x.2).choose_spec.1).choose x.1,
    fun _ hσ ↦ let ⟨m, hm⟩ := cartier_spec Φ D hσ; ⟨m, fun _ hx ↦
      let hxs := Φ.mem_support.1 (Φ.subset_support hσ hx)
      cartier_character_eq_on_inter Φ hxs.choose_spec.1 hσ
        (cartier_spec Φ D hxs.choose_spec.1).choose_spec hm hxs.choose_spec.2 hx⟩⟩

private lemma supportFunctionOfCartier_apply_of_mem (Φ : Fan i) (D : Φ.cartierSubgroup) {σ}
    (hσ : σ ∈ Φ.cones) {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D.1 ρ) {v} (hv : v ∈ σ) (hvsupp) :
    supportFunctionOfCartier Φ D ⟨v, hvsupp⟩ = Φ.lattice.realCharacter m v :=
  cartier_character_eq_on_inter Φ (Φ.mem_support.1 hvsupp).choose_spec.1 hσ
    (cartier_spec Φ D (Φ.mem_support.1 hvsupp).choose_spec.1).choose_spec hm
    (Φ.mem_support.1 hvsupp).choose_spec.2 hv

private lemma exists_neg_int_ray_val (Φ : Fan i) (φ : Φ.SupportFun) (ρ : Φ.Ray) : ∃ k : ℤ,
    φ ⟨i (Φ.rayGenerator ρ), Φ.subset_support ρ.toCone.2 (Φ.rayGenerator_mem ρ)⟩ = -(k : ℝ) :=
  let ⟨m, hm⟩ := φ.exists_character ρ.toCone.2; ⟨-m (Φ.rayGenerator ρ), by
    rw [hm _ (Φ.rayGenerator_mem ρ), Φ.lattice.realCharacter_apply, Int.cast_neg, neg_neg]⟩

private noncomputable def cartierOfSupportFunction (Φ : Fan i) (φ : Φ.SupportFun) :
    Φ.cartierSubgroup :=
  ⟨fun ρ ↦ (exists_neg_int_ray_val Φ φ ρ).choose, mem_cartierSubgroup.2 <| isCartierDivisor_iff.2
    fun _ hσ ↦ let ⟨m, hm⟩ := φ.exists_character hσ; ⟨m, fun ρ hρ ↦ Int.cast_injective (α := ℝ) <|
      by rw [Int.cast_neg, ← Φ.lattice.realCharacter_apply, ← hm _ (hρ (Φ.rayGenerator_mem ρ))]
         exact (exists_neg_int_ray_val Φ φ ρ).choose_spec⟩⟩

private lemma cartierOfSupportFunction_spec (Φ : Fan i) (φ : Φ.SupportFun) (ρ : Φ.Ray) :
    (((cartierOfSupportFunction Φ φ).1 ρ : ℤ) : ℝ) =
      -φ ⟨i (Φ.rayGenerator ρ), Φ.subset_support ρ.toCone.2 (Φ.rayGenerator_mem ρ)⟩ := by
  have h := (exists_neg_int_ray_val Φ φ ρ).choose_spec
  change (((exists_neg_int_ray_val Φ φ ρ).choose : ℤ) : ℝ) = _; linarith

/-- Canonical group isomorphism `CDiv_T(Φ) ≃+ SF(Φ)` on `Φ`. -/
noncomputable def cartierEquivSupportFunction (Φ : Fan i) :
    Φ.cartierSubgroup ≃+ Φ.SupportFun :=
  { toFun := supportFunctionOfCartier Φ, invFun := cartierOfSupportFunction Φ
    left_inv := fun D ↦ Subtype.ext <| funext fun ρ ↦ Int.cast_injective (α := ℝ) <| by
      obtain ⟨m, hm⟩ := cartier_spec Φ D ρ.toCone.2
      rw [cartierOfSupportFunction_spec,
        supportFunctionOfCartier_apply_of_mem Φ D ρ.toCone.2 hm (Φ.rayGenerator_mem ρ),
        Φ.lattice.realCharacter_apply, hm ρ le_rfl, Int.cast_neg, neg_neg]
    right_inv := fun φ ↦ SupportFun.ext fun ⟨v, hv⟩ ↦ by
      obtain ⟨σ, hσ, hvσ⟩ := Φ.mem_support.1 hv; obtain ⟨m, hm⟩ := φ.exists_character hσ
      refine (supportFunctionOfCartier_apply_of_mem Φ _ hσ
        (fun ρ hρ ↦ Int.cast_injective (α := ℝ) ?_) hvσ hv).trans (hm v hvσ).symm
      rw [Int.cast_neg, cartierOfSupportFunction_spec, neg_neg, ← Φ.lattice.realCharacter_apply,
        ← hm _ (hρ (Φ.rayGenerator_mem ρ))]
    map_add' := fun D₁ D₂ ↦ SupportFun.ext fun ⟨v, hv⟩ ↦ by
      obtain ⟨σ, hσ, hvσ⟩ := Φ.mem_support.1 hv
      obtain ⟨m₁, hm₁⟩ := cartier_spec Φ D₁ hσ; obtain ⟨m₂, hm₂⟩ := cartier_spec Φ D₂ hσ
      rw [supportFunctionOfCartier_apply_of_mem Φ (D₁ + D₂) hσ (m := m₁ + m₂) (fun ρ hρ ↦ by
        rw [AddMonoidHom.add_apply, hm₁ ρ hρ, hm₂ ρ hρ, AddSubgroup.coe_add, Pi.add_apply, neg_add])
        hvσ hv, SupportFun.add_apply, supportFunctionOfCartier_apply_of_mem Φ D₁ hσ hm₁ hvσ hv,
        supportFunctionOfCartier_apply_of_mem Φ D₂ hσ hm₂ hvσ hv, map_add, LinearMap.add_apply] }

/-- Evaluating `cartierEquivSupportFunction Φ D` on `σ ∈ Φ.cones` agrees with local Cartier `m`. -/
theorem cartierEquivSupportFunction_apply_of_mem_cone (Φ : Fan i) (D : Φ.cartierSubgroup)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D.1 ρ) {v : V} (hv : v ∈ σ)
    (hvsupp : v ∈ Φ.support) :
    Φ.cartierEquivSupportFunction D ⟨v, hvsupp⟩ = Φ.lattice.realCharacter m v :=
  supportFunctionOfCartier_apply_of_mem Φ D hσ hm hv hvsupp

/-- At every primitive ray generator `i (u_ρ)`, `φ_D` evaluates to `-D ρ`. -/
@[simp, grind =] theorem cartierEquivSupportFunction_rayGenerator (Φ : Fan i)
    (D : Φ.cartierSubgroup) (ρ : Φ.Ray) (hmem : i (Φ.rayGenerator ρ) ∈ Φ.support) :
    Φ.cartierEquivSupportFunction D ⟨i (Φ.rayGenerator ρ), hmem⟩ = -(D.1 ρ : ℝ) := by
  obtain ⟨m, hm⟩ := cartier_spec Φ D ρ.toCone.2
  rw [Φ.cartierEquivSupportFunction_apply_of_mem_cone D ρ.toCone.2 hm (Φ.rayGenerator_mem ρ) hmem,
    Φ.lattice.realCharacter_apply, hm ρ le_rfl, Int.cast_neg]

/-- On a complete fan, `(cartierEquivSupportFunction Φ D).eval hΦ (i (u_ρ)) = -D ρ`. -/
@[simp, grind =] theorem eval_cartierEquivSupportFunction_rayGenerator {Φ : Fan i}
    (hΦ : Φ.IsComplete)
    (D : Φ.cartierSubgroup) (ρ : Φ.Ray) :
    (Φ.cartierEquivSupportFunction D).eval hΦ (i (Φ.rayGenerator ρ)) = -(D.1 ρ : ℝ) :=
  Φ.cartierEquivSupportFunction_rayGenerator D ρ (hΦ.mem_support (i (Φ.rayGenerator ρ)))

/-- The inverse `(cartierEquivSupportFunction Φ).symm φ` has ray coefficients `-φ(i(u_ρ))`. -/
@[simp, grind =] theorem coe_cartierEquivSupportFunction_symm_apply (Φ : Fan i)
    (φ : Φ.SupportFun) (ρ : Φ.Ray) :
    (((Φ.cartierEquivSupportFunction.symm φ : Φ.cartierSubgroup).1 ρ : ℤ) : ℝ) =
      -φ ⟨i (Φ.rayGenerator ρ), Φ.subset_support ρ.toCone.2 (Φ.rayGenerator_mem ρ)⟩ :=
  cartierOfSupportFunction_spec Φ φ ρ

/-- `φ` corresponds to `D` iff `φ(i(u_ρ)) = -D ρ` at every ray `ρ : Φ.Ray`. -/
theorem cartierEquivSupportFunction_eq_iff (Φ : Fan i) (D : Φ.cartierSubgroup)
    (φ : Φ.SupportFun) : Φ.cartierEquivSupportFunction D = φ ↔ ∀ ρ : Φ.Ray,
      φ ⟨i (Φ.rayGenerator ρ), Φ.subset_support ρ.toCone.2 (Φ.rayGenerator_mem ρ)⟩ = -(D.1 ρ : ℝ) :=
  ⟨fun h ρ ↦ h ▸ Φ.cartierEquivSupportFunction_rayGenerator D ρ _, fun h ↦ by
    rw [← Φ.cartierEquivSupportFunction.eq_symm_apply]; exact Subtype.ext <| funext fun ρ ↦
      Int.cast_injective (α := ℝ) <| by rw [Φ.coe_cartierEquivSupportFunction_symm_apply, h ρ,
        neg_neg]⟩

/-- The support function of a principal Cartier divisor `div(χ^m)` is `v ↦ -⟨m, v⟩`. -/
@[simp, grind =] theorem cartierEquivSupportFunction_principalCartierHom_apply (Φ : Fan i)
    (m : N →+ ℤ) (x : Φ.support) : Φ.cartierEquivSupportFunction (Φ.principalCartierHom m) x =
      -Φ.lattice.realCharacter m x.1 :=
  let ⟨_, hσ, hxσ⟩ := Φ.mem_support.1 x.2
  (Φ.cartierEquivSupportFunction_apply_of_mem_cone (Φ.principalCartierHom m) hσ (m := -m)
    (fun _ _ ↦ by simp) hxσ x.2).trans (by rw [map_neg, LinearMap.neg_apply])

/-- On a complete fan, the support function of `div(χ^m)` evaluates to `-⟨m, v⟩`. -/
@[simp] theorem eval_cartierEquivSupportFunction_principalCartierHom {Φ : Fan i}
    (hΦ : Φ.IsComplete) (m : N →+ ℤ)
    (v : V) : (Φ.cartierEquivSupportFunction (Φ.principalCartierHom m)).eval hΦ v =
      -Φ.lattice.realCharacter m v :=
  Φ.cartierEquivSupportFunction_principalCartierHom_apply m ⟨v, hΦ.mem_support v⟩

/-- Principal translation rule `Γ_M(D + div(χ^m)) = {m' - m | m' ∈ Γ_M(D)}`. -/
theorem divisorGlobalSections_add_characterDivisorHom (Φ : Fan i) (D : Φ.ToricWeilDivisor)
    (m : N →+ ℤ) :
    Φ.divisorGlobalSections (D + Φ.characterDivisorHom m) =
      (fun m' ↦ m' - m) '' Φ.divisorGlobalSections D := by
  ext m''; simp only [mem_divisorGlobalSections, Pi.add_apply, characterDivisorHom_apply,
    Set.mem_image]; refine ⟨fun h ↦ ⟨m'' + m, fun ρ ↦ ?_, add_sub_cancel_right m'' m⟩,
    fun ⟨m', hm', h⟩ ρ ↦ by subst h; have hρ := hm' ρ; rw [AddMonoidHom.sub_apply]; omega⟩
  have hρ := h ρ; rw [AddMonoidHom.add_apply]; omega
end CartierBijection
section PolyhedronTranslation
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
/-- Principal translation rule for divisorial polyhedra: `P_{D + div(χ^m)} = (-ℓ_m) +ᵥ P_D`. -/
theorem divisorPolyhedron_add_characterDivisorHom (Φ : Fan i) (D : Φ.ToricWeilDivisor)
    (m : N →+ ℤ) :
    Φ.divisorPolyhedron (D + Φ.characterDivisorHom m) =
      (-continuousCharacter Φ.lattice m) +ᵥ Φ.divisorPolyhedron D := by
  rw [divisorPolyhedron_def, divisorPolyhedron_def,
    ← facetPolyhedron_add (-continuousCharacter Φ.lattice m)]; congr 1; ext ρ
  simp only [Pi.add_apply, characterDivisorHom_apply, Int.cast_add, neg_apply,
    continuousCharacter_apply, IsIntegralLattice.realCharacter_apply]; ring
end PolyhedronTranslation

/-! ### 3. Full-dimensional cover, convexity equivalence, compactness, and vertices -/
section ConvexityAndPolyhedron
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
private lemma linearMap_eq_of_eq_on_maxCone {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones)
    {f g : V →ₗ[ℝ] ℝ} (h : ∀ v ∈ σ, f v = g v) : f = g :=
  LinearMap.ext fun v ↦ sub_eq_zero.1 <|
    (hσ.2 ▸ Submodule.span_le.2 fun u hu ↦ by simp [LinearMap.mem_ker, h u hu] :
      (⊤ : Submodule ℝ V) ≤ LinearMap.ker (f - g)) trivial

/-- On a complete fan `Φ` in a real normed space `V`, `Φ.maxCones` covers `V`. -/
theorem IsComplete.iUnion_maxCones_eq_univ {Φ : Fan i} (hΦ : Φ.IsComplete) :
    ⋃ σ ∈ Φ.maxCones, (σ : Set V) = Set.univ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  refine Set.eq_univ_of_forall fun v ↦ ?_; let S : Set (PointedCone ℝ V) := Φ.cones \ Φ.maxCones
  have hSfin : S.Finite := Φ.finite_cones.sdiff; have _ : Finite S := hSfin.to_subtype
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun τ : S ↦ Submodule.span ℝ (τ.1 : Set V)) (fun τ htop ↦ τ.2.2 ⟨τ.2.1, htop⟩)
  let x : ℕ → V := fun n ↦ v + (n : ℝ)⁻¹ • w
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds v) := by
    simpa [x] using tendsto_const_nhds.add
      ((tendsto_inv_atTop_nhds_zero_nat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) _ _).smul_const w)
  have hbad_fin : {n : ℕ | 1 ≤ n ∧ ∃ τ ∈ S, x n ∈ Submodule.span ℝ (τ : Set V)}.Finite := by
    rw [show {n : ℕ | 1 ≤ n ∧ ∃ τ ∈ S, x n ∈ Submodule.span ℝ (τ : Set V)} =
        ⋃ τ ∈ S, {n : ℕ | 1 ≤ n ∧ x n ∈ Submodule.span ℝ (τ : Set V)} by ext; simp]
    refine hSfin.biUnion fun τ hτ ↦ Set.Subsingleton.finite fun m hm k hk ↦ ?_
    by_contra hmk; have hdiff : x m - x k = ((m : ℝ)⁻¹ - (k : ℝ)⁻¹) • w := by simp [x, sub_smul]
    exact hw ⟨τ, hτ⟩ (((Submodule.span ℝ (τ : Set V)).smul_mem_iff fun heq ↦
      hmk (Nat.cast_injective (inv_inj.1 (sub_eq_zero.1 heq)))).1
      (hdiff ▸ Submodule.sub_mem _ hm.2 hk.2))
  have hev_max : ∀ᶠ n in Filter.atTop, x n ∈ ⋃ σ ∈ Φ.maxCones, (σ : Set V) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      Nat.cofinite_eq_atTop ▸ hbad_fin.compl_mem_cofinite] with n hn1 hn
    obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hΦ (x n); by_cases hmax : σ ∈ Φ.maxCones
    · exact Set.mem_biUnion hmax hxσ
    · exact absurd ⟨hn1, σ, ⟨hσ, hmax⟩, Submodule.subset_span hxσ⟩ hn
  exact ((Φ.finite_cones.subset fun _ h ↦ (mem_maxCones.1 h).1).isClosed_biUnion fun _ hσ ↦
    let ⟨_, hs⟩ := PointedCone.fg_iff_dualFG.1 (Φ.isToricCone (mem_maxCones.1 hσ).1).fg
    hs ▸ PointedCone.isClosed_dual LinearMap.continuous_of_finiteDimensional).mem_of_tendsto
    hx_tendsto hev_max

/-- Every `v : V` belongs to some `σ ∈ Φ.maxCones` when `Φ` is complete. -/
theorem IsComplete.exists_mem_maxCones {Φ : Fan i} (hΦ : Φ.IsComplete) (v : V) :
    ∃ σ ∈ Φ.maxCones, v ∈ σ :=
  let ⟨σ, hσ, hv⟩ := Set.mem_iUnion₂.1 (hΦ.iUnion_maxCones_eq_univ ▸ Set.mem_univ v); ⟨σ, hσ, hv⟩

/-- Every complete fan in a real normed space has at least one full-dimensional cone. -/
theorem IsComplete.maxCones_nonempty {Φ : Fan i} (hΦ : Φ.IsComplete) : Φ.maxCones.Nonempty :=
  let ⟨σ, hσ, _⟩ := hΦ.exists_mem_maxCones 0; ⟨σ, hσ⟩
namespace SupportFun
/-- On every `σ ∈ Φ.maxCones` of a complete fan `Φ`, a unique `m : N →+ ℤ` represents `φ`. -/
theorem existsUnique_character_of_mem_maxCones {Φ : Fan i} (hΦ : Φ.IsComplete)
    (φ : Φ.SupportFun) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) :
    ∃! m : N →+ ℤ, ∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v :=
  let ⟨m, hm⟩ := φ.exists_character hσ.1; ⟨m, fun v hv ↦ hm v hv, fun _ hm' ↦
    Φ.lattice.realCharacter_injective
      (linearMap_eq_of_eq_on_maxCone hσ fun v hv ↦ (hm' v hv).symm.trans (hm v hv))⟩

/-- The unique character `m_σ : N →+ ℤ` representing `φ` on `σ ∈ Φ.maxCones`. -/
noncomputable def maxConeCharacter {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) : N →+ ℤ :=
  (φ.existsUnique_character_of_mem_maxCones hΦ hσ).choose

/-- Defining specification of `SupportFun.maxConeCharacter` on `σ`. -/
theorem maxConeCharacter_spec {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) {v : V} (hv : v ∈ σ) :
    φ.eval hΦ v = Φ.lattice.realCharacter (φ.maxConeCharacter hΦ hσ) v :=
  (φ.existsUnique_character_of_mem_maxCones hΦ hσ).choose_spec.1 v hv

/-- Uniqueness of `SupportFun.maxConeCharacter` on `σ ∈ Φ.maxCones`. -/
theorem maxConeCharacter_unique {Φ : Fan i} (hΦ : Φ.IsComplete) (φ : Φ.SupportFun)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) {m : N →+ ℤ}
    (hm : ∀ v ∈ σ, φ.eval hΦ v = Φ.lattice.realCharacter m v) : m = φ.maxConeCharacter hΦ hσ :=
  (φ.existsUnique_character_of_mem_maxCones hΦ hσ).choose_spec.2 m hm

/-- On a complete fan in a real normed space, `IsUpperConvex` iff `IsCharUpperConvex`. -/
theorem isUpperConvex_iff_isCharUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    (φ : Φ.SupportFun) : φ.IsUpperConvex hΦ ↔ φ.IsCharUpperConvex hΦ := by
  refine ⟨fun hconv σ hσ m hm v ↦ ?_, fun hchar v w ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with hV | hV
    · exact (hm v (Subsingleton.elim v 0 ▸ σ.zero_mem)).le
    · obtain ⟨s₁, hs₁, s₂, hs₂, hv⟩ := Set.mem_sub.1
        ((ConvexCone.IsReproducing.of_span_eq_top (C := σ.toConvexCone) hσ.2).sub_eq_univ ▸
          Set.mem_univ v)
      have hs₁_eq : v + s₂ = s₁ := by rw [← hv, sub_add_cancel]
      have hle := hconv v s₂; rw [hs₁_eq, hm s₁ hs₁, hm s₂ hs₂] at hle
      linarith [show Φ.lattice.realCharacter m s₁ =
        Φ.lattice.realCharacter m v + Φ.lattice.realCharacter m s₂ by rw [← hs₁_eq, map_add]]
  · obtain ⟨σ, hσ, hvw⟩ := hΦ.exists_mem_maxCones (v + w)
    have hspec := fun u hu ↦ φ.maxConeCharacter_spec hΦ hσ (v := u) hu
    rw [φ.maxConeCharacter_spec hΦ hσ hvw, map_add]
    linarith [hchar σ hσ _ hspec v, hchar σ hσ _ hspec w]

/-- Under upper convexity, `m_σ` majorizes `φ` globally on `V` for every `σ ∈ Φ.maxCones`. -/
theorem eval_le_maxConeCharacter_of_isUpperConvex {Φ : Fan i} {hΦ : Φ.IsComplete}
    {φ : Φ.SupportFun} (hconv : φ.IsUpperConvex hΦ) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.maxCones) (v : V) :
    φ.eval hΦ v ≤ Φ.lattice.realCharacter (φ.maxConeCharacter hΦ hσ) v :=
  (φ.isUpperConvex_iff_isCharUpperConvex hΦ).1 hconv σ hσ _
    (fun _ hu ↦ φ.maxConeCharacter_spec hΦ hσ hu) v

/-- Under strict upper convexity, `σ ↦ φ.maxConeCharacter hΦ hσ` is injective on `Φ.maxCones`. -/
theorem maxConeCharacter_injective_of_isStrictlyUpperConvex {Φ : Fan i} {hΦ : Φ.IsComplete}
    {φ : Φ.SupportFun} (hstrict : φ.IsStrictlyUpperConvex hΦ) {σ τ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.maxCones) (hτ : τ ∈ Φ.maxCones)
    (heq : φ.maxConeCharacter hΦ hσ = φ.maxConeCharacter hΦ hτ) : σ = τ := by
  have hsub : ∀ {α β : PointedCone ℝ V} (hα : α ∈ Φ.maxCones) (hβ : β ∈ Φ.maxCones),
      φ.maxConeCharacter hΦ hα = φ.maxConeCharacter hΦ hβ → (α : Set V) ⊆ β :=
    fun hα hβ hαβ v hvα ↦ by
      by_contra hvβ
      have hlt := hstrict.2 _ hβ _ (fun _ hu ↦ φ.maxConeCharacter_spec hΦ hβ hu) v hvβ
      rw [← hαβ, ← φ.maxConeCharacter_spec hΦ hα hvα] at hlt; exact lt_irrefl _ hlt
  exact SetLike.coe_injective (Set.Subset.antisymm (hsub hσ hτ heq) (hsub hτ hσ heq.symm))
end SupportFun
/-- Every `x ∈ Φ.divisorPolyhedron D.1` is bounded below pointwise on `V` by `φ_D`. -/
theorem eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron {Φ : Fan i}
    (hΦ : Φ.IsComplete) (D : Φ.cartierSubgroup) {x : StrongDual ℝ V}
    (hx : x ∈ Φ.divisorPolyhedron D.1) (v : V) :
    (Φ.cartierEquivSupportFunction D).eval hΦ v ≤ x v := by
  obtain ⟨τ, hτ, hvτ⟩ := Φ.isComplete_iff.1 hΦ v; obtain ⟨m, hm⟩ := cartier_spec Φ D hτ
  have hv_hull : v ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨τ, hτ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨τ, hτ⟩]
  have hnonneg : ∀ w ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨τ, hτ⟩}),
      0 ≤ (x.toLinearMap - Φ.lattice.realCharacter m) w := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨ρ, hρ, rfl⟩ := hz; have hxρ := (mem_divisorPolyhedron.1 hx) ρ
      simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, Function.comp_apply,
        Φ.lattice.realCharacter_apply, hm ρ hρ, Int.cast_neg]; linarith
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
    | smul a _ _ h => rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]; exact mul_nonneg a.2 h
  have hv_diff := hnonneg v hv_hull
  simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe] at hv_diff
  have hval : (Φ.cartierEquivSupportFunction D).eval hΦ v = Φ.lattice.realCharacter m v :=
    Φ.cartierEquivSupportFunction_apply_of_mem_cone D hτ hm hvτ _; linarith

/-- Under upper convexity of `φ_D`, `m_σ ∈ Φ.divisorGlobalSections D.1` for `σ ∈ Φ.maxCones`. -/
theorem maxConeCharacter_mem_divisorGlobalSections_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) :
    (Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ ∈ Φ.divisorGlobalSections D.1 :=
  mem_divisorGlobalSections.2 fun ρ ↦ by
    have hle := (Φ.cartierEquivSupportFunction D).eval_le_maxConeCharacter_of_isUpperConvex
      hconv hσ (i (Φ.rayGenerator ρ))
    rwa [Φ.eval_cartierEquivSupportFunction_rayGenerator hΦ D ρ, Φ.lattice.realCharacter_apply,
      ← Int.cast_neg, Int.cast_le] at hle

/-- Under upper convexity of `φ_D`, `ℓ_{m_σ} ∈ Φ.divisorPolyhedron D.1` for `σ ∈ Φ.maxCones`. -/
theorem continuousCharacter_maxConeCharacter_mem_divisorPolyhedron_of_isUpperConvex {Φ : Fan i}
    (hΦ : Φ.IsComplete) {D : Φ.cartierSubgroup}
    (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.maxCones) :
    continuousCharacter Φ.lattice ((Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ) ∈
      Φ.divisorPolyhedron D.1 :=
  (Φ.continuousCharacter_mem_divisorPolyhedron_iff D.1 _).2
    (maxConeCharacter_mem_divisorGlobalSections_of_isUpperConvex hΦ hconv hσ)

/-- Under upper convexity on a complete fan, `Φ.divisorGlobalSections D.1` is nonempty. -/
theorem divisorGlobalSections_nonempty_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) :
    (Φ.divisorGlobalSections D.1).Nonempty :=
  let ⟨_, hσ⟩ := hΦ.maxCones_nonempty
  ⟨_, maxConeCharacter_mem_divisorGlobalSections_of_isUpperConvex hΦ hconv hσ⟩

/-- Under upper convexity on a complete fan, `Φ.divisorPolyhedron D.1` is nonempty. -/
theorem divisorPolyhedron_nonempty_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) :
    (Φ.divisorPolyhedron D.1).Nonempty :=
  let ⟨_, hσ⟩ := hΦ.maxCones_nonempty
  ⟨_, continuousCharacter_maxConeCharacter_mem_divisorPolyhedron_of_isUpperConvex hΦ hconv hσ⟩

/-- On a complete fan `Φ` in a real normed space `V`, `P_D` is compact for every Cartier `D`. -/
theorem isCompact_divisorPolyhedron {Φ : Fan i} (hΦ : Φ.IsComplete) (D : Φ.cartierSubgroup) :
    IsCompact (Φ.divisorPolyhedron D.1) := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  let φ := Φ.cartierEquivSupportFunction D; let b := Module.finBasis ℝ V
  let M : Fin (Module.finrank ℝ V) → ℝ := fun k ↦ max (|φ.eval hΦ (b k)|) (|φ.eval hΦ (-b k)|)
  refine Metric.isCompact_of_isClosed_isBounded (Φ.isClosed_divisorPolyhedron D.1)
    (b.isBounded_of_norm_apply_le (M := ∑ k, M k) fun x hx k ↦ ?_)
  have hlo := eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D hx (b k)
  have hhi := (map_neg x (b k)) ▸
    eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D hx (-b k)
  refine (Real.norm_eq_abs _ ▸ abs_le.2 ⟨?_, ?_⟩ : ‖x (b k)‖ ≤ M k).trans
    (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ k))
  · linarith [le_max_left (|φ.eval hΦ (b k)|) (|φ.eval hΦ (-b k)|), neg_abs_le (φ.eval hΦ (b k))]
  · linarith [le_max_right (|φ.eval hΦ (b k)|) (|φ.eval hΦ (-b k)|), neg_abs_le (φ.eval hΦ (-b k))]

/-- Under upper convexity, `φ_D(v)` is the attained minimum of `x ↦ x v` over `P_D`. -/
theorem isLeast_image_divisorPolyhedron_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) (v : V) :
    IsLeast ((fun x : StrongDual ℝ V ↦ x v) '' Φ.divisorPolyhedron D.1)
      ((Φ.cartierEquivSupportFunction D).eval hΦ v) :=
  let ⟨_, hσ, hvσ⟩ := hΦ.exists_mem_maxCones v
  ⟨⟨continuousCharacter Φ.lattice ((Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ),
    continuousCharacter_maxConeCharacter_mem_divisorPolyhedron_of_isUpperConvex hΦ hconv hσ,
    by simpa using ((Φ.cartierEquivSupportFunction D).maxConeCharacter_spec hΦ hσ hvσ).symm⟩,
    fun _ ⟨x, hx, h⟩ ↦ h ▸ eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D hx v⟩

/-- Under upper convexity, `φ_D(v)` is the attained minimum of `m ↦ ⟨m, v⟩` over `Γ_M(D)`. -/
theorem isLeast_image_divisorGlobalSections_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) (v : V) :
    IsLeast ((fun m : N →+ ℤ ↦ Φ.lattice.realCharacter m v) '' Φ.divisorGlobalSections D.1)
      ((Φ.cartierEquivSupportFunction D).eval hΦ v) :=
  let ⟨_, hσ, hvσ⟩ := hΦ.exists_mem_maxCones v
  ⟨⟨(Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ,
    maxConeCharacter_mem_divisorGlobalSections_of_isUpperConvex hΦ hconv hσ,
    ((Φ.cartierEquivSupportFunction D).maxConeCharacter_spec hΦ hσ hvσ).symm⟩, fun _ ⟨m, hm, h⟩ ↦
    h ▸ eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D
      ((Φ.continuousCharacter_mem_divisorPolyhedron_iff D.1 m).2 hm) v⟩

/-- Under upper convexity, `{x v | x ∈ P_D}` is nonempty and bounded below with `sInf = φ_D(v)`. -/
theorem eval_eq_sInf_divisorPolyhedron_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) (v : V) :
    ((fun x : StrongDual ℝ V ↦ x v) '' Φ.divisorPolyhedron D.1).Nonempty ∧
      BddBelow ((fun x : StrongDual ℝ V ↦ x v) '' Φ.divisorPolyhedron D.1) ∧
      (Φ.cartierEquivSupportFunction D).eval hΦ v =
        sInf ((fun x : StrongDual ℝ V ↦ x v) '' Φ.divisorPolyhedron D.1) :=
  let h := isLeast_image_divisorPolyhedron_of_isUpperConvex hΦ hconv v
  ⟨⟨_, h.1⟩, h.bddBelow, h.csInf_eq.symm⟩

/-- Under upper convexity, `{⟨m, v⟩ | m ∈ Γ_M(D)}` is nonempty, bounded below, `sInf = φ_D(v)`. -/
theorem eval_eq_sInf_divisorGlobalSections_of_isUpperConvex {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ) (v : V) :
    ((fun m : N →+ ℤ ↦ Φ.lattice.realCharacter m v) '' Φ.divisorGlobalSections D.1).Nonempty ∧
      BddBelow ((fun m : N →+ ℤ ↦ Φ.lattice.realCharacter m v) '' Φ.divisorGlobalSections D.1) ∧
      (Φ.cartierEquivSupportFunction D).eval hΦ v =
        sInf ((fun m : N →+ ℤ ↦ Φ.lattice.realCharacter m v) '' Φ.divisorGlobalSections D.1) :=
  let h := isLeast_image_divisorGlobalSections_of_isUpperConvex hΦ hconv v
  ⟨⟨_, h.1⟩, h.bddBelow, h.csInf_eq.symm⟩

/-- Under upper convexity of `φ_D`, `ℓ_{m_σ}` is an extreme point of `P_D` for `σ ∈ Φ.maxCones`. -/
theorem continuousCharacter_maxConeCharacter_mem_extremePoints {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.cartierSubgroup} (hconv : (Φ.cartierEquivSupportFunction D).IsUpperConvex hΦ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) :
    continuousCharacter Φ.lattice ((Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ) ∈
      (Φ.divisorPolyhedron D.1).extremePoints ℝ := by
  let φ := Φ.cartierEquivSupportFunction D
  let x₀ := continuousCharacter Φ.lattice (φ.maxConeCharacter hΦ hσ)
  refine mem_extremePoints_iff_left.2
    ⟨continuousCharacter_maxConeCharacter_mem_divisorPolyhedron_of_isUpperConvex hΦ hconv hσ,
      fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ContinuousLinearMap.coe_injective <|
        linearMap_eq_of_eq_on_maxCone hσ (f := x₁.toLinearMap) (g := x₀.toLinearMap) fun v hv ↦ ?_⟩
  have h₁ := eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D hx₁ v
  have h₂ := eval_cartierEquivSupportFunction_le_of_mem_divisorPolyhedron hΦ D hx₂ v
  have h₀ : x₀ v = φ.eval hΦ v := by simpa [x₀] using (φ.maxConeCharacter_spec hΦ hσ hv).symm
  have hcomb : a * x₁ v + b * x₂ v = φ.eval hΦ v := by
    simpa only [add_apply, smul_apply, smul_eq_mul] using (DFunLike.congr_fun heq v).trans h₀
  have hsum : a * (x₁ v - φ.eval hΦ v) + b * (x₂ v - φ.eval hΦ v) = 0 := by
    linear_combination hcomb - φ.eval hΦ v * hab
  have ha0 : a * (x₁ v - φ.eval hΦ v) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 h₁), mul_nonneg hb.le (sub_nonneg.2 h₂)]
  change x₁ v = x₀ v; linarith [(mul_eq_zero.1 ha0).resolve_left ha.ne']

/-- Under strict upper convexity, `ℓ_{m_σ} ∈ (P_D).extremePoints ℝ` for `σ ∈ Φ.maxCones`. -/
theorem SupportFun.IsStrictlyUpperConvex.mem_extremePoints_divisorPolyhedron {Φ : Fan i}
    {hΦ : Φ.IsComplete}
    {D : Φ.cartierSubgroup} (hstrict : (Φ.cartierEquivSupportFunction D).IsStrictlyUpperConvex hΦ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.maxCones) :
    continuousCharacter Φ.lattice ((Φ.cartierEquivSupportFunction D).maxConeCharacter hΦ hσ) ∈
      (Φ.divisorPolyhedron D.1).extremePoints ℝ :=
  continuousCharacter_maxConeCharacter_mem_extremePoints hΦ hstrict.isUpperConvex hσ
end ConvexityAndPolyhedron

/-! ### 4. Projective line degree, convexity criteria, and global section counts -/
section ProjectiveLine
private lemma span_p1_cone_eq_top {σ : PointedCone ℝ (Fin 1 → ℝ)} {u : Fin 1 → ℝ} (hu : u ∈ σ)
    (hu0 : u 0 ≠ 0) : Submodule.span ℝ (σ : Set (Fin 1 → ℝ)) = ⊤ := eq_top_iff.2 fun x _ ↦ by
  have hx : x = (x 0 / u 0) • u := by ext j; simp [Subsingleton.elim j 0, div_mul_cancel₀ _ hu0]
  exact hx ▸ Submodule.smul_mem _ _ (Submodule.subset_span hu)

private lemma span_affineRayCone_eq_top : Submodule.span ℝ (affineRayCone : Set (Fin 1 → ℝ)) = ⊤ :=
  span_p1_cone_eq_top ((mem_affineRayCone_iff 1).2 (by norm_num)) one_ne_zero

private lemma span_negativeRayCone_eq_top :
    Submodule.span ℝ (negativeRayCone : Set (Fin 1 → ℝ)) = ⊤ :=
  span_p1_cone_eq_top ((mem_negativeRayCone_iff (-1)).2 (by norm_num)) (by norm_num)

/-- The positive standard ray `ρ_+ = ℝ≥0` of `projectiveLineFan`. -/
def p1PosRay : projectiveLineFan.Ray := ⟨⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩, by
  rw [span_affineRayCone_eq_top, finrank_top, Module.finrank_pi]; simp⟩

/-- The negative standard ray `ρ_- = ℝ≤0` of `projectiveLineFan`. -/
def p1NegRay : projectiveLineFan.Ray := ⟨⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩,
  by rw [span_negativeRayCone_eq_top, finrank_top, Module.finrank_pi]; simp⟩

/-- The underlying cone of `p1PosRay` is `affineRayCone`. -/
@[simp] theorem toCone_p1PosRay : p1PosRay.toCone.1 = affineRayCone := (rfl)

/-- The underlying cone of `p1NegRay` is `negativeRayCone`. -/
@[simp] theorem toCone_p1NegRay : p1NegRay.toCone.1 = negativeRayCone := (rfl)

/-- The two rays `p1PosRay` and `p1NegRay` of `projectiveLineFan` are distinct. -/
theorem p1PosRay_ne_p1NegRay : p1PosRay ≠ p1NegRay := fun h ↦ by
  have hcone : affineRayCone = negativeRayCone := congrArg (fun ρ ↦ ρ.toCone.1) h
  have hle := (mem_negativeRayCone_iff 1).1 (hcone ▸ (mem_affineRayCone_iff 1).2 (by norm_num))
  norm_num at hle

/-- Every ray of `projectiveLineFan` is either `p1PosRay` or `p1NegRay`. -/
theorem eq_p1PosRay_or_eq_p1NegRay (ρ : projectiveLineFan.Ray) : ρ = p1PosRay ∨ ρ = p1NegRay := by
  rcases (mem_projectiveLineFan_cones ρ.toCone.1).1 ρ.toCone.2 with hbot | hpos | hneg
  · exact absurd hbot ρ.toCone_ne_bot
  · exact Or.inl (Subtype.ext (Subtype.ext hpos))
  · exact Or.inr (Subtype.ext (Subtype.ext hneg))

/-- The full-dimensional cones of `projectiveLineFan` are `affineRayCone` and `negativeRayCone`. -/
theorem mem_projectiveLineFan_maxCones {σ : PointedCone ℝ (Fin 1 → ℝ)} :
    σ ∈ projectiveLineFan.maxCones ↔ σ = affineRayCone ∨ σ = negativeRayCone := by
  rw [mem_maxCones, mem_projectiveLineFan_cones]; refine ⟨fun ⟨hc, hspan⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hc with rfl | rfl | rfl
    · have h1 : (1 : Fin 1 → ℝ) ∈ (⊤ : Submodule ℝ (Fin 1 → ℝ)) := trivial
      rw [show Submodule.span ℝ ((⊥ : PointedCone ℝ (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) = ⊥
        by simp] at hspan; rw [← hspan, Submodule.mem_bot] at h1
      exact absurd (congrFun h1 0) (by norm_num)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), span_affineRayCone_eq_top⟩
    · exact ⟨Or.inr (Or.inr rfl), span_negativeRayCone_eq_top⟩

/-- The primitive ray generator of `p1PosRay` on `projectiveLineFan` is `1`. -/
@[simp] theorem rayGenerator_p1PosRay : projectiveLineFan.rayGenerator p1PosRay = 1 := by
  rw [projectiveLineFan.rayGenerator_def]
  exact (IsPrimitiveGenerator.eq_primitiveGenerator (v := 1)
    (ρ := p1PosRay.toToricRay projectiveLineFan p1PosRay.toCone le_rfl)
    (isPrimitiveGenerator_iff.2 ⟨by
      change _ ∈ (p1PosRay.toToricRay projectiveLineFan p1PosRay.toCone le_rfl).toPointedCone
      rw [Ray.toPointedCone_toToricRay, toCone_p1PosRay]; simp [intCast_finOne_one],
      by simpa only [basisFun_finOne_eq_one] using (Pi.basisFun ℤ (Fin 1)).isPrimitive 0⟩)
    projectiveLineFan.lattice (projectiveLineFan.isToricCone p1PosRay.toCone.2)).symm

/-- The primitive ray generator of `p1NegRay` on `projectiveLineFan` is `-1`. -/
@[simp] theorem rayGenerator_p1NegRay : projectiveLineFan.rayGenerator p1NegRay = -1 := by
  rw [projectiveLineFan.rayGenerator_def]
  exact (IsPrimitiveGenerator.eq_primitiveGenerator (v := -1)
    (ρ := p1NegRay.toToricRay projectiveLineFan p1NegRay.toCone le_rfl)
    (isPrimitiveGenerator_iff.2 ⟨by
      change _ ∈ (p1NegRay.toToricRay projectiveLineFan p1NegRay.toCone le_rfl).toPointedCone
      rw [Ray.toPointedCone_toToricRay, toCone_p1NegRay]; simp [intCast_finOne_one],
      by simpa only [basisFun_finOne_eq_one] using ((Pi.basisFun ℤ (Fin 1)).isPrimitive 0).neg⟩)
    projectiveLineFan.lattice (projectiveLineFan.isToricCone p1NegRay.toCone.2)).symm

private def p1CharOfInt (k : ℤ) : (Fin 1 → ℤ) →+ ℤ :=
  (k • LinearMap.proj (R := ℤ) (0 : Fin 1)).toAddMonoidHom

private lemma p1CharOfInt_apply (k : ℤ) (n : Fin 1 → ℤ) : p1CharOfInt k n = k * n 0 :=
  by simp [p1CharOfInt]

private lemma realCharacter_p1CharOfInt (k : ℤ) (v : Fin 1 → ℝ) :
    projectiveLineFan.lattice.realCharacter (p1CharOfInt k) v = (k : ℝ) * v 0 := by
  have hv : v = v 0 • ((Int.castAddHom ℝ).compLeft (Fin 1) (1 : Fin 1 → ℤ)) := by
    ext j; simp [Subsingleton.elim j 0, intCast_finOne_one]
  conv_lhs => rw [hv]
  rw [map_smul, projectiveLineFan.lattice.realCharacter_apply, p1CharOfInt_apply]; simp [mul_comm]

private lemma p1Cartier_pos_witness (D : projectiveLineFan.ToricWeilDivisor)
    (ρ : projectiveLineFan.Ray) (hρ : ρ.toCone.1 ≤ affineRayCone) :
    p1CharOfInt (-D p1PosRay) (projectiveLineFan.rayGenerator ρ) = -D ρ := by
  rcases eq_p1PosRay_or_eq_p1NegRay ρ with rfl | rfl
  · simp [p1CharOfInt_apply]
  · exact absurd ((mem_affineRayCone_iff (-1)).1
      (hρ ((mem_negativeRayCone_iff (-1)).2 (by norm_num)))) (by norm_num)

private lemma p1Cartier_neg_witness (D : projectiveLineFan.ToricWeilDivisor)
    (ρ : projectiveLineFan.Ray) (hρ : ρ.toCone.1 ≤ negativeRayCone) :
    p1CharOfInt (D p1NegRay) (projectiveLineFan.rayGenerator ρ) = -D ρ := by
  rcases eq_p1PosRay_or_eq_p1NegRay ρ with rfl | rfl
  · exact absurd ((mem_negativeRayCone_iff 1).1
      (hρ ((mem_affineRayCone_iff 1).2 (by norm_num)))) (by norm_num)
  · simp [p1CharOfInt_apply]

/-- Every torus-invariant Weil divisor on `projectiveLineFan` is Cartier. -/
theorem isCartierDivisor_projectiveLineFan (D : projectiveLineFan.ToricWeilDivisor) :
    projectiveLineFan.IsCartierDivisor D :=
  isRegular_projectiveLineFan.isCartierDivisor D

/-- The degree homomorphism `deg : Div_T(Φ_{ℙ¹}) →+ ℤ` sending `D` to `D(ρ_+) + D(ρ_-)`. -/
def p1DegreeHom : projectiveLineFan.ToricWeilDivisor →+ ℤ :=
  ⟨⟨fun D ↦ D p1PosRay + D p1NegRay, by simp⟩, fun _ _ ↦ by simp [add_add_add_comm]⟩

/-- Evaluating `p1DegreeHom D` returns `D p1PosRay + D p1NegRay`. -/
@[simp, grind =] theorem p1DegreeHom_apply (D : projectiveLineFan.ToricWeilDivisor) :
    p1DegreeHom D = D p1PosRay + D p1NegRay := (rfl)

/-- The prime Weil divisor of `p1PosRay` has degree `1`. -/
theorem p1DegreeHom_primeWeilDivisor_pos :
    p1DegreeHom (projectiveLineFan.primeWeilDivisor p1PosRay) = 1 := by
  rw [p1DegreeHom_apply, projectiveLineFan.primeWeilDivisor_self,
    projectiveLineFan.primeWeilDivisor_of_ne p1PosRay_ne_p1NegRay.symm, add_zero]

/-- The prime Weil divisor of `p1NegRay` has degree `1`. -/
theorem p1DegreeHom_primeWeilDivisor_neg :
    p1DegreeHom (projectiveLineFan.primeWeilDivisor p1NegRay) = 1 := by
  rw [p1DegreeHom_apply, projectiveLineFan.primeWeilDivisor_of_ne p1PosRay_ne_p1NegRay,
    projectiveLineFan.primeWeilDivisor_self, zero_add]

/-- The degree homomorphism on `projectiveLineFan` is surjective. -/
theorem p1DegreeHom_surjective : Function.Surjective p1DegreeHom := fun d ↦
  ⟨d • projectiveLineFan.primeWeilDivisor p1NegRay, by
    rw [map_zsmul, p1DegreeHom_primeWeilDivisor_neg, smul_eq_mul, mul_one]⟩

/-- The kernel of `p1DegreeHom` equals the range of `projectiveLineFan.characterDivisorHom`. -/
theorem ker_p1DegreeHom_eq_range_characterDivisorHom :
    p1DegreeHom.ker = projectiveLineFan.characterDivisorHom.range := by
  ext D; rw [AddMonoidHom.mem_ker, p1DegreeHom_apply, AddMonoidHom.mem_range]
  refine ⟨fun hdeg ↦ ⟨p1CharOfInt (D p1PosRay), funext fun ρ ↦ ?_⟩,
    fun ⟨m, hm⟩ ↦ by subst hm; simp [characterDivisorHom_apply]⟩
  rcases eq_p1PosRay_or_eq_p1NegRay ρ with rfl | rfl
  · simp [p1CharOfInt_apply]
  · simp only [characterDivisorHom_apply, rayGenerator_p1NegRay, p1CharOfInt_apply,
      Pi.neg_apply, Pi.one_apply, mul_neg, mul_one]; omega

/-- Canonical group isomorphism `Cl(Φ_{ℙ¹}) ≃+ ℤ` induced by the degree homomorphism. -/
noncomputable def p1ClassGroupEquivInt : projectiveLineFan.WeilClassGroup ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_p1DegreeHom_eq_range_characterDivisorHom.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective p1DegreeHom p1DegreeHom_surjective)

/-- `p1ClassGroupEquivInt` sends the class of `D` to `p1DegreeHom D`. -/
@[simp, grind =] theorem p1ClassGroupEquivInt_mkClassGroup
    (D : projectiveLineFan.ToricWeilDivisor) :
    p1ClassGroupEquivInt (projectiveLineFan.mkClassGroup D) = p1DegreeHom D :=
  mkClassGroup_def projectiveLineFan ▸ rfl

/-- Canonical group isomorphism `Pic(Φ_{ℙ¹}) ≃+ ℤ` on the regular projective-line fan. -/
noncomputable def p1PicardGroupEquivInt : projectiveLineFan.CartierPicardGroup ≃+ ℤ :=
  isRegular_projectiveLineFan.picardEquivClass.trans p1ClassGroupEquivInt

/-- `p1PicardGroupEquivInt` sends the Picard class of `D` to `p1DegreeHom D.1`. -/
@[simp, grind =] theorem p1PicardGroupEquivInt_mkPicardGroup
    (D : projectiveLineFan.cartierSubgroup) :
    p1PicardGroupEquivInt (projectiveLineFan.mkPicardGroup D) = p1DegreeHom D.1 := by
  rw [p1PicardGroupEquivInt, AddEquiv.trans_apply, IsRegular.picardEquivClass_apply,
    projectiveLineFan.picardToClassHom_mkPicardGroup, p1ClassGroupEquivInt_mkClassGroup]

/-- Formula for `φ_D(v)` on `v 0 ≥ 0` on `projectiveLineFan`: `φ_D(v) = -(D ρ_+) * v 0`. -/
theorem eval_p1SupportFunction_of_nonneg (D : projectiveLineFan.cartierSubgroup) {v : Fin 1 → ℝ}
    (hv : 0 ≤ v 0) : (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v = -(D.1 p1PosRay : ℝ) * v 0 := by
  rw [SupportFun.eval_def, projectiveLineFan.cartierEquivSupportFunction_apply_of_mem_cone D
    affineRayCone_mem_projectiveLineFan (p1Cartier_pos_witness D.1)
    ((mem_affineRayCone_iff v).2 hv), realCharacter_p1CharOfInt, Int.cast_neg]

/-- Formula for `φ_D(v)` on `v 0 ≤ 0` on `projectiveLineFan`: `φ_D(v) = (D ρ_-) * v 0`. -/
theorem eval_p1SupportFunction_of_nonpos (D : projectiveLineFan.cartierSubgroup) {v : Fin 1 → ℝ}
    (hv : v 0 ≤ 0) : (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v = (D.1 p1NegRay : ℝ) * v 0 := by
  rw [SupportFun.eval_def, projectiveLineFan.cartierEquivSupportFunction_apply_of_mem_cone D
    negativeRayCone_mem_projectiveLineFan (p1Cartier_neg_witness D.1)
    ((mem_negativeRayCone_iff v).2 hv), realCharacter_p1CharOfInt]

private lemma eval_p1_eq_realCharacter_pos (D : projectiveLineFan.cartierSubgroup) {v}
    (hv : v ∈ affineRayCone) : (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v =
      projectiveLineFan.lattice.realCharacter (p1CharOfInt (-D.1 p1PosRay)) v := by
  rw [eval_p1SupportFunction_of_nonneg D ((mem_affineRayCone_iff v).1 hv),
    realCharacter_p1CharOfInt, Int.cast_neg]

private lemma eval_p1_eq_realCharacter_neg (D : projectiveLineFan.cartierSubgroup) {v}
    (hv : v ∈ negativeRayCone) : (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v =
      projectiveLineFan.lattice.realCharacter (p1CharOfInt (D.1 p1NegRay)) v := by
  rw [eval_p1SupportFunction_of_nonpos D ((mem_negativeRayCone_iff v).1 hv),
    realCharacter_p1CharOfInt]

private lemma p1_char_eq_of_eq_on_maxCone {D : projectiveLineFan.cartierSubgroup}
    {σ : PointedCone ℝ (Fin 1 → ℝ)} (hσ : σ ∈ projectiveLineFan.maxCones) {m m₀ : (Fin 1 → ℤ) →+ ℤ}
    (hm : ∀ v ∈ σ, (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v = projectiveLineFan.lattice.realCharacter m v)
    (hm₀ : ∀ v ∈ σ, (projectiveLineFan.cartierEquivSupportFunction D).eval
      isComplete_projectiveLineFan v = projectiveLineFan.lattice.realCharacter m₀ v) : m = m₀ :=
  ((projectiveLineFan.cartierEquivSupportFunction D).maxConeCharacter_unique
    isComplete_projectiveLineFan hσ hm).trans
    ((projectiveLineFan.cartierEquivSupportFunction D).maxConeCharacter_unique
      isComplete_projectiveLineFan hσ hm₀).symm

private lemma p1_eval_neg_one_sub (D : projectiveLineFan.cartierSubgroup) :
    projectiveLineFan.lattice.realCharacter (p1CharOfInt (-D.1 p1PosRay)) (-1) -
      (projectiveLineFan.cartierEquivSupportFunction D).eval isComplete_projectiveLineFan (-1) =
      (p1DegreeHom D.1 : ℝ) := by
  rw [eval_p1SupportFunction_of_nonpos D (by norm_num), realCharacter_p1CharOfInt,
    p1DegreeHom_apply]; simp only [Pi.neg_apply, Pi.one_apply, Int.cast_neg, Int.cast_add]; ring

/-- On `projectiveLineFan`, `φ_D` is upper convex if and only if `0 ≤ deg(D)`. -/
theorem isUpperConvex_projectiveLineFan_iff (D : projectiveLineFan.cartierSubgroup) :
    (projectiveLineFan.cartierEquivSupportFunction D).IsUpperConvex
      isComplete_projectiveLineFan ↔ 0 ≤ p1DegreeHom D.1 := by
  rw [(projectiveLineFan.cartierEquivSupportFunction D).isUpperConvex_iff_isCharUpperConvex
    isComplete_projectiveLineFan, SupportFun.isCharUpperConvex_iff]
  refine ⟨fun hchar ↦ ?_, fun hdeg σ hσ m hm v ↦ ?_⟩
  · have hle := hchar affineRayCone (mem_projectiveLineFan_maxCones.2 (Or.inl rfl))
      (p1CharOfInt (-D.1 p1PosRay)) (fun _ hv ↦ eval_p1_eq_realCharacter_pos D hv) (-1)
    have hr : (0 : ℝ) ≤ (p1DegreeHom D.1 : ℝ) := by linarith [p1_eval_neg_one_sub D]
    exact_mod_cast hr
  · have hdegR : (0 : ℝ) ≤ (D.1 p1PosRay : ℝ) + (D.1 p1NegRay : ℝ) := by exact_mod_cast hdeg
    rcases mem_projectiveLineFan_maxCones.1 hσ with rfl | rfl <;>
      rcases le_total 0 (v 0) with hv | hv
    · rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_pos D,
        realCharacter_p1CharOfInt, Int.cast_neg, eval_p1SupportFunction_of_nonneg D hv]
    · rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_pos D,
        realCharacter_p1CharOfInt, Int.cast_neg, eval_p1SupportFunction_of_nonpos D hv]; nlinarith
    · rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_neg D,
        realCharacter_p1CharOfInt, eval_p1SupportFunction_of_nonneg D hv]; nlinarith
    · rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_neg D,
        realCharacter_p1CharOfInt, eval_p1SupportFunction_of_nonpos D hv]

/-- On `projectiveLineFan`, `φ_D` is strictly upper convex across `maxCones` iff `0 < deg(D)`. -/
theorem isStrictlyUpperConvex_projectiveLineFan_iff (D : projectiveLineFan.cartierSubgroup) :
    (projectiveLineFan.cartierEquivSupportFunction D).IsStrictlyUpperConvex
      isComplete_projectiveLineFan ↔ 0 < p1DegreeHom D.1 := by
  refine ⟨fun hstrict ↦ ?_, fun hdeg ↦ ?_⟩
  · have hlt := hstrict.2 affineRayCone (mem_projectiveLineFan_maxCones.2 (Or.inl rfl))
      (p1CharOfInt (-D.1 p1PosRay)) (fun _ hv ↦ eval_p1_eq_realCharacter_pos D hv) (-1)
      (by rw [mem_affineRayCone_iff]; norm_num)
    have hr : (0 : ℝ) < (p1DegreeHom D.1 : ℝ) := by linarith [p1_eval_neg_one_sub D]
    exact_mod_cast hr
  · refine ⟨(isUpperConvex_projectiveLineFan_iff D).2 hdeg.le, fun σ hσ m hm v hv ↦ ?_⟩
    have hdegR : (0 : ℝ) < (D.1 p1PosRay : ℝ) + (D.1 p1NegRay : ℝ) := by exact_mod_cast hdeg
    rcases mem_projectiveLineFan_maxCones.1 hσ with rfl | rfl
    · have hv0 : v 0 < 0 := lt_of_not_ge (mt (mem_affineRayCone_iff v).2 hv)
      rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_pos D,
        realCharacter_p1CharOfInt, Int.cast_neg, eval_p1SupportFunction_of_nonpos D hv0.le]
      nlinarith
    · have hv0 : 0 < v 0 := lt_of_not_ge (mt (mem_negativeRayCone_iff v).2 hv)
      rw [p1_char_eq_of_eq_on_maxCone hσ hm fun _ ↦ eval_p1_eq_realCharacter_neg D,
        realCharacter_p1CharOfInt, eval_p1SupportFunction_of_nonneg D hv0.le]; nlinarith

/-- Characterization of `Γ_M(d • D_-)` on `projectiveLineFan`: `m ∈ Γ_M(d • D_-) ↔ 0 ≤ m 1 ≤ d`. -/
theorem mem_divisorGlobalSections_p1NegRay_iff (d : ℤ) (m : (Fin 1 → ℤ) →+ ℤ) :
    m ∈ projectiveLineFan.divisorGlobalSections (d • projectiveLineFan.primeWeilDivisor p1NegRay) ↔
      0 ≤ m 1 ∧ m 1 ≤ d := by
  rw [mem_divisorGlobalSections]; refine ⟨fun h ↦ ?_, fun ⟨h0, hd⟩ ρ ↦ ?_⟩
  · have hpos := h p1PosRay; have hneg := h p1NegRay
    rw [rayGenerator_p1PosRay, Pi.smul_apply,
      projectiveLineFan.primeWeilDivisor_of_ne p1PosRay_ne_p1NegRay, smul_zero, neg_zero] at hpos
    rw [rayGenerator_p1NegRay, map_neg, Pi.smul_apply, projectiveLineFan.primeWeilDivisor_self,
      smul_eq_mul, mul_one] at hneg; exact ⟨hpos, by omega⟩
  · rcases eq_p1PosRay_or_eq_p1NegRay ρ with rfl | rfl
    · simpa [projectiveLineFan.primeWeilDivisor_of_ne p1PosRay_ne_p1NegRay] using h0
    · rw [rayGenerator_p1NegRay, map_neg, Pi.smul_apply, projectiveLineFan.primeWeilDivisor_self,
        smul_eq_mul, mul_one]; omega

private lemma divisorGlobalSections_p1NegRay_eq_image_Icc (d : ℤ) :
    projectiveLineFan.divisorGlobalSections (d • projectiveLineFan.primeWeilDivisor p1NegRay) =
      p1CharOfInt '' Set.Icc 0 d := by
  ext m; rw [mem_divisorGlobalSections_p1NegRay_iff, Set.mem_image]
  refine ⟨fun hm ↦ ⟨m 1, hm, DFunLike.ext _ _ fun x ↦ ?_⟩, fun ⟨k, hk, h⟩ ↦ ?_⟩
  · have hx : x = x 0 • (1 : Fin 1 → ℤ) := by ext j; simp [Subsingleton.elim j 0]
    rw [p1CharOfInt_apply]; conv_rhs => rw [hx]; rw [map_zsmul, smul_eq_mul, mul_comm]
  · subst h; simpa [p1CharOfInt_apply] using hk

/-- For every `d : ℕ`, `Γ_M(d • D_-)` on `projectiveLineFan` has cardinality `d + 1`. -/
theorem ncard_divisorGlobalSections_p1NegRay (d : ℕ) : (projectiveLineFan.divisorGlobalSections
    ((d : ℤ) • projectiveLineFan.primeWeilDivisor p1NegRay)).ncard = d + 1 := by
  have hinj : Function.Injective p1CharOfInt := fun _ _ h ↦ by
    simpa [p1CharOfInt_apply] using DFunLike.congr_fun h 1
  rw [divisorGlobalSections_p1NegRay_eq_image_Icc, Set.ncard_image_of_injective _ hinj,
    ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]; omega

/-- For every integer `d ≥ 0`, `((Γ_M(d • D_-)).ncard : ℤ) = d + 1`. -/
theorem ncard_divisorGlobalSections_p1NegRay_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    ((projectiveLineFan.divisorGlobalSections
      (d • projectiveLineFan.primeWeilDivisor p1NegRay)).ncard : ℤ) = d + 1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  exact_mod_cast ncard_divisorGlobalSections_p1NegRay n

/-- For every negative integer `d < 0`, `Γ_M(d • D_-)` on `projectiveLineFan` is empty. -/
theorem divisorGlobalSections_p1NegRay_eq_empty_of_neg {d : ℤ} (hd : d < 0) :
    projectiveLineFan.divisorGlobalSections (d • projectiveLineFan.primeWeilDivisor p1NegRay) =
      ∅ := by ext m; rw [mem_divisorGlobalSections_p1NegRay_iff]; simp; omega

/-- Positive witness: `projectiveLineFan` carries a strictly upper convex support function. -/
theorem exists_isStrictlyUpperConvex_projectiveLineFan : ∃ φ : projectiveLineFan.SupportFun,
    φ.IsStrictlyUpperConvex isComplete_projectiveLineFan :=
  ⟨projectiveLineFan.cartierEquivSupportFunction ⟨_, mem_cartierSubgroup.2
    (isCartierDivisor_projectiveLineFan (projectiveLineFan.primeWeilDivisor p1NegRay))⟩,
    (isStrictlyUpperConvex_projectiveLineFan_iff _).2
      (p1DegreeHom_primeWeilDivisor_neg.symm ▸ zero_lt_one)⟩

/-- Separating witness: `projectiveLineFan` has an upper convex non-strict support function. -/
theorem exists_isUpperConvex_and_not_isStrictlyUpperConvex_projectiveLineFan :
    ∃ φ : projectiveLineFan.SupportFun, φ.IsUpperConvex isComplete_projectiveLineFan ∧
      ¬ φ.IsStrictlyUpperConvex isComplete_projectiveLineFan :=
  ⟨projectiveLineFan.cartierEquivSupportFunction 0, (isUpperConvex_projectiveLineFan_iff 0).2
    (by simp), mt (isStrictlyUpperConvex_projectiveLineFan_iff 0).1 (by simp)⟩

/-- Negative witness: `projectiveLineFan` carries a non-upper-convex support function. -/
theorem exists_not_isUpperConvex_projectiveLineFan : ∃ φ : projectiveLineFan.SupportFun,
    ¬ φ.IsUpperConvex isComplete_projectiveLineFan ∧
      ¬ φ.IsCharUpperConvex isComplete_projectiveLineFan := by
  let D : projectiveLineFan.cartierSubgroup := ⟨-projectiveLineFan.primeWeilDivisor p1NegRay,
    mem_cartierSubgroup.2 (isCartierDivisor_projectiveLineFan _)⟩
  have hnot := mt (isUpperConvex_projectiveLineFan_iff D).1 (by
    change ¬ 0 ≤ p1DegreeHom (-_); rw [map_neg, p1DegreeHom_primeWeilDivisor_neg]; omega)
  exact ⟨_, hnot, mt (SupportFun.isUpperConvex_iff_isCharUpperConvex _ _).2 hnot⟩
end ProjectiveLine
end Fan
end TauCeti.Toric
