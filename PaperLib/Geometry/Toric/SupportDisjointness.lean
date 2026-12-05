module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Toric.Algebraic.Cone.Inf
import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

/-!
# Rational Support Functions, Support Disjointness, Fan Refinements, and Conical Monge–Ampère

For a finite toric fan `Φ : Fan i` in an integral lattice `i : N →+ V`, this module develops the
piecewise-linear and convex-analytic foundations for torus-invariant `ℚ`-Cartier divisors:

- **Rational support functions (`Fan.RatSupportFunction`)**: functions `Φ.support → ℝ` agreeing on
  each cone `σ ∈ Φ.cones` with a rational multiple `(q : ℝ) * Φ.lattice.realCharacter m x`, with
  `AddCommGroup` and `Module ℚ` structures, canonical embedding `SupportFunction.toRat`,
  contravariant `ℚ`-linear pullback `RatSupportFunction.comap`, and denominator clearing
  `exists_pos_nsmul_eq_supportFunction`.
- **Cone-support disjointness**: the cone-hyperplane avoidance lemma
  `exists_forall_eq_zero_of_prod_eq_zero_on_cone`, the toric divisor support
  `Fan.toricDivisorSupport` (characterized by rays in `mem_toricDivisorSupport_iff_exists_ray`),
  and the complete-fan disjointness equivalence
  `iInter_toricDivisorSupport_eq_empty_iff`.
- **Fan refinements, linear-equivalence preimages, and chamber realization**:
  `Fan.commonRefinement`, `IsIntegralLattice.extendLinearEquivOfInjective`,
  `Fan.preimageOfLinearEquiv`, and simultaneous complete-fan realization of finite rational minima
  (`exists_complete_fan_realizing_ratMin`, `exists_complete_fan_realizing_fin_ratMin`).
- **Conical Monge–Ampère Dirac mass**: for convex positively homogeneous `f : E → ℝ` on a
  finite-dimensional real inner product space, `subdifferential_subset_frontier_of_ne_zero`,
  `mongeAmpereMeasure_of_posHom_eq_dirac`, and `integral_posHom_mongeAmpereMeasure_eq_zero`.
- **Examples**: disjoint and overlapping support-function examples on `projectiveLineFan`,
  plus the one-dimensional example `x ↦ |x|` with `MA(abs) = 2 • δ_0`.

## Main declarations

- `TauCeti.Toric.Fan.RatSupportFunction`, `TauCeti.Toric.Fan.SupportFunction.toRat`,
  `TauCeti.Toric.Fan.RatSupportFunction.comap`,
  `TauCeti.Toric.Fan.RatSupportFunction.exists_pos_nsmul_eq_supportFunction`.
- `TauCeti.Toric.exists_forall_eq_zero_of_prod_eq_zero_on_cone`,
  `TauCeti.Toric.Fan.toricDivisorSupport`,
  `TauCeti.Toric.Fan.mem_toricDivisorSupport_iff_exists_ray`,
  `TauCeti.Toric.Fan.iInter_toricDivisorSupport_eq_empty_iff`.
- `TauCeti.Toric.Fan.commonRefinement`, `TauCeti.Toric.Fan.commonRefinement_isSubdivision_left`,
  `TauCeti.Toric.Fan.commonRefinement_isSubdivision_right`,
  `TauCeti.Toric.IsIntegralLattice.extendLinearEquivOfInjective`,
  `TauCeti.Toric.Fan.preimageOfLinearEquiv`, `TauCeti.Toric.Fan.preimageOfLinearEquivHom`,
  `TauCeti.Toric.exists_complete_fan_realizing_ratMin`,
  `TauCeti.Toric.exists_complete_fan_realizing_fin_ratMin`.
- `TauCeti.Toric.subdifferential_subset_frontier_of_ne_zero`,
  `TauCeti.Toric.mongeAmpereMeasure_of_posHom_eq_dirac`,
  `TauCeti.Toric.integral_posHom_mongeAmpereMeasure_eq_zero`.
- `TauCeti.Toric.p1DisjointRatSupportPair`, `TauCeti.Toric.p1OverlappingRatSupportPair`,
  `TauCeti.Toric.mongeAmpereMeasure_abs_eq_two_dirac`.
-/

public section

open scoped BigOperators ENNReal

namespace TauCeti.Toric

/-! ### 1. Rational support functions on toric fans -/

namespace Fan

section RatSupportFunctionSection

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A *rational support function* (torus-invariant `ℚ`-Cartier divisor) on a finite fan `Φ` is a
function `Φ.support → ℝ` agreeing on each cone `σ ∈ Φ.cones` with a rational multiple of the real
extension of an integral character `m : N →+ ℤ`. -/
structure RatSupportFunction (Φ : Fan i) where
  /-- Pointwise real values on the fan support `Φ.support`. -/
  toFun : Φ.support → ℝ
  /-- On every cone of `Φ`, `toFun` agrees with `(q : ℝ) * realCharacter m` for some `q : ℚ` and
  `m : N →+ ℤ`. -/
  exists_rat_character : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones),
    ∃ (q : ℚ) (m : N →+ ℤ), ∀ (x : V) (hx : x ∈ σ),
      toFun ⟨x, Φ.subset_support hσ hx⟩ = (q : ℝ) * Φ.lattice.realCharacter m x

namespace RatSupportFunction

variable {Φ : Fan i}

/-- `RatSupportFunction Φ` coerces injectively to functions `Φ.support → ℝ`. -/
instance instFunLike : FunLike (RatSupportFunction Φ) Φ.support ℝ :=
  ⟨toFun, fun φ₁ φ₂ h ↦ by cases φ₁; cases φ₂; congr⟩

/-- The underlying `toFun` field of a rational support function equals its function coercion. -/
@[simp] theorem toFun_eq_coe (φ : RatSupportFunction Φ) : φ.toFun = ⇑φ := (rfl)

/-- Coercing a constructed `RatSupportFunction` recovers its underlying function. -/
@[simp] theorem coe_mk (f : Φ.support → ℝ)
    (hf : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ (q : ℚ) (m : N →+ ℤ),
      ∀ (x : V) (hx : x ∈ σ), f ⟨x, Φ.subset_support hσ hx⟩ =
        (q : ℝ) * Φ.lattice.realCharacter m x) :
    ⇑(⟨f, hf⟩ : RatSupportFunction Φ) = f := (rfl)

/-- Two rational support functions are equal iff they agree at every point of `Φ.support`. -/
@[ext] theorem ext {φ₁ φ₂ : RatSupportFunction Φ} (h : ∀ x : Φ.support, φ₁ x = φ₂ x) :
    φ₁ = φ₂ := DFunLike.ext φ₁ φ₂ h

private lemma exists_rat_character_add (Φ : Fan i) (q₁ q₂ : ℚ) (m₁ m₂ : N →+ ℤ) :
    ∃ (q : ℚ) (m : N →+ ℤ), ∀ x : V,
      (q₁ : ℝ) * Φ.lattice.realCharacter m₁ x + (q₂ : ℝ) * Φ.lattice.realCharacter m₂ x =
        (q : ℝ) * Φ.lattice.realCharacter m x := by
  let a : ℤ := q₁.num * q₂.den
  let b : ℤ := q₂.num * q₁.den
  refine ⟨((q₁.den * q₂.den : ℚ))⁻¹, a • m₁ + b • m₂, fun x ↦ ?_⟩
  have hd₁ : (q₁.den : ℝ) ≠ 0 := by exact_mod_cast q₁.den_ne_zero
  have hd₂ : (q₂.den : ℝ) ≠ 0 := by exact_mod_cast q₂.den_ne_zero
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul, a, b]
  push_cast
  rw [Rat.cast_def q₁, Rat.cast_def q₂]
  field_simp

/-- Zero rational support function on `Φ`. -/
instance instZero : Zero (RatSupportFunction Φ) :=
  ⟨⟨0, fun _ _ ↦ ⟨0, 0, fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise sum of two rational support functions on `Φ`. -/
instance instAdd : Add (RatSupportFunction Φ) := ⟨fun φ₁ φ₂ ↦ ⟨φ₁ + φ₂, fun σ hσ ↦ by
  obtain ⟨q₁, m₁, hm₁⟩ := φ₁.exists_rat_character σ hσ
  obtain ⟨q₂, m₂, hm₂⟩ := φ₂.exists_rat_character σ hσ
  obtain ⟨q, m, hqm⟩ := exists_rat_character_add Φ q₁ q₂ m₁ m₂
  exact ⟨q, m, fun x hx ↦ by
    simp only [Pi.add_apply, ← hqm x, ← hm₁ x hx, ← hm₂ x hx, toFun_eq_coe]⟩⟩⟩

/-- Pointwise negation of a rational support function on `Φ`. -/
instance instNeg : Neg (RatSupportFunction Φ) := ⟨fun φ ↦ ⟨-φ, fun σ hσ ↦ by
  obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
  exact ⟨-q, m, fun x hx ↦ by
    simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, ← hm x hx, toFun_eq_coe]⟩⟩⟩

/-- Pointwise difference of two rational support functions on `Φ`. -/
instance instSub : Sub (RatSupportFunction Φ) := ⟨fun φ₁ φ₂ ↦ ⟨φ₁ - φ₂, fun σ hσ ↦ by
  obtain ⟨q₁, m₁, hm₁⟩ := φ₁.exists_rat_character σ hσ
  obtain ⟨q₂, m₂, hm₂⟩ := φ₂.exists_rat_character σ hσ
  obtain ⟨q, m, hqm⟩ := exists_rat_character_add Φ q₁ (-q₂) m₁ m₂
  refine ⟨q, m, fun x hx ↦ ?_⟩
  have h1 := hm₁ x hx; have h2 := hm₂ x hx; have h3 := hqm x
  simp only [Rat.cast_neg, neg_mul] at h3
  simp only [Pi.sub_apply, toFun_eq_coe] at h1 h2 ⊢; linarith⟩⟩

/-- Natural-number scalar multiplication on rational support functions. -/
instance instSMulNat : SMul ℕ (RatSupportFunction Φ) := ⟨fun n φ ↦ ⟨n • ⇑φ, fun σ hσ ↦ by
  obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
  exact ⟨(n : ℚ) * q, m, fun x hx ↦ by
    simp only [Pi.smul_apply, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, mul_assoc,
      ← hm x hx, toFun_eq_coe]⟩⟩⟩

/-- Integer scalar multiplication on rational support functions. -/
instance instSMulInt : SMul ℤ (RatSupportFunction Φ) := ⟨fun z φ ↦ ⟨z • ⇑φ, fun σ hσ ↦ by
  obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
  exact ⟨(z : ℚ) * q, m, fun x hx ↦ by
    simp only [Pi.smul_apply, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_assoc,
      ← hm x hx, toFun_eq_coe]⟩⟩⟩

/-- Rational scalar multiplication on rational support functions. -/
instance instSMulRat : SMul ℚ (RatSupportFunction Φ) := ⟨fun c φ ↦ ⟨fun x ↦ (c : ℝ) * φ x,
  fun σ hσ ↦ by
    obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
    exact ⟨c * q, m, fun x hx ↦ by simp only [Rat.cast_mul, mul_assoc, ← hm x hx, toFun_eq_coe]⟩⟩⟩

/-- Pointwise evaluation of the zero rational support function. -/
@[simp, grind =] theorem zero_apply (x : Φ.support) : (0 : RatSupportFunction Φ) x = 0 := (rfl)

/-- Pointwise evaluation of a sum of rational support functions. -/
@[simp, grind =] theorem add_apply (φ₁ φ₂ : RatSupportFunction Φ) (x : Φ.support) :
    (φ₁ + φ₂) x = φ₁ x + φ₂ x := (rfl)

/-- Pointwise evaluation of the negation of a rational support function. -/
@[simp, grind =] theorem neg_apply (φ : RatSupportFunction Φ) (x : Φ.support) :
    (-φ) x = -φ x := (rfl)

/-- Pointwise evaluation of a difference of rational support functions. -/
@[simp, grind =] theorem sub_apply (φ₁ φ₂ : RatSupportFunction Φ) (x : Φ.support) :
    (φ₁ - φ₂) x = φ₁ x - φ₂ x := (rfl)

/-- Pointwise evaluation of a natural multiple of a rational support function. -/
@[simp, grind =] theorem nsmul_apply (n : ℕ) (φ : RatSupportFunction Φ) (x : Φ.support) :
    (n • φ) x = n • φ x := (rfl)

/-- Pointwise evaluation of an integer multiple of a rational support function. -/
@[simp, grind =] theorem zsmul_apply (z : ℤ) (φ : RatSupportFunction Φ) (x : Φ.support) :
    (z • φ) x = z • φ x := (rfl)

/-- Pointwise evaluation of a rational scalar multiple of a rational support function. -/
@[simp, grind =] theorem qsmul_apply (c : ℚ) (φ : RatSupportFunction Φ) (x : Φ.support) :
    (c • φ) x = (c : ℝ) * φ x := (rfl)

/-- `RatSupportFunction Φ` forms an additive commutative group under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (RatSupportFunction Φ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `RatSupportFunction Φ` is a `ℚ`-vector space under pointwise operations. -/
instance instModuleRat : Module ℚ (RatSupportFunction Φ) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

/-- Every rational support function vanishes at the origin whenever `0 ∈ Φ.support`. -/
@[simp]
theorem map_zero (φ : RatSupportFunction Φ) (h0 : (0 : V) ∈ Φ.support) : φ ⟨0, h0⟩ = 0 := by
  obtain ⟨σ, hσ, -⟩ := Φ.mem_support.1 h0
  obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
  simpa using hm 0 (zero_mem σ)

/-- Every rational support function is positively homogeneous on `Φ.support`. -/
theorem map_smul_of_nonneg (φ : RatSupportFunction Φ) {c : ℝ} (hc : 0 ≤ c) (x : Φ.support) :
    φ ⟨c • x.1, Φ.smul_mem_support hc x.2⟩ = c * φ x := by
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 x.2
  obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
  have hcx := hm (c • x.1) (σ.smul_mem hc hxσ)
  have hx := hm x.1 hxσ
  simp only [toFun_eq_coe, map_smul, smul_eq_mul] at hcx hx
  rw [hcx, hx]
  ring

/-- Clearing denominators over the finite fan `Φ.cones`: every rational support function has a
positive natural multiple equal to an integral `SupportFunction Φ`. -/
theorem exists_pos_nsmul_eq_supportFunction (φ : RatSupportFunction Φ) :
    ∃ n : ℕ, 0 < n ∧ ∃ ψ : SupportFunction Φ, ∀ x : Φ.support, (n : ℝ) * φ x = ψ x := by
  classical
  have : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  choose q m hqm using fun σ : Φ.cones ↦ φ.exists_rat_character σ.1 σ.2
  let n : ℕ := ∏ σ : Φ.cones, (q σ).den
  have hn : 0 < n := Finset.prod_pos fun σ _ ↦ (q σ).pos
  refine ⟨n, hn, ⟨fun x ↦ (n : ℝ) * φ x, fun σ hσ ↦ ?_⟩, fun _ ↦ rfl⟩
  let σ' : Φ.cones := ⟨σ, hσ⟩
  have hdvd : (q σ').den ∣ n := Finset.dvd_prod_of_mem (fun τ : Φ.cones ↦ (q τ).den)
    (Finset.mem_univ σ')
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨((k : ℤ) * (q σ').num) • m σ', fun x hx ↦ ?_⟩
  have hval : φ ⟨x, Φ.subset_support hσ hx⟩ = (q σ' : ℝ) * Φ.lattice.realCharacter (m σ') x :=
    hqm σ' x hx
  have hden : ((q σ').den : ℝ) ≠ 0 := by exact_mod_cast (q σ').den_ne_zero
  rw [hval, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hk, Rat.cast_def]
  push_cast
  field_simp

section Comap

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'}
  {Ψ : Fan i'}

/-- Contravariant `ℚ`-linear pullback of rational support functions along a fan morphism
`f : FanHom Φ Ψ`. -/
noncomputable def comap (f : FanHom Φ Ψ) : RatSupportFunction Ψ →ₗ[ℚ] RatSupportFunction Φ where
  toFun φ :=
    { toFun := fun x ↦ φ ⟨f.realMap x.1, f.mapsTo_support x.2⟩
      exists_rat_character := fun σ hσ ↦ by
        obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
        obtain ⟨q, m, hm⟩ := φ.exists_rat_character τ hτ
        refine ⟨q, m.comp f.latticeMap, fun x hx ↦ ?_⟩
        rw [Φ.lattice.realCharacter_comp Ψ.lattice f.latticeMap f.realMap f.map_lattice m]
        exact hm (f.realMap x) (hστ ⟨x, hx, rfl⟩) }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of the pulled-back rational support function `comap f φ`. -/
@[simp, grind =]
theorem comap_apply (f : FanHom Φ Ψ) (φ : RatSupportFunction Ψ) (x : Φ.support) :
    comap f φ x = φ ⟨f.realMap x.1, f.mapsTo_support x.2⟩ := (rfl)

/-- Pulling back rational support functions along `FanHom.id` is the identity. -/
@[simp]
theorem comap_id : comap (FanHom.id Φ) = LinearMap.id (R := ℚ) (M := RatSupportFunction Φ) := by
  ext φ x; simp

/-- Contravariant functoriality of `RatSupportFunction.comap`. -/
@[simp]
theorem comap_comp {N'' V'' : Type*} [AddCommGroup N''] [AddCommGroup V''] [Module ℝ V'']
    {i'' : N'' →+ V''} {Ω : Fan i''} (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    comap (g.comp f) = (comap f).comp (comap g) := by
  ext φ x; simp

end Comap

end RatSupportFunction

/-- Canonical additive embedding of integral support functions `SupportFunction Φ` into
`RatSupportFunction Φ`. -/
def SupportFunction.toRat (Φ : Fan i) : SupportFunction Φ →+ RatSupportFunction Φ where
  toFun ψ :=
    { toFun := ⇑ψ
      exists_rat_character := fun σ hσ ↦ by
        obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
        exact ⟨1, m, fun x hx ↦ by simpa using hm x hx⟩ }
  map_zero' := RatSupportFunction.ext fun _ ↦ rfl
  map_add' _ _ := RatSupportFunction.ext fun _ ↦ rfl

/-- Pointwise evaluation of `SupportFunction.toRat`. -/
@[simp, grind =]
theorem SupportFunction.toRat_apply (Φ : Fan i) (ψ : SupportFunction Φ) (x : Φ.support) :
    SupportFunction.toRat Φ ψ x = ψ x := (rfl)

/-- `SupportFunction.toRat` is injective. -/
theorem SupportFunction.toRat_injective (Φ : Fan i) :
    Function.Injective (SupportFunction.toRat Φ) := fun _ _ h ↦
  SupportFunction.ext fun x ↦ DFunLike.congr_fun h x

end RatSupportFunctionSection

end Fan

/-! ### 2. Cone-hyperplane avoidance and cone-support disjointness -/

section SupportDisjointness

/-- **Cone-hyperplane avoidance.** If a finite product of real linear functionals vanishes
identically on a pointed cone `σ`, then one of the functionals vanishes identically on `σ`. -/
theorem exists_forall_eq_zero_of_prod_eq_zero_on_cone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} {n : ℕ} (F : Fin n → V →ₗ[ℝ] ℝ)
    (hprod : ∀ x ∈ σ, ∏ j : Fin n, F j x = 0) :
    ∃ j : Fin n, ∀ x ∈ σ, F j x = 0 := by
  by_contra h
  push Not at h
  have hstep : ∀ k ≤ n, ∃ v ∈ σ, ∀ j : Fin n, (j : ℕ) < k → F j v ≠ 0 := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨0, zero_mem σ, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hvσ, hv⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin n := ⟨k, hk⟩
      obtain ⟨w, hwσ, hw⟩ := h j₀
      let bad : Set ℝ := ⋃ j : {j : Fin n // (j : ℕ) ≤ k}, {t : ℝ | F j.1 (v + t • w) = 0}
      have hbad_fin : bad.Finite := Set.finite_iUnion fun ⟨j, hj⟩ ↦
        (Set.finite_singleton (-(F j v / F j w))).subset fun t ht ↦ by
          simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ht
          by_cases hfw : F j w = 0
          · have hjlt : (j : ℕ) < k :=
              lt_of_le_of_ne hj fun heq ↦ hw ((Fin.ext heq : j = j₀) ▸ hfw)
            exact absurd (by simpa [hfw] using ht) (hv j hjlt)
          · simp only [Set.mem_singleton_iff]; field_simp [hfw]; linarith
      obtain ⟨t, htpos, htnot⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff hbad_fin).nonempty
      exact ⟨v + t • w, σ.add_mem hvσ (σ.smul_mem (le_of_lt htpos) hwσ),
        fun j hj hzero ↦ htnot (Set.mem_iUnion.2 ⟨⟨j, Nat.lt_succ_iff.1 hj⟩, hzero⟩)⟩
  obtain ⟨v, hvσ, hv⟩ := hstep n le_rfl
  exact (Finset.prod_ne_zero_iff.2 fun j _ ↦ hv j j.isLt) (hprod v hvσ)

namespace Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The *toric divisor support* of a rational support function `φ` on `Φ`: the set of cones
`σ ∈ Φ.cones` on which `φ` does not vanish identically (corresponding to torus orbits meeting
`Supp(D_φ)`). -/
def toricDivisorSupport (Φ : Fan i) (φ : RatSupportFunction Φ) : Set (PointedCone ℝ V) :=
  {σ | ∃ hσ : σ ∈ Φ.cones, ∃ (x : V) (hx : x ∈ σ), φ ⟨x, Φ.subset_support hσ hx⟩ ≠ 0}

/-- Definitional unfolding of `Fan.toricDivisorSupport`. -/
theorem toricDivisorSupport_def (Φ : Fan i) (φ : RatSupportFunction Φ) :
    toricDivisorSupport Φ φ =
      {σ | ∃ hσ : σ ∈ Φ.cones, ∃ (x : V) (hx : x ∈ σ), φ ⟨x, Φ.subset_support hσ hx⟩ ≠ 0} := (rfl)

/-- Membership criterion for `Fan.toricDivisorSupport`. -/
theorem mem_toricDivisorSupport_iff {Φ : Fan i} {φ : RatSupportFunction Φ} {σ : PointedCone ℝ V} :
    σ ∈ toricDivisorSupport Φ φ ↔
      ∃ hσ : σ ∈ Φ.cones, ∃ (x : V) (hx : x ∈ σ), φ ⟨x, Φ.subset_support hσ hx⟩ ≠ 0 := Iff.rfl

/-- The zero cone never belongs to `toricDivisorSupport Φ φ`. -/
theorem bot_notMem_toricDivisorSupport (Φ : Fan i) (φ : RatSupportFunction Φ) :
    (⊥ : PointedCone ℝ V) ∉ toricDivisorSupport Φ φ := by
  rintro ⟨hbot, x, hx, hne⟩
  rw [Submodule.mem_bot] at hx; subst hx
  exact hne (φ.map_zero (Φ.subset_support hbot (zero_mem _)))

/-- A cone `σ ∈ Φ.cones` belongs to `toricDivisorSupport Φ φ` iff `φ` is nonzero on the primitive
generator of some ray `ρ ≤ σ`. -/
theorem mem_toricDivisorSupport_iff_exists_ray {Φ : Fan i} {φ : RatSupportFunction Φ}
    {σ : PointedCone ℝ V} :
    σ ∈ toricDivisorSupport Φ φ ↔
      ∃ hσ : σ ∈ Φ.cones, ∃ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ, hσ⟩ ∧
        φ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ ≠ 0 := by
  constructor
  · rintro ⟨hσ, x, hxσ, hne⟩
    refine ⟨hσ, ?_⟩
    by_contra hall; push Not at hall
    obtain ⟨q, m, hm⟩ := φ.exists_rat_character σ hσ
    let F : V →ₗ[ℝ] ℝ := (q : ℝ) • Φ.lattice.realCharacter m
    have hx_hull : x ∈ PointedCone.hull ℝ
        ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
      rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
    have hker : (i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩} ⊆
        (LinearMap.ker F : Set V) := by
      rintro _ ⟨ρ, hρ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Function.comp_apply,
        ← show φ ⟨_, _⟩ = F _ from hm _ (Φ.rayGenerator_mem_of_le hρ)]
      exact hall ρ hρ
    exact hne ((hm x hxσ).trans ((Submodule.span_le.2 hker) (PointedCone.hull_le_span ℝ _ hx_hull)))
  · rintro ⟨hσ, ρ, hρ, hne⟩
    exact ⟨hσ, i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_of_le hρ, hne⟩

/-- **Cone-support disjointness characterization.** On a complete fan `Φ`, the toric divisor
supports of finitely many rational support functions `φ₀, …, φ_{n-1}` have empty intersection if
and only if the pointwise product `∏ j, φ j x` vanishes identically on `V`. -/
theorem iInter_toricDivisorSupport_eq_empty_iff {Φ : Fan i} (hΦ : Φ.IsComplete) {n : ℕ}
    (φ : Fin n → RatSupportFunction Φ) :
    (⋂ j : Fin n, toricDivisorSupport Φ (φ j)) = ∅ ↔
      ∀ x : V, ∏ j : Fin n, φ j ⟨x, hΦ.mem_support x⟩ = 0 := by
  constructor
  · intro hempty x
    obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hΦ x
    have hnot : σ ∉ ⋂ j : Fin n, toricDivisorSupport Φ (φ j) := by simp [hempty]
    rw [Set.mem_iInter] at hnot; push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by_contra fun hne ↦ hj ⟨hσ, x, hxσ, hne⟩)
  · intro hprod
    rw [Set.eq_empty_iff_forall_notMem]
    intro σ hσmem
    rw [Set.mem_iInter] at hσmem
    cases n with
    | zero => simpa using hprod 0
    | succ m =>
      have hσ : σ ∈ Φ.cones := (hσmem 0).1
      choose q ch hqch using fun j : Fin (m + 1) ↦ (φ j).exists_rat_character σ hσ
      let F : Fin (m + 1) → V →ₗ[ℝ] ℝ := fun j ↦ (q j : ℝ) • Φ.lattice.realCharacter (ch j)
      have hprodF : ∀ x ∈ σ, ∏ j : Fin (m + 1), F j x = 0 := fun x hx ↦
        (Finset.prod_congr rfl fun j _ ↦ (hqch j x hx).symm).trans (hprod x)
      obtain ⟨j, hj⟩ := exists_forall_eq_zero_of_prod_eq_zero_on_cone F hprodF
      obtain ⟨_, x, hxσ, hne⟩ := hσmem j
      exact hne ((hqch j x hxσ).trans (hj x hxσ))

end Fan

end SupportDisjointness

/-! ### 3. Common refinements, linear-equivalence preimages, and chamber fans -/

section FanRefinementAndPreimage

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

namespace Fan

/-- The *common refinement* of two finite fans `Φ₁, Φ₂` in the same lattice: the fan generated by
all pairwise intersections `σ₁ ⊓ σ₂` (`σ₁ ∈ Φ₁.cones`, `σ₂ ∈ Φ₂.cones`) and their faces. -/
def commonRefinement (Φ₁ Φ₂ : Fan i) : Fan i :=
  Fan.ofCones Φ₁.lattice
    {τ | ∃ σ₁ ∈ Φ₁.cones, ∃ σ₂ ∈ Φ₂.cones, τ = σ₁ ⊓ σ₂}
    (((Φ₁.finite_cones.prod Φ₂.finite_cones).image (fun p ↦ p.1 ⊓ p.2)).subset <| by
      rintro τ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩; exact ⟨(σ₁, σ₂), ⟨hσ₁, hσ₂⟩, rfl⟩)
    (by
      rintro τ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
      exact (Φ₁.isToricCone hσ₁).inf Φ₁.lattice.isBaseChange.liftBaseChange_injective
        (Φ₂.isToricCone hσ₂))
    (by
      rintro τ₁ τ₂ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ ⟨σ₁', hσ₁', σ₂', hσ₂', rfl⟩
      have h12 := (Φ₁.inf_isFaceOf_left hσ₁ hσ₁').inf (Φ₂.inf_isFaceOf_left hσ₂ hσ₂')
      rwa [show (σ₁ ⊓ σ₁') ⊓ (σ₂ ⊓ σ₂') = (σ₁ ⊓ σ₂) ⊓ (σ₁' ⊓ σ₂') by ac_rfl] at h12)

/-- Characterization of the cones of `commonRefinement Φ₁ Φ₂`. -/
theorem mem_commonRefinement_cones (Φ₁ Φ₂ : Fan i) {τ : PointedCone ℝ V} :
    τ ∈ (Φ₁.commonRefinement Φ₂).cones ↔
      ∃ σ₁ ∈ Φ₁.cones, ∃ σ₂ ∈ Φ₂.cones, τ.IsFaceOf (σ₁ ⊓ σ₂) := by
  simp only [commonRefinement, mem_ofCones_cones, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, h⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, h⟩,
    fun ⟨σ₁, hσ₁, σ₂, hσ₂, h⟩ ↦ ⟨σ₁ ⊓ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, h⟩⟩

/-- The support of `Φ₁.commonRefinement Φ₂` is `Φ₁.support ∩ Φ₂.support`. -/
@[simp]
theorem commonRefinement_support_eq_inter (Φ₁ Φ₂ : Fan i) :
    (Φ₁.commonRefinement Φ₂).support = Φ₁.support ∩ Φ₂.support := by
  ext x
  simp only [commonRefinement, support_ofCones, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Fan.mem_support]
  exact ⟨fun ⟨_, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩ ↦ ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩,
    fun ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩ ↦ ⟨σ₁ ⊓ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩⟩

/-- When `Φ₁` and `Φ₂` have equal supports, their common refinement has the same support. -/
theorem commonRefinement_support (Φ₁ Φ₂ : Fan i) (hsupp : Φ₁.support = Φ₂.support) :
    (Φ₁.commonRefinement Φ₂).support = Φ₁.support := by
  rw [commonRefinement_support_eq_inter, hsupp, Set.inter_self]

/-- When `Φ₁.support = Φ₂.support`, `Φ₁.commonRefinement Φ₂` is a subdivision of `Φ₁`. -/
theorem commonRefinement_isSubdivision_left (Φ₁ Φ₂ : Fan i) (hsupp : Φ₁.support = Φ₂.support) :
    (Φ₁.commonRefinement Φ₂).IsSubdivision Φ₁ where
  exists_cone_le τ hτ := by
    obtain ⟨σ₁, hσ₁, _, _, hface⟩ := (mem_commonRefinement_cones Φ₁ Φ₂).1 hτ
    exact ⟨σ₁, hσ₁, hface.le.trans inf_le_left⟩
  support_eq := commonRefinement_support Φ₁ Φ₂ hsupp

/-- When `Φ₁.support = Φ₂.support`, `Φ₁.commonRefinement Φ₂` is a subdivision of `Φ₂`. -/
theorem commonRefinement_isSubdivision_right (Φ₁ Φ₂ : Fan i) (hsupp : Φ₁.support = Φ₂.support) :
    (Φ₁.commonRefinement Φ₂).IsSubdivision Φ₂ where
  exists_cone_le τ hτ := by
    obtain ⟨_, _, σ₂, hσ₂, hface⟩ := (mem_commonRefinement_cones Φ₁ Φ₂).1 hτ
    exact ⟨σ₂, hσ₂, hface.le.trans inf_le_right⟩
  support_eq := (commonRefinement_support Φ₁ Φ₂ hsupp).trans hsupp

/-- The common refinement of two complete fans is complete. -/
theorem IsComplete.commonRefinement {Φ₁ Φ₂ : Fan i} (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) :
    (Φ₁.commonRefinement Φ₂).IsComplete := by
  rw [Fan.isComplete_iff]
  intro x
  obtain ⟨σ₁, hσ₁, hx₁⟩ := Φ₁.isComplete_iff.1 h₁ x
  obtain ⟨σ₂, hσ₂, hx₂⟩ := Φ₂.isComplete_iff.1 h₂ x
  exact ⟨σ₁ ⊓ σ₂,
    (mem_commonRefinement_cones Φ₁ Φ₂).2 ⟨σ₁, hσ₁, σ₂, hσ₂, PointedCone.IsFaceOf.refl _⟩,
    hx₁, hx₂⟩

end Fan

section PreimageFan

variable {N₁ N₂ V₁ V₂ : Type*} [AddCommGroup N₁] [AddCommGroup N₂]
  [AddCommGroup V₁] [AddCommGroup V₂] [Module ℝ V₁] [Module ℝ V₂]
  {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}

/-- If `H : N₁ →+ N₂` is an injective homomorphism between integral lattices of equal real
dimension, then its real-linear extension `hi₁.extend i₂ H : V₁ →ₗ[ℝ] V₂` is a linear
equivalence. -/
noncomputable def IsIntegralLattice.extendLinearEquivOfInjective
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (H : N₁ →+ N₂) (hH : Function.Injective H)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂) : V₁ ≃ₗ[ℝ] V₂ := by
  let _ := hi₁.free; let _ := hi₁.finite; let _ := hi₂.free; let _ := hi₂.finite
  have : FiniteDimensional ℝ V₁ := hi₁.finiteDimensional
  have : FiniteDimensional ℝ V₂ := hi₂.finiteDimensional
  let b := Module.Free.chooseBasis ℤ N₁
  have hliV₂ : LinearIndependent ℝ (i₂ ∘ (H ∘ b)) :=
    (linearIndependent_comp_iff_of_liftBaseChange_injective
      hi₂.isBaseChange.liftBaseChange_injective).2
      (b.linearIndependent.map' H.toIntLinearMap (LinearMap.ker_eq_bot.2 hH))
  have hinj : Function.Injective (hi₁.extend i₂ H) := by
    let B := hi₁.isBaseChange.basis b
    have hB : (hi₁.extend i₂ H) ∘ B = i₂ ∘ (H ∘ b) := funext fun j ↦ by
      simp only [Function.comp_apply, B]
      rw [hi₁.isBaseChange.basis_apply b j]
      exact hi₁.extend_apply i₂ H (b j)
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ j, B.repr v j • (i₂ ∘ (H ∘ b)) j = 0 := by
      have h1 : hi₁.extend i₂ H (∑ j, B.repr v j • B j) = 0 := by rw [B.sum_repr v, hv]
      simpa only [map_sum, map_smul, ← Function.comp_apply (f := hi₁.extend i₂ H) (g := B), hB]
        using h1
    have hcoeff := Fintype.linearIndependent_iff.1 hliV₂ (B.repr v) hsum
    rw [← B.sum_repr v]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hcoeff j, zero_smul]
  exact LinearEquiv.ofBijective (hi₁.extend i₂ H)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- Evaluation of `extendLinearEquivOfInjective` on a lattice vector recovers `i₂ (H n)`. -/
@[simp]
theorem IsIntegralLattice.extendLinearEquivOfInjective_apply
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (H : N₁ →+ N₂) (hH : Function.Injective H)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂) (n : N₁) :
    hi₁.extendLinearEquivOfInjective hi₂ H hH hdim (i₁ n) = i₂ (H n) :=
  hi₁.extend_apply i₂ H n

/-- Under a real-linear equivalence `e : V₁ ≃ₗ[ℝ] V₂` compatible with a lattice map `H : N₁ →+ N₂`
between integral lattices, the preimage of a lattice-rational cone is lattice rational. -/
private lemma isLatticeRational_comap_of_linearEquiv
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n))
    {σ : PointedCone ℝ V₂} (hσ : IsLatticeRational i₂ σ) :
    IsLatticeRational i₁ (σ.comap e.toLinearMap) := by
  classical
  let _ := hi₁.free; let _ := hi₁.finite; let _ := hi₂.free; let _ := hi₂.finite
  have : FiniteDimensional ℝ V₁ := hi₁.finiteDimensional
  have : FiniteDimensional ℝ V₂ := hi₂.finiteDimensional
  let b₁ := Module.Free.chooseBasis ℤ N₁
  let b₂ := Module.Free.chooseBasis ℤ N₂
  let eqv := Fintype.equivOfCardEq (show Fintype.card (Module.Free.ChooseBasisIndex ℤ N₁) =
      Fintype.card (Module.Free.ChooseBasisIndex ℤ N₂) by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      hi₁.finrank_eq, hi₂.finrank_eq, e.finrank_eq])
  let M : Matrix _ _ ℤ := Matrix.of fun k j ↦ b₂.repr (H (b₁ (eqv.symm j))) k
  have hM_mul : ∀ j, i₂ (H (b₁ (eqv.symm j))) = ∑ k, (M k j : ℝ) • i₂ (b₂ k) := fun j ↦ by
    conv_lhs => rw [← b₂.sum_repr (H (b₁ (eqv.symm j))), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, Int.cast_smul_eq_zsmul]; rfl
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    have hdetR : (M.map (Int.castRingHom ℝ)).det = 0 := by
      simpa [RingHom.mapMatrix_apply, hdet0] using ((Int.castRingHom ℝ).map_det M).symm
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetR
    have hsum0 : e (∑ j, v j • i₁ (b₁ (eqv.symm j))) = 0 := by
      rw [map_sum]
      have h1 : ∀ j, e (v j • i₁ (b₁ (eqv.symm j))) =
          ∑ k, (v j * (M k j : ℝ)) • i₂ (b₂ k) := fun j ↦ by
        rw [map_smul, he, hM_mul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_smul]
      have hk := congrFun hv_mul k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, eq_intCast] at hk
      rw [show (∑ j, v j * (M k j : ℝ)) = 0 by simpa [mul_comm] using hk, zero_smul]
    have hli₁ : LinearIndependent ℝ (fun j ↦ i₁ (b₁ (eqv.symm j))) :=
      (hi₁.linearIndependent_basis b₁).comp eqv.symm eqv.symm.injective
    exact hv_ne (funext fun j ↦ Fintype.linearIndependent_iff.1 hli₁ v
      (e.injective (hsum0.trans (map_zero e).symm)) j)
  let d : ℕ := M.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.2 hdet_ne
  have hd_mem : ∀ w : N₂, ∃ u : N₁, H u = (d : ℤ) • w := fun w ↦ by
    let c := M.adjugate.mulVec (fun k ↦ b₂.repr w k)
    have hu : H (∑ j, c j • b₁ (eqv.symm j)) = M.det • w := by
      apply b₂.repr.injective; ext k
      have hsum : b₂.repr (H (∑ j, c j • b₁ (eqv.symm j))) k = ∑ j, c j * M k j := by
        change b₂.coord k (H (∑ j, c j • b₁ (eqv.symm j))) = _
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
      have hmul : (M * M.adjugate).mulVec (fun l ↦ b₂.repr w l) k =
          (M.det • (1 : Matrix _ _ ℤ)).mulVec (fun l ↦ b₂.repr w l) k := by rw [Matrix.mul_adjugate]
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul] at hmul
      rw [hsum, map_zsmul, Finsupp.smul_apply, smul_eq_mul, ← hmul]
      simp only [Matrix.mulVec, dotProduct, c]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rcases Int.natAbs_eq M.det with hpos | hneg
    · exact ⟨_, by rwa [← hpos]⟩
    · exact ⟨-(∑ j, c j • b₁ (eqv.symm j)), by rw [map_neg, hu, ← neg_smul, hneg, neg_neg]⟩
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.1 hσ
  choose u hu using hd_mem
  refine isLatticeRational_iff.2 ⟨s.image u, le_antisymm ?_ ?_⟩
  · intro x hx
    have hle : PointedCone.hull ℝ (i₂ '' (s : Set N₂)) ≤
        PointedCone.map e.toLinearMap
          (PointedCone.hull ℝ (i₁ '' ((s.image u : Finset N₁) : Set N₁))) := by
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      refine ⟨(d : ℝ)⁻¹ • i₁ (u w), PointedCone.smul_mem _ (inv_nonneg.2 hdR.le)
        (PointedCone.subset_hull ⟨u w, Finset.mem_coe.2 (Finset.mem_image_of_mem u hw), rfl⟩), ?_⟩
      change e ((d : ℝ)⁻¹ • i₁ (u w)) = i₂ w
      rw [map_smul, he, hu w, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
        smul_smul, inv_mul_cancel₀ hdR.ne', one_smul]
    obtain ⟨y, hy, hey⟩ := hle hx
    rwa [e.injective hey] at hy
  · rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    change e (i₁ (u w)) ∈ PointedCone.hull ℝ (i₂ '' (s : Set N₂))
    rw [he, hu w, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    exact PointedCone.smul_mem _ (Nat.cast_nonneg d) (PointedCone.subset_hull ⟨w, hw, rfl⟩)

namespace Fan

/-- Pulling back a finite fan `Ψ : Fan i₂` along a real-linear equivalence `e : V₁ ≃ₗ[ℝ] V₂`
compatible with a lattice map `H : N₁ →+ N₂` yields a finite fan `Fan i₁` whose cones are
`σ.comap e.toLinearMap` for `σ ∈ Ψ.cones`. -/
def preimageOfLinearEquiv (hi₁ : IsIntegralLattice i₁) (Ψ : Fan i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n)) : Fan i₁ where
  lattice := hi₁
  cones := (fun σ : PointedCone ℝ V₂ ↦ σ.comap e.toLinearMap) '' Ψ.cones
  finite_cones := Ψ.finite_cones.image _
  isToricCone := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨isLatticeRational_comap_of_linearEquiv hi₁ Ψ.lattice H e he (Ψ.isToricCone hσ).rational,
      fun x hx hx0 hnx ↦ (Ψ.isToricCone hσ).salient (e x) hx
        (fun h ↦ hx0 (e.injective (h.trans (map_zero e).symm))) (by simpa [map_neg] using hnx)⟩
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    have hface : (τ.map e.toLinearMap).IsFaceOf σ :=
      ⟨fun _ ⟨_, hx, hxy⟩ ↦ hxy ▸ hτ.le hx, fun {x y a} hx hy ha ⟨z, hz, hze⟩ ↦ by
        have hz' : a • e.symm x + e.symm y = z :=
          e.injective (by rw [show e z = a • x + y from hze, map_add, map_smul,
            e.apply_symm_apply, e.apply_symm_apply])
        exact ⟨e.symm x, hτ.2 (show e (e.symm x) ∈ σ by simpa using hx)
          (show e (e.symm y) ∈ σ by simpa using hy) ha (hz'.symm ▸ hz), e.apply_symm_apply x⟩⟩
    exact ⟨τ.map e.toLinearMap, Ψ.mem_of_isFaceOf hσ hface,
      by ext x; simp [PointedCone.mem_map, e.injective.eq_iff]⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
    refine ⟨inf_le_left, fun {x y a} hx hy ha hxy ↦ ⟨hx, ?_⟩⟩
    have hxy₁ : e (a • x + y) ∈ σ₁ := hxy.1
    have hxy₂ : e (a • x + y) ∈ σ₂ := hxy.2
    rw [map_add, map_smul] at hxy₁ hxy₂
    exact ((Ψ.inf_isFaceOf_left hσ₁ hσ₂).2 hx hy ha ⟨hxy₁, hxy₂⟩).2

/-- Characterization of cones of `preimageOfLinearEquiv`. -/
@[simp]
theorem mem_preimageOfLinearEquiv_cones (hi₁ : IsIntegralLattice i₁) (Ψ : Fan i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n)) {τ : PointedCone ℝ V₁} :
    τ ∈ (Ψ.preimageOfLinearEquiv hi₁ H e he).cones ↔
      ∃ σ ∈ Ψ.cones, σ.comap e.toLinearMap = τ := Iff.rfl

/-- Canonical fan morphism from `Ψ.preimageOfLinearEquiv hi₁ H e he` to `Ψ` lifting `H`. -/
def preimageOfLinearEquivHom (hi₁ : IsIntegralLattice i₁) (Ψ : Fan i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n)) :
    FanHom (Ψ.preimageOfLinearEquiv hi₁ H e he) Ψ where
  latticeMap := H
  realMap := e.toLinearMap
  map_lattice := he
  map_cone := by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, fun _ ⟨_, hx, hxy⟩ ↦ hxy ▸ hx⟩

/-- The integral map of `preimageOfLinearEquivHom` is `H`. -/
@[simp]
theorem preimageOfLinearEquivHom_latticeMap (hi₁ : IsIntegralLattice i₁) (Ψ : Fan i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n)) :
    (Ψ.preimageOfLinearEquivHom hi₁ H e he).latticeMap = H := (rfl)

/-- The real-linear map of `preimageOfLinearEquivHom` is `e`. -/
@[simp]
theorem preimageOfLinearEquivHom_realMap (hi₁ : IsIntegralLattice i₁) (Ψ : Fan i₂)
    (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ n, e (i₁ n) = i₂ (H n)) :
    (Ψ.preimageOfLinearEquivHom hi₁ H e he).realMap = e.toLinearMap := (rfl)

/-- Preimage of a complete fan along a compatible linear equivalence is complete. -/
theorem IsComplete.preimageOfLinearEquiv {Ψ : Fan i₂} (hΨ : Ψ.IsComplete)
    (hi₁ : IsIntegralLattice i₁) (H : N₁ →+ N₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ n, e (i₁ n) = i₂ (H n)) :
    (Ψ.preimageOfLinearEquiv hi₁ H e he).IsComplete := by
  rw [Fan.isComplete_iff]
  intro x
  obtain ⟨σ, hσ, hxσ⟩ := Ψ.isComplete_iff.1 hΨ (e x)
  exact ⟨σ.comap e.toLinearMap, ⟨σ, hσ, rfl⟩, hxσ⟩

end Fan

end PreimageFan

section ChamberFanRealization

/-- Cutting a lattice-rational cone `σ` by the nonnegative halfspace `{x | 0 ≤ m_ℝ(x)}` of an
integral character `m : N →+ ℤ` preserves lattice rationality. -/
private lemma isLatticeRational_inf_dual_realCharacter (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (m : N →+ ℤ) :
    IsLatticeRational i
      (σ ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {hi.realCharacter m}) := by
  classical
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.1 hσ
  let f := hi.realCharacter m
  let sPos : Finset N := s.filter fun v ↦ 0 ≤ m v
  let sPairs : Finset N :=
    ((s ×ˢ s).filter fun p ↦ 0 < m p.1 ∧ m p.2 < 0).image fun p ↦ (-m p.2) • p.1 + (m p.1) • p.2
  refine isLatticeRational_iff.2 ⟨sPos ∪ sPairs, ?_⟩
  rw [← Finset.coe_image (f := i), ← Finset.hull_halfspaceGenerators (s.image i) f]
  congr 1; ext x
  simp only [Finset.mem_coe, Finset.mem_halfspaceGenerators_iff, Finset.mem_image,
    Set.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Prod.exists,
    sPos, sPairs]
  constructor
  · rintro (⟨⟨w, hw, rfl⟩, hfw⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hfu, hfv, rfl⟩)
    · exact ⟨w, Or.inl ⟨hw, by simpa [f] using hfw⟩, rfl⟩
    · exact ⟨(-m v) • u + (m u) • v,
        Or.inr ⟨u, v, ⟨⟨hu, hv⟩, by simpa [f] using hfu, by simpa [f] using hfv⟩, rfl⟩,
        by simp [LinearMap.boundaryCombination_def, f, map_add, map_zsmul, Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨w, ⟨hw, hmw⟩ | ⟨u, v, ⟨⟨hu, hv⟩, hmu, hmv⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨w, hw, rfl⟩, by simpa [f] using hmw⟩
    · exact Or.inr ⟨i u, ⟨u, hu, rfl⟩, i v, ⟨v, hv, rfl⟩, by simpa [f] using hmu,
        by simpa [f] using hmv,
        by simp [LinearMap.boundaryCombination_def, f, map_add, map_zsmul, Int.cast_smul_eq_zsmul]⟩

/-- Cutting a lattice-rational cone by the nonnegative halfspace of a rational functional
`(q : ℝ) * m_ℝ(x) ≥ 0` preserves lattice rationality. -/
private lemma isLatticeRational_inf_nonneg_ratDiff (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (a b : ℚ × (N →+ ℤ)) :
    IsLatticeRational i
      (σ ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {(b.1 : ℝ) • hi.realCharacter b.2 - (a.1 : ℝ) • hi.realCharacter a.2}) := by
  let m : N →+ ℤ := (b.1.num * a.1.den : ℤ) • b.2 - (a.1.num * b.1.den : ℤ) • a.2
  have hd : (0 : ℝ) < (a.1.den : ℝ) * (b.1.den : ℝ) :=
    mul_pos (Nat.cast_pos.2 a.1.pos) (Nat.cast_pos.2 b.1.pos)
  have hchar : ∀ x : V, hi.realCharacter m x = ((a.1.den : ℝ) * (b.1.den : ℝ)) *
      (((b.1 : ℝ) • hi.realCharacter b.2 - (a.1 : ℝ) • hi.realCharacter a.2) x) := fun x ↦ by
    have hda : (a.1.den : ℝ) ≠ 0 := by exact_mod_cast a.1.den_ne_zero
    have hdb : (b.1.den : ℝ) ≠ 0 := by exact_mod_cast b.1.den_ne_zero
    simp only [m, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
      smul_eq_mul]
    push_cast; rw [Rat.cast_def a.1, Rat.cast_def b.1]; field_simp
  have heq : PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
      {(b.1 : ℝ) • hi.realCharacter b.2 - (a.1 : ℝ) • hi.realCharacter a.2} =
      PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {hi.realCharacter m} := by
    ext x
    simp only [PointedCone.mem_dual, Set.mem_singleton_iff, forall_eq, LinearMap.id_apply, hchar x]
    exact ⟨fun h ↦ mul_nonneg hd.le h, fun h ↦ nonneg_of_mul_nonneg_right h hd⟩
  rw [heq]; exact isLatticeRational_inf_dual_realCharacter hi hσ m

/-- **Chamber-fan realization of a single finite rational minimum.** Given a nonempty finite set
`F : Finset (ℚ × (N →+ ℤ))`, there exists a complete fan `Φ : Fan i` and a rational support
function `φ : Fan.RatSupportFunction Φ` realizing the concave piecewise-linear function
`x ↦ F.inf' hF (fun a ↦ (a.1 : ℝ) * hi.realCharacter a.2 x)`. -/
theorem exists_complete_fan_realizing_ratMin (hi : IsIntegralLattice i)
    (F : Finset (ℚ × (N →+ ℤ))) (hF : F.Nonempty) :
    ∃ (Φ : Fan i) (hΦ : Φ.IsComplete) (φ : Fan.RatSupportFunction Φ),
      ∀ x : V, φ ⟨x, hΦ.mem_support x⟩ =
        F.inf' hF (fun a ↦ (a.1 : ℝ) * hi.realCharacter a.2 x) := by
  classical
  let _ := hi.free; let _ := hi.finite
  let Ω : Fan i := Fan.projectiveSpace (Module.Free.chooseBasis ℤ N) hi
  have hΩ : Ω.IsComplete := Fan.isComplete_projectiveSpace _ hi
  let ℓ : ℚ × (N →+ ℤ) → Module.Dual ℝ V := fun a ↦ (a.1 : ℝ) • hi.realCharacter a.2
  let chamber : ℚ × (N →+ ℤ) → PointedCone ℝ V := fun a ↦
    PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
      ((fun b ↦ ℓ b - ℓ a) '' (F : Set (ℚ × (N →+ ℤ))))
  have hmem_chamber : ∀ a x, x ∈ chamber a ↔ ∀ b ∈ F, ℓ a x ≤ ℓ b x := fun a x ↦ by
    simp only [chamber, PointedCone.mem_dual, Set.mem_image, Finset.mem_coe, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, LinearMap.id_apply, LinearMap.sub_apply, sub_nonneg]
  let S : Set (PointedCone ℝ V) := {σ | ∃ a ∈ F, ∃ τ ∈ Ω.cones, σ = τ ⊓ chamber a}
  have hS_fin : S.Finite :=
    ((F.finite_toSet.prod Ω.finite_cones).image (fun p ↦ p.2 ⊓ chamber p.1)).subset <| by
      rintro σ ⟨a, ha, τ, hτ, rfl⟩; exact ⟨(a, τ), ⟨ha, hτ⟩, rfl⟩
  have hS_toric : ∀ ⦃σ⦄, σ ∈ S → IsToricCone i σ := by
    rintro _ ⟨a, _, τ, hτ, rfl⟩
    refine ⟨?_, (Ω.isToricCone hτ).salient.anti fun _ hx ↦ hx.1⟩
    suffices ∀ G : Finset (ℚ × (N →+ ℤ)), IsLatticeRational i
        (τ ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
          ((fun b ↦ ℓ b - ℓ a) '' (G : Set (ℚ × (N →+ ℤ))))) from this F
    intro G
    induction G using Finset.induction_on with
    | empty => simpa using (Ω.isToricCone hτ).rational
    | @insert c G _ ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, PointedCone.dual_insert,
        show τ ⊓ (PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
            {ℓ c - ℓ a} ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
              ((fun b ↦ ℓ b - ℓ a) '' (G : Set (ℚ × (N →+ ℤ))))) =
          (τ ⊓ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
            ((fun b ↦ ℓ b - ℓ a) '' (G : Set (ℚ × (N →+ ℤ))))) ⊓
          PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
            {ℓ c - ℓ a} by ac_rfl]
      exact isLatticeRational_inf_nonneg_ratDiff hi ih a c
  have hS_inf : ∀ ⦃σ₁ σ₂⦄, σ₁ ∈ S → σ₂ ∈ S → (σ₁ ⊓ σ₂).IsFaceOf σ₁ := by
    rintro _ _ ⟨a, ha, τ₁, hτ₁, rfl⟩ ⟨b, hb, τ₂, hτ₂, rfl⟩
    have hch_face : (chamber a ⊓ chamber b).IsFaceOf (chamber a) := by
      have hker := PointedCone.isFaceOf_inf_ker (φ := ℓ b - ℓ a)
        (fun x hx ↦ sub_nonneg.2 ((hmem_chamber a x).1 hx b hb))
      rwa [show chamber a ⊓ PointedCone.ofSubmodule (LinearMap.ker (ℓ b - ℓ a)) =
          chamber a ⊓ chamber b by
        ext x
        simp only [Submodule.mem_inf, hmem_chamber, PointedCone.mem_ofSubmodule_iff,
          LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        exact ⟨fun ⟨hxa, heq⟩ ↦ ⟨hxa, fun c hc ↦ heq ▸ hxa c hc⟩,
          fun ⟨hxa, hxb⟩ ↦ ⟨hxa, le_antisymm (hxb a ha) (hxa b hb)⟩⟩] at hker
    have hinf := (Ω.inf_isFaceOf_left hτ₁ hτ₂).inf hch_face
    rwa [show (τ₁ ⊓ τ₂) ⊓ (chamber a ⊓ chamber b) = (τ₁ ⊓ chamber a) ⊓ (τ₂ ⊓ chamber b) by
      ac_rfl] at hinf
  let Φ : Fan i := Fan.ofCones hi S hS_fin hS_toric hS_inf
  have hΦ : Φ.IsComplete := (Fan.isComplete_iff Φ).2 fun x ↦ by
    obtain ⟨τ, hτ, hxτ⟩ := Ω.isComplete_iff.1 hΩ x
    obtain ⟨a, ha, hmin⟩ := F.exists_min_image (fun c ↦ ℓ c x) hF
    exact ⟨τ ⊓ chamber a, Fan.subset_ofCones_cones hi S hS_fin hS_toric hS_inf
      ⟨a, ha, τ, hτ, rfl⟩, hxτ, (hmem_chamber a x).2 fun c hc ↦ hmin c hc⟩
  refine ⟨Φ, hΦ, ⟨fun x ↦ F.inf' hF (fun a ↦ (a.1 : ℝ) * hi.realCharacter a.2 x.1), fun σ hσ ↦ ?_⟩,
    fun _ ↦ rfl⟩
  obtain ⟨_, ⟨a, ha, _, _, rfl⟩, hface⟩ := (Fan.mem_ofCones_cones hi S hS_fin hS_toric hS_inf).1 hσ
  exact ⟨a.1, a.2, fun x hx ↦ le_antisymm
    (Finset.inf'_le (fun c ↦ (c.1 : ℝ) * hi.realCharacter c.2 x) ha)
    ((Finset.le_inf'_iff hF _).2 fun c hc ↦ (hmem_chamber a x).1 (hface.le hx).2 c hc)⟩

/-- **Simultaneous complete-fan realization of a finite family of rational minima.** Given `m`
nonempty finite sets `F j : Finset (ℚ × (N →+ ℤ))`, there exists a single complete fan `Φ : Fan i`
and rational support functions `φ j : Fan.RatSupportFunction Φ` simultaneously realizing every
`x ↦ (F j).inf' (hF j) (fun a ↦ (a.1 : ℝ) * hi.realCharacter a.2 x)`. -/
theorem exists_complete_fan_realizing_fin_ratMin (hi : IsIntegralLattice i) {m : ℕ}
    (F : Fin m → Finset (ℚ × (N →+ ℤ))) (hF : ∀ j, (F j).Nonempty) :
    ∃ (Φ : Fan i) (hΦ : Φ.IsComplete) (φ : Fin m → Fan.RatSupportFunction Φ),
      ∀ (j : Fin m) (x : V), φ j ⟨x, hΦ.mem_support x⟩ =
        (F j).inf' (hF j) (fun a ↦ (a.1 : ℝ) * hi.realCharacter a.2 x) := by
  induction m with
  | zero =>
    let _ := hi.free; let _ := hi.finite
    exact ⟨Fan.projectiveSpace (Module.Free.chooseBasis ℤ N) hi,
      Fan.isComplete_projectiveSpace _ hi, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨Φ₁, hΦ₁, φ₁, hφ₁⟩ := ih (fun j ↦ F j.castSucc) (fun j ↦ hF j.castSucc)
    obtain ⟨Φ₂, hΦ₂, φ₂, hφ₂⟩ := exists_complete_fan_realizing_ratMin hi (F (Fin.last k))
      (hF (Fin.last k))
    have hsupp : Φ₁.support = Φ₂.support := by ext x; simp [hΦ₁.mem_support x, hΦ₂.mem_support x]
    let f₁ := (Φ₁.commonRefinement_isSubdivision_left Φ₂ hsupp).toFanHom
    let f₂ := (Φ₁.commonRefinement_isSubdivision_right Φ₂ hsupp).toFanHom
    refine ⟨Φ₁.commonRefinement Φ₂, hΦ₁.commonRefinement hΦ₂,
      Fin.snoc (fun j ↦ Fan.RatSupportFunction.comap f₁ (φ₁ j))
        (Fan.RatSupportFunction.comap f₂ φ₂), fun j x ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa [f₂] using hφ₂ x
    · simpa [f₁] using hφ₁ j' x

end ChamberFanRealization

end FanRefinementAndPreimage

/-! ### 4. Conical Monge–Ampère Dirac mass and vanishing theorem -/

section ConicalMongeAmpere

open MeasureTheory Measure Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Boundary localization of subgradients for positively homogeneous functions.** If `f : E → ℝ`
is positively homogeneous (`f (c • x) = c * f x` for `c ≥ 0`), then for every `x ≠ 0`, every
subgradient of `f` at `x` lies in the topological frontier of the subdifferential `∂f(0)`. -/
theorem subdifferential_subset_frontier_of_ne_zero {f : E → ℝ}
    (hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : E, f (c • x) = c * f x) {x : E} (hx : x ≠ 0) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x ⊆
      frontier (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) 0) := by
  have hf0 : f 0 = 0 := by simpa using hhom (le_refl (0 : ℝ)) 0
  intro y hy
  rw [TauCeti.mem_subdifferential_coe_iff] at hy
  have hge : inner ℝ x y ≥ f x := by
    have h0 := hy 0
    simp only [zero_sub, innerₗ_apply_apply, inner_neg_left] at h0; linarith [hf0]
  have hle : inner ℝ x y ≤ f x := by
    have h2 := hy ((2 : ℝ) • x)
    rw [show (2 : ℝ) • x - x = x by rw [two_smul, add_sub_cancel_right],
      innerₗ_apply_apply, hhom (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  have heq : inner ℝ x y = f x := le_antisymm hle hge
  have hy0 : y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) 0 :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).2 fun z ↦ by
      have hz := hy z; simp only [sub_zero, innerₗ_apply_apply, inner_sub_left] at hz ⊢; linarith
  refine ⟨subset_closure hy0, fun hyint ↦ ?_⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hyint)
  let ε : ℝ := r / (2 * ‖x‖)
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hεpos : 0 < ε := div_pos hrpos (by positivity)
  have hpert : y + ε • x ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεpos.le]
    have : ε * ‖x‖ = r / 2 := by simp only [ε]; field_simp [hxnorm.ne']
    linarith
  have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 (hrball hpert) x
  simp only [sub_zero, innerₗ_apply_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hf0, zero_add] at hmem
  have : 0 < ε * ‖x‖ ^ 2 := by positivity
  linarith

/-- **Conical Monge–Ampère Dirac mass theorem.** For a convex, positively homogeneous function
`f : E → ℝ` on a finite-dimensional real inner product space with additive Haar measure `μ`, the
Aleksandrov Monge–Ampère measure of `f` is a pure Dirac mass at the origin:
`MA_μ(f) = μ(∂f(0)) • δ_0`. -/
theorem mongeAmpereMeasure_of_posHom_eq_dirac [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f)
    (hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : E, f (c • x) = c * f x) :
    TauCeti.mongeAmpereMeasure μ (fun z ↦ (f z : EReal)) =
      μ (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) 0) • Measure.dirac 0 := by
  set F : E → EReal := fun z ↦ (f z : EReal)
  have hFconv : Convex ℝ {p : E × ℝ | F p.1 ≤ p.2} := by
    simpa [F] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
  have hcompl_null : μ (TauCeti.subgradientImage (innerₗ E) F ({(0 : E)}ᶜ)) = 0 :=
    measure_mono_null (fun _ hy ↦ by
      obtain ⟨_, hx0, hyx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ E)).1 hy
      exact subdifferential_subset_frontier_of_ne_zero hhom hx0 hyx)
      ((TauCeti.convex_subdifferential (innerₗ E) F 0).addHaar_frontier μ)
  ext S hS
  rw [TauCeti.mongeAmpereMeasure_apply μ hFconv (fun _ ↦ EReal.coe_ne_bot _)
      AbsolutelyContinuous.rfl hS,
    show interior {x : E | F x ≠ ⊤} = Set.univ by simp [F], Set.inter_univ, smul_apply,
    Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases h0 : (0 : E) ∈ S
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    refine le_antisymm ?_
      (measure_mono fun _ hy ↦ (TauCeti.mem_subgradientImage_iff (innerₗ E)).2 ⟨0, h0, hy⟩)
    calc
      μ (TauCeti.subgradientImage (innerₗ E) F S)
          ≤ μ (TauCeti.subdifferential (innerₗ E) F 0 ∪
              TauCeti.subgradientImage (innerₗ E) F ({(0 : E)}ᶜ)) := measure_mono fun _ hy ↦ by
            obtain ⟨x, _, hyx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ E)).1 hy
            by_cases hx : x = 0
            · exact Or.inl (hx ▸ hyx)
            · exact Or.inr ((TauCeti.mem_subgradientImage_iff (innerₗ E)).2 ⟨x, hx, hyx⟩)
      _ ≤ μ (TauCeti.subdifferential (innerₗ E) F 0) +
            μ (TauCeti.subgradientImage (innerₗ E) F ({(0 : E)}ᶜ)) := measure_union_le _ _
      _ = μ (TauCeti.subdifferential (innerₗ E) F 0) := by rw [hcompl_null, add_zero]
  · rw [Set.indicator_of_notMem h0, mul_zero]
    exact measure_mono_null
      (TauCeti.subgradientImage_mono (innerₗ E) (s := S) (t := {(0 : E)}ᶜ)
        fun _ hx hxeq ↦ h0 (hxeq ▸ hx)) hcompl_null

/-- **Vanishing of integrals against conical Monge–Ampère measures.** For any convex positively
homogeneous `f : E → ℝ` and any function `g : E → ℝ` vanishing at the origin (`g 0 = 0`), the
Bochner integral `∫ x, g x ∂(MA_μ(f))` equals `0`. -/
theorem integral_posHom_mongeAmpereMeasure_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f)
    (hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : E, f (c • x) = c * f x)
    {g : E → ℝ} (hg0 : g 0 = 0) :
    ∫ x, g x ∂(TauCeti.mongeAmpereMeasure μ (fun z ↦ (f z : EReal))) = 0 := by
  rw [mongeAmpereMeasure_of_posHom_eq_dirac μ hconv hhom, integral_smul_measure, integral_dirac,
    hg0, smul_zero]

end ConicalMongeAmpere

/-! ### 5. Examples -/

section Witnesses

open MeasureTheory

private lemma p1_realCharacter_coord_zero (x : Fin 1 → ℝ) :
    projectiveLineFan.lattice.realCharacter
      ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom x = x 0 := by
  have hB : projectiveLineFan.lattice.isBaseChange.basis (Pi.basisFun ℤ (Fin 1)) =
      Pi.basisFun ℝ (Fin 1) := by
    ext j k
    have h2 := congrFun (projectiveLineFan.lattice.isBaseChange.basis_apply
      (Pi.basisFun ℤ (Fin 1)) j) k
    simpa [Pi.basisFun_apply, Pi.single_apply, apply_ite] using h2
  rw [projectiveLineFan.lattice.realCharacter_coord (Pi.basisFun ℤ (Fin 1)) 0, hB]; simp

/-- Rational support function on `projectiveLineFan` equal to `x 0` on the positive ray and `0` on
the negative ray. -/
noncomputable def p1PosRatSupport : Fan.RatSupportFunction projectiveLineFan where
  toFun x := max (x.1 0) 0
  exists_rat_character σ hσ := by
    rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · exact ⟨0, 0, fun x hx ↦ by rw [Submodule.mem_bot] at hx; subst hx; simp⟩
    · exact ⟨1, (Pi.basisFun ℤ (Fin 1)).coord 0 |>.toAddMonoidHom, fun x hx ↦ by
        rw [p1_realCharacter_coord_zero, Rat.cast_one, one_mul,
          max_eq_left ((mem_affineRayCone_iff x).1 hx)]⟩
    · exact ⟨0, 0, fun x hx ↦ by simp [max_eq_right ((mem_negativeRayCone_iff x).1 hx)]⟩

/-- Rational support function on `projectiveLineFan` equal to `0` on the positive ray and `-x 0` on
the negative ray. -/
noncomputable def p1NegRatSupport : Fan.RatSupportFunction projectiveLineFan where
  toFun x := max (-x.1 0) 0
  exists_rat_character σ hσ := by
    rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · exact ⟨0, 0, fun x hx ↦ by rw [Submodule.mem_bot] at hx; subst hx; simp⟩
    · exact ⟨0, 0, fun x hx ↦ by
        simp [max_eq_right (neg_nonpos.2 ((mem_affineRayCone_iff x).1 hx))]⟩
    · exact ⟨-1, (Pi.basisFun ℤ (Fin 1)).coord 0 |>.toAddMonoidHom, fun x hx ↦ by
        rw [p1_realCharacter_coord_zero, Rat.cast_neg, Rat.cast_one, neg_one_mul,
          max_eq_left (neg_nonneg.2 ((mem_negativeRayCone_iff x).1 hx))]⟩

/-- Disjoint pair `(p1PosRatSupport, p1NegRatSupport)` on `projectiveLineFan`. -/
noncomputable def p1DisjointRatSupportPair : Fin 2 → Fan.RatSupportFunction projectiveLineFan :=
  ![p1PosRatSupport, p1NegRatSupport]

/-- Overlapping pair `(p1PosRatSupport, p1PosRatSupport)` on `projectiveLineFan`. -/
noncomputable def p1OverlappingRatSupportPair : Fin 2 → Fan.RatSupportFunction projectiveLineFan :=
  ![p1PosRatSupport, p1PosRatSupport]

/-- Positive witness for `iInter_toricDivisorSupport_eq_empty_iff` on `projectiveLineFan`: the
supports of `p1PosRatSupport` and `p1NegRatSupport` are disjoint and their pointwise product is
identically `0`. -/
theorem p1DisjointRatSupportPair_disjoint :
    (⋂ j : Fin 2, Fan.toricDivisorSupport projectiveLineFan (p1DisjointRatSupportPair j)) = ∅ ∧
      ∀ x : Fin 1 → ℝ,
        ∏ j : Fin 2, p1DisjointRatSupportPair j
          ⟨x, isComplete_projectiveLineFan.mem_support x⟩ = 0 := by
  have hprod : ∀ x : Fin 1 → ℝ,
      ∏ j : Fin 2, p1DisjointRatSupportPair j
        ⟨x, isComplete_projectiveLineFan.mem_support x⟩ = 0 := fun x ↦ by
    simp only [Fin.prod_univ_two, p1DisjointRatSupportPair, Matrix.cons_val_zero,
      Matrix.cons_val_one, p1PosRatSupport, p1NegRatSupport, Fan.RatSupportFunction.coe_mk]
    rcases le_total (x 0) 0 with hx | hx
    · rw [max_eq_right hx, zero_mul]
    · rw [max_eq_right (neg_nonpos.2 hx), mul_zero]
  exact ⟨(Fan.iInter_toricDivisorSupport_eq_empty_iff isComplete_projectiveLineFan
    p1DisjointRatSupportPair).2 hprod, hprod⟩

/-- Negative witness for `iInter_toricDivisorSupport_eq_empty_iff` on `projectiveLineFan`: the
repeated support function `p1PosRatSupport` has nonempty common support (`affineRayCone`) and
nonzero product at `(1 : Fin 1 → ℝ)`. -/
theorem p1OverlappingRatSupportPair_nonempty :
    (⋂ j : Fin 2,
      Fan.toricDivisorSupport projectiveLineFan (p1OverlappingRatSupportPair j)).Nonempty ∧
      ¬ ∀ x : Fin 1 → ℝ,
        ∏ j : Fin 2, p1OverlappingRatSupportPair j
          ⟨x, isComplete_projectiveLineFan.mem_support x⟩ = 0 := by
  refine ⟨⟨affineRayCone, Set.mem_iInter.2 fun j ↦
      ⟨affineRayCone_mem_projectiveLineFan, (1 : Fin 1 → ℝ),
        (mem_affineRayCone_iff _).2 (by simp), by
          fin_cases j <;> simp [p1OverlappingRatSupportPair, p1PosRatSupport]⟩⟩, fun h ↦ ?_⟩
  have h1 := h (1 : Fin 1 → ℝ)
  simp only [Fin.prod_univ_two, p1OverlappingRatSupportPair, Matrix.cons_val_zero,
    Matrix.cons_val_one, p1PosRatSupport, Fan.RatSupportFunction.coe_mk, Pi.one_apply] at h1
  norm_num at h1

/-- Concrete `ℝ`-witness for `mongeAmpereMeasure_of_posHom_eq_dirac`: the positively homogeneous
convex function `x ↦ |x|` has subdifferential `[-1, 1]` at `0` and Aleksandrov Monge–Ampère
measure `2 • δ_0` with respect to Lebesgue measure. -/
theorem mongeAmpereMeasure_abs_eq_two_dirac :
    TauCeti.mongeAmpereMeasure (volume : Measure ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) =
      (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (abs_add_le _ _).trans_eq <| by
      simp [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : ℝ, |c • x| = c * |x| := fun hc x ↦ by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [mongeAmpereMeasure_of_posHom_eq_dirac (volume : Measure ℝ) hconv hhom]
  have hsub : TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 =
      Set.Icc (-1 : ℝ) 1 := by
    ext y
    rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_Icc]
    simp only [abs_zero, zero_add, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    refine ⟨fun h ↦ ?_, fun ⟨hy1, hy2⟩ x ↦ ?_⟩
    · have h1 := h 1; have hm1 := h (-1); norm_num at h1 hm1; constructor <;> linarith
    · rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; nlinarith
      · rw [abs_of_nonpos hx]; nlinarith
  rw [hsub, Real.volume_Icc]; norm_num

end Witnesses

end TauCeti.Toric
