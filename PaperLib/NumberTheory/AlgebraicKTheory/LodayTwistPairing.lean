module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Loday Twist Pairings, Frobenius Reciprocity, and Soulé's Cyclotomic Manufacture

This module develops the algebraic foundations of Loday's multiplicative pairing on Tate-twisted
group cohomology, the inhomogeneous cup pairings `H⁰ × H¹ → H¹` and `H¹ × H¹ → H²`, finite-index
coset-transversal corestriction and Frobenius reciprocity (projection formulas), and Soulé's
cyclotomic twisting-and-transfer manufacture of higher-weight étale cohomology classes (C. Soulé,
*K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent. Math. **55**
(1979), 251--295, §§II.3--III.1, and W. G. Dwyer and E. M. Friedlander, *Algebraic and etale
K-theory*, Trans. Amer. Math. Soc. **292** (1985), 247--280, §4).

## Main declarations

1. **Tate-twist characters and graded `H⁰` invariants**:
   `TateTwistCharacter`, `twistAct`, `twistH0Submodule`, `TwistH0`, `mulTwistH0`,
   `cyclotomicOrientation`, and `unitHom_zpow_eq_one_of_isUnit_mem_twistH0`.
2. **Inhomogeneous `1`- and `2`-cocycles, coboundaries, and `TwistH1` / `TwistH2`**:
   `TwistOneCocycle`, `coboundaryZero`, `TwistH1`, `mkTwistH1_ne_zero_of_mem_ker`,
   `TwistTwoCocycle`, `twoCoboundary_le_twoCocycle`, `coboundaryOne`, `TwistH2`, and
   `twoCocycleSkewFunctional`.
3. **Graded Tate-twisted cup pairings**:
   `cupZeroOne`, `cupZeroOneUnitEquiv`, `cyclotomicKernelTwistEquiv`, `cupOneOne`, `cupH1H1`,
   `cupH1H1_anticomm`, and `two_nsmul_cupH1H1_self_eq_zero`.
4. **Restriction, coset-transversal corestriction, and Frobenius reciprocity**:
   `CosetTransversal`, `CosetTransversal.index_eq_card`, `resH0`, `resH1`, `corH0`, `corH1`,
   `corH1_resH1`, `corH1_cupZeroOne_resH0_left`, and `corH1_cupZeroOne_resH1_right`.
5. **Soulé's cyclotomic twist-transfer and torsion-tower functoriality**:
   `souleTwistMap`, `souleTwistTransfer`, `lodayTwistTransfer`,
   `souleTwistTransfer_resH1_eq_zero_of_trace_zero`, `mapRingH1`, `mapRingH2`, and
   `souleTwistTransfer_zmod_tower`.
6. **Concrete `0`-axiom arithmetic ground producers and sharpness counterexamples**:
   `quadCharMod9` (`G = ZMod 2 × ℤ` over `ZMod 9`), `CyclotomicSemidirect`, `quarticCharMod25`
   (`p = 5` over `ZMod 25` with index-`4` cyclotomic kernel), `semidirectCharMod9`,
   `soule_parity_vanishing_mod9`, `naive_mul_not_oneCocycle_mod9`, and
   `quarticCup_ne_swapped_mod25`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NumberTheory.AlgebraicKTheory.LodayTwistPairing

/-! ### 1. Tate-Twist Characters, Graded Group Actions, and `H⁰(G, R(j))` -/

section TateTwistCharacters
/-- A multiplicative character `χ : G →* Rˣ` equipping a commutative ring `R` with integer-graded
Tate-twisted `G`-actions `R(i)` (`g •ᵢ x = χ(g)ⁱ * x`). -/
@[scoped ext]
structure TateTwistCharacter (G : Type*) [Group G] (R : Type*) [CommRing R] where
  /-- Underlying group homomorphism into the unit group `Rˣ`. -/
  unitHom : G →* Rˣ
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- The cyclotomic kernel subgroup `ker(χ) ≤ G` on which all integer Tate twists act trivially. -/
def TateTwistCharacter.ker (χ : TateTwistCharacter G R) : Subgroup G := χ.unitHom.ker
@[scoped simp] theorem TateTwistCharacter.mem_ker_iff (χ : TateTwistCharacter G R) (g : G) :
    g ∈ χ.ker ↔ χ.unitHom g = 1 := Iff.rfl
/-- Restriction of a `TateTwistCharacter` to a subgroup `H ≤ G`. -/
def TateTwistCharacter.restrict (χ : TateTwistCharacter G R) (H : Subgroup G) :
    TateTwistCharacter H R := ⟨χ.unitHom.comp H.subtype⟩
@[scoped simp] theorem TateTwistCharacter.restrict_unitHom_apply (χ : TateTwistCharacter G R)
    (H : Subgroup G) (h : H) : (χ.restrict H).unitHom h = χ.unitHom (h : G) := rfl
/-- Pushforward of a `TateTwistCharacter` along a ring homomorphism `φ : R →+* S`. -/
def TateTwistCharacter.mapRing {S : Type*} [CommRing S] (χ : TateTwistCharacter G R)
    (φ : R →+* S) : TateTwistCharacter G S := ⟨(Units.map (φ : R →* S)).comp χ.unitHom⟩
@[scoped simp] theorem TateTwistCharacter.mapRing_unitHom_val {S : Type*} [CommRing S]
    (χ : TateTwistCharacter G R) (φ : R →+* S) (g : G) :
    (((χ.mapRing φ).unitHom g : Sˣ) : S) = φ ((χ.unitHom g : Rˣ) : R) := rfl
open scoped TateTwistCharacter
/-- Weight-`i` Tate-twisted action `g •ᵢ x := χ(g)ⁱ * x` for `i : ℤ`. -/
def twistAct (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (x : R) : R :=
  ((χ.unitHom g ^ i : Rˣ) : R) * x
@[scoped simp] theorem twistAct_zero_weight (χ : TateTwistCharacter G R) (g : G) (x : R) :
    twistAct χ 0 g x = x := by simp [twistAct]
@[scoped simp] theorem twistAct_one_group (χ : TateTwistCharacter G R) (i : ℤ) (x : R) :
    twistAct χ i 1 x = x := by simp [twistAct]
theorem twistAct_mul_group (χ : TateTwistCharacter G R) (i : ℤ) (g₁ g₂ : G) (x : R) :
    twistAct χ i (g₁ * g₂) x = twistAct χ i g₁ (twistAct χ i g₂ x) := by
  simp only [twistAct, map_mul, mul_zpow, Units.val_mul, mul_assoc]
@[scoped simp] theorem twistAct_inv_cancel (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (x : R) :
    twistAct χ i g⁻¹ (twistAct χ i g x) = x := by
  rw [← twistAct_mul_group, inv_mul_cancel, twistAct_one_group]
@[scoped simp] theorem twistAct_zero (χ : TateTwistCharacter G R) (i : ℤ) (g : G) :
    twistAct χ i g 0 = 0 := by simp [twistAct]
theorem twistAct_add (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (x y : R) :
    twistAct χ i g (x + y) = twistAct χ i g x + twistAct χ i g y := by simp [twistAct, mul_add]
theorem twistAct_neg (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (x : R) :
    twistAct χ i g (-x) = -twistAct χ i g x := by simp [twistAct]
theorem twistAct_sub (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (x y : R) :
    twistAct χ i g (x - y) = twistAct χ i g x - twistAct χ i g y := by simp [twistAct, mul_sub]
theorem twistAct_mul_scalar (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (r x : R) :
    twistAct χ i g (r * x) = r * twistAct χ i g x := by
  simp only [twistAct]
  ring
theorem twistAct_smul (χ : TateTwistCharacter G R) (i : ℤ) (g : G) (r x : R) :
    twistAct χ i g (r • x) = r • twistAct χ i g x := by simp only [smul_eq_mul, twistAct_mul_scalar]
/-- Graded multiplicativity of Tate-twisted actions across weights `i` and `j`. -/
theorem twistAct_mul_weights (χ : TateTwistCharacter G R) (i j : ℤ) (g : G) (x y : R) :
    twistAct χ (i + j) g (x * y) = twistAct χ i g x * twistAct χ j g y := by
  simp only [twistAct, zpow_add, Units.val_mul]
  ring
theorem twistAct_of_mem_ker (χ : TateTwistCharacter G R) {g : G} (hg : g ∈ χ.ker)
    (i : ℤ) (x : R) : twistAct χ i g x = x := by
  have h1 : χ.unitHom g = 1 := hg
  simp [twistAct, h1]
@[scoped simp] theorem twistAct_restrict (χ : TateTwistCharacter G R) (H : Subgroup G) (i : ℤ)
    (h : H) (x : R) : twistAct (χ.restrict H) i h x = twistAct χ i (h : G) x := rfl
theorem unitHom_zpow_mapRing_val {S : Type*} [CommRing S] (χ : TateTwistCharacter G R)
    (φ : R →+* S) (i : ℤ) (g : G) :
    (((χ.mapRing φ).unitHom g ^ i : Sˣ) : S) = φ ((χ.unitHom g ^ i : Rˣ) : R) := by
  have hm : (χ.mapRing φ).unitHom g ^ i = Units.map (φ : R →* S) (χ.unitHom g ^ i) :=
    (map_zpow (Units.map (φ : R →* S)) (χ.unitHom g) i).symm
  rw [hm]
  rfl
theorem map_twistAct {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S)
    (i : ℤ) (g : G) (x : R) : φ (twistAct χ i g x) = twistAct (χ.mapRing φ) i g (φ x) := by
  simp only [twistAct, map_mul, unitHom_zpow_mapRing_val]
/-- The `R`-submodule of weight-`j` `G`-invariant elements `H⁰(G, R(j)) ⊆ R`. -/
def twistH0Submodule (χ : TateTwistCharacter G R) (j : ℤ) : Submodule R R :=
  ⟨⟨⟨{ξ : R | ∀ g : G, twistAct χ j g ξ = ξ}, fun {a b} ha hb g ↦ by
    rw [twistAct_add, ha g, hb g]⟩, fun g ↦ twistAct_zero χ j g⟩,
    fun r {a} ha g ↦ by rw [twistAct_smul, ha g]⟩
/-- Weight-`j` zeroth Tate-twisted cohomology `{ξ : R // ∀ g, twistAct χ j g ξ = ξ}`. -/
abbrev TwistH0 (χ : TateTwistCharacter G R) (j : ℤ) : Type _ := ↥(twistH0Submodule χ j)
@[scoped simp] theorem mem_twistH0Submodule_iff (χ : TateTwistCharacter G R) (j : ℤ) (ξ : R) :
    ξ ∈ twistH0Submodule χ j ↔ ∀ g : G, twistAct χ j g ξ = ξ := Iff.rfl
@[scoped simp]
theorem twistH0_twistAct (χ : TateTwistCharacter G R) {j : ℤ} (ξ : TwistH0 χ j) (g : G) :
    twistAct χ j g ξ.1 = ξ.1 := ξ.2 g
/-- The multiplicative identity `1 ∈ H⁰(G, R(0))`. -/
def oneTwistH0 (χ : TateTwistCharacter G R) : TwistH0 χ 0 :=
  ⟨1, fun g ↦ twistAct_zero_weight χ g 1⟩
@[scoped simp] theorem oneTwistH0_val (χ : TateTwistCharacter G R) : (oneTwistH0 χ).1 = 1 := rfl
/-- Canonical unit orientation `1 ∈ H⁰(H, R(j))` over a cyclotomic subgroup `H ≤ ker(χ)`. -/
def cyclotomicOrientation (χ : TateTwistCharacter G R) {H : Subgroup G} (hH : H ≤ χ.ker)
    (j : ℤ) : TwistH0 (χ.restrict H) j := ⟨1, fun h ↦ twistAct_of_mem_ker χ (hH h.2) j 1⟩
@[scoped simp] theorem cyclotomicOrientation_val (χ : TateTwistCharacter G R) {H : Subgroup G}
    (hH : H ≤ χ.ker) (j : ℤ) : (cyclotomicOrientation χ hH j).1 = 1 := rfl
/-- Graded `R`-bilinear multiplication `H⁰(G, R(j₁)) →ₗ[R] H⁰(G, R(j₂)) →ₗ[R] H⁰(G, R(j₁ + j₂))`. -/
def mulTwistH0 (χ : TateTwistCharacter G R) (j₁ j₂ : ℤ) :
    TwistH0 χ j₁ →ₗ[R] TwistH0 χ j₂ →ₗ[R] TwistH0 χ (j₁ + j₂) := LinearMap.mk₂ R
  (fun ξ₁ ξ₂ ↦ ⟨ξ₁.1 * ξ₂.1, fun g ↦ by rw [twistAct_mul_weights, ξ₁.2 g, ξ₂.2 g]⟩)
  (fun a b c ↦ Subtype.ext (add_mul a.1 b.1 c.1))
  (fun r a b ↦ Subtype.ext (mul_assoc r a.1 b.1))
  (fun a b c ↦ Subtype.ext (mul_add a.1 b.1 c.1))
  (fun r a b ↦ Subtype.ext (by
    change a.1 * (r * b.1) = r * (a.1 * b.1)
    ring))
@[scoped simp] theorem mulTwistH0_val (χ : TateTwistCharacter G R) (j₁ j₂ : ℤ)
    (ξ₁ : TwistH0 χ j₁) (ξ₂ : TwistH0 χ j₂) : (mulTwistH0 χ j₁ j₂ ξ₁ ξ₂).1 = ξ₁.1 * ξ₂.1 := rfl
/-- If `ξ ∈ H⁰(G, R(j))` is a unit in `R`, then `χ(g)ʲ = 1` in `Rˣ` for all `g : G`. -/
theorem unitHom_zpow_eq_one_of_isUnit_mem_twistH0 (χ : TateTwistCharacter G R) {j : ℤ}
    (ξ : TwistH0 χ j) (hξ : IsUnit ξ.1) (g : G) : χ.unitHom g ^ j = 1 := by
  have heq : χ.unitHom g ^ j * hξ.unit = 1 * hξ.unit := by
    apply Units.ext
    simpa [twistAct, IsUnit.unit_spec hξ] using ξ.2 g
  exact mul_right_cancel heq
theorem inv_unit_mem_twistH0Submodule (χ : TateTwistCharacter G R) {j : ℤ}
    (ξ : TwistH0 χ j) (hξ : IsUnit ξ.1) :
    ((hξ.unit⁻¹ : Rˣ) : R) ∈ twistH0Submodule χ (-j) := fun g ↦ by
  have h1 := unitHom_zpow_eq_one_of_isUnit_mem_twistH0 χ ξ hξ g
  simp [twistAct, zpow_neg, h1]
end TateTwistCharacters
open scoped TateTwistCharacter

/-! ### 2. Inhomogeneous `1`- and `2`-Cocycles, Coboundaries, and `TwistH1` / `TwistH2` -/
section TwistedCohomology
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- The `R`-submodule of inhomogeneous weight-`i` `1`-cocycles `Z¹(G, R(i)) ⊆ (G → R)`. -/
def twistOneCocycleSubmodule (χ : TateTwistCharacter G R) (i : ℤ) : Submodule R (G → R) :=
  ⟨⟨⟨{c : G → R | ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + twistAct χ i g₁ (c g₂)},
    fun {a b} ha hb g₁ g₂ ↦ by
      simp only [Pi.add_apply, ha g₁ g₂, hb g₁ g₂, twistAct_add]
      ring⟩, fun _ _ ↦ by simp⟩,
    fun r {a} ha g₁ g₂ ↦ by
      simp only [Pi.smul_apply, ha g₁ g₂, smul_eq_mul, twistAct_mul_scalar]
      ring⟩
/-- Type of inhomogeneous weight-`i` `1`-cocycles `Z¹(G, R(i))`. -/
abbrev TwistOneCocycle (χ : TateTwistCharacter G R) (i : ℤ) : Type _ :=
  ↥(twistOneCocycleSubmodule χ i)
@[scoped simp] theorem mem_twistOneCocycleSubmodule_iff (χ : TateTwistCharacter G R) (i : ℤ)
    (c : G → R) : c ∈ twistOneCocycleSubmodule χ i ↔
      ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + twistAct χ i g₁ (c g₂) := Iff.rfl
/-- The `0`-coboundary map `d⁰ : R →ₗ[R] Z¹(G, R(i))` sending `a ↦ (g ↦ twistAct χ i g a - a)`. -/
def coboundaryZero (χ : TateTwistCharacter G R) (i : ℤ) : R →ₗ[R] TwistOneCocycle χ i where
  toFun a := ⟨fun g ↦ twistAct χ i g a - a, fun g₁ g₂ ↦ by
    simp only [twistAct_sub, ← twistAct_mul_group]
    ring⟩
  map_add' a b := Subtype.ext (funext fun g ↦ by
    change twistAct χ i g (a + b) - (a + b) = (twistAct χ i g a - a) + (twistAct χ i g b - b)
    rw [twistAct_add]
    ring)
  map_smul' r a := Subtype.ext (funext fun g ↦ by
    change twistAct χ i g (r * a) - r * a = r * (twistAct χ i g a - a)
    rw [twistAct_mul_scalar]
    ring)
@[scoped simp]
theorem coboundaryZero_val_apply (χ : TateTwistCharacter G R) (i : ℤ) (a : R) (g : G) :
    (coboundaryZero χ i a).1 g = twistAct χ i g a - a := rfl
/-- Exactness at degree `0`: `ker(d⁰ : R → Z¹(G, R(i))) = H⁰(G, R(i))`. -/
theorem ker_coboundaryZero_eq_twistH0 (χ : TateTwistCharacter G R) (i : ℤ) :
    LinearMap.ker (coboundaryZero χ i) = twistH0Submodule χ i := by
  ext a
  simp only [LinearMap.mem_ker, Subtype.ext_iff, funext_iff, coboundaryZero_val_apply,
    Submodule.coe_zero, Pi.zero_apply, sub_eq_zero, mem_twistH0Submodule_iff]
/-- Submodule of `1`-coboundaries `B¹(G, R(i)) = im(d⁰) ≤ Z¹(G, R(i))`. -/
def twistOneCoboundarySubmodule (χ : TateTwistCharacter G R) (i : ℤ) :
    Submodule R (TwistOneCocycle χ i) := LinearMap.range (coboundaryZero χ i)
/-- First Tate-twisted group cohomology `H¹(G, R(i)) := Z¹(G, R(i)) ⧸ B¹(G, R(i))`. -/
abbrev TwistH1 (χ : TateTwistCharacter G R) (i : ℤ) : Type _ :=
  TwistOneCocycle χ i ⧸ twistOneCoboundarySubmodule χ i
/-- Quotient projection `Z¹(G, R(i)) →ₗ[R] H¹(G, R(i))`. -/
def mkTwistH1 (χ : TateTwistCharacter G R) (i : ℤ) :
    TwistOneCocycle χ i →ₗ[R] TwistH1 χ i := (twistOneCoboundarySubmodule χ i).mkQ
@[scoped simp] theorem mkTwistH1_coboundaryZero (χ : TateTwistCharacter G R) (i : ℤ) (a : R) :
    mkTwistH1 χ i (coboundaryZero χ i a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
theorem mkTwistH1_eq_zero_iff (χ : TateTwistCharacter G R) (i : ℤ) (c : TwistOneCocycle χ i) :
    mkTwistH1 χ i c = 0 ↔ ∃ a : R, ∀ g : G, c.1 g = twistAct χ i g a - a := by
  rw [mkTwistH1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun g ↦ congrFun (congrArg Subtype.val ha.symm) g⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext (funext fun g ↦ (ha g).symm)⟩⟩
/-- Non-vanishing criterion in `H¹(G, R(i))`: a `1`-cocycle non-zero on `ker(χ)` is non-zero. -/
theorem mkTwistH1_ne_zero_of_mem_ker (χ : TateTwistCharacter G R) (i : ℤ)
    (c : TwistOneCocycle χ i) {g : G} (hg : g ∈ χ.ker) (hne : c.1 g ≠ 0) :
    mkTwistH1 χ i c ≠ 0 := fun hzero ↦ by
  rcases (mkTwistH1_eq_zero_iff χ i c).mp hzero with ⟨a, ha⟩
  exact hne (by rw [ha g, twistAct_of_mem_ker χ hg i a, sub_self])
/-- Transport of `TwistOneCocycle` across `h : i₁ = i₂`. -/
def congrWeightOneCocycle (χ : TateTwistCharacter G R) {i₁ i₂ : ℤ} (h : i₁ = i₂) :
    TwistOneCocycle χ i₁ ≃ₗ[R] TwistOneCocycle χ i₂ :=
  { toFun := fun c ↦ ⟨c.1, fun g₁ g₂ ↦ h ▸ c.2 g₁ g₂⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun c ↦ ⟨c.1, fun g₁ g₂ ↦ h.symm ▸ c.2 g₁ g₂⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
@[scoped simp]
theorem congrWeightOneCocycle_val (χ : TateTwistCharacter G R) {i₁ i₂ : ℤ} (h : i₁ = i₂)
    (c : TwistOneCocycle χ i₁) : (congrWeightOneCocycle χ h c).1 = c.1 := rfl
/-- Canonical `R`-linear equivalence `H¹(G, R(i₁)) ≃ₗ[R] H¹(G, R(i₂))` along `h : i₁ = i₂`. -/
def congrWeightH1 (χ : TateTwistCharacter G R) {i₁ i₂ : ℤ} (h : i₁ = i₂) :
    TwistH1 χ i₁ ≃ₗ[R] TwistH1 χ i₂ :=
  Submodule.Quotient.equiv (twistOneCoboundarySubmodule χ i₁) (twistOneCoboundarySubmodule χ i₂)
    (congrWeightOneCocycle χ h) (by
      subst h
      ext c
      simp [congrWeightOneCocycle])
@[scoped simp] theorem congrWeightH1_mk (χ : TateTwistCharacter G R) {i₁ i₂ : ℤ} (h : i₁ = i₂)
    (c : TwistOneCocycle χ i₁) :
    congrWeightH1 χ h (mkTwistH1 χ i₁ c) = mkTwistH1 χ i₂ (congrWeightOneCocycle χ h c) := rfl
/-- The `R`-submodule of inhomogeneous weight-`k` `2`-cocycles `Z²(G, R(k)) ⊆ (G × G → R)`. -/
def twistTwoCocycleSubmodule (χ : TateTwistCharacter G R) (k : ℤ) : Submodule R (G × G → R) :=
  ⟨⟨⟨{f : G × G → R | ∀ g₁ g₂ g₃ : G,
      twistAct χ k g₁ (f (g₂, g₃)) - f (g₁ * g₂, g₃) + f (g₁, g₂ * g₃) - f (g₁, g₂) = 0},
    fun {f₁ f₂} hf₁ hf₂ g₁ g₂ g₃ ↦ by
      have h₁ := hf₁ g₁ g₂ g₃
      have h₂ := hf₂ g₁ g₂ g₃
      simp only [Pi.add_apply, twistAct_add]
      linear_combination h₁ + h₂⟩, fun _ _ _ ↦ by simp⟩,
    fun r {f} hf g₁ g₂ g₃ ↦ by
      have h := hf g₁ g₂ g₃
      simp only [Pi.smul_apply, smul_eq_mul, twistAct_mul_scalar]
      linear_combination r * h⟩
/-- Type of inhomogeneous weight-`k` `2`-cocycles `Z²(G, R(k))`. -/
abbrev TwistTwoCocycle (χ : TateTwistCharacter G R) (k : ℤ) : Type _ :=
  ↥(twistTwoCocycleSubmodule χ k)
/-- Raw `1`-differential `d¹ b (g₁, g₂) = twistAct χ k g₁ (b g₂) - b (g₁ * g₂) + b g₁`. -/
def rawCoboundaryOne (χ : TateTwistCharacter G R) (k : ℤ) : (G → R) →ₗ[R] (G × G → R) where
  toFun b p := twistAct χ k p.1 (b p.2) - b (p.1 * p.2) + b p.1
  map_add' b₁ b₂ := funext fun p ↦ by
    simp only [Pi.add_apply, twistAct_add]
    ring
  map_smul' r b := funext fun p ↦ by
    change twistAct χ k p.1 (r * b p.2) - r * b (p.1 * p.2) + r * b p.1 =
      r * (twistAct χ k p.1 (b p.2) - b (p.1 * p.2) + b p.1)
    rw [twistAct_mul_scalar]
    ring
@[scoped simp] theorem rawCoboundaryOne_apply (χ : TateTwistCharacter G R) (k : ℤ) (b : G → R)
    (g₁ g₂ : G) : rawCoboundaryOne χ k b (g₁, g₂) = twistAct χ k g₁ (b g₂) - b (g₁ * g₂) + b g₁ :=
  rfl
/-- Exactness at degree `1`: `ker(d¹) = Z¹(G, R(k))`. -/
theorem ker_rawCoboundaryOne_eq_oneCocycle (χ : TateTwistCharacter G R) (k : ℤ) :
    LinearMap.ker (rawCoboundaryOne χ k) = twistOneCocycleSubmodule χ k := by
  ext b
  rw [LinearMap.mem_ker, mem_twistOneCocycleSubmodule_iff, funext_iff, Prod.forall]
  refine forall₂_congr fun g₁ g₂ ↦ ?_
  simp only [rawCoboundaryOne_apply, Pi.zero_apply]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
/-- Every inhomogeneous `2`-coboundary `d¹ b` satisfies `d²(d¹ b) = 0`. -/
theorem rawCoboundaryOne_mem_twoCocycle (χ : TateTwistCharacter G R) (k : ℤ) (b : G → R) :
    rawCoboundaryOne χ k b ∈ twistTwoCocycleSubmodule χ k := fun g₁ g₂ g₃ ↦ by
  simp only [rawCoboundaryOne_apply, twistAct_sub, twistAct_add, ← twistAct_mul_group, mul_assoc]
  ring
/-- Inclusion `B²(G, R(k)) ≤ Z²(G, R(k))` (`d² ∘ d¹ = 0`). -/
theorem twoCoboundary_le_twoCocycle (χ : TateTwistCharacter G R) (k : ℤ) :
    LinearMap.range (rawCoboundaryOne χ k) ≤ twistTwoCocycleSubmodule χ k := by
  rintro _ ⟨b, rfl⟩
  exact rawCoboundaryOne_mem_twoCocycle χ k b
/-- The `1`-coboundary map `d¹ : (G → R) →ₗ[R] Z²(G, R(k))`. -/
def coboundaryOne (χ : TateTwistCharacter G R) (k : ℤ) : (G → R) →ₗ[R] TwistTwoCocycle χ k where
  toFun b := ⟨rawCoboundaryOne χ k b, rawCoboundaryOne_mem_twoCocycle χ k b⟩
  map_add' b₁ b₂ := Subtype.ext (map_add (rawCoboundaryOne χ k) b₁ b₂)
  map_smul' r b := Subtype.ext (map_smul (rawCoboundaryOne χ k) r b)
@[scoped simp] theorem coboundaryOne_val_apply (χ : TateTwistCharacter G R) (k : ℤ) (b : G → R)
    (g₁ g₂ : G) :
    (coboundaryOne χ k b).1 (g₁, g₂) = twistAct χ k g₁ (b g₂) - b (g₁ * g₂) + b g₁ := rfl
/-- Submodule of `2`-coboundaries `B²(G, R(k)) = im(d¹) ≤ Z²(G, R(k))`. -/
def twistTwoCoboundarySubmodule (χ : TateTwistCharacter G R) (k : ℤ) :
    Submodule R (TwistTwoCocycle χ k) := LinearMap.range (coboundaryOne χ k)
/-- Second Tate-twisted group cohomology `H²(G, R(k)) := Z²(G, R(k)) ⧸ B²(G, R(k))`. -/
abbrev TwistH2 (χ : TateTwistCharacter G R) (k : ℤ) : Type _ :=
  TwistTwoCocycle χ k ⧸ twistTwoCoboundarySubmodule χ k
/-- Quotient projection `Z²(G, R(k)) →ₗ[R] H²(G, R(k))`. -/
def mkTwistH2 (χ : TateTwistCharacter G R) (k : ℤ) :
    TwistTwoCocycle χ k →ₗ[R] TwistH2 χ k := (twistTwoCoboundarySubmodule χ k).mkQ
@[scoped simp] theorem mkTwistH2_coboundaryOne (χ : TateTwistCharacter G R) (k : ℤ) (b : G → R) :
    mkTwistH2 χ k (coboundaryOne χ k b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
/-- Transport of `TwistTwoCocycle` across `h : k₁ = k₂`. -/
def congrWeightTwoCocycle (χ : TateTwistCharacter G R) {k₁ k₂ : ℤ} (h : k₁ = k₂) :
    TwistTwoCocycle χ k₁ ≃ₗ[R] TwistTwoCocycle χ k₂ :=
  { toFun := fun f ↦ ⟨f.1, fun g₁ g₂ g₃ ↦ h ▸ f.2 g₁ g₂ g₃⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun f ↦ ⟨f.1, fun g₁ g₂ g₃ ↦ h.symm ▸ f.2 g₁ g₂ g₃⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
/-- Canonical `R`-linear equivalence `H²(G, R(k₁)) ≃ₗ[R] H²(G, R(k₂))` along `h : k₁ = k₂`. -/
def congrWeightH2 (χ : TateTwistCharacter G R) {k₁ k₂ : ℤ} (h : k₁ = k₂) :
    TwistH2 χ k₁ ≃ₗ[R] TwistH2 χ k₂ :=
  Submodule.Quotient.equiv (twistTwoCoboundarySubmodule χ k₁) (twistTwoCoboundarySubmodule χ k₂)
    (congrWeightTwoCocycle χ h) (by
      subst h
      ext f
      simp [congrWeightTwoCocycle])
@[scoped simp] theorem congrWeightH2_mk (χ : TateTwistCharacter G R) {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f : TwistTwoCocycle χ k₁) :
    congrWeightH2 χ h (mkTwistH2 χ k₁ f) = mkTwistH2 χ k₂ (congrWeightTwoCocycle χ h f) := rfl
/-- Commuting-kernel skew functional `Δ_{u, v} : H²(G, R(k)) →ₗ[R] R` sending `[f]` to `f(u, v) -
f(v, u)` for commuting `u, v ∈ ker(χ)`. -/
def twoCocycleSkewFunctional (χ : TateTwistCharacter G R) (k : ℤ) {u v : G}
    (hu : u ∈ χ.ker) (hv : v ∈ χ.ker) (hcomm : u * v = v * u) : TwistH2 χ k →ₗ[R] R :=
  (twistTwoCoboundarySubmodule χ k).liftQ
    { toFun := fun f ↦ f.1 (u, v) - f.1 (v, u)
      map_add' := fun f₁ f₂ ↦ by
        change (f₁.1 (u, v) + f₂.1 (u, v)) - (f₁.1 (v, u) + f₂.1 (v, u)) = _
        ring
      map_smul' := fun r f ↦ by
        change r * f.1 (u, v) - r * f.1 (v, u) = r • (f.1 (u, v) - f.1 (v, u))
        simp only [smul_eq_mul]
        ring }
    (by
      rintro _ ⟨b, rfl⟩
      change (coboundaryOne χ k b).1 (u, v) - (coboundaryOne χ k b).1 (v, u) = 0
      rw [coboundaryOne_val_apply, coboundaryOne_val_apply, twistAct_of_mem_ker χ hu,
        twistAct_of_mem_ker χ hv, hcomm]
      ring)
@[scoped simp] theorem twoCocycleSkewFunctional_mk (χ : TateTwistCharacter G R) (k : ℤ) {u v : G}
    (hu : u ∈ χ.ker) (hv : v ∈ χ.ker) (hcomm : u * v = v * u) (f : TwistTwoCocycle χ k) :
    twoCocycleSkewFunctional χ k hu hv hcomm (mkTwistH2 χ k f) = f.1 (u, v) - f.1 (v, u) := rfl
end TwistedCohomology

/-! ### 3. Graded `H⁰ × H¹ → H¹` and `H¹ × H¹ → H²` Cup Pairings -/
section GradedCupPairings
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- Cocycle-level `H⁰(G, R(j)) × Z¹(G, R(i)) → Z¹(G, R(i + j))` twist-cup pairing. -/
def cupZeroOneCocycle (χ : TateTwistCharacter G R) (i j : ℤ) :
    TwistH0 χ j →ₗ[R] TwistOneCocycle χ i →ₗ[R] TwistOneCocycle χ (i + j) := LinearMap.mk₂ R
  (fun ξ c ↦ ⟨fun g ↦ ξ.1 * c.1 g, fun g₁ g₂ ↦ by
    dsimp only
    rw [c.2 g₁ g₂, mul_add, add_comm i j, twistAct_mul_weights, ξ.2 g₁]⟩)
  (fun ξ₁ ξ₂ c ↦ Subtype.ext (funext fun g ↦ add_mul ξ₁.1 ξ₂.1 (c.1 g)))
  (fun r ξ c ↦ Subtype.ext (funext fun g ↦ mul_assoc r ξ.1 (c.1 g)))
  (fun ξ c₁ c₂ ↦ Subtype.ext (funext fun g ↦ mul_add ξ.1 (c₁.1 g) (c₂.1 g)))
  (fun r ξ c ↦ Subtype.ext (funext fun g ↦ by
    change ξ.1 * (r * c.1 g) = r * (ξ.1 * c.1 g)
    ring))
@[scoped simp] theorem cupZeroOneCocycle_val_apply (χ : TateTwistCharacter G R) (i j : ℤ)
    (ξ : TwistH0 χ j) (c : TwistOneCocycle χ i) (g : G) :
    (cupZeroOneCocycle χ i j ξ c).1 g = ξ.1 * c.1 g := rfl
theorem cupZeroOneCocycle_coboundaryZero (χ : TateTwistCharacter G R) (i j : ℤ)
    (ξ : TwistH0 χ j) (a : R) :
    cupZeroOneCocycle χ i j ξ (coboundaryZero χ i a) = coboundaryZero χ (i + j) (ξ.1 * a) := by
  ext g
  simp only [cupZeroOneCocycle_val_apply, coboundaryZero_val_apply, mul_sub]
  rw [add_comm i j, twistAct_mul_weights, ξ.2 g]
/-- The `R`-bilinear Tate-twisted cup pairing `H⁰(G, R(j)) →ₗ[R] H¹(G, R(i)) →ₗ[R] H¹(G, R(i +
j))`. -/
def cupZeroOne (χ : TateTwistCharacter G R) (i j : ℤ) :
    TwistH0 χ j →ₗ[R] TwistH1 χ i →ₗ[R] TwistH1 χ (i + j) where
  toFun ξ :=
    Submodule.mapQ (twistOneCoboundarySubmodule χ i) (twistOneCoboundarySubmodule χ (i + j))
      (cupZeroOneCocycle χ i j ξ) (by
        rintro _ ⟨a, rfl⟩
        exact ⟨ξ.1 * a, (cupZeroOneCocycle_coboundaryZero χ i j ξ a).symm⟩)
  map_add' ξ₁ ξ₂ := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ by
    change mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j (ξ₁ + ξ₂) c) =
      mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j ξ₁ c) +
        mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j ξ₂ c)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r ξ := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ by
    change mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j (r • ξ) c) =
      r • mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j ξ c)
    rw [map_smul, LinearMap.smul_apply, map_smul]
@[scoped simp] theorem cupZeroOne_mk (χ : TateTwistCharacter G R) (i j : ℤ)
    (ξ : TwistH0 χ j) (c : TwistOneCocycle χ i) :
    cupZeroOne χ i j ξ (mkTwistH1 χ i c) = mkTwistH1 χ (i + j) (cupZeroOneCocycle χ i j ξ c) := rfl
/-- Unitality of `cupZeroOne` with respect to `1 ∈ H⁰(G, R(0))`. -/
theorem cupZeroOne_oneTwistH0 (χ : TateTwistCharacter G R) (i : ℤ) (x : TwistH1 χ i) :
    cupZeroOne χ i 0 (oneTwistH0 χ) x = congrWeightH1 χ (add_zero i).symm x := by
  refine Submodule.Quotient.induction_on _ x fun c ↦ ?_
  rw [show (Submodule.Quotient.mk c : TwistH1 χ i) = mkTwistH1 χ i c from rfl,
    cupZeroOne_mk, congrWeightH1_mk]
  exact congrArg (mkTwistH1 χ _) (Subtype.ext (funext fun g ↦ by simp))
/-- Associativity of `cupZeroOne` across weights `(j₁, j₂, i)`. -/
theorem cupZeroOne_mulTwistH0 (χ : TateTwistCharacter G R) (i j₁ j₂ : ℤ)
    (ξ₁ : TwistH0 χ j₁) (ξ₂ : TwistH0 χ j₂) (x : TwistH1 χ i) :
    cupZeroOne χ i (j₁ + j₂) (mulTwistH0 χ j₁ j₂ ξ₁ ξ₂) x =
      congrWeightH1 χ (by omega) (cupZeroOne χ (i + j₂) j₁ ξ₁ (cupZeroOne χ i j₂ ξ₂ x)) := by
  refine Submodule.Quotient.induction_on _ x fun c ↦ ?_
  rw [show (Submodule.Quotient.mk c : TwistH1 χ i) = mkTwistH1 χ i c from rfl,
    cupZeroOne_mk, cupZeroOne_mk, cupZeroOne_mk, congrWeightH1_mk]
  exact congrArg (mkTwistH1 χ _) (Subtype.ext (funext fun g ↦ by simp [mul_assoc]))
/-- Whenever `ξ ∈ H⁰(G, R(j))` has `IsUnit ξ.val`, `ξ ∪ ·` is an `R`-linear isomorphism `H¹(G,
R(i)) ≃ₗ[R] H¹(G, R(i + j))`. -/
def cupZeroOneUnitEquiv (χ : TateTwistCharacter G R) (i : ℤ) {j : ℤ}
    (ξ : TwistH0 χ j) (hξ : IsUnit ξ.1) : TwistH1 χ i ≃ₗ[R] TwistH1 χ (i + j) :=
  let ξInv : TwistH0 χ (-j) := ⟨((hξ.unit⁻¹ : Rˣ) : R), inv_unit_mem_twistH0Submodule χ ξ hξ⟩
  have hInvL : ((hξ.unit⁻¹ : Rˣ) : R) * ξ.1 = 1 :=
    (congrArg (((hξ.unit⁻¹ : Rˣ) : R) * ·) (IsUnit.unit_spec hξ).symm).trans (Units.inv_mul hξ.unit)
  have hInvR : ξ.1 * ((hξ.unit⁻¹ : Rˣ) : R) = 1 :=
    (congrArg (· * ((hξ.unit⁻¹ : Rˣ) : R)) (IsUnit.unit_spec hξ).symm).trans (Units.mul_inv hξ.unit)
  { (cupZeroOne χ i j ξ) with
    invFun := (congrWeightH1 χ (by omega : (i + j) + -j = i)).toLinearMap.comp
      (cupZeroOne χ (i + j) (-j) ξInv)
    left_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ by
      change congrWeightH1 χ (by omega : (i + j) + -j = i)
        (cupZeroOne χ (i + j) (-j) ξInv (cupZeroOne χ i j ξ (mkTwistH1 χ i c))) = mkTwistH1 χ i c
      rw [cupZeroOne_mk, cupZeroOne_mk, congrWeightH1_mk]
      exact congrArg (mkTwistH1 χ i) (Subtype.ext (funext fun g ↦ by
        simp only [congrWeightOneCocycle_val, cupZeroOneCocycle_val_apply, ξInv, ← mul_assoc,
          hInvL, one_mul]))
    right_inv := fun y ↦ Submodule.Quotient.induction_on _ y fun c ↦ by
      change cupZeroOne χ i j ξ (congrWeightH1 χ (by omega : (i + j) + -j = i)
        (cupZeroOne χ (i + j) (-j) ξInv (mkTwistH1 χ (i + j) c))) = mkTwistH1 χ (i + j) c
      rw [cupZeroOne_mk, congrWeightH1_mk, cupZeroOne_mk]
      exact congrArg (mkTwistH1 χ (i + j)) (Subtype.ext (funext fun g ↦ by
        simp only [cupZeroOneCocycle_val_apply, congrWeightOneCocycle_val, ξInv, ← mul_assoc,
          hInvR, one_mul])) }
@[scoped simp] theorem cupZeroOneUnitEquiv_apply (χ : TateTwistCharacter G R) (i : ℤ) {j : ℤ}
    (ξ : TwistH0 χ j) (hξ : IsUnit ξ.1) (x : TwistH1 χ i) :
    cupZeroOneUnitEquiv χ i ξ hξ x = cupZeroOne χ i j ξ x := rfl
/-- Over any subgroup `H ≤ ker(χ)`, unit orientation induces `H¹(H, R(i)) ≃ₗ[R] H¹(H, R(i + j))`. -/
def cyclotomicKernelTwistEquiv (χ : TateTwistCharacter G R) {H : Subgroup G} (hH : H ≤ χ.ker)
    (i j : ℤ) : TwistH1 (χ.restrict H) i ≃ₗ[R] TwistH1 (χ.restrict H) (i + j) :=
  cupZeroOneUnitEquiv (χ.restrict H) i (cyclotomicOrientation χ hH j) isUnit_one
/-- Inhomogeneous front/back cup product on `1`-cocycles `(c₁ ∪ c₂)(g₁, g₂) := c₁(g₁) * twistAct χ
j g₁ (c₂(g₂))`. -/
def cupOneOne (χ : TateTwistCharacter G R) (i j : ℤ) :
    TwistOneCocycle χ i →ₗ[R] TwistOneCocycle χ j →ₗ[R] TwistTwoCocycle χ (i + j) :=
  LinearMap.mk₂ R
    (fun c₁ c₂ ↦ ⟨fun p ↦ c₁.1 p.1 * twistAct χ j p.1 (c₂.1 p.2), fun g₁ g₂ g₃ ↦ by
      dsimp only
      rw [twistAct_mul_weights, ← twistAct_mul_group, c₁.2 g₁ g₂, c₂.2 g₂ g₃, twistAct_add,
        ← twistAct_mul_group]
      ring⟩)
    (fun c₁ d₁ c₂ ↦ Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ add_mul (c₁.1 g₁) (d₁.1 g₁) _))
    (fun r c₁ c₂ ↦ Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ mul_assoc r (c₁.1 g₁) _))
    (fun c₁ c₂ d₂ ↦ Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
      change c₁.1 g₁ * twistAct χ j g₁ (c₂.1 g₂ + d₂.1 g₂) = _
      rw [twistAct_add, mul_add]
      rfl))
    (fun r c₁ c₂ ↦ Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
      change c₁.1 g₁ * twistAct χ j g₁ (r * c₂.1 g₂) = r * (c₁.1 g₁ * twistAct χ j g₁ (c₂.1 g₂))
      rw [twistAct_mul_scalar]
      ring))
@[scoped simp] theorem cupOneOne_val_apply (χ : TateTwistCharacter G R) (i j : ℤ)
    (c₁ : TwistOneCocycle χ i) (c₂ : TwistOneCocycle χ j) (g₁ g₂ : G) :
    (cupOneOne χ i j c₁ c₂).1 (g₁, g₂) = c₁.1 g₁ * twistAct χ j g₁ (c₂.1 g₂) := rfl
/-- Left coboundary exactness `(d⁰ a) ∪ c₂ = d¹(g ↦ a * c₂(g))` in `Z²(G, R(i + j))`. -/
theorem cupOneOne_coboundaryZero_left (χ : TateTwistCharacter G R) (i j : ℤ)
    (a : R) (c₂ : TwistOneCocycle χ j) : cupOneOne χ i j (coboundaryZero χ i a) c₂ =
      coboundaryOne χ (i + j) (fun g ↦ a * c₂.1 g) := by
  ext ⟨g₁, g₂⟩
  simp only [cupOneOne_val_apply, coboundaryZero_val_apply, coboundaryOne_val_apply]
  rw [twistAct_mul_weights, c₂.2 g₁ g₂]
  ring
/-- Right coboundary exactness `c₁ ∪ (d⁰ b) = d¹(g ↦ -(c₁(g) * twistAct χ j g b))`. -/
theorem cupOneOne_coboundaryZero_right (χ : TateTwistCharacter G R) (i j : ℤ)
    (c₁ : TwistOneCocycle χ i) (b : R) : cupOneOne χ i j c₁ (coboundaryZero χ j b) =
      coboundaryOne χ (i + j) (fun g ↦ -(c₁.1 g * twistAct χ j g b)) := by
  ext ⟨g₁, g₂⟩
  simp only [cupOneOne_val_apply, coboundaryZero_val_apply, coboundaryOne_val_apply]
  rw [twistAct_sub, ← twistAct_mul_group, twistAct_neg, twistAct_mul_weights,
    ← twistAct_mul_group, c₁.2 g₁ g₂]
  ring
/-- The genuine `R`-bilinear Tate-twisted cohomology cup pairing `H¹(G, R(i)) →ₗ[R] H¹(G, R(j))
→ₗ[R] H²(G, R(i + j))`. -/
def cupH1H1 (χ : TateTwistCharacter G R) (i j : ℤ) :
    TwistH1 χ i →ₗ[R] TwistH1 χ j →ₗ[R] TwistH2 χ (i + j) :=
  (twistOneCoboundarySubmodule χ i).liftQ
    { toFun := fun c₁ ↦
        Submodule.mapQ (twistOneCoboundarySubmodule χ j) (twistTwoCoboundarySubmodule χ (i + j))
          (cupOneOne χ i j c₁) (by
            rintro _ ⟨b, rfl⟩
            exact ⟨fun g ↦ -(c₁.1 g * twistAct χ j g b),
              (cupOneOne_coboundaryZero_right χ i j c₁ b).symm⟩)
      map_add' := fun c₁ d₁ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun c₂ ↦ by
        change mkTwistH2 χ (i + j) (cupOneOne χ i j (c₁ + d₁) c₂) =
          mkTwistH2 χ (i + j) (cupOneOne χ i j c₁ c₂) + mkTwistH2 χ (i + j) (cupOneOne χ i j d₁ c₂)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r c₁ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun c₂ ↦ by
        change mkTwistH2 χ (i + j) (cupOneOne χ i j (r • c₁) c₂) =
          r • mkTwistH2 χ (i + j) (cupOneOne χ i j c₁ c₂)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    (by
      rintro _ ⟨a, rfl⟩
      refine LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
      change mkTwistH2 χ (i + j) (cupOneOne χ i j (coboundaryZero χ i a) c₂) = 0
      rw [cupOneOne_coboundaryZero_left, mkTwistH2_coboundaryOne])
@[scoped simp] theorem cupH1H1_mk (χ : TateTwistCharacter G R) (i j : ℤ)
    (c₁ : TwistOneCocycle χ i) (c₂ : TwistOneCocycle χ j) :
    cupH1H1 χ i j (mkTwistH1 χ i c₁) (mkTwistH1 χ j c₂) =
      mkTwistH2 χ (i + j) (cupOneOne χ i j c₁ c₂) := rfl
/-- Cochain homotopy `(c₁ ∪ c₂) + (c₂ ∪ c₁) = d¹(g ↦ -(c₁(g) * c₂(g)))`. -/
theorem cupOneOne_add_swap_eq_coboundaryOne (χ : TateTwistCharacter G R) (i j : ℤ)
    (c₁ : TwistOneCocycle χ i) (c₂ : TwistOneCocycle χ j) :
    cupOneOne χ i j c₁ c₂ + congrWeightTwoCocycle χ (add_comm j i) (cupOneOne χ j i c₂ c₁) =
      coboundaryOne χ (i + j) (fun g ↦ -(c₁.1 g * c₂.1 g)) := by
  ext ⟨g₁, g₂⟩
  change c₁.1 g₁ * twistAct χ j g₁ (c₂.1 g₂) + c₂.1 g₁ * twistAct χ i g₁ (c₁.1 g₂) =
    twistAct χ (i + j) g₁ (-(c₁.1 g₂ * c₂.1 g₂)) -
      (-(c₁.1 (g₁ * g₂) * c₂.1 (g₁ * g₂))) + (-(c₁.1 g₁ * c₂.1 g₁))
  rw [twistAct_neg, twistAct_mul_weights, c₁.2 g₁ g₂, c₂.2 g₁ g₂]
  ring
/-- Graded anticommutativity `x ∪ y = - congrWeightH2 (j + i = i + j) (y ∪ x)`. -/
theorem cupH1H1_anticomm (χ : TateTwistCharacter G R) (i j : ℤ)
    (x : TwistH1 χ i) (y : TwistH1 χ j) :
    cupH1H1 χ i j x y = -congrWeightH2 χ (add_comm j i) (cupH1H1 χ j i y x) := by
  refine Submodule.Quotient.induction_on _ x fun c₁ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
  rw [show (Submodule.Quotient.mk c₁ : TwistH1 χ i) = mkTwistH1 χ i c₁ from rfl,
    show (Submodule.Quotient.mk c₂ : TwistH1 χ j) = mkTwistH1 χ j c₂ from rfl,
    cupH1H1_mk, cupH1H1_mk, congrWeightH2_mk]
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, cupOneOne_add_swap_eq_coboundaryOne, mkTwistH2_coboundaryOne]
/-- Two-torsion square law `2 • (x ∪ x) = 0` in `H²(G, R(i + i))`. -/
theorem two_nsmul_cupH1H1_self_eq_zero (χ : TateTwistCharacter G R) (i : ℤ) (x : TwistH1 χ i) :
    (2 : ℕ) • cupH1H1 χ i i x x = 0 := by
  rw [two_nsmul]
  nth_rw 1 [cupH1H1_anticomm χ i i x x]
  have hid : congrWeightH2 χ (add_comm i i) (cupH1H1 χ i i x x) = cupH1H1 χ i i x x :=
    Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  rw [hid, neg_add_cancel]
end GradedCupPairings

/-! ### 4. Subgroup Restriction, Coset-Transversal Corestriction, and Frobenius Reciprocity -/
section RestrictionCorestrictionProjection
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- Restriction `res⁰ : H⁰(G, R(j)) →ₗ[R] H⁰(H, R(j))` to `H ≤ G`. -/
def resH0 (χ : TateTwistCharacter G R) (H : Subgroup G) (j : ℤ) :
    TwistH0 χ j →ₗ[R] TwistH0 (χ.restrict H) j :=
  { toFun := fun ξ ↦ ⟨ξ.1, fun h ↦ ξ.2 (h : G)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
@[scoped simp] theorem resH0_val (χ : TateTwistCharacter G R) (H : Subgroup G) (j : ℤ)
    (ξ : TwistH0 χ j) : (resH0 χ H j ξ).1 = ξ.1 := rfl
/-- Cocycle-level restriction `Z¹(G, R(i)) →ₗ[R] Z¹(H, R(i))`. -/
def resOneCocycle (χ : TateTwistCharacter G R) (H : Subgroup G) (i : ℤ) :
    TwistOneCocycle χ i →ₗ[R] TwistOneCocycle (χ.restrict H) i :=
  { toFun := fun c ↦ ⟨fun h ↦ c.1 (h : G), fun h₁ h₂ ↦ c.2 (h₁ : G) (h₂ : G)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
@[scoped simp] theorem resOneCocycle_val_apply (χ : TateTwistCharacter G R) (H : Subgroup G) (i : ℤ)
    (c : TwistOneCocycle χ i) (h : H) : (resOneCocycle χ H i c).1 h = c.1 (h : G) := rfl
/-- Restriction `res¹ : H¹(G, R(i)) →ₗ[R] H¹(H, R(i))` on first cohomology. -/
def resH1 (χ : TateTwistCharacter G R) (H : Subgroup G) (i : ℤ) :
    TwistH1 χ i →ₗ[R] TwistH1 (χ.restrict H) i :=
  Submodule.mapQ (twistOneCoboundarySubmodule χ i) (twistOneCoboundarySubmodule (χ.restrict H) i)
    (resOneCocycle χ H i) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩)
@[scoped simp] theorem resH1_mk (χ : TateTwistCharacter G R) (H : Subgroup G) (i : ℤ)
    (c : TwistOneCocycle χ i) :
    resH1 χ H i (mkTwistH1 χ i c) = mkTwistH1 (χ.restrict H) i (resOneCocycle χ H i c) := rfl
theorem resH1_cupZeroOne (χ : TateTwistCharacter G R) (H : Subgroup G) (i j : ℤ)
    (ξ : TwistH0 χ j) (x : TwistH1 χ i) : resH1 χ H (i + j) (cupZeroOne χ i j ξ x) =
      cupZeroOne (χ.restrict H) i j (resH0 χ H j ξ) (resH1 χ H i x) :=
  Submodule.Quotient.induction_on _ x fun _ ↦ rfl
/-- Conjugation `h ↦ g⁻¹ h g` on a normal subgroup `H ◁ G`. -/
def conjSubgroupElem (H : Subgroup G) [hN : H.Normal] (g : G) (h : H) : H :=
  ⟨g⁻¹ * (h : G) * g, by simpa [mul_assoc] using hN.conj_mem (h : G) h.2 g⁻¹⟩
/-- Conjugation action of `g : G` on `Z¹(H, R(i))` for `H ◁ G`: `(g • c)(h) := twistAct χ i g
(c(g⁻¹ h g))`. -/
def conjActOneCocycle (χ : TateTwistCharacter G R) (H : Subgroup G) [H.Normal]
    (i : ℤ) (g : G) :
    TwistOneCocycle (χ.restrict H) i →ₗ[R] TwistOneCocycle (χ.restrict H) i where
  toFun c := ⟨fun h ↦ twistAct χ i g (c.1 (conjSubgroupElem H g h)), fun h₁ h₂ ↦ by
    dsimp only
    have hmul : conjSubgroupElem H g (h₁ * h₂) =
        conjSubgroupElem H g h₁ * conjSubgroupElem H g h₂ := by
      ext
      dsimp [conjSubgroupElem]
      group
    rw [hmul, c.2, twistAct_add, twistAct_restrict, ← twistAct_mul_group]
    have hg : g * (conjSubgroupElem H g h₁ : G) = (h₁ : G) * g := by
      dsimp [conjSubgroupElem]
      group
    rw [hg, twistAct_mul_group]
    rfl⟩
  map_add' c₁ c₂ := Subtype.ext (funext fun h ↦ twistAct_add χ i g _ _)
  map_smul' r c := Subtype.ext (funext fun h ↦ twistAct_smul χ i g r _)
@[scoped simp] theorem conjActOneCocycle_val_apply (χ : TateTwistCharacter G R) (H : Subgroup G)
    [H.Normal] (i : ℤ) (g : G) (c : TwistOneCocycle (χ.restrict H) i) (h : H) :
    (conjActOneCocycle χ H i g c).1 h = twistAct χ i g (c.1 (conjSubgroupElem H g h)) := rfl
/-- Conjugation action of `g : G` on `H¹(H, R(i))` for a normal subgroup `H ◁ G`. -/
def conjActH1 (χ : TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ) (g : G) :
    TwistH1 (χ.restrict H) i →ₗ[R] TwistH1 (χ.restrict H) i :=
  Submodule.mapQ (twistOneCoboundarySubmodule (χ.restrict H) i)
    (twistOneCoboundarySubmodule (χ.restrict H) i) (conjActOneCocycle χ H i g) (by
      rintro _ ⟨a, rfl⟩
      refine ⟨twistAct χ i g a, Subtype.ext (funext fun h ↦ ?_)⟩
      simp only [coboundaryZero_val_apply, conjActOneCocycle_val_apply, twistAct_restrict,
        twistAct_sub, ← twistAct_mul_group]
      have hg : g * (conjSubgroupElem H g h : G) = (h : G) * g := by
        dsimp [conjSubgroupElem]
        group
      rw [hg])
@[scoped simp] theorem conjActH1_mk (χ : TateTwistCharacter G R) (H : Subgroup G) [H.Normal]
    (i : ℤ) (g : G) (c : TwistOneCocycle (χ.restrict H) i) :
    conjActH1 χ H i g (mkTwistH1 (χ.restrict H) i c) =
      mkTwistH1 (χ.restrict H) i (conjActOneCocycle χ H i g c) := rfl
end RestrictionCorestrictionProjection
/-- A finite left-coset transversal `G = ⊔_{s : ι} rep(s) H` of `H ≤ G`, with coset permutations
`perm g : ι ≃ ι` and subgroup factors `factor g s : H` satisfying `g * rep s = rep (perm g s) *
factor g s`. -/
structure CosetTransversal (G : Type*) [Group G] (H : Subgroup G) (ι : Type*) [Fintype ι] where
  /-- Left-coset representative `t_s ∈ G` for each index `s : ι`. -/
  rep : ι → G
  /-- Permutation `σ_g : ι ≃ ι` induced by left multiplication by `g`. -/
  perm : G → (ι ≃ ι)
  /-- Subgroup factor `h_{g, s} ∈ H` satisfying `g * rep s = rep (perm g s) * factor g s`. -/
  factor : G → ι → H
  /-- Fundamental left-coset factorization identity `g * t_s = t_{σ_g(s)} * h_{g, s}`. -/
  mul_rep : ∀ (g : G) (s : ι), g * rep s = rep (perm g s) * (factor g s : G)
  /-- Exhaustiveness: every `g : G` belongs to some left coset `rep s * H`. -/
  covers : ∀ g : G, ∃ s : ι, (rep s)⁻¹ * g ∈ H
  /-- Irredundancy: distinct indices represent disjoint left cosets of `H`. -/
  disjoint : ∀ s₁ s₂ : ι, (rep s₁)⁻¹ * rep s₂ ∈ H → s₁ = s₂
section TransversalProperties
variable {G : Type*} [Group G] {R : Type*} [CommRing R] {H : Subgroup G} {ι : Type*} [Fintype ι]
/-- Bijection `ι ≃ G ⧸ H` induced by a `CosetTransversal`. -/
def CosetTransversal.quotientEquiv (T : CosetTransversal G H ι) : ι ≃ G ⧸ H :=
  Equiv.ofBijective (fun s ↦ (T.rep s : G ⧸ H))
    ⟨fun s₁ s₂ h ↦ T.disjoint s₁ s₂ (QuotientGroup.eq.mp h), fun q ↦ by
      refine Quotient.inductionOn' q fun g ↦ ?_
      rcases T.covers g with ⟨s, hs⟩
      exact ⟨s, QuotientGroup.eq.mpr hs⟩⟩
/-- Subgroup index identity `[G : H] = |ι|` for any `CosetTransversal G H ι`. -/
theorem CosetTransversal.index_eq_card (T : CosetTransversal G H ι) :
    H.index = Fintype.card ι := by
  rw [Subgroup.index, ← Nat.card_congr T.quotientEquiv, Nat.card_eq_fintype_card]
theorem CosetTransversal.mul_rep_mul (T : CosetTransversal G H ι) (g₁ g₂ : G) (s : ι) :
    T.rep (T.perm (g₁ * g₂) s) * (T.factor (g₁ * g₂) s : G) =
      T.rep (T.perm g₁ (T.perm g₂ s)) *
        ((T.factor g₁ (T.perm g₂ s) : G) * (T.factor g₂ s : G)) := by
  rw [← T.mul_rep (g₁ * g₂) s, mul_assoc g₁ g₂, T.mul_rep g₂ s, ← mul_assoc g₁,
    T.mul_rep g₁ (T.perm g₂ s), mul_assoc]
theorem CosetTransversal.perm_mul (T : CosetTransversal G H ι) (g₁ g₂ : G) (s : ι) :
    T.perm (g₁ * g₂) s = T.perm g₁ (T.perm g₂ s) := by
  apply T.disjoint
  have hcomb := T.mul_rep_mul g₁ g₂ s
  have heq : (T.rep (T.perm (g₁ * g₂) s))⁻¹ * T.rep (T.perm g₁ (T.perm g₂ s)) =
      (T.factor (g₁ * g₂) s : G) *
        ((T.factor g₁ (T.perm g₂ s) : G) * (T.factor g₂ s : G))⁻¹ := by
    calc (T.rep (T.perm (g₁ * g₂) s))⁻¹ * T.rep (T.perm g₁ (T.perm g₂ s))
        = (T.rep (T.perm (g₁ * g₂) s))⁻¹ *
            (T.rep (T.perm g₁ (T.perm g₂ s)) *
              ((T.factor g₁ (T.perm g₂ s) : G) * (T.factor g₂ s : G))) *
            ((T.factor g₁ (T.perm g₂ s) : G) * (T.factor g₂ s : G))⁻¹ := by group
      _ = (T.factor (g₁ * g₂) s : G) *
            ((T.factor g₁ (T.perm g₂ s) : G) * (T.factor g₂ s : G))⁻¹ := by
            rw [← hcomb]
            group
  rw [heq]
  exact H.mul_mem (T.factor (g₁ * g₂) s).2
    (H.inv_mem (H.mul_mem (T.factor g₁ (T.perm g₂ s)).2 (T.factor g₂ s).2))
theorem CosetTransversal.factor_mul (T : CosetTransversal G H ι) (g₁ g₂ : G) (s : ι) :
    T.factor (g₁ * g₂) s = T.factor g₁ (T.perm g₂ s) * T.factor g₂ s := by
  ext
  have hcomb := T.mul_rep_mul g₁ g₂ s
  rw [T.perm_mul] at hcomb
  exact mul_left_cancel hcomb
/-- Corestriction on `H⁰`: `cor⁰_T(ξ) = ∑_{s : ι} twistAct χ j (rep s) ξ ∈ H⁰(G, R(j))`. -/
def corH0 (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (j : ℤ) :
    TwistH0 (χ.restrict H) j →ₗ[R] TwistH0 χ j where
  toFun ξ := ⟨∑ s : ι, twistAct χ j (T.rep s) ξ.1, fun g ↦ by
    have hsum : twistAct χ j g (∑ s : ι, twistAct χ j (T.rep s) ξ.1) =
        ∑ s : ι, twistAct χ j (g * T.rep s) ξ.1 := by
      simp only [twistAct, Finset.mul_sum, map_mul, mul_zpow, Units.val_mul, mul_assoc]
    have hterm : ∀ s : ι,
        twistAct χ j (g * T.rep s) ξ.1 = twistAct χ j (T.rep (T.perm g s)) ξ.1 := fun s ↦ by
      rw [T.mul_rep g s, twistAct_mul_group]
      exact congrArg (twistAct χ j (T.rep (T.perm g s))) (ξ.2 (T.factor g s))
    rw [hsum]
    simp_rw [hterm]
    exact Equiv.sum_comp (T.perm g) fun u ↦ twistAct χ j (T.rep u) ξ.1⟩
  map_add' ξ₁ ξ₂ := Subtype.ext (by
    change (∑ s : ι, twistAct χ j (T.rep s) (ξ₁.1 + ξ₂.1)) = _
    simp_rw [twistAct_add]
    exact Finset.sum_add_distrib)
  map_smul' r ξ := Subtype.ext (by
    change (∑ s : ι, twistAct χ j (T.rep s) (r * ξ.1)) = r * ∑ s : ι, twistAct χ j (T.rep s) ξ.1
    simp_rw [twistAct_mul_scalar]
    rw [Finset.mul_sum])
@[scoped simp] theorem corH0_val (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (j : ℤ)
    (ξ : TwistH0 (χ.restrict H) j) :
    (corH0 χ T j ξ).1 = ∑ s : ι, twistAct χ j (T.rep s) ξ.1 := rfl
/-- Restriction-corestriction index law on `H⁰`: `cor⁰_T(res⁰(x)) = |ι| • x`. -/
theorem corH0_resH0 (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (j : ℤ)
    (x : TwistH0 χ j) : corH0 χ T j (resH0 χ H j x) = Fintype.card ι • x := by
  ext
  change (∑ s : ι, twistAct χ j (T.rep s) x.1) = Fintype.card ι • x.1
  simp
/-- Cocycle-level corestriction `(cor¹_T c)(g) := ∑_{s : ι} twistAct χ i (rep (perm g s)) (c
(factor g s))`. -/
def corOneCocycle (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (i : ℤ) :
    TwistOneCocycle (χ.restrict H) i →ₗ[R] TwistOneCocycle χ i where
  toFun c :=
    ⟨fun g ↦ ∑ s : ι, twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s)), fun g₁ g₂ ↦ by
      dsimp only
      have hexp : ∀ s : ι,
          twistAct χ i (T.rep (T.perm (g₁ * g₂) s)) (c.1 (T.factor (g₁ * g₂) s)) =
            twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s))) (c.1 (T.factor g₁ (T.perm g₂ s))) +
              twistAct χ i g₁
                (twistAct χ i (T.rep (T.perm g₂ s)) (c.1 (T.factor g₂ s))) := fun s ↦ by
        rw [T.perm_mul, T.factor_mul, c.2, twistAct_add, twistAct_restrict,
          ← twistAct_mul_group, ← T.mul_rep g₁ (T.perm g₂ s), twistAct_mul_group]
      simp_rw [hexp]
      rw [Finset.sum_add_distrib]
      have h1 := Equiv.sum_comp (T.perm g₂)
        fun u ↦ twistAct χ i (T.rep (T.perm g₁ u)) (c.1 (T.factor g₁ u))
      have h2 : twistAct χ i g₁
          (∑ s : ι, twistAct χ i (T.rep (T.perm g₂ s)) (c.1 (T.factor g₂ s))) =
          ∑ s : ι, twistAct χ i g₁
            (twistAct χ i (T.rep (T.perm g₂ s)) (c.1 (T.factor g₂ s))) := by
        simp only [twistAct, Finset.mul_sum]
      rw [h1, h2]⟩
  map_add' c₁ c₂ := Subtype.ext (funext fun g ↦ by
    change (∑ s : ι, twistAct χ i (T.rep (T.perm g s))
      (c₁.1 (T.factor g s) + c₂.1 (T.factor g s))) = _
    simp_rw [twistAct_add]
    exact Finset.sum_add_distrib)
  map_smul' r c := Subtype.ext (funext fun g ↦ by
    change (∑ s : ι, twistAct χ i (T.rep (T.perm g s)) (r * c.1 (T.factor g s))) =
      r * ∑ s : ι, twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s))
    simp_rw [twistAct_mul_scalar]
    rw [Finset.mul_sum])
@[scoped simp] theorem corOneCocycle_val_apply (χ : TateTwistCharacter G R)
    (T : CosetTransversal G H ι) (i : ℤ) (c : TwistOneCocycle (χ.restrict H) i) (g : G) :
    (corOneCocycle χ T i c).1 g =
      ∑ s : ι, twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s)) := rfl
/-- Corestriction of a `1`-coboundary `d⁰_H a` equals `d⁰_G (∑_s twistAct χ i (rep s) a)`. -/
theorem corOneCocycle_coboundaryZero (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι)
    (i : ℤ) (a : R) : corOneCocycle χ T i (coboundaryZero (χ.restrict H) i a) =
      coboundaryZero χ i (∑ s : ι, twistAct χ i (T.rep s) a) := by
  ext g
  simp only [corOneCocycle_val_apply, coboundaryZero_val_apply, twistAct_restrict, twistAct_sub,
    ← twistAct_mul_group, ← T.mul_rep g, Finset.sum_sub_distrib]
  have h1 : (∑ s : ι, twistAct χ i (g * T.rep s) a) =
      twistAct χ i g (∑ s : ι, twistAct χ i (T.rep s) a) := by
    simp only [twistAct, Finset.mul_sum, map_mul, mul_zpow, Units.val_mul, mul_assoc]
  rw [h1, Equiv.sum_comp (T.perm g) fun u ↦ twistAct χ i (T.rep u) a]
/-- Corestriction (transfer) `cor¹_T : H¹(H, R(i)) →ₗ[R] H¹(G, R(i))`. -/
def corH1 (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (i : ℤ) :
    TwistH1 (χ.restrict H) i →ₗ[R] TwistH1 χ i :=
  Submodule.mapQ (twistOneCoboundarySubmodule (χ.restrict H) i) (twistOneCoboundarySubmodule χ i)
    (corOneCocycle χ T i) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨∑ s : ι, twistAct χ i (T.rep s) a, (corOneCocycle_coboundaryZero χ T i a).symm⟩)
@[scoped simp] theorem corH1_mk (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (i : ℤ)
    (c : TwistOneCocycle (χ.restrict H) i) :
    corH1 χ T i (mkTwistH1 (χ.restrict H) i c) = mkTwistH1 χ i (corOneCocycle χ T i c) := rfl
/-- Restriction-corestriction index law on `H¹`: `cor¹_T(res¹(z)) = |ι| • z`. -/
theorem corH1_resH1 (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι) (i : ℤ)
    (z : TwistH1 χ i) : corH1 χ T i (resH1 χ H i z) = Fintype.card ι • z := by
  refine Submodule.Quotient.induction_on _ z fun c ↦ ?_
  change corH1 χ T i (resH1 χ H i (mkTwistH1 χ i c)) = Fintype.card ι • mkTwistH1 χ i c
  rw [resH1_mk, corH1_mk, ← map_nsmul]
  apply sub_eq_zero.mp
  rw [← map_sub, mkTwistH1_eq_zero_iff]
  refine ⟨∑ s : ι, c.1 (T.rep s), fun g ↦ ?_⟩
  change (corOneCocycle χ T i (resOneCocycle χ H i c)).1 g - Fintype.card ι • c.1 g =
    twistAct χ i g (∑ s : ι, c.1 (T.rep s)) - ∑ s : ι, c.1 (T.rep s)
  simp only [corOneCocycle_val_apply, resOneCocycle_val_apply]
  have hterm : ∀ s : ι,
      twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s : G)) =
        c.1 g + twistAct χ i g (c.1 (T.rep s)) - c.1 (T.rep (T.perm g s)) := fun s ↦ by
    have h1 := c.2 g (T.rep s)
    have h2 := c.2 (T.rep (T.perm g s)) (T.factor g s : G)
    rw [T.mul_rep g s] at h1
    linear_combination h1 - h2
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Equiv.sum_comp (T.perm g) fun u ↦ c.1 (T.rep u)]
  have htw : twistAct χ i g (∑ s : ι, c.1 (T.rep s)) = ∑ s : ι, twistAct χ i g (c.1 (T.rep s)) := by
    simp only [twistAct, Finset.mul_sum]
  rw [htw, nsmul_eq_mul]
  ring
/-- **Frobenius Reciprocity / Projection Formula (Left Base Class)**: `cor¹_T(res⁰(x) ∪ y) = x ∪
cor¹_T(y)` in `H¹(G, R(i + j))`. -/
theorem corH1_cupZeroOne_resH0_left (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι)
    (i j : ℤ) (x : TwistH0 χ j) (y : TwistH1 (χ.restrict H) i) :
    corH1 χ T (i + j) (cupZeroOne (χ.restrict H) i j (resH0 χ H j x) y) =
      cupZeroOne χ i j x (corH1 χ T i y) := by
  refine Submodule.Quotient.induction_on _ y fun c ↦ ?_
  rw [show (Submodule.Quotient.mk c : TwistH1 (χ.restrict H) i) =
    mkTwistH1 (χ.restrict H) i c from rfl, cupZeroOne_mk, corH1_mk, corH1_mk, cupZeroOne_mk]
  congr 1
  ext g
  simp only [corOneCocycle_val_apply, cupZeroOneCocycle_val_apply, resH0_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [add_comm i j, twistAct_mul_weights, x.2]
/-- **Frobenius Reciprocity / Projection Formula (Right Base Class)**: `cor¹_T(ξ ∪ res¹(z)) =
cor⁰_T(ξ) ∪ z` in `H¹(G, R(i + j))`. -/
theorem corH1_cupZeroOne_resH1_right (χ : TateTwistCharacter G R) (T : CosetTransversal G H ι)
    (i j : ℤ) (ξ : TwistH0 (χ.restrict H) j) (z : TwistH1 χ i) :
    corH1 χ T (i + j) (cupZeroOne (χ.restrict H) i j ξ (resH1 χ H i z)) =
      cupZeroOne χ i j (corH0 χ T j ξ) z := by
  refine Submodule.Quotient.induction_on _ z fun c ↦ ?_
  rw [show (Submodule.Quotient.mk c : TwistH1 χ i) = mkTwistH1 χ i c from rfl,
    resH1_mk, cupZeroOne_mk, corH1_mk, cupZeroOne_mk]
  apply sub_eq_zero.mp
  rw [← map_sub, mkTwistH1_eq_zero_iff]
  refine ⟨∑ s : ι, twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s), fun g ↦ ?_⟩
  change (corOneCocycle χ T (i + j)
      (cupZeroOneCocycle (χ.restrict H) i j ξ (resOneCocycle χ H i c))).1 g -
      (cupZeroOneCocycle χ i j (corH0 χ T j ξ) c).1 g =
    twistAct χ (i + j) g (∑ s : ι, twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s)) -
      ∑ s : ι, twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s)
  simp only [corOneCocycle_val_apply, cupZeroOneCocycle_val_apply, resOneCocycle_val_apply,
    corH0_val]
  have hterm : ∀ s : ι,
      twistAct χ (i + j) (T.rep (T.perm g s)) (ξ.1 * c.1 (T.factor g s : G)) =
        twistAct χ j (T.rep (T.perm g s)) ξ.1 * c.1 g +
          twistAct χ (i + j) g (twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s)) -
          twistAct χ j (T.rep (T.perm g s)) ξ.1 * c.1 (T.rep (T.perm g s)) := fun s ↦ by
    have hc1 := c.2 g (T.rep s)
    have hc2 := c.2 (T.rep (T.perm g s)) (T.factor g s : G)
    rw [T.mul_rep g s] at hc1
    have hcfac : twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s : G)) =
        c.1 g + twistAct χ i g (c.1 (T.rep s)) - c.1 (T.rep (T.perm g s)) := by
      linear_combination hc1 - hc2
    have hxi : twistAct χ j (T.rep (T.perm g s)) ξ.1 = twistAct χ j (g * T.rep s) ξ.1 := by
      rw [T.mul_rep g s, twistAct_mul_group, ← twistAct_restrict, ξ.2 (T.factor g s)]
    rw [add_comm i j, twistAct_mul_weights, hcfac, mul_sub, mul_add]
    congr 1
    congr 1
    rw [hxi, twistAct_mul_group, ← twistAct_mul_weights, add_comm j i]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Equiv.sum_comp (T.perm g) fun u ↦ twistAct χ j (T.rep u) ξ.1,
    Equiv.sum_comp (T.perm g) fun u ↦ twistAct χ j (T.rep u) ξ.1 * c.1 (T.rep u)]
  have htw : twistAct χ (i + j) g (∑ s : ι, twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s)) =
      ∑ s : ι, twistAct χ (i + j) g (twistAct χ j (T.rep s) ξ.1 * c.1 (T.rep s)) := by
    simp only [twistAct, Finset.mul_sum]
  rw [htw]
  ring
end TransversalProperties

/-! ### 5. Soulé's Cyclotomic Twist-Transfer and Torsion-Tower Functoriality -/
section SouleCyclotomicManufacture
variable {G : Type*} [Group G] {R : Type*} [CommRing R]
/-- Cocycle-level re-indexing of a weight-`1` cocycle on `H ≤ ker(χ)` to weight `i`. -/
def souleTwistCocycle (χ : TateTwistCharacter G R) {H : Subgroup G} (hH : H ≤ χ.ker) (i : ℤ)
    (κ : TwistOneCocycle (χ.restrict H) 1) : TwistOneCocycle (χ.restrict H) i :=
  ⟨κ.1, fun h₁ h₂ ↦ by
    rw [κ.2 h₁ h₂, twistAct_restrict, twistAct_of_mem_ker χ (hH h₁.2),
      twistAct_restrict, twistAct_of_mem_ker χ (hH h₁.2)]⟩
/-- Soulé's cyclotomic orientation isomorphism `H¹(H, R(1)) ≃ₗ[R] H¹(H, R(i))` over `H ≤ ker(χ)`
given by cup product with `1 ∈ H⁰(H, R(i - 1))`. -/
def souleTwistMap (χ : TateTwistCharacter G R) {H : Subgroup G} (hH : H ≤ χ.ker) (i : ℤ) :
    TwistH1 (χ.restrict H) 1 ≃ₗ[R] TwistH1 (χ.restrict H) i :=
  (cyclotomicKernelTwistEquiv χ hH 1 (i - 1)).trans
    (congrWeightH1 (χ.restrict H) (by omega : 1 + (i - 1) = i))
@[scoped simp]
theorem souleTwistMap_mk (χ : TateTwistCharacter G R) {H : Subgroup G} (hH : H ≤ χ.ker)
    (i : ℤ) (κ : TwistOneCocycle (χ.restrict H) 1) :
    souleTwistMap χ hH i (mkTwistH1 (χ.restrict H) 1 κ) =
      mkTwistH1 (χ.restrict H) i (souleTwistCocycle χ hH i κ) := by
  change congrWeightH1 (χ.restrict H) (by omega : 1 + (i - 1) = i)
      (cupZeroOne (χ.restrict H) 1 (i - 1) (cyclotomicOrientation χ hH (i - 1))
        (mkTwistH1 (χ.restrict H) 1 κ)) = _
  rw [cupZeroOne_mk, congrWeightH1_mk]
  exact congrArg (mkTwistH1 (χ.restrict H) i)
    (Subtype.ext (funext fun h ↦ by simp [souleTwistCocycle]))
/-- **Soulé's Cyclotomic Twist-Transfer Operator** (`Soulé 1979 §III.1`): twists a weight-`1`
Kummer class `κ ∈ H¹(H, R(1))` on `H ≤ ker(χ)` into weight `i` via unit orientation and applies
corestriction `cor¹_T` to manufacture classes in `H¹(G, R(i))`. -/
def souleTwistTransfer (χ : TateTwistCharacter G R) {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : CosetTransversal G H ι) (hH : H ≤ χ.ker) (i : ℤ) :
    TwistH1 (χ.restrict H) 1 →ₗ[R] TwistH1 χ i :=
  (corH1 χ T i).comp (souleTwistMap χ hH i).toLinearMap
/-- Bilinear Loday twist-transfer pairing `H⁰(H, R(i - 1)) →ₗ[R] H¹(H, R(1)) →ₗ[R] H¹(G, R(i))`
modeling `N_{F(μ_{p^m})/F} ∘ (∪) : K_{2i-2} × K₁ → K_{2i-1}` in étale cohomology. -/
def lodayTwistTransfer (χ : TateTwistCharacter G R) {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : CosetTransversal G H ι) (i : ℤ) :
    TwistH0 (χ.restrict H) (i - 1) →ₗ[R] TwistH1 (χ.restrict H) 1 →ₗ[R] TwistH1 χ i where
  toFun ξ := (corH1 χ T i).comp
    ((congrWeightH1 (χ.restrict H) (by omega : 1 + (i - 1) = i)).toLinearMap.comp
      (cupZeroOne (χ.restrict H) 1 (i - 1) ξ))
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul]
@[scoped simp] theorem lodayTwistTransfer_orientation (χ : TateTwistCharacter G R) {H : Subgroup G}
    {ι : Type*} [Fintype ι] (T : CosetTransversal G H ι) (hH : H ≤ χ.ker) (i : ℤ)
    (κ : TwistH1 (χ.restrict H) 1) :
    lodayTwistTransfer χ T i (cyclotomicOrientation χ hH (i - 1)) κ =
      souleTwistTransfer χ T hH i κ := rfl
theorem congrWeightH1_corH1 (χ : TateTwistCharacter G R) {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : CosetTransversal G H ι) {i₁ i₂ : ℤ} (h : i₁ = i₂) (y : TwistH1 (χ.restrict H) i₁) :
    corH1 χ T i₂ (congrWeightH1 (χ.restrict H) h y) = congrWeightH1 χ h (corH1 χ T i₁ y) := by
  subst h
  exact Submodule.Quotient.induction_on _ y fun _ ↦ rfl
/-- Base `H⁰` projection law for `lodayTwistTransfer`. -/
theorem lodayTwistTransfer_resH0_left (χ : TateTwistCharacter G R) {H : Subgroup G}
    {ι : Type*} [Fintype ι] (T : CosetTransversal G H ι) (i : ℤ)
    (x : TwistH0 χ (i - 1)) (κ : TwistH1 (χ.restrict H) 1) :
    lodayTwistTransfer χ T i (resH0 χ H (i - 1) x) κ =
      congrWeightH1 χ (by omega) (cupZeroOne χ 1 (i - 1) x (corH1 χ T 1 κ)) := by
  change corH1 χ T i (congrWeightH1 (χ.restrict H) (by omega : 1 + (i - 1) = i)
      (cupZeroOne (χ.restrict H) 1 (i - 1) (resH0 χ H (i - 1) x) κ)) = _
  rw [congrWeightH1_corH1, corH1_cupZeroOne_resH0_left]
/-- Base Kummer `H¹` projection law for `lodayTwistTransfer`. -/
theorem lodayTwistTransfer_resH1_right (χ : TateTwistCharacter G R) {H : Subgroup G}
    {ι : Type*} [Fintype ι] (T : CosetTransversal G H ι) (i : ℤ)
    (ξ : TwistH0 (χ.restrict H) (i - 1)) (z : TwistH1 χ 1) :
    lodayTwistTransfer χ T i ξ (resH1 χ H 1 z) =
      congrWeightH1 χ (by omega) (cupZeroOne χ 1 (i - 1) (corH0 χ T (i - 1) ξ) z) := by
  change corH1 χ T i (congrWeightH1 (χ.restrict H) (by omega : 1 + (i - 1) = i)
      (cupZeroOne (χ.restrict H) 1 (i - 1) ξ (resH1 χ H 1 z))) = _
  rw [congrWeightH1_corH1, corH1_cupZeroOne_resH1_right]
/-- **Soulé's Character-Trace Vanishing Theorem**: whenever the weight-`(i - 1)` cyclotomic trace
`∑_{s : ι} χ(rep s)^(i - 1) = 0` vanishes in `R`, `souleTwistTransfer` annihilates `res¹(z)` for
every base Kummer class `z ∈ H¹(G, R(1))`. -/
theorem souleTwistTransfer_resH1_eq_zero_of_trace_zero (χ : TateTwistCharacter G R)
    {H : Subgroup G} {ι : Type*} [Fintype ι] (T : CosetTransversal G H ι) (hH : H ≤ χ.ker)
    (i : ℤ) (htrace : (∑ s : ι, ((χ.unitHom (T.rep s) ^ (i - 1) : Rˣ) : R)) = 0)
    (z : TwistH1 χ 1) : souleTwistTransfer χ T hH i (resH1 χ H 1 z) = 0 := by
  rw [← lodayTwistTransfer_orientation, lodayTwistTransfer_resH1_right]
  have hcor0 : corH0 χ T (i - 1) (cyclotomicOrientation χ hH (i - 1)) = 0 := by
    ext
    simpa [corH0_val, twistAct] using htrace
  rw [hcor0]
  simp
/-- Covariant pushforward on `Z¹` along `φ : R →+* S`. -/
def mapRingOneCocycle {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S)
    (i : ℤ) : TwistOneCocycle χ i →ₛₗ[φ] TwistOneCocycle (χ.mapRing φ) i where
  toFun c := ⟨fun g ↦ φ (c.1 g), fun g₁ g₂ ↦ by
    dsimp only
    rw [c.2 g₁ g₂, map_add, map_twistAct]⟩
  map_add' a b := Subtype.ext (funext fun g ↦ map_add φ (a.1 g) (b.1 g))
  map_smul' r a := Subtype.ext (funext fun g ↦ map_mul φ r (a.1 g))
/-- Covariant pushforward `H¹(G, R(i)) →ₛₗ[φ] H¹(G, S(i))` along `φ : R →+* S`. -/
def mapRingH1 {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S) (i : ℤ) :
    TwistH1 χ i →ₛₗ[φ] TwistH1 (χ.mapRing φ) i := Submodule.mapQ (twistOneCoboundarySubmodule χ i)
  (twistOneCoboundarySubmodule (χ.mapRing φ) i) (mapRingOneCocycle χ φ i) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨φ a, Subtype.ext (funext fun g ↦ ?_)⟩
    change twistAct (χ.mapRing φ) i g (φ a) - φ a = φ (twistAct χ i g a - a)
    rw [map_sub, map_twistAct])
@[scoped simp] theorem mapRingH1_mk {S : Type*} [CommRing S] (χ : TateTwistCharacter G R)
    (φ : R →+* S) (i : ℤ) (c : TwistOneCocycle χ i) :
    mapRingH1 χ φ i (mkTwistH1 χ i c) = mkTwistH1 (χ.mapRing φ) i (mapRingOneCocycle χ φ i c) := rfl
/-- Covariant pushforward on `Z²` along `φ : R →+* S`. -/
def mapRingTwoCocycle {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S)
    (k : ℤ) : TwistTwoCocycle χ k →ₛₗ[φ] TwistTwoCocycle (χ.mapRing φ) k where
  toFun f := ⟨fun p ↦ φ (f.1 p), fun g₁ g₂ g₃ ↦ by
    dsimp only
    simpa [map_sub, map_add, map_twistAct] using congrArg φ (f.2 g₁ g₂ g₃)⟩
  map_add' a b := Subtype.ext (funext fun p ↦ map_add φ (a.1 p) (b.1 p))
  map_smul' r a := Subtype.ext (funext fun p ↦ map_mul φ r (a.1 p))
/-- Covariant pushforward `H²(G, R(k)) →ₛₗ[φ] H²(G, S(k))` along `φ : R →+* S`. -/
def mapRingH2 {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S) (k : ℤ) :
    TwistH2 χ k →ₛₗ[φ] TwistH2 (χ.mapRing φ) k := Submodule.mapQ (twistTwoCoboundarySubmodule χ k)
  (twistTwoCoboundarySubmodule (χ.mapRing φ) k) (mapRingTwoCocycle χ φ k) (by
    rintro _ ⟨b, rfl⟩
    refine ⟨fun g ↦ φ (b g), Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_)⟩
    change twistAct (χ.mapRing φ) k g₁ (φ (b g₂)) - φ (b (g₁ * g₂)) + φ (b g₁) =
      φ (twistAct χ k g₁ (b g₂) - b (g₁ * g₂) + b g₁)
    rw [map_add, map_sub, map_twistAct])
@[scoped simp] theorem mapRingH2_mk {S : Type*} [CommRing S] (χ : TateTwistCharacter G R)
    (φ : R →+* S) (k : ℤ) (f : TwistTwoCocycle χ k) :
    mapRingH2 χ φ k (mkTwistH2 χ k f) = mkTwistH2 (χ.mapRing φ) k (mapRingTwoCocycle χ φ k f) := rfl
theorem mapRingH2_cupH1H1 {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S)
    (i j : ℤ) (x : TwistH1 χ i) (y : TwistH1 χ j) : mapRingH2 χ φ (i + j) (cupH1H1 χ i j x y) =
      cupH1H1 (χ.mapRing φ) i j (mapRingH1 χ φ i x) (mapRingH1 χ φ j y) := by
  refine Submodule.Quotient.induction_on _ x fun c₁ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
  rw [show (Submodule.Quotient.mk c₁ : TwistH1 χ i) = mkTwistH1 χ i c₁ from rfl,
    show (Submodule.Quotient.mk c₂ : TwistH1 χ j) = mkTwistH1 χ j c₂ from rfl,
    cupH1H1_mk, mapRingH2_mk, mapRingH1_mk, mapRingH1_mk, cupH1H1_mk]
  exact congrArg (mkTwistH2 (χ.mapRing φ) (i + j)) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
    change φ (c₁.1 g₁ * twistAct χ j g₁ (c₂.1 g₂)) =
      φ (c₁.1 g₁) * twistAct (χ.mapRing φ) j g₁ (φ (c₂.1 g₂))
    rw [map_mul, map_twistAct]))
theorem ker_le_mapRing_ker {S : Type*} [CommRing S] (χ : TateTwistCharacter G R) (φ : R →+* S)
    {H : Subgroup G} (hH : H ≤ χ.ker) : H ≤ (χ.mapRing φ).ker := fun g hg ↦ by
  change Units.map (φ : R →* S) (χ.unitHom g) = 1
  have h1 : χ.unitHom g = 1 := hH hg
  rw [h1, map_one]
/-- Compatibility of `souleTwistTransfer` with ring homomorphisms `φ : R →+* S`. -/
theorem mapRingH1_souleTwistTransfer {S : Type*} [CommRing S] (χ : TateTwistCharacter G R)
    (φ : R →+* S) {H : Subgroup G} {ι : Type*} [Fintype ι] (T : CosetTransversal G H ι)
    (hH : H ≤ χ.ker) (i : ℤ) (κ : TwistH1 (χ.restrict H) 1) :
    mapRingH1 χ φ i (souleTwistTransfer χ T hH i κ) =
      souleTwistTransfer (χ.mapRing φ) T (ker_le_mapRing_ker χ φ hH) i
        (mapRingH1 (χ.restrict H) φ 1 κ) := by
  refine Submodule.Quotient.induction_on _ κ fun c ↦ ?_
  rw [show (Submodule.Quotient.mk c : TwistH1 (χ.restrict H) 1) =
    mkTwistH1 (χ.restrict H) 1 c from rfl]
  have hrhs : mapRingH1 (χ.restrict H) φ 1 (mkTwistH1 (χ.restrict H) 1 c) =
      mkTwistH1 ((χ.mapRing φ).restrict H) 1
        ⟨fun h ↦ φ (c.1 h), (mapRingOneCocycle (χ.restrict H) φ 1 c).2⟩ := rfl
  rw [hrhs]
  simp only [souleTwistTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, mapRingH1_mk,
    souleTwistMap_mk, corH1_mk]
  apply congrArg (mkTwistH1 (χ.mapRing φ) i)
  ext g
  change φ (∑ s : ι, twistAct χ i (T.rep (T.perm g s)) (c.1 (T.factor g s))) =
    ∑ s : ι, twistAct (χ.mapRing φ) i (T.rep (T.perm g s)) (φ (c.1 (T.factor g s)))
  simp only [map_sum, map_twistAct]
/-- Canonical torsion-tower reduction `ZMod (p ^ m') →+* ZMod (p ^ m)` for `m ≤ m'`. -/
def zmodTowerHom (p : ℕ) {m m' : ℕ} (hm : m ≤ m') : ZMod (p ^ m') →+* ZMod (p ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m))
/-- Tower compatibility of `souleTwistTransfer` along `ZMod (p ^ m') →+* ZMod (p ^ m)`. -/
theorem souleTwistTransfer_zmod_tower {p m m' : ℕ} (hm : m ≤ m')
    (χ : TateTwistCharacter G (ZMod (p ^ m'))) {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : CosetTransversal G H ι) (hH : H ≤ χ.ker) (i : ℤ) (κ : TwistH1 (χ.restrict H) 1) :
    mapRingH1 χ (zmodTowerHom p hm) i (souleTwistTransfer χ T hH i κ) =
      souleTwistTransfer (χ.mapRing (zmodTowerHom p hm)) T
        (ker_le_mapRing_ker χ (zmodTowerHom p hm) hH) i
        (mapRingH1 (χ.restrict H) (zmodTowerHom p hm) 1 κ) :=
  mapRingH1_souleTwistTransfer χ (zmodTowerHom p hm) T hH i κ
end SouleCyclotomicManufacture

/-! ### 6. Concrete `0`-Axiom Ground Producers and Sharpness Counterexamples -/
section ArithmeticGroundProducers
/-- Abelian Galois model `G₃ := Multiplicative (ZMod 2) × Multiplicative ℤ` for quadratic
cyclotomic twisting at `p = 3` over `ZMod 9`. -/
abbrev QuadGalGroup : Type := Multiplicative (ZMod 2) × Multiplicative ℤ
/-- Non-trivial sign character `Multiplicative (ZMod 2) →* (ZMod 9)ˣ` (`1 ↦ -1`). -/
def quadSignHom9 : Multiplicative (ZMod 2) →* (ZMod 9)ˣ where
  toFun a := (-1 : (ZMod 9)ˣ) ^ (Multiplicative.toAdd a).val
  map_one' := rfl
  map_mul' a b := by
    have h : ∀ x y : ZMod 2, (-1 : (ZMod 9)ˣ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
      decide
    exact h (Multiplicative.toAdd a) (Multiplicative.toAdd b)
/-- Ground Producer 1: mod-`9` cyclotomic character on `G₃ = ZMod 2 × ℤ` (`p = 3`). -/
def quadCharMod9 : TateTwistCharacter QuadGalGroup (ZMod 9) :=
  ⟨quadSignHom9.comp (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative ℤ))⟩
private theorem sign9_pow_eq_one_iff :
    ∀ x : ZMod 2, (-1 : (ZMod 9)ˣ) ^ x.val = 1 ↔ x = 0 := by decide
theorem mem_quadCharMod9_ker_iff (g : QuadGalGroup) : g ∈ quadCharMod9.ker ↔ g.1 = 1 :=
  ⟨fun h ↦ Multiplicative.toAdd.injective ((sign9_pow_eq_one_iff _).mp h),
    fun h ↦ by simp [quadCharMod9, quadSignHom9, h]⟩
/-- Index-`2` left-coset transversal of `H₃ = {0} × ℤ = ker(quadCharMod9)` in `G₃`. -/
def quadTransversal : CosetTransversal QuadGalGroup quadCharMod9.ker (ZMod 2) where
  rep s := (Multiplicative.ofAdd s, 1)
  perm g := Equiv.addLeft (Multiplicative.toAdd g.1)
  factor g _ := ⟨(1, g.2), (mem_quadCharMod9_ker_iff _).mpr rfl⟩
  mul_rep g s := by
    ext
    · change g.1 * Multiplicative.ofAdd s = Multiplicative.ofAdd (Multiplicative.toAdd g.1 + s) * 1
      rw [mul_one, ofAdd_add, ofAdd_toAdd]
    · simp
  covers g := ⟨Multiplicative.toAdd g.1, (mem_quadCharMod9_ker_iff _).mpr (by simp)⟩
  disjoint s₁ s₂ h := by
    have hadd : -s₁ + s₂ = 0 := congrArg Multiplicative.toAdd ((mem_quadCharMod9_ker_iff _).mp h)
    linear_combination -hadd
/-- Weight-`1` Kummer `1`-cocycle `(0, n) ↦ (n : ZMod 9)` on `H₃ = ker(quadCharMod9)`. -/
def quadKummerCocycle : TwistOneCocycle (quadCharMod9.restrict quadCharMod9.ker) 1 :=
  ⟨fun h ↦ ((Multiplicative.toAdd h.1.2 : ℤ) : ZMod 9), fun h₁ h₂ ↦ by
    dsimp only
    rw [twistAct_restrict, twistAct_of_mem_ker quadCharMod9 h₁.2]
    change ((Multiplicative.toAdd (h₁.1.2 * h₂.1.2) : ℤ) : ZMod 9) = _
    rw [toAdd_mul, Int.cast_add]⟩
/-- Weight-`1` Kummer cohomology class in `H¹(H₃, (ZMod 9)(1))`. -/
def quadKummerClass : TwistH1 (quadCharMod9.restrict quadCharMod9.ker) 1 :=
  mkTwistH1 (quadCharMod9.restrict quadCharMod9.ker) 1 quadKummerCocycle
/-- Non-trivial involution `(1, 0) ∈ G₃` generating `G₃ / H₃ ≃ ZMod 2`. -/
def quadSwap : QuadGalGroup := (Multiplicative.ofAdd 1, 1)
scoped instance instNormalQuadKer : quadCharMod9.ker.Normal := quadCharMod9.unitHom.normal_ker
/-- `quadKummerClass` lies in the `-1` eigenspace of `quadSwap` and is NOT `G₃`-invariant. -/
theorem quadKummerClass_neg_eigenspace :
    conjActH1 quadCharMod9 quadCharMod9.ker 1 quadSwap quadKummerClass = -quadKummerClass ∧
      conjActH1 quadCharMod9 quadCharMod9.ker 1 quadSwap quadKummerClass ≠ quadKummerClass := by
  have heig : conjActH1 quadCharMod9 quadCharMod9.ker 1 quadSwap quadKummerClass =
      -quadKummerClass := by
    rw [quadKummerClass, conjActH1_mk, ← map_neg]
    congr 1
    ext h
    change twistAct quadCharMod9 1 quadSwap ((Multiplicative.toAdd
        (quadSwap⁻¹ * (h : QuadGalGroup) * quadSwap).2 : ℤ) : ZMod 9) =
      -((Multiplicative.toAdd h.1.2 : ℤ) : ZMod 9)
    have hcomm : (quadSwap⁻¹ * (h : QuadGalGroup) * quadSwap).2 = h.1.2 := by simp [quadSwap]
    have hval : (((-1 : (ZMod 9)ˣ) ^ (1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) = -1 := by decide
    rw [hcomm]
    change (((-1 : (ZMod 9)ˣ) ^ (1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) * _ = _
    rw [hval]
    ring
  refine ⟨heig, ?_⟩
  rw [heig]
  intro heq
  have hzero : mkTwistH1 (quadCharMod9.restrict quadCharMod9.ker) 1
      (quadKummerCocycle + quadKummerCocycle) = 0 := by
    rw [map_add, ← quadKummerClass]
    nth_rw 1 [← heq]
    exact neg_add_cancel quadKummerClass
  let hgen : quadCharMod9.ker := ⟨(1, Multiplicative.ofAdd (1 : ℤ)),
    (mem_quadCharMod9_ker_iff _).mpr rfl⟩
  have hgen_ker : hgen ∈ (quadCharMod9.restrict quadCharMod9.ker).ker := hgen.2
  refine mkTwistH1_ne_zero_of_mem_ker (quadCharMod9.restrict quadCharMod9.ker) 1
    (quadKummerCocycle + quadKummerCocycle) hgen_ker ?_ hzero
  change (1 : ZMod 9) + 1 ≠ 0
  decide
/-- Twisting `quadKummerClass` via `souleTwistTransfer` manufactures a **non-zero** weight-`2`
class in `H¹(G₃, (ZMod 9)(2))`. -/
theorem quadSouleW2_ne_zero :
    souleTwistTransfer quadCharMod9 quadTransversal le_rfl 2 quadKummerClass ≠ 0 := by
  simp only [souleTwistTransfer, quadKummerClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    souleTwistMap_mk, corH1_mk]
  have hker : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ℤ)) ∈ quadCharMod9.ker :=
    (mem_quadCharMod9_ker_iff _).mpr rfl
  refine mkTwistH1_ne_zero_of_mem_ker quadCharMod9 2 _ hker ?_
  rw [corOneCocycle_val_apply]
  change ∑ s : ZMod 2, twistAct quadCharMod9 2 (quadTransversal.rep (0 + s)) (1 : ZMod 9) ≠ 0
  decide
/-- **Sharpness Counterexample 1 (`Soulé's Parity Vanishing`, `p = 3`, `j = 1` odd)**: On `G₃ =
ZMod 2 × ℤ` over `ZMod 9`, `corH0 quadTransversal 1 = 1 + (-1) = 0`, so twisting the restriction
`resH1 z` of ANY base class `z` by unit orientation `1` and transferring vanishes identically,
while `souleTwistTransfer` on `quadKummerClass` in the `-1` eigenspace is non-zero. -/
theorem soule_parity_vanishing_mod9 :
    corH0 quadCharMod9 quadTransversal 1 (cyclotomicOrientation quadCharMod9 le_rfl 1) = 0 ∧
      (∀ (i : ℤ) (z : TwistH1 quadCharMod9 i), corH1 quadCharMod9 quadTransversal (i + 1)
          (cupZeroOne (quadCharMod9.restrict quadCharMod9.ker) i 1
            (cyclotomicOrientation quadCharMod9 le_rfl 1)
            (resH1 quadCharMod9 quadCharMod9.ker i z)) = 0) ∧
      (∀ z : TwistH1 quadCharMod9 1,
        souleTwistTransfer quadCharMod9 quadTransversal le_rfl 2
          (resH1 quadCharMod9 quadCharMod9.ker 1 z) = 0) ∧
      souleTwistTransfer quadCharMod9 quadTransversal le_rfl 2 quadKummerClass ≠ 0 := by
  have hcor0 : corH0 quadCharMod9 quadTransversal 1
      (cyclotomicOrientation quadCharMod9 le_rfl 1) = 0 := by
    ext
    change (∑ s : ZMod 2, twistAct quadCharMod9 1 (quadTransversal.rep s) 1) = 0
    decide
  refine ⟨hcor0, fun i z ↦ ?_, fun z ↦ ?_, quadSouleW2_ne_zero⟩
  · rw [corH1_cupZeroOne_resH1_right, hcor0, map_zero, LinearMap.zero_apply]
  · refine souleTwistTransfer_resH1_eq_zero_of_trace_zero quadCharMod9 quadTransversal le_rfl 2 ?_ z
    decide
/-- Untwisted additive `1`-cocycle `(a, n) ↦ (n : ZMod 9)` in `Z¹(G₃, (ZMod 9)(0))`. -/
def quadUntwistedCocycle : TwistOneCocycle quadCharMod9 0 :=
  ⟨fun g ↦ ((Multiplicative.toAdd g.2 : ℤ) : ZMod 9), fun g₁ g₂ ↦ by
    dsimp only
    rw [twistAct_zero_weight]
    change ((Multiplicative.toAdd (g₁.2 * g₂.2) : ℤ) : ZMod 9) = _
    rw [toAdd_mul, Int.cast_add]⟩
/-- **Sharpness Counterexample 2 (`G`-invariance necessity in `cupZeroOne`)**: For `ξ = 1 : ZMod
9` at weight `j = 1`, `ξ ∉ H⁰(G₃, (ZMod 9)(1))` and naive multiplication `g ↦ ξ *
quadUntwistedCocycle(g)` FAILS the weight-`1` `1`-cocycle identity! -/
theorem naive_mul_not_oneCocycle_mod9 : (1 : ZMod 9) ∉ twistH0Submodule quadCharMod9 1 ∧
      (fun g : QuadGalGroup ↦ (1 : ZMod 9) * quadUntwistedCocycle.1 g) ∉
        twistOneCocycleSubmodule quadCharMod9 1 :=
  ⟨fun hmem ↦ absurd (hmem quadSwap) (by decide),
    fun hcoc ↦ absurd (hcoc quadSwap (1, Multiplicative.ofAdd (1 : ℤ))) (by decide)⟩
/-- Parametric cyclotomic semidirect product `(ZMod n → ℤ) ⋊ ZMod n` modeling the Galois action of
`Gal(F(μ_{p^m})/F) ≃ ZMod n` on a normal-basis lattice of cyclotomic `S`-units. -/
@[scoped ext]
structure CyclotomicSemidirect (n : ℕ) where
  /-- Coset projection in `ZMod n`. -/
  coset : ZMod n
  /-- Normal-basis lattice coordinates `ZMod n → ℤ`. -/
  lattice : ZMod n → ℤ
/-- Semidirect product group structure on `CyclotomicSemidirect n`. -/
scoped instance instGroupCyclotomicSemidirect (n : ℕ) : Group (CyclotomicSemidirect n) where
  mul g₁ g₂ := ⟨g₁.coset + g₂.coset, fun x ↦ g₁.lattice x + g₂.lattice (x - g₁.coset)⟩
  one := ⟨0, fun _ ↦ 0⟩
  inv g := ⟨-g.coset, fun x ↦ -g.lattice (x + g.coset)⟩
  mul_assoc g₁ g₂ g₃ := by
    ext x
    · exact add_assoc g₁.coset g₂.coset g₃.coset
    · change (g₁.lattice x + g₂.lattice (x - g₁.coset)) +
          g₃.lattice (x - (g₁.coset + g₂.coset)) =
        g₁.lattice x + (g₂.lattice (x - g₁.coset) + g₃.lattice (x - g₁.coset - g₂.coset))
      rw [sub_sub, add_assoc]
  one_mul g := by
    ext x
    · exact zero_add g.coset
    · change 0 + g.lattice (x - 0) = g.lattice x
      simp
  mul_one g := by
    ext x
    · exact add_zero g.coset
    · change g.lattice x + 0 = g.lattice x
      simp
  inv_mul_cancel g := by
    ext x
    · exact neg_add_cancel g.coset
    · change -g.lattice (x + g.coset) + g.lattice (x - -g.coset) = 0
      rw [sub_neg_eq_add, neg_add_cancel]
/-- Projection homomorphism `CyclotomicSemidirect n →* Multiplicative (ZMod n)`. -/
def semidirectCosetHom (n : ℕ) : CyclotomicSemidirect n →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd g.coset
  map_one' := rfl
  map_mul' g₁ g₂ := ofAdd_add g₁.coset g₂.coset
/-- Normal abelian kernel subgroup `{g | g.coset = 0} ≤ CyclotomicSemidirect n` of index `n`. -/
def latticeSubgroup (n : ℕ) : Subgroup (CyclotomicSemidirect n) := (semidirectCosetHom n).ker
@[scoped simp] theorem mem_latticeSubgroup_iff (n : ℕ) (g : CyclotomicSemidirect n) :
    g ∈ latticeSubgroup n ↔ g.coset = 0 :=
  ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩
/-- Canonical left-coset transversal of `latticeSubgroup n` in `CyclotomicSemidirect n`. -/
def semidirectTransversal (n : ℕ) [NeZero n] :
    CosetTransversal (CyclotomicSemidirect n) (latticeSubgroup n) (ZMod n) where
  rep s := ⟨s, fun _ ↦ 0⟩
  perm g := Equiv.addLeft g.coset
  factor g s := ⟨⟨0, fun y ↦ g.lattice (y + (g.coset + s))⟩, (mem_latticeSubgroup_iff n _).mpr rfl⟩
  mul_rep g s := by
    ext x
    · exact (add_zero (g.coset + s)).symm
    · change g.lattice x + 0 = 0 + g.lattice (x - (g.coset + s) + (g.coset + s))
      rw [add_zero, zero_add, sub_add_cancel]
  covers g := ⟨g.coset, (mem_latticeSubgroup_iff n _).mpr (neg_add_cancel g.coset)⟩
  disjoint s₁ s₂ h := by
    have hs : -s₁ + s₂ = 0 := (mem_latticeSubgroup_iff n _).mp h
    linear_combination -hs
/-- Standard `k`-th basis element `(0, e_k) ∈ latticeSubgroup n`. -/
def basisLattice (n : ℕ) (k : ZMod n) : CyclotomicSemidirect n :=
  ⟨0, fun x ↦ if x = k then 1 else 0⟩
theorem basisLattice_mem (n : ℕ) (k : ZMod n) : basisLattice n k ∈ latticeSubgroup n := rfl
theorem basisLattice_comm (n : ℕ) (k₁ k₂ : ZMod n) :
    basisLattice n k₁ * basisLattice n k₂ = basisLattice n k₂ * basisLattice n k₁ := by
  ext x
  · rfl
  · change (if x = k₁ then (1 : ℤ) else 0) + (if x - 0 = k₂ then 1 else 0) =
      (if x = k₂ then 1 else 0) + (if x - 0 = k₁ then 1 else 0)
    rw [sub_zero, add_comm]
/-- Normal-basis Kummer `1`-cocycle `h ↦ (h.lattice 0 : R)` on `latticeSubgroup n`. -/
def normalBasisCocycle (n : ℕ) {R : Type*} [CommRing R]
    (χ : TateTwistCharacter (CyclotomicSemidirect n) R) (hker : latticeSubgroup n ≤ χ.ker) :
    TwistOneCocycle (χ.restrict (latticeSubgroup n)) 1 :=
  ⟨fun h ↦ (h.1.lattice 0 : R), fun h₁ h₂ ↦ by
    dsimp only
    rw [twistAct_restrict, twistAct_of_mem_ker χ (hker h₁.2)]
    have hc : h₁.1.coset = 0 := (mem_latticeSubgroup_iff n h₁.1).mp h₁.2
    change ((h₁.1.lattice 0 + h₂.1.lattice (0 - h₁.1.coset) : ℤ) : R) = _
    rw [hc, sub_zero, Int.cast_add]⟩
/-- Normal-basis Kummer class in `H¹(latticeSubgroup n, R(1))`. -/
def normalBasisClass (n : ℕ) {R : Type*} [CommRing R]
    (χ : TateTwistCharacter (CyclotomicSemidirect n) R) (hker : latticeSubgroup n ≤ χ.ker) :
    TwistH1 (χ.restrict (latticeSubgroup n)) 1 :=
  mkTwistH1 (χ.restrict (latticeSubgroup n)) 1 (normalBasisCocycle n χ hker)
/-- Exact evaluation of Soulé's manufactured cocycle on `basisLattice n k`: it picks out the
`k`-th coset character power `χ(rep k)^i`. -/
theorem souleCocycle_apply_basisLattice (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (χ : TateTwistCharacter (CyclotomicSemidirect n) R) (hker : latticeSubgroup n ≤ χ.ker)
    (i : ℤ) (k : ZMod n) : (corOneCocycle χ (semidirectTransversal n) i
      (souleTwistCocycle χ hker i (normalBasisCocycle n χ hker))).1 (basisLattice n k) =
      ((χ.unitHom ((semidirectTransversal n).rep k) ^ i : Rˣ) : R) := by
  rw [corOneCocycle_val_apply, Finset.sum_eq_single k]
  · change twistAct χ i ((semidirectTransversal n).rep ((0 : ZMod n) + k))
        (((if (0 : ZMod n) + ((0 : ZMod n) + k) = k then (1 : ℤ) else 0) : ℤ) : R) = _
    simp [twistAct]
  · intro s _ hsk
    change twistAct χ i ((semidirectTransversal n).rep ((0 : ZMod n) + s))
        (((if (0 : ZMod n) + ((0 : ZMod n) + s) = k then (1 : ℤ) else 0) : ℤ) : R) = 0
    simp [hsk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk
/-- Order-`4` primitive root `7 ∈ (ZMod 25)ˣ` (`7⁻¹ = 18`, `7⁴ ≡ 1 mod 25`). -/
def quarticUnit25 : (ZMod 25)ˣ := ⟨7, 18, by decide, by decide⟩
private theorem quarticUnit25_pow_eq_one_iff :
    ∀ s : ZMod 4, quarticUnit25 ^ s.val = 1 ↔ s = 0 := by decide
theorem quarticUnit25_pow_add : ∀ x y : ZMod 4,
    quarticUnit25 ^ (x + y).val = quarticUnit25 ^ x.val * quarticUnit25 ^ y.val := by decide
/-- Ground Producer 2 (`p = 5` over `ZMod 25` with index-`4` cyclotomic kernel subgroup):
cyclotomic character `χ₅ : CyclotomicSemidirect 4 →* (ZMod 25)ˣ`. -/
def quarticCharMod25 : TateTwistCharacter (CyclotomicSemidirect 4) (ZMod 25) :=
  ⟨{ toFun := fun g ↦ quarticUnit25 ^ g.coset.val
     map_one' := rfl
     map_mul' := fun g₁ g₂ ↦ quarticUnit25_pow_add g₁.coset g₂.coset }⟩
theorem quarticCharMod25_ker_eq : quarticCharMod25.ker = latticeSubgroup 4 := by
  ext g
  rw [mem_latticeSubgroup_iff]
  exact quarticUnit25_pow_eq_one_iff g.coset
theorem lattice_le_quarticKer : latticeSubgroup 4 ≤ quarticCharMod25.ker :=
  quarticCharMod25_ker_eq.ge
/-- Manufactured weight-`2` Soulé class in `H¹(CyclotomicSemidirect 4, (ZMod 25)(2))`. -/
def quarticSouleW2 : TwistH1 quarticCharMod25 2 :=
  souleTwistTransfer quarticCharMod25 (semidirectTransversal 4) lattice_le_quarticKer 2
    (normalBasisClass 4 quarticCharMod25 lattice_le_quarticKer)
/-- Manufactured weight-`3` Soulé class in `H¹(CyclotomicSemidirect 4, (ZMod 25)(3))`. -/
def quarticSouleW3 : TwistH1 quarticCharMod25 3 :=
  souleTwistTransfer quarticCharMod25 (semidirectTransversal 4) lattice_le_quarticKer 3
    (normalBasisClass 4 quarticCharMod25 lattice_le_quarticKer)
/-- Both manufactured classes `quarticSouleW2` (weight `2`) and `quarticSouleW3` (weight `3`) are
non-zero in `TwistH1` over `ZMod 25`, while untwisted base Kummer restrictions vanish. -/
theorem quarticSoule_w2_w3_ne_zero_and_base_vanishing : quarticSouleW2 ≠ 0 ∧ quarticSouleW3 ≠ 0 ∧
      (∀ z : TwistH1 quarticCharMod25 1,
        souleTwistTransfer quarticCharMod25 (semidirectTransversal 4) lattice_le_quarticKer 2
          (resH1 quarticCharMod25 (latticeSubgroup 4) 1 z) = 0) ∧
      (∀ z : TwistH1 quarticCharMod25 1,
        souleTwistTransfer quarticCharMod25 (semidirectTransversal 4) lattice_le_quarticKer 3
          (resH1 quarticCharMod25 (latticeSubgroup 4) 1 z) = 0) := by
  have hmem0 : basisLattice 4 0 ∈ quarticCharMod25.ker :=
    lattice_le_quarticKer (basisLattice_mem 4 0)
  refine ⟨?_, ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [quarticSouleW2, souleTwistTransfer, normalBasisClass, LinearMap.comp_apply,
      LinearEquiv.coe_coe, souleTwistMap_mk, corH1_mk]
    refine mkTwistH1_ne_zero_of_mem_ker quarticCharMod25 2 _ hmem0 ?_
    rw [souleCocycle_apply_basisLattice]
    decide
  · simp only [quarticSouleW3, souleTwistTransfer, normalBasisClass, LinearMap.comp_apply,
      LinearEquiv.coe_coe, souleTwistMap_mk, corH1_mk]
    refine mkTwistH1_ne_zero_of_mem_ker quarticCharMod25 3 _ hmem0 ?_
    rw [souleCocycle_apply_basisLattice]
    decide
  · refine souleTwistTransfer_resH1_eq_zero_of_trace_zero quarticCharMod25
      (semidirectTransversal 4) lattice_le_quarticKer 2 ?_ z
    decide
  · refine souleTwistTransfer_resH1_eq_zero_of_trace_zero quarticCharMod25
      (semidirectTransversal 4) lattice_le_quarticKer 3 ?_ z
    decide
theorem quarticCupW2W3_skew_eq : twoCocycleSkewFunctional quarticCharMod25 (2 + 3)
      (lattice_le_quarticKer (basisLattice_mem 4 0))
      (lattice_le_quarticKer (basisLattice_mem 4 1)) (basisLattice_comm 4 0 1)
      (cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3) = (19 : ZMod 25) := by
  have hu : basisLattice 4 0 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 0)
  have hv : basisLattice 4 1 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 1)
  simp only [quarticSouleW2, quarticSouleW3, souleTwistTransfer, normalBasisClass,
    LinearMap.comp_apply, LinearEquiv.coe_coe, souleTwistMap_mk, corH1_mk, cupH1H1_mk,
    twoCocycleSkewFunctional_mk, cupOneOne_val_apply, twistAct_of_mem_ker _ hu,
    twistAct_of_mem_ker _ hv, souleCocycle_apply_basisLattice]
  decide
/-- **Non-zero `H¹ × H¹ → H²` Cup Product & Mod-`5` Tower Persistence (`p = 5`)**: `quarticSouleW2
∪ quarticSouleW3 ≠ 0` in `H²(G₅, (ZMod 25)(5))` (skew value `19 ∈ (ZMod 25)ˣ`), and its tower
reduction along `ZMod 25 →+* ZMod 5` (`m = 1 ≤ m' = 2`) remains non-zero (`4 ≠ 0`). -/
theorem quarticCupW2W3_ne_zero_and_mod5_tower :
    cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3 ≠ 0 ∧
      mapRingH2 quarticCharMod25 (zmodTowerHom 5 (by decide : 1 ≤ 2)) (2 + 3)
        (cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3) ≠ 0 := by
  have hu : basisLattice 4 0 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 0)
  have hv : basisLattice 4 1 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 1)
  have hcomm := basisLattice_comm 4 0 1
  have hskew := quarticCupW2W3_skew_eq
  refine ⟨fun hzero ↦ ?_, fun hzero5 ↦ ?_⟩
  · rw [hzero, map_zero] at hskew
    exact absurd hskew (by decide)
  · let φ := zmodTowerHom (p := 5) (m := 1) (m' := 2) (by decide)
    have hu5 : basisLattice 4 0 ∈ (quarticCharMod25.mapRing φ).ker :=
      ker_le_mapRing_ker quarticCharMod25 φ le_rfl hu
    have hv5 : basisLattice 4 1 ∈ (quarticCharMod25.mapRing φ).ker :=
      ker_le_mapRing_ker quarticCharMod25 φ le_rfl hv
    have hskew5 : twoCocycleSkewFunctional (quarticCharMod25.mapRing φ) (2 + 3) hu5 hv5 hcomm
        (mapRingH2 quarticCharMod25 φ (2 + 3)
          (cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3)) = φ 19 := by
      rw [← hskew]
      simp only [quarticSouleW2, quarticSouleW3, souleTwistTransfer, normalBasisClass,
        LinearMap.comp_apply, LinearEquiv.coe_coe, souleTwistMap_mk, corH1_mk, cupH1H1_mk,
        mapRingH2_mk, twoCocycleSkewFunctional_mk, map_sub]
      rfl
    rw [hzero5, map_zero] at hskew5
    exact absurd hskew5 (by decide)
/-- **Sharpness Counterexample 3 (Non-commutativity of `cupH1H1` on cohomology)**: `quarticSouleW2
∪ quarticSouleW3 ≠ congrWeightH2 (3 + 2 = 2 + 3) (quarticSouleW3 ∪ quarticSouleW2)` in `H²(G₅,
(ZMod 25)(5))`, witnessing the nontrivial sign in `cupH1H1_anticomm`. -/
theorem quarticCup_ne_swapped_mod25 : cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3 ≠
      congrWeightH2 quarticCharMod25 (add_comm 3 2)
        (cupH1H1 quarticCharMod25 3 2 quarticSouleW3 quarticSouleW2) := by
  intro heq
  have hu : basisLattice 4 0 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 0)
  have hv : basisLattice 4 1 ∈ quarticCharMod25.ker := lattice_le_quarticKer (basisLattice_mem 4 1)
  have hcomm := basisLattice_comm 4 0 1
  have hsum : cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3 +
      cupH1H1 quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3 = 0 := by
    nth_rw 2 [cupH1H1_anticomm quarticCharMod25 2 3 quarticSouleW2 quarticSouleW3]
    rw [← heq, add_neg_cancel]
  have hval := congrArg (twoCocycleSkewFunctional quarticCharMod25 (2 + 3) hu hv hcomm) hsum
  rw [map_add, map_zero, quarticCupW2W3_skew_eq] at hval
  exact absurd hval (by decide)
/-- Second distinct `TwistH2` cup-product ground producer: `CyclotomicSemidirect 2` over `ZMod 9`
(`p = 3`) with non-zero cup product `H¹(1) × H¹(2) → H²(3)` (`skew = 2 ≠ 0` in `ZMod 9`). -/
def semidirectCharMod9 : TateTwistCharacter (CyclotomicSemidirect 2) (ZMod 9) :=
  ⟨quadSignHom9.comp (semidirectCosetHom 2)⟩
theorem lattice_le_semidirectKer9 : latticeSubgroup 2 ≤ semidirectCharMod9.ker := fun g hg ↦ by
  have hc : g.coset = 0 := (mem_latticeSubgroup_iff 2 g).mp hg
  simp [semidirectCharMod9, semidirectCosetHom, hc, quadSignHom9]
theorem semidirectCupW1W2_ne_zero_mod9 : cupH1H1 semidirectCharMod9 1 2
      (souleTwistTransfer semidirectCharMod9 (semidirectTransversal 2) lattice_le_semidirectKer9 1
        (normalBasisClass 2 semidirectCharMod9 lattice_le_semidirectKer9))
      (souleTwistTransfer semidirectCharMod9 (semidirectTransversal 2) lattice_le_semidirectKer9 2
        (normalBasisClass 2 semidirectCharMod9 lattice_le_semidirectKer9)) ≠ 0 := by
  have hu : basisLattice 2 0 ∈ semidirectCharMod9.ker :=
    lattice_le_semidirectKer9 (basisLattice_mem 2 0)
  have hv : basisLattice 2 1 ∈ semidirectCharMod9.ker :=
    lattice_le_semidirectKer9 (basisLattice_mem 2 1)
  have hcomm := basisLattice_comm 2 0 1
  intro hzero
  have hval := congrArg (twoCocycleSkewFunctional semidirectCharMod9 (1 + 2) hu hv hcomm) hzero
  rw [map_zero] at hval
  simp only [souleTwistTransfer, normalBasisClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    souleTwistMap_mk, corH1_mk, cupH1H1_mk, twoCocycleSkewFunctional_mk, cupOneOne_val_apply,
    twistAct_of_mem_ker _ hu, twistAct_of_mem_ker _ hv, souleCocycle_apply_basisLattice] at hval
  exact absurd hval (by decide)
end ArithmeticGroundProducers
end NumberTheory.AlgebraicKTheory.LodayTwistPairing
