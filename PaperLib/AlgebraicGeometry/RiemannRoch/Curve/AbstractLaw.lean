module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class

/-!
# Abstract Curve Riemann–Roch Law, Clifford Index, and Special Line Bundles

This module formalizes the abstract Curve Riemann–Roch law (`IsCurveRiemannRochLaw`), the Clifford
index (`LineBundleClass.cliffordIndex`), special line bundles
(`LineBundleClass.IsSpecialLineBundle`), and their consequences under standard Lean axioms on
curves over a field
`K`:

1. **Clifford index and special line bundles**:
   On any scheme `X`, we define `LineBundleClass.cliffordIndex` and
   `LineBundleClass.IsSpecialLineBundle` with Serre-residual symmetry.
2. **Abstract Curve Riemann–Roch law (`IsCurveRiemannRochLaw`)**:
   On a curve `C` over `K` (`Scheme.IsCurveOver K`), `IsCurveRiemannRochLaw` packages `h⁰(1) = 1`,
   negative-degree vanishing, degree-zero nontrivial vanishing, and the Serre-duality identity
   `h⁰(L) - h⁰(κ · L⁻¹) = deg(L) + 1 - g`.
3. **Algebraic consequences**:
   Degree-zero triviality dichotomy, uniqueness of the canonical class, canonical invariants
   `h⁰(κ) = g` and `deg(κ) = 2g - 2`, Riemann's inequality, `H¹`-vanishing and the exact dimension
   formula above degree `2g - 2`, genus-zero degree injectivity and exact dimension formulas,
   genus-one canonical triviality `κ = 1` and positive-degree exactness, Clifford Serre duality
   `Cliff(κ · L⁻¹) = Cliff(L)`, degree bounds `0 ≤ deg(L) ≤ 2g - 2` for special bundles, and
   Clifford's inequality from section subadditivity.

## Main declarations

- `TauCeti.AlgebraicGeometry.LineBundleClass.cliffordIndex`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsSpecialLineBundle`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw`,
  `TauCeti.AlgebraicGeometry.isCurveRiemannRochLaw_def`,
  `TauCeti.AlgebraicGeometry.isCurveRiemannRochLaw_iff`.
- `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.h0_le_one_of_deg_eq_zero`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.eq_one_iff_h0_eq_one_of_deg_eq_zero`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.canonical_eq_of_isCurveRiemannRochLaw`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.h0_canonical`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.deg_canonical`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.riemann_inequality`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.h0_canonical_mul_inv_eq_zero_of_lt_deg`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.h0_eq_of_two_mul_genus_sub_two_lt_deg`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.deg_injective_of_genus_eq_zero`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.canonical_eq_one_of_genus_eq_one`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.cliffordIndex_canonical_mul_inv`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.two_mul_h0_le_deg_add_two_of_subadditive`,
  `TauCeti.AlgebraicGeometry.IsCurveRiemannRochLaw.cliffordIndex_nonneg_of_subadditive`.
-/

@[expose] public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-! ### Section 1: Clifford Index, Special Line Bundles, and Abstract Curve Riemann–Roch Law -/

namespace LineBundleClass

section CliffordAndSpecial

variable {X : Scheme.{u}}

/-- The *Clifford index* `Cliff(L) = deg(L) - 2 (h⁰(L) - 1) ∈ ℤ` of a line-bundle class `L` on a
scheme `X` with respect to an additive degree homomorphism `deg : Additive (LineBundleClass X) →+ ℤ`
and a section-dimension functional `h0 : LineBundleClass X → ℕ`. -/
def cliffordIndex (deg : Additive (LineBundleClass X) →+ ℤ) (h0 : LineBundleClass X → ℕ)
    (L : LineBundleClass X) : ℤ :=
  deg (Additive.ofMul L) - 2 * ((h0 L : ℤ) - 1)

/-- Definitional unfolding of `LineBundleClass.cliffordIndex`. -/
lemma cliffordIndex_def (deg : Additive (LineBundleClass X) →+ ℤ) (h0 : LineBundleClass X → ℕ)
    (L : LineBundleClass X) :
    cliffordIndex deg h0 L = deg (Additive.ofMul L) - 2 * ((h0 L : ℤ) - 1) :=
  rfl

/-- The trivial line-bundle class has Clifford index `0` whenever `h0 1 = 1`. -/
@[simp, grind =]
lemma cliffordIndex_one_of_h0_one (deg : Additive (LineBundleClass X) →+ ℤ)
    {h0 : LineBundleClass X → ℕ} (h1 : h0 1 = 1) :
    cliffordIndex deg h0 1 = 0 := by
  simp [cliffordIndex_def, h1]

/-- Nonnegativity of `cliffordIndex deg h0 L` is equivalent to `2 * h0 L ≤ deg L + 2`. -/
lemma nonneg_cliffordIndex_iff (deg : Additive (LineBundleClass X) →+ ℤ)
    (h0 : LineBundleClass X → ℕ) (L : LineBundleClass X) :
    0 ≤ cliffordIndex deg h0 L ↔ 2 * (h0 L : ℤ) ≤ deg (Additive.ofMul L) + 2 := by
  rw [cliffordIndex_def]
  omega

/-- A line-bundle class `L ∈ Pic(X)` is *special* with respect to a section-dimension functional
`h0 : LineBundleClass X → ℕ` and a canonical class `κ ∈ Pic(X)` if both `h0 L > 0` and
`h0 (κ * L⁻¹) > 0`. -/
def IsSpecialLineBundle (h0 : LineBundleClass X → ℕ) (κ L : LineBundleClass X) : Prop :=
  0 < h0 L ∧ 0 < h0 (κ * L⁻¹)

/-- Definitional unfolding of `LineBundleClass.IsSpecialLineBundle`. -/
lemma isSpecialLineBundle_def (h0 : LineBundleClass X → ℕ) (κ L : LineBundleClass X) :
    IsSpecialLineBundle h0 κ L = (0 < h0 L ∧ 0 < h0 (κ * L⁻¹)) :=
  rfl

/-- Characterization of `IsSpecialLineBundle h0 κ L` as `0 < h0 L ∧ 0 < h0 (κ * L⁻¹)`. -/
@[simp, grind =]
lemma isSpecialLineBundle_iff (h0 : LineBundleClass X → ℕ) (κ L : LineBundleClass X) :
    IsSpecialLineBundle h0 κ L ↔ 0 < h0 L ∧ 0 < h0 (κ * L⁻¹) :=
  Iff.rfl

/-- A special line-bundle class has strictly positive `h0 L`. -/
lemma IsSpecialLineBundle.h0_pos {h0 : LineBundleClass X → ℕ} {κ L : LineBundleClass X}
    (h : IsSpecialLineBundle h0 κ L) : 0 < h0 L :=
  h.1

/-- The Serre residual `κ * L⁻¹` of a special line-bundle class `L` has `0 < h0 (κ * L⁻¹)`. -/
lemma IsSpecialLineBundle.h0_canonical_mul_inv_pos {h0 : LineBundleClass X → ℕ}
    {κ L : LineBundleClass X} (h : IsSpecialLineBundle h0 κ L) : 0 < h0 (κ * L⁻¹) :=
  h.2

/-- Serre-residual symmetry of `IsSpecialLineBundle`: `κ * L⁻¹` is special if and only if `L` is
special. -/
@[grind =]
lemma isSpecialLineBundle_canonical_mul_inv_iff (h0 : LineBundleClass X → ℕ)
    (κ L : LineBundleClass X) :
    IsSpecialLineBundle h0 κ (κ * L⁻¹) ↔ IsSpecialLineBundle h0 κ L := by
  have hcancel : κ * (κ * L⁻¹)⁻¹ = L := by
    rw [mul_inv_rev, inv_inv, mul_comm L κ⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [isSpecialLineBundle_iff, isSpecialLineBundle_iff, hcancel, and_comm]

/-- If `L` is a special line-bundle class, then so is its Serre residual `κ * L⁻¹`. -/
lemma IsSpecialLineBundle.canonical_mul_inv {h0 : LineBundleClass X → ℕ} {κ L : LineBundleClass X}
    (h : IsSpecialLineBundle h0 κ L) : IsSpecialLineBundle h0 κ (κ * L⁻¹) :=
  (isSpecialLineBundle_canonical_mul_inv_iff h0 κ L).mpr h

end CliffordAndSpecial

end LineBundleClass

section AbstractLaw

/-- **Abstract Curve Riemann–Roch Law.** For a curve `C` over a field `K`, an additive degree
homomorphism `deg : Additive (LineBundleClass C) →+ ℤ`, a section-dimension functional
`h0 : LineBundleClass C → ℕ`, a canonical class `κ : LineBundleClass C`, and an integer `g : ℕ`,
`IsCurveRiemannRochLaw K deg h0 κ g` asserts:
1. `h0 1 = 1`;
2. `h0 L = 0` whenever `deg L < 0`;
3. `h0 L = 0` whenever `deg L = 0` and `L ≠ 1`;
4. `(h0 L : ℤ) - (h0 (κ * L⁻¹) : ℤ) = deg L + 1 - (g : ℤ)` for all `L ∈ Pic(C)`. -/
@[nolint unusedArguments]
def IsCurveRiemannRochLaw (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    [C.IsCurveOver K] (deg : Additive (LineBundleClass C) →+ ℤ) (h0 : LineBundleClass C → ℕ)
    (κ : LineBundleClass C) (g : ℕ) : Prop :=
  h0 1 = 1 ∧
    (∀ L : LineBundleClass C, deg (Additive.ofMul L) < 0 → h0 L = 0) ∧
    (∀ L : LineBundleClass C, deg (Additive.ofMul L) = 0 → L ≠ 1 → h0 L = 0) ∧
    ∀ L : LineBundleClass C,
      (h0 L : ℤ) - (h0 (κ * L⁻¹) : ℤ) = deg (Additive.ofMul L) + 1 - (g : ℤ)

/-- Definitional unfolding of `IsCurveRiemannRochLaw`. -/
lemma isCurveRiemannRochLaw_def (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    [C.IsCurveOver K] (deg : Additive (LineBundleClass C) →+ ℤ) (h0 : LineBundleClass C → ℕ)
    (κ : LineBundleClass C) (g : ℕ) :
    IsCurveRiemannRochLaw K deg h0 κ g =
      (h0 1 = 1 ∧
        (∀ L : LineBundleClass C, deg (Additive.ofMul L) < 0 → h0 L = 0) ∧
        (∀ L : LineBundleClass C, deg (Additive.ofMul L) = 0 → L ≠ 1 → h0 L = 0) ∧
        ∀ L : LineBundleClass C,
          (h0 L : ℤ) - (h0 (κ * L⁻¹) : ℤ) = deg (Additive.ofMul L) + 1 - (g : ℤ)) :=
  rfl

/-- Expanded four-axiom characterization of `IsCurveRiemannRochLaw K deg h0 κ g`. -/
@[grind =]
lemma isCurveRiemannRochLaw_iff (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    [C.IsCurveOver K] (deg : Additive (LineBundleClass C) →+ ℤ) (h0 : LineBundleClass C → ℕ)
    (κ : LineBundleClass C) (g : ℕ) :
    IsCurveRiemannRochLaw K deg h0 κ g ↔
      h0 1 = 1 ∧
        (∀ L : LineBundleClass C, deg (Additive.ofMul L) < 0 → h0 L = 0) ∧
        (∀ L : LineBundleClass C, deg (Additive.ofMul L) = 0 → L ≠ 1 → h0 L = 0) ∧
        ∀ L : LineBundleClass C,
          (h0 L : ℤ) - (h0 (κ * L⁻¹) : ℤ) = deg (Additive.ofMul L) + 1 - (g : ℤ) :=
  Iff.rfl

/-! ### Section 2: Consequences of the Curve Riemann–Roch Law -/

namespace IsCurveRiemannRochLaw

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  {deg : Additive (LineBundleClass C) →+ ℤ} {h0 : LineBundleClass C → ℕ}
  {κ : LineBundleClass C} {g : ℕ}

/-- Axiom (a): the trivial line-bundle class has `h⁰(1) = 1`. -/
lemma h0_one (h : IsCurveRiemannRochLaw K deg h0 κ g) : h0 1 = 1 :=
  h.1

/-- Axiom (b): every line-bundle class of strictly negative degree has `h⁰(L) = 0`. -/
lemma h0_eq_zero_of_deg_neg (h : IsCurveRiemannRochLaw K deg h0 κ g) {L : LineBundleClass C}
    (hdeg : deg (Additive.ofMul L) < 0) : h0 L = 0 :=
  h.2.1 L hdeg

/-- Axiom (c): every nontrivial line-bundle class of degree zero has `h⁰(L) = 0`. -/
lemma h0_eq_zero_of_deg_eq_zero (h : IsCurveRiemannRochLaw K deg h0 κ g) {L : LineBundleClass C}
    (hdeg : deg (Additive.ofMul L) = 0) (hne : L ≠ 1) : h0 L = 0 :=
  h.2.2.1 L hdeg hne

/-- Axiom (d): the Serre-duality Curve Riemann–Roch equation
`h⁰(L) - h⁰(κ · L⁻¹) = deg(L) + 1 - g`. -/
lemma riemann_roch (h : IsCurveRiemannRochLaw K deg h0 κ g) (L : LineBundleClass C) :
    (h0 L : ℤ) - (h0 (κ * L⁻¹) : ℤ) = deg (Additive.ofMul L) + 1 - (g : ℤ) :=
  h.2.2.2 L

/-- If `h⁰(L) > 0`, then `deg(L) ≥ 0`. -/
lemma deg_nonneg_of_h0_pos (h : IsCurveRiemannRochLaw K deg h0 κ g) {L : LineBundleClass C}
    (hpos : 0 < h0 L) : 0 ≤ deg (Additive.ofMul L) := by
  by_contra hlt
  exact hpos.ne' (h.h0_eq_zero_of_deg_neg (lt_of_not_ge hlt))

/-- **Degree-zero upper bound**: any `L ∈ Pic(C)` with `deg(L) = 0` satisfies `h⁰(L) ≤ 1`. -/
theorem h0_le_one_of_deg_eq_zero (h : IsCurveRiemannRochLaw K deg h0 κ g) {L : LineBundleClass C}
    (hdeg : deg (Additive.ofMul L) = 0) : h0 L ≤ 1 := by
  by_cases hL : L = 1
  · rw [hL, h.h0_one]
  · rw [h.h0_eq_zero_of_deg_eq_zero hdeg hL]
    exact Nat.zero_le 1

/-- **Degree-zero triviality dichotomy**: when `deg(L) = 0`, `L = 1` holds iff `h⁰(L) = 1`. -/
theorem eq_one_iff_h0_eq_one_of_deg_eq_zero (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hdeg : deg (Additive.ofMul L) = 0) :
    L = 1 ↔ h0 L = 1 := by
  refine ⟨fun hL ↦ hL ▸ h.h0_one, fun hh0 ↦ ?_⟩
  by_contra hne
  have hz := h.h0_eq_zero_of_deg_eq_zero hdeg hne
  omega

/-- **Canonical global sections**: the canonical class satisfies `h⁰(κ) = g`. -/
theorem h0_canonical (h : IsCurveRiemannRochLaw K deg h0 κ g) : h0 κ = g := by
  have hrr := h.riemann_roch 1
  rw [h.h0_one, inv_one, mul_one, ofMul_one, map_zero] at hrr
  omega

/-- **Canonical degree**: the canonical class satisfies `deg(κ) = 2g - 2`. -/
theorem deg_canonical (h : IsCurveRiemannRochLaw K deg h0 κ g) :
    deg (Additive.ofMul κ) = 2 * (g : ℤ) - 2 := by
  have hrr := h.riemann_roch κ
  rw [h.h0_canonical, mul_inv_cancel, h.h0_one] at hrr
  omega

/-- **Uniqueness of the canonical class**: if `κ` and `κ'` both satisfy the Curve Riemann–Roch law
for the same `(deg, h0, g)`, then `κ' = κ`. -/
theorem canonical_eq_of_isCurveRiemannRochLaw (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {κ' : LineBundleClass C} (h' : IsCurveRiemannRochLaw K deg h0 κ' g) : κ' = κ := by
  have hdeg : deg (Additive.ofMul (κ' * κ⁻¹)) = 0 := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, h'.deg_canonical, h.deg_canonical, add_neg_cancel]
  have hrr := h'.riemann_roch κ
  rw [h.h0_canonical, h.deg_canonical] at hrr
  have hone : κ' * κ⁻¹ = 1 :=
    (h.eq_one_iff_h0_eq_one_of_deg_eq_zero hdeg).mpr (by omega)
  exact mul_inv_eq_one.mp hone

/-- Degree of the Serre residual class: `deg(κ · L⁻¹) = 2g - 2 - deg(L)`. -/
lemma deg_canonical_mul_inv (h : IsCurveRiemannRochLaw K deg h0 κ g) (L : LineBundleClass C) :
    deg (Additive.ofMul (κ * L⁻¹)) = 2 * (g : ℤ) - 2 - deg (Additive.ofMul L) := by
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, h.deg_canonical]
  ring

/-- **Riemann's inequality**: `deg(L) + 1 - g ≤ h⁰(L)` for every `L ∈ Pic(C)`. -/
theorem riemann_inequality (h : IsCurveRiemannRochLaw K deg h0 κ g) (L : LineBundleClass C) :
    deg (Additive.ofMul L) + 1 - (g : ℤ) ≤ (h0 L : ℤ) := by
  have hrr := h.riemann_roch L
  omega

/-- **Non-special Serre vanishing**: whenever `deg(L) > 2g - 2`, one has `h⁰(κ · L⁻¹) = 0`. -/
theorem h0_canonical_mul_inv_eq_zero_of_lt_deg (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hdeg : 2 * (g : ℤ) - 2 < deg (Additive.ofMul L)) :
    h0 (κ * L⁻¹) = 0 := by
  apply h.h0_eq_zero_of_deg_neg
  rw [h.deg_canonical_mul_inv]
  omega

/-- **Non-special exact Riemann–Roch formula**: whenever `deg(L) > 2g - 2`,
`h⁰(L) = deg(L) + 1 - g`. -/
theorem h0_eq_of_two_mul_genus_sub_two_lt_deg (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hdeg : 2 * (g : ℤ) - 2 < deg (Additive.ofMul L)) :
    (h0 L : ℤ) = deg (Additive.ofMul L) + 1 - (g : ℤ) := by
  have hrr := h.riemann_roch L
  rw [h.h0_canonical_mul_inv_eq_zero_of_lt_deg hdeg] at hrr
  omega

/-- When `deg(L) ≥ 2g`, global sections satisfy `h⁰(L) ≥ g + 1` (basepoint-free threshold). -/
theorem genus_add_one_le_h0_of_two_mul_genus_le_deg (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hdeg : 2 * (g : ℤ) ≤ deg (Additive.ofMul L)) :
    g + 1 ≤ h0 L := by
  have heq := h.h0_eq_of_two_mul_genus_sub_two_lt_deg (L := L) (by omega)
  omega

/-- When `deg(L) ≥ 2g + 1`, global sections satisfy `h⁰(L) ≥ g + 2` (very-ample threshold). -/
theorem genus_add_two_le_h0_of_two_mul_genus_add_one_le_deg
    (h : IsCurveRiemannRochLaw K deg h0 κ g) {L : LineBundleClass C}
    (hdeg : 2 * (g : ℤ) + 1 ≤ deg (Additive.ofMul L)) :
    g + 2 ≤ h0 L := by
  have heq := h.h0_eq_of_two_mul_genus_sub_two_lt_deg (L := L) (by omega)
  omega

/-- **Genus-zero exact section formula**: if `g = 0` and `deg(L) ≥ 0`, then `h⁰(L) = deg(L) + 1`. -/
theorem h0_eq_deg_add_one_of_genus_eq_zero (h : IsCurveRiemannRochLaw K deg h0 κ g) (hg : g = 0)
    {L : LineBundleClass C} (hdeg : 0 ≤ deg (Additive.ofMul L)) :
    (h0 L : ℤ) = deg (Additive.ofMul L) + 1 := by
  have heq := h.h0_eq_of_two_mul_genus_sub_two_lt_deg (L := L) (by omega)
  omega

/-- **Genus-zero degree-one formula**: if `g = 0` and `deg(L) = 1`, then `h⁰(L) = 2`. -/
theorem h0_eq_two_of_genus_eq_zero_of_deg_eq_one (h : IsCurveRiemannRochLaw K deg h0 κ g)
    (hg : g = 0) {L : LineBundleClass C} (hdeg : deg (Additive.ofMul L) = 1) :
    h0 L = 2 := by
  have heq := h.h0_eq_deg_add_one_of_genus_eq_zero hg (L := L) (by omega)
  omega

/-- **Genus-zero Picard injectivity of degree**: if `g = 0`, then
`deg : Additive (LineBundleClass C) →+ ℤ` is injective. -/
theorem deg_injective_of_genus_eq_zero (h : IsCurveRiemannRochLaw K deg h0 κ g) (hg : g = 0) :
    Function.Injective deg := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro a ha
  rw [AddMonoidHom.mem_ker] at ha
  have hof : Additive.ofMul a.toMul = a := ofMul_toMul a
  have ha' : deg (Additive.ofMul a.toMul) = 0 := hof.symm ▸ ha
  have hh0 : (h0 a.toMul : ℤ) = 1 := by
    rw [h.h0_eq_deg_add_one_of_genus_eq_zero hg (le_of_eq ha'.symm), ha', zero_add]
  have hone : a.toMul = 1 :=
    (h.eq_one_iff_h0_eq_one_of_deg_eq_zero ha').mpr (Int.ofNat.inj hh0)
  rw [AddSubgroup.mem_bot, ← hof, hone, ofMul_one]

/-- **Genus-one canonical triviality**: if `g = 1`, then `κ = 1` in `LineBundleClass C`. -/
theorem canonical_eq_one_of_genus_eq_one (h : IsCurveRiemannRochLaw K deg h0 κ g) (hg : g = 1) :
    κ = 1 := by
  have hdeg : deg (Additive.ofMul κ) = 0 := by
    rw [h.deg_canonical, hg]
    norm_num
  exact (h.eq_one_iff_h0_eq_one_of_deg_eq_zero hdeg).mpr (h.h0_canonical.trans hg)

/-- **Genus-one positive-degree exact formula**: if `g = 1` and `deg(L) > 0`, then
`h⁰(L) = deg(L)`. -/
theorem h0_eq_deg_of_genus_eq_one_of_deg_pos (h : IsCurveRiemannRochLaw K deg h0 κ g) (hg : g = 1)
    {L : LineBundleClass C} (hdeg : 0 < deg (Additive.ofMul L)) :
    (h0 L : ℤ) = deg (Additive.ofMul L) := by
  have heq := h.h0_eq_of_two_mul_genus_sub_two_lt_deg (L := L) (by omega)
  omega

/-- **Clifford Serre-duality invariance**: `Cliff(κ · L⁻¹) = Cliff(L)` for every `L ∈ Pic(C)`. -/
theorem cliffordIndex_canonical_mul_inv (h : IsCurveRiemannRochLaw K deg h0 κ g)
    (L : LineBundleClass C) :
    LineBundleClass.cliffordIndex deg h0 (κ * L⁻¹) =
      LineBundleClass.cliffordIndex deg h0 L := by
  have hrr := h.riemann_roch L
  rw [LineBundleClass.cliffordIndex_def, LineBundleClass.cliffordIndex_def,
    h.deg_canonical_mul_inv]
  omega

/-- Under the Curve Riemann–Roch law, `Cliff(1) = 0`. -/
theorem cliffordIndex_one (h : IsCurveRiemannRochLaw K deg h0 κ g) :
    LineBundleClass.cliffordIndex deg h0 1 = 0 :=
  LineBundleClass.cliffordIndex_one_of_h0_one deg h.h0_one

/-- Under the Curve Riemann–Roch law, `Cliff(κ) = 0`. -/
theorem cliffordIndex_canonical (h : IsCurveRiemannRochLaw K deg h0 κ g) :
    LineBundleClass.cliffordIndex deg h0 κ = 0 := by
  simpa using (h.cliffordIndex_canonical_mul_inv 1).trans h.cliffordIndex_one

/-- Every special line bundle `L` satisfies `0 ≤ deg(L) ≤ 2g - 2`. -/
theorem deg_bounds_of_isSpecialLineBundle (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hspec : LineBundleClass.IsSpecialLineBundle h0 κ L) :
    0 ≤ deg (Additive.ofMul L) ∧ deg (Additive.ofMul L) ≤ 2 * (g : ℤ) - 2 := by
  refine ⟨h.deg_nonneg_of_h0_pos hspec.h0_pos, ?_⟩
  have hdual := h.deg_nonneg_of_h0_pos hspec.h0_canonical_mul_inv_pos
  rw [h.deg_canonical_mul_inv] at hdual
  omega

/-- **Clifford's inequality from section subadditivity**: if
`h⁰(L) + h⁰(κ · L⁻¹) ≤ 1 + h⁰(κ)`, then `2 h⁰(L) ≤ deg(L) + 2`. -/
theorem two_mul_h0_le_deg_add_two_of_subadditive (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hsub : h0 L + h0 (κ * L⁻¹) ≤ 1 + h0 κ) :
    2 * (h0 L : ℤ) ≤ deg (Additive.ofMul L) + 2 := by
  have hrr := h.riemann_roch L
  have hκ := h.h0_canonical
  omega

/-- Equivalent Clifford-index form: if `h⁰(L) + h⁰(κ · L⁻¹) ≤ 1 + h⁰(κ)`, then `Cliff(L) ≥ 0`. -/
theorem cliffordIndex_nonneg_of_subadditive (h : IsCurveRiemannRochLaw K deg h0 κ g)
    {L : LineBundleClass C} (hsub : h0 L + h0 (κ * L⁻¹) ≤ 1 + h0 κ) :
    0 ≤ LineBundleClass.cliffordIndex deg h0 L :=
  (LineBundleClass.nonneg_cliffordIndex_iff deg h0 L).mpr
    (h.two_mul_h0_le_deg_add_two_of_subadditive hsub)

end IsCurveRiemannRochLaw

end AbstractLaw

end

end TauCeti.AlgebraicGeometry
