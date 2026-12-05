module

public import PaperLib.AlgebraicGeometry.QuantumFlag.AlcoveFloorSum
public import PaperLib.AlgebraicGeometry.QuantumFlag.LaurentExtension
public import PaperLib.AlgebraicGeometry.QuantumFlag.QuantumModule
public import Mathlib.Topology.Defs.Basic

import Mathlib.Topology.Basic

/-!
# Clutching Fibration Geometry, Vertical Tangent Bundles, and Loop-Group Vanishing

Standard Lean axioms for two-chart clutching fibrations over $\mathbb{P}^1$, Borel fixed-point
openness, vertical tangent bundles and section classes of torus-invariant sections, and
loop-group $\mathcal{K}$-orbit $H^1$-vanishing.

## Main declarations

* `AlgebraicGeometry.LaurentBundle`: `TwoChartBase`, `UniversalClutching`,
  `universalClutchingRightAct`, `ClutchingQuotient`, `universalClutchingLeftAct`,
  `universalClutchingLeftAct_rightAct_comm`, `clutchingQuotientLeftAct`, `ClutchingFiber`,
  `TwoChartFiber`, `twoChartFiberFixedSection`, `clutchingFiberEquivTwoChart`,
  `clutchingFiberEquivTwoChart_witness`, `eq_univ_of_isOpen_of_fixedPoints_subset`,
  `eq_univ_of_isOpen_of_addFixedPoints_subset`, `borelOpenness_sharpness_int`,
  `borelOpenness_sharpness_multiplicativeInt`, `borelOpenness_optionFin2_witness`.
* `RootPairing` / `RootPairing.Base` / `RootPairing.AffineCoxeter`: `corootIntPair`,
  `LoopQuotientMode`, `kOrbitModeSubmodule`, `verticalTangentRoots`,
  `verticalTangentRoots_eq_negEvalSet`, `verticalTangentWeight`, `verticalTangentBundle`,
  `finrank_laurentH1_verticalTangentBundle`, `verticalTangentFirstChern`,
  `verticalTangentFirstChern_eq_parabolicDegreeDefect`, `verticalTangentFirstChern_sum_eq_zero_iff`,
  `sectionClassOfTInvariant`, `corootQuotient_eq_of_forall_linearMap_int`,
  `sectionClassOfTInvariant_unique`, `sectionClassOfTInvariant_coweightAct_eq_of_mem_parabolic`,
  `loopModeToVerticalLaurent`, `clutchingTangentExt`, `clutchingTangentExt_deg_lt`,
  `surjective_truncatedEval_of_kOrbit_le_range`, `subsingleton_laurentH1_of_kOrbit_le_range`,
  `kOrbitExtension`, `subsingleton_laurentH1_kOrbitExtension`,
  `a2_clutchingFibration_tangent_witness`.
-/

@[expose] public section

open Function Set Submodule
open scoped BigOperators

namespace AlgebraicGeometry.LaurentBundle

/-! ### 1. Universal Two-Chart Clutching Fibration and Constant-Map Isomorphism -/

section TwoChartBase
variable {D₀ : Type*} {A : Set D₀} (invA : A → A)

/-- Gluing relation on `D₀ ⊕ D₀` identifying `Sum.inl z.1` with `Sum.inr (invA z).1` for `z : A`. -/
inductive TwoChartBaseRel : D₀ ⊕ D₀ → D₀ ⊕ D₀ → Prop
  | glue (z : A) : TwoChartBaseRel (Sum.inl z.1) (Sum.inr (invA z).1)

/-- Two-chart glued base space obtained by gluing two copies of `D₀` along `A` via `invA`. -/
abbrev TwoChartBase : Type _ := Quot (TwoChartBaseRel invA)

/-- Inclusion of the `0`-chart into `TwoChartBase invA`. -/
def twoChartBaseInl (z : D₀) : TwoChartBase invA := Quot.mk _ (Sum.inl z)

/-- Inclusion of the `∞`-chart into `TwoChartBase invA`. -/
def twoChartBaseInr (z : D₀) : TwoChartBase invA := Quot.mk _ (Sum.inr z)

/-- Overlap gluing identity in `TwoChartBase invA`. -/
theorem twoChartBase_glue (z : A) : twoChartBaseInl invA z.1 = twoChartBaseInr invA (invA z).1 :=
  Quot.sound (TwoChartBaseRel.glue z)

end TwoChartBase

section UniversalClutchingTypes
variable {D₀ G H : Type*} {A : Set D₀} [Group G] [Group H]
  (invA : A → A) (evalA : G →* (A → H))

/-- Gluing relation on `(D₀ × G × Y) ⊕ (D₀ × G × Y)` for the universal two-chart clutching space. -/
inductive UniversalClutchingRel {Y : Type*} [MulAction H Y] :
    (D₀ × G × Y) ⊕ (D₀ × G × Y) → (D₀ × G × Y) ⊕ (D₀ × G × Y) → Prop
  | glue (z : A) (φ : G) (y : Y) :
      UniversalClutchingRel (Sum.inl (z.1, φ, y)) (Sum.inr ((invA z).1, φ, evalA φ z • y))

/-- Universal two-chart clutching space gluing two copies of `D₀ × G × Y` along `A × G × Y`. -/
abbrev UniversalClutching (Y : Type*) [MulAction H Y] : Type _ :=
  Quot (UniversalClutchingRel (Y := Y) invA evalA)

/-- Gluing relation on `(D₀ × G₀ × Y) ⊕ (D₀ × G₀ × Y)` for the pre-quotient clutching fiber over
`x G₀`. -/
inductive PreClutchingFiberRel {Y : Type*} [MulAction H Y] {G₀ : Subgroup G} (x : G) :
    (D₀ × G₀ × Y) ⊕ (D₀ × G₀ × Y) → (D₀ × G₀ × Y) ⊕ (D₀ × G₀ × Y) → Prop
  | glue (z : A) (ψ : G₀) (y : Y) :
      PreClutchingFiberRel x (Sum.inl (z.1, ψ, y)) (Sum.inr ((invA z).1, ψ, evalA (x * ψ.1) z • y))

/-- Pre-quotient clutching fiber over `x G₀` before dividing by the right `G₀`-action. -/
abbrev PreClutchingFiber (Y : Type*) [MulAction H Y] (G₀ : Subgroup G) (x : G) : Type _ :=
  Quot (PreClutchingFiberRel (Y := Y) (G₀ := G₀) invA evalA x)

end UniversalClutchingTypes

section UniversalClutchingOps
variable {D₀ G H Y : Type*} {A : Set D₀} [Group G] [Group H] [MulAction H Y]
  (invA : A → A) (evalA : G →* (A → H))

/-- `0`-chart inclusion into `UniversalClutching`. -/
def universalClutchingInl (z : D₀) (φ : G) (y : Y) : UniversalClutching invA evalA Y :=
  Quot.mk _ (Sum.inl (z, φ, y))

/-- `∞`-chart inclusion into `UniversalClutching`. -/
def universalClutchingInr (z : D₀) (φ : G) (y : Y) : UniversalClutching invA evalA Y :=
  Quot.mk _ (Sum.inr (z, φ, y))

/-- Overlap gluing identity in `UniversalClutching`. -/
theorem universalClutching_glue (z : A) (φ : G) (y : Y) :
    universalClutchingInl invA evalA z.1 φ y =
      universalClutchingInr invA evalA (invA z).1 φ (evalA φ z • y) :=
  Quot.sound (UniversalClutchingRel.glue z φ y)

/-- Projection `UniversalClutching → TwoChartBase × G` forgetting the `Y`-fiber. -/
def universalClutchingProj : UniversalClutching invA evalA Y → TwoChartBase invA × G :=
  Quot.lift
    (fun s ↦ match s with
      | Sum.inl (z, φ, _) => (twoChartBaseInl invA z, φ)
      | Sum.inr (z, φ, _) => (twoChartBaseInr invA z, φ))
    (by rintro _ _ ⟨z, φ, _⟩; exact Prod.ext (twoChartBase_glue invA z) rfl)

@[simp, grind =] lemma universalClutchingProj_inl (z : D₀) (φ : G) (y : Y) :
    universalClutchingProj invA evalA (universalClutchingInl invA evalA z φ y) =
      (twoChartBaseInl invA z, φ) := rfl

@[simp, grind =] lemma universalClutchingProj_inr (z : D₀) (φ : G) (y : Y) :
    universalClutchingProj invA evalA (universalClutchingInr invA evalA z φ y) =
      (twoChartBaseInr invA z, φ) := rfl

section RightAction
variable {G₀ : Subgroup G} (eval0 : G₀ →* (D₀ → H))
  (heval0 : ∀ (g : G₀) (z : A), eval0 g z.1 = evalA g.1 z)

/-- Right `G₀`-action on `UniversalClutching`: `(z, φ, y) · ψ = (z, φ * ψ, (eval0 ψ z)⁻¹ • y)` on
the `0`-chart and `(z, φ, y) · ψ = (z, φ * ψ, y)` on the `∞`-chart. -/
def universalClutchingRightAct (p : UniversalClutching invA evalA Y) (ψ : G₀) :
    UniversalClutching invA evalA Y :=
  Quot.liftOn p
    (fun s ↦ match s with
      | Sum.inl (z, φ, y) => universalClutchingInl invA evalA z (φ * ψ.1) ((eval0 ψ z)⁻¹ • y)
      | Sum.inr (z, φ, y) => universalClutchingInr invA evalA z (φ * ψ.1) y)
    (by
      rintro _ _ ⟨z, φ, y⟩; dsimp only
      rw [universalClutching_glue invA evalA z (φ * ψ.1) ((eval0 ψ z.1)⁻¹ • y)]
      congr 1; rw [← mul_smul, map_mul, Pi.mul_apply, ← heval0 ψ z, mul_inv_cancel_right])

@[simp, grind =] lemma universalClutchingRightAct_inl (z : D₀) (φ : G) (y : Y) (ψ : G₀) :
    universalClutchingRightAct invA evalA eval0 heval0
        (universalClutchingInl invA evalA z φ y) ψ =
      universalClutchingInl invA evalA z (φ * ψ.1) ((eval0 ψ z)⁻¹ • y) := rfl

@[simp, grind =] lemma universalClutchingRightAct_inr (z : D₀) (φ : G) (y : Y) (ψ : G₀) :
    universalClutchingRightAct invA evalA eval0 heval0
        (universalClutchingInr invA evalA z φ y) ψ =
      universalClutchingInr invA evalA z (φ * ψ.1) y := rfl

/-- Identity law for the right `G₀`-action on `UniversalClutching`. -/
@[simp] theorem universalClutchingRightAct_one (p : UniversalClutching invA evalA Y) :
    universalClutchingRightAct invA evalA eval0 heval0 p 1 = p :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩
    · change universalClutchingInl invA evalA z (φ * 1) ((eval0 1 z)⁻¹ • y) = _; simp; rfl
    · change universalClutchingInr invA evalA z (φ * 1) y = _; simp; rfl

/-- Right-action associativity law on `UniversalClutching`. -/
theorem universalClutchingRightAct_mul (p : UniversalClutching invA evalA Y) (ψ₁ ψ₂ : G₀) :
    universalClutchingRightAct invA evalA eval0 heval0
        (universalClutchingRightAct invA evalA eval0 heval0 p ψ₁) ψ₂ =
      universalClutchingRightAct invA evalA eval0 heval0 p (ψ₁ * ψ₂) :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩
    · change universalClutchingInl invA evalA z ((φ * ψ₁.1) * ψ₂.1)
          ((eval0 ψ₂ z)⁻¹ • ((eval0 ψ₁ z)⁻¹ • y)) =
        universalClutchingInl invA evalA z (φ * (ψ₁.1 * ψ₂.1)) ((eval0 (ψ₁ * ψ₂) z)⁻¹ • y)
      rw [mul_assoc, ← mul_smul, map_mul, Pi.mul_apply, mul_inv_rev]
    · change universalClutchingInr invA evalA z ((φ * ψ₁.1) * ψ₂.1) y =
        universalClutchingInr invA evalA z (φ * (ψ₁.1 * ψ₂.1)) y; rw [mul_assoc]

/-- Orbit equivalence relation on `UniversalClutching` induced by the right `G₀`-action. -/
def clutchingQuotientSetoid : Setoid (UniversalClutching invA evalA Y) where
  r p q := ∃ ψ : G₀, universalClutchingRightAct invA evalA eval0 heval0 p ψ = q
  iseqv :=
    ⟨fun p ↦ ⟨1, universalClutchingRightAct_one invA evalA eval0 heval0 p⟩,
     fun ⟨ψ, h⟩ ↦ ⟨ψ⁻¹, by
       rw [← h, universalClutchingRightAct_mul, mul_inv_cancel, universalClutchingRightAct_one]⟩,
     fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ ↦ ⟨ψ₁ * ψ₂, by rw [← universalClutchingRightAct_mul, h₁, h₂]⟩⟩

/-- `0`-chart inclusion into `PreClutchingFiber`. -/
def preClutchingFiberInl (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    PreClutchingFiber invA evalA Y G₀ x := Quot.mk _ (Sum.inl (z, ψ, y))

/-- `∞`-chart inclusion into `PreClutchingFiber`. -/
def preClutchingFiberInr (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    PreClutchingFiber invA evalA Y G₀ x := Quot.mk _ (Sum.inr (z, ψ, y))

/-- Overlap gluing identity in `PreClutchingFiber`. -/
theorem preClutchingFiber_glue (x : G) (z : A) (ψ : G₀) (y : Y) :
    preClutchingFiberInl invA evalA x z.1 ψ y =
      preClutchingFiberInr invA evalA x (invA z).1 ψ (evalA (x * ψ.1) z • y) :=
  Quot.sound (PreClutchingFiberRel.glue z ψ y)

/-- Right `G₀`-action on `PreClutchingFiber` over `x G₀`. -/
def preClutchingFiberRightAct (x : G) (p : PreClutchingFiber invA evalA Y G₀ x) (η : G₀) :
    PreClutchingFiber invA evalA Y G₀ x :=
  Quot.liftOn p
    (fun s ↦ match s with
      | Sum.inl (z, ψ, y) => preClutchingFiberInl invA evalA x z (ψ * η) ((eval0 η z)⁻¹ • y)
      | Sum.inr (z, ψ, y) => preClutchingFiberInr invA evalA x z (ψ * η) y)
    (by
      rintro _ _ ⟨z, ψ, y⟩; dsimp only
      rw [preClutchingFiber_glue invA evalA x z (ψ * η) ((eval0 η z.1)⁻¹ • y)]
      congr 1; rw [← mul_smul, Subgroup.coe_mul, ← mul_assoc, map_mul, Pi.mul_apply, ← heval0 η z,
        mul_inv_cancel_right])

@[simp] theorem preClutchingFiberRightAct_one (x : G) (p : PreClutchingFiber invA evalA Y G₀ x) :
    preClutchingFiberRightAct invA evalA eval0 heval0 x p 1 = p :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, ψ, y⟩ | ⟨z, ψ, y⟩
    · change preClutchingFiberInl invA evalA x z (ψ * 1) ((eval0 1 z)⁻¹ • y) = _; simp; rfl
    · change preClutchingFiberInr invA evalA x z (ψ * 1) y = _; simp; rfl

theorem preClutchingFiberRightAct_mul (x : G) (p : PreClutchingFiber invA evalA Y G₀ x)
    (η₁ η₂ : G₀) :
    preClutchingFiberRightAct invA evalA eval0 heval0 x
        (preClutchingFiberRightAct invA evalA eval0 heval0 x p η₁) η₂ =
      preClutchingFiberRightAct invA evalA eval0 heval0 x p (η₁ * η₂) :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, ψ, y⟩ | ⟨z, ψ, y⟩
    · change preClutchingFiberInl invA evalA x z ((ψ * η₁) * η₂)
          ((eval0 η₂ z)⁻¹ • ((eval0 η₁ z)⁻¹ • y)) =
        preClutchingFiberInl invA evalA x z (ψ * (η₁ * η₂)) ((eval0 (η₁ * η₂) z)⁻¹ • y)
      rw [mul_assoc, ← mul_smul, map_mul, Pi.mul_apply, mul_inv_rev]
    · change preClutchingFiberInr invA evalA x z ((ψ * η₁) * η₂) y =
        preClutchingFiberInr invA evalA x z (ψ * (η₁ * η₂)) y; rw [mul_assoc]

/-- Right `G₀`-orbit equivalence relation on `PreClutchingFiber`. -/
def clutchingFiberSetoid (x : G) : Setoid (PreClutchingFiber invA evalA Y G₀ x) where
  r p q := ∃ η : G₀, preClutchingFiberRightAct invA evalA eval0 heval0 x p η = q
  iseqv :=
    ⟨fun p ↦ ⟨1, preClutchingFiberRightAct_one invA evalA eval0 heval0 x p⟩,
     fun ⟨η, h⟩ ↦ ⟨η⁻¹, by
       rw [← h, preClutchingFiberRightAct_mul, mul_inv_cancel, preClutchingFiberRightAct_one]⟩,
     fun ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ ↦ ⟨η₁ * η₂, by rw [← preClutchingFiberRightAct_mul, h₁, h₂]⟩⟩
end RightAction
end UniversalClutchingOps

section QuotientTypes
variable {D₀ G H : Type*} {A : Set D₀} [Group G] [Group H] (invA : A → A) (evalA : G →* (A → H))
  {G₀ : Subgroup G} (eval0 : G₀ →* (D₀ → H))
  (heval0 : ∀ (g : G₀) (z : A), eval0 g z.1 = evalA g.1 z)

/-- Quotient clutching fibration `UniversalClutching / G₀` over `TwoChartBase × (G ⧸ G₀)`. -/
abbrev ClutchingQuotient (Y : Type*) [MulAction H Y] : Type _ :=
  Quotient (clutchingQuotientSetoid (Y := Y) invA evalA eval0 heval0)

/-- Clutching fiber over the coset `x G₀`, defined as `PreClutchingFiber / G₀`. -/
abbrev ClutchingFiber (Y : Type*) [MulAction H Y] (x : G) : Type _ :=
  Quotient (clutchingFiberSetoid (Y := Y) invA evalA eval0 heval0 x)

end QuotientTypes

section QuotientAndLeftOps
variable {D₀ G H Y : Type*} {A : Set D₀} [Group G] [Group H] [MulAction H Y]
  (invA : A → A) (evalA : G →* (A → H)) {G₀ : Subgroup G} (eval0 : G₀ →* (D₀ → H))
  (heval0 : ∀ (g : G₀) (z : A), eval0 g z.1 = evalA g.1 z)

/-- Quotient projection `UniversalClutching → ClutchingQuotient`. -/
def clutchingQuotientMk (p : UniversalClutching invA evalA Y) :
    ClutchingQuotient invA evalA eval0 heval0 Y := Quotient.mk _ p

/-- Right `G₀`-invariance of `clutchingQuotientMk`. -/
@[simp] theorem clutchingQuotientMk_rightAct (p : UniversalClutching invA evalA Y) (ψ : G₀) :
    clutchingQuotientMk invA evalA eval0 heval0
        (universalClutchingRightAct invA evalA eval0 heval0 p ψ) =
      clutchingQuotientMk invA evalA eval0 heval0 p := by
  change Quotient.mk _ _ = Quotient.mk _ _
  exact (@Quotient.sound _ (clutchingQuotientSetoid (Y := Y) invA evalA eval0 heval0) _ _
    ⟨ψ, rfl⟩).symm

/-- Induced projection `ClutchingQuotient → TwoChartBase × (G ⧸ G₀)`. -/
def clutchingQuotientProj :
    ClutchingQuotient invA evalA eval0 heval0 Y → TwoChartBase invA × (G ⧸ G₀) :=
  Quotient.lift
    (fun p ↦ ((universalClutchingProj invA evalA p).1,
      QuotientGroup.mk (universalClutchingProj invA evalA p).2))
    (by
      rintro p q ⟨ψ, rfl⟩; refine Quot.inductionOn p fun s ↦ ?_
      rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩ <;>
        exact Prod.ext rfl (QuotientGroup.eq.mpr (by
          change φ⁻¹ * (φ * ψ.1) ∈ G₀; rw [← mul_assoc, inv_mul_cancel, one_mul]; exact ψ.2)))

@[simp, grind =] lemma clutchingQuotientProj_mk_inl (z : D₀) (φ : G) (y : Y) :
    clutchingQuotientProj invA evalA eval0 heval0
        (clutchingQuotientMk invA evalA eval0 heval0 (universalClutchingInl invA evalA z φ y)) =
      (twoChartBaseInl invA z, QuotientGroup.mk φ) := rfl

@[simp, grind =] lemma clutchingQuotientProj_mk_inr (z : D₀) (φ : G) (y : Y) :
    clutchingQuotientProj invA evalA eval0 heval0
        (clutchingQuotientMk invA evalA eval0 heval0 (universalClutchingInr invA evalA z φ y)) =
      (twoChartBaseInr invA z, QuotientGroup.mk φ) := rfl

section LeftAction
variable {GInf : Subgroup G} (evalInf : GInf →* (D₀ → H))
  (hinv : ∀ z : A, invA (invA z) = z)
  (hevalInf : ∀ (g : GInf) (z : A), evalInf g z.1 = evalA g.1 (invA z))

/-- Left `GInf`-action on `UniversalClutching`: `ψ • (z, φ, y) = (z, ψ * φ, y)` on the `0`-chart
and `ψ • (z, φ, y) = (z, ψ * φ, evalInf ψ z • y)` on the `∞`-chart. -/
def universalClutchingLeftAct (ψ : GInf) (p : UniversalClutching invA evalA Y) :
    UniversalClutching invA evalA Y :=
  Quot.liftOn p
    (fun s ↦ match s with
      | Sum.inl (z, φ, y) => universalClutchingInl invA evalA z (ψ.1 * φ) y
      | Sum.inr (z, φ, y) => universalClutchingInr invA evalA z (ψ.1 * φ) (evalInf ψ z • y))
    (by
      rintro _ _ ⟨z, φ, y⟩; dsimp only
      rw [universalClutching_glue invA evalA z (ψ.1 * φ) y]
      congr 1; rw [← mul_smul, map_mul, Pi.mul_apply, hevalInf ψ (invA z), hinv z])

@[simp, grind =] lemma universalClutchingLeftAct_inl (ψ : GInf) (z : D₀) (φ : G) (y : Y) :
    universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ
        (universalClutchingInl invA evalA z φ y) =
      universalClutchingInl invA evalA z (ψ.1 * φ) y := rfl

@[simp, grind =] lemma universalClutchingLeftAct_inr (ψ : GInf) (z : D₀) (φ : G) (y : Y) :
    universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ
        (universalClutchingInr invA evalA z φ y) =
      universalClutchingInr invA evalA z (ψ.1 * φ) (evalInf ψ z • y) := rfl

/-- Identity law for the left `GInf`-action on `UniversalClutching`. -/
@[simp] theorem universalClutchingLeftAct_one (p : UniversalClutching invA evalA Y) :
    universalClutchingLeftAct invA evalA evalInf hinv hevalInf 1 p = p :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩
    · change universalClutchingInl invA evalA z (1 * φ) y = _; simp; rfl
    · change universalClutchingInr invA evalA z (1 * φ) (evalInf 1 z • y) = _; simp; rfl

/-- Left-action associativity law on `UniversalClutching`. -/
theorem universalClutchingLeftAct_mul (ψ₁ ψ₂ : GInf) (p : UniversalClutching invA evalA Y) :
    universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ₁
        (universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ₂ p) =
      universalClutchingLeftAct invA evalA evalInf hinv hevalInf (ψ₁ * ψ₂) p :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩
    · change universalClutchingInl invA evalA z (ψ₁.1 * (ψ₂.1 * φ)) y =
        universalClutchingInl invA evalA z ((ψ₁.1 * ψ₂.1) * φ) y; rw [mul_assoc]
    · change universalClutchingInr invA evalA z (ψ₁.1 * (ψ₂.1 * φ))
          (evalInf ψ₁ z • (evalInf ψ₂ z • y)) =
        universalClutchingInr invA evalA z ((ψ₁.1 * ψ₂.1) * φ) (evalInf (ψ₁ * ψ₂) z • y)
      rw [mul_assoc, ← mul_smul, map_mul, Pi.mul_apply]

/-- The left `GInf`-action and right `G₀`-action on `UniversalClutching` commute. -/
theorem universalClutchingLeftAct_rightAct_comm (ψInf : GInf)
    (p : UniversalClutching invA evalA Y) (ψ₀ : G₀) :
    universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψInf
        (universalClutchingRightAct invA evalA eval0 heval0 p ψ₀) =
      universalClutchingRightAct invA evalA eval0 heval0
        (universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψInf p) ψ₀ :=
  Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩
    · change universalClutchingInl invA evalA z (ψInf.1 * (φ * ψ₀.1)) ((eval0 ψ₀ z)⁻¹ • y) =
        universalClutchingInl invA evalA z ((ψInf.1 * φ) * ψ₀.1) ((eval0 ψ₀ z)⁻¹ • y)
      rw [mul_assoc]
    · change universalClutchingInr invA evalA z (ψInf.1 * (φ * ψ₀.1)) (evalInf ψInf z • y) =
        universalClutchingInr invA evalA z ((ψInf.1 * φ) * ψ₀.1) (evalInf ψInf z • y)
      rw [mul_assoc]

/-- Descended left `GInf`-action on `ClutchingQuotient`. -/
def clutchingQuotientLeftAct (ψ : GInf) (q : ClutchingQuotient invA evalA eval0 heval0 Y) :
    ClutchingQuotient invA evalA eval0 heval0 Y :=
  Quotient.liftOn q
    (fun p ↦ clutchingQuotientMk invA evalA eval0 heval0
      (universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ p))
    (by
      rintro p₁ p₂ ⟨η, rfl⟩
      exact Quotient.sound ⟨η, (universalClutchingLeftAct_rightAct_comm invA evalA eval0 heval0
        evalInf hinv hevalInf ψ p₁ η).symm⟩)

@[simp, grind =] lemma clutchingQuotientLeftAct_mk (ψ : GInf)
    (p : UniversalClutching invA evalA Y) :
    clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf ψ
        (clutchingQuotientMk invA evalA eval0 heval0 p) =
      clutchingQuotientMk invA evalA eval0 heval0
        (universalClutchingLeftAct invA evalA evalInf hinv hevalInf ψ p) := rfl

@[simp] theorem clutchingQuotientLeftAct_one (q : ClutchingQuotient invA evalA eval0 heval0 Y) :
    clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf 1 q = q :=
  Quotient.inductionOn q fun p ↦ congrArg (clutchingQuotientMk invA evalA eval0 heval0)
    (universalClutchingLeftAct_one invA evalA evalInf hinv hevalInf p)

theorem clutchingQuotientLeftAct_mul (ψ₁ ψ₂ : GInf)
    (q : ClutchingQuotient invA evalA eval0 heval0 Y) :
    clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf ψ₁
        (clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf ψ₂ q) =
      clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf (ψ₁ * ψ₂) q :=
  Quotient.inductionOn q fun p ↦ congrArg (clutchingQuotientMk invA evalA eval0 heval0)
    (universalClutchingLeftAct_mul invA evalA evalInf hinv hevalInf ψ₁ ψ₂ p)

/-- `GInf`-equivariance of `clutchingQuotientProj`. -/
theorem clutchingQuotientProj_leftAct (ψ : GInf) (q : ClutchingQuotient invA evalA eval0 heval0 Y) :
    clutchingQuotientProj invA evalA eval0 heval0
        (clutchingQuotientLeftAct invA evalA eval0 heval0 evalInf hinv hevalInf ψ q) =
      ((clutchingQuotientProj invA evalA eval0 heval0 q).1,
        ψ.1 • (clutchingQuotientProj invA evalA eval0 heval0 q).2) :=
  Quotient.inductionOn q fun p ↦ Quot.inductionOn p fun s ↦ by
    rcases s with ⟨z, φ, y⟩ | ⟨z, φ, y⟩ <;> rfl
end LeftAction
/-- `0`-chart inclusion into `ClutchingFiber`. -/
def clutchingFiberInl (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    ClutchingFiber invA evalA eval0 heval0 Y x :=
  Quotient.mk _ (preClutchingFiberInl invA evalA x z ψ y)

/-- `∞`-chart inclusion into `ClutchingFiber`. -/
def clutchingFiberInr (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    ClutchingFiber invA evalA eval0 heval0 Y x :=
  Quotient.mk _ (preClutchingFiberInr invA evalA x z ψ y)

/-- Overlap gluing identity in `ClutchingFiber`. -/
theorem clutchingFiber_glue (x : G) (z : A) (ψ : G₀) (y : Y) :
    clutchingFiberInl invA evalA eval0 heval0 x z.1 ψ y =
      clutchingFiberInr invA evalA eval0 heval0 x (invA z).1 ψ (evalA (x * ψ.1) z • y) :=
  congrArg (Quotient.mk _) (preClutchingFiber_glue invA evalA x z ψ y)
end QuotientAndLeftOps

section TwoChartFiber
variable {D₀ H : Type*} {A : Set D₀} (invA : A → A) (g : A → H)

/-- Gluing relation on `(D₀ × Y) ⊕ (D₀ × Y)` identifying `(z, y)` with `(invA z, g z • y)`. -/
inductive TwoChartFiberRel {Y : Type*} [SMul H Y] :
    (D₀ × Y) ⊕ (D₀ × Y) → (D₀ × Y) ⊕ (D₀ × Y) → Prop
  | glue (z : A) (y : Y) : TwoChartFiberRel (Sum.inl (z.1, y)) (Sum.inr ((invA z).1, g z • y))

/-- Explicit two-chart clutching bundle `(D₀ × Y) ∪ (D₀ × Y) / (z, y) ~ (invA z, g z • y)`. -/
abbrev TwoChartFiber (Y : Type*) [SMul H Y] : Type _ := Quot (TwoChartFiberRel (Y := Y) invA g)

/-- `0`-chart inclusion into `TwoChartFiber`. -/
def twoChartFiberInl {Y : Type*} [SMul H Y] (z : D₀) (y : Y) : TwoChartFiber invA g Y :=
  Quot.mk _ (Sum.inl (z, y))

/-- `∞`-chart inclusion into `TwoChartFiber`. -/
def twoChartFiberInr {Y : Type*} [SMul H Y] (z : D₀) (y : Y) : TwoChartFiber invA g Y :=
  Quot.mk _ (Sum.inr (z, y))

/-- Overlap gluing identity in `TwoChartFiber`. -/
theorem twoChartFiber_glue {Y : Type*} [SMul H Y] (z : A) (y : Y) :
    twoChartFiberInl invA g z.1 y = twoChartFiberInr invA g (invA z).1 (g z • y) :=
  Quot.sound (TwoChartFiberRel.glue z y)

/-- Constant section `z ↦ (z, y₀)` of `TwoChartFiber invA g Y` for a fixed point `y₀`. -/
def twoChartFiberFixedSection {Y : Type*} [SMul H Y] (y₀ : Y) (hfix : ∀ z : A, g z • y₀ = y₀) :
    TwoChartBase invA → TwoChartFiber invA g Y :=
  Quot.lift
    (fun s ↦ match s with
      | Sum.inl z => twoChartFiberInl invA g z y₀
      | Sum.inr z => twoChartFiberInr invA g z y₀)
    (by rintro _ _ ⟨z⟩; dsimp only; rw [twoChartFiber_glue invA g z y₀, hfix z])

end TwoChartFiber

section ClutchingFiberIso
variable {D₀ G H Y : Type*} {A : Set D₀} [Group G] [Group H] [MulAction H Y]
  (invA : A → A) (evalA : G →* (A → H)) {G₀ : Subgroup G}
  (eval0 : G₀ →* (D₀ → H)) (heval0 : ∀ (g : G₀) (z : A), eval0 g z.1 = evalA g.1 z)

/-- Explicit equivalence identifying `ClutchingFiber` over `x G₀` with `TwoChartFiber` glued by
`evalA x`, induced by `(z, ψ, y) ↦ (z, eval0 ψ z • y)` on the `0`-chart and `(z, ψ, y) ↦ (z, y)`
on the `∞`-chart. -/
def clutchingFiberEquivTwoChart (x : G) :
    ClutchingFiber invA evalA eval0 heval0 Y x ≃ TwoChartFiber invA (evalA x) Y where
  toFun :=
    Quotient.lift
      (Quot.lift
        (fun s ↦ match s with
          | Sum.inl (z, ψ, y) => twoChartFiberInl invA (evalA x) z (eval0 ψ z • y)
          | Sum.inr (z, _, y) => twoChartFiberInr invA (evalA x) z y)
        (by
          rintro _ _ ⟨z, ψ, y⟩; dsimp only
          rw [twoChartFiber_glue invA (evalA x) z (eval0 ψ z.1 • y)]
          congr 1; rw [← mul_smul, heval0 ψ z, ← Pi.mul_apply, ← map_mul]))
      (by
        rintro p q ⟨η, rfl⟩; refine Quot.inductionOn p fun s ↦ ?_
        rcases s with ⟨z, ψ, y⟩ | ⟨z, ψ, y⟩
        · change twoChartFiberInl invA (evalA x) z (eval0 ψ z • y) =
            twoChartFiberInl invA (evalA x) z (eval0 (ψ * η) z • ((eval0 η z)⁻¹ • y))
          congr 1; rw [← mul_smul, map_mul, Pi.mul_apply, mul_inv_cancel_right]
        · rfl)
  invFun :=
    Quot.lift
      (fun s ↦ match s with
        | Sum.inl (z, y) => clutchingFiberInl invA evalA eval0 heval0 x z 1 y
        | Sum.inr (z, y) => clutchingFiberInr invA evalA eval0 heval0 x z 1 y)
      (by
        rintro _ _ ⟨z, y⟩; dsimp only
        rw [clutchingFiber_glue invA evalA eval0 heval0 x z 1 y, Subgroup.coe_one, mul_one])
  left_inv q := by
    refine Quotient.inductionOn q fun p ↦ Quot.inductionOn p fun s ↦ ?_
    rcases s with ⟨z, ψ, y⟩ | ⟨z, ψ, y⟩
    · exact Quotient.sound ⟨ψ, by
        change preClutchingFiberInl invA evalA x z (1 * ψ) ((eval0 ψ z)⁻¹ • (eval0 ψ z • y)) =
          preClutchingFiberInl invA evalA x z ψ y; rw [one_mul, inv_smul_smul]⟩
    · exact Quotient.sound ⟨ψ, by
        change preClutchingFiberInr invA evalA x z (1 * ψ) y =
          preClutchingFiberInr invA evalA x z ψ y; rw [one_mul]⟩
  right_inv q := by
    refine Quot.inductionOn q fun s ↦ ?_
    rcases s with ⟨z, y⟩ | ⟨z, y⟩
    · change twoChartFiberInl invA (evalA x) z (eval0 1 z • y) = _; simp; rfl
    · rfl

@[simp, grind =] lemma clutchingFiberEquivTwoChart_inl (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    clutchingFiberEquivTwoChart invA evalA eval0 heval0 x
        (clutchingFiberInl invA evalA eval0 heval0 x z ψ y) =
      twoChartFiberInl invA (evalA x) z (eval0 ψ z • y) := rfl

@[simp, grind =] lemma clutchingFiberEquivTwoChart_inr (x : G) (z : D₀) (ψ : G₀) (y : Y) :
    clutchingFiberEquivTwoChart invA evalA eval0 heval0 x
        (clutchingFiberInr invA evalA eval0 heval0 x z ψ y) =
      twoChartFiberInr invA (evalA x) z y := rfl

@[simp, grind =] lemma clutchingFiberEquivTwoChart_symm_inl (x : G) (z : D₀) (y : Y) :
    (clutchingFiberEquivTwoChart invA evalA eval0 heval0 x).symm
        (twoChartFiberInl invA (evalA x) z y) =
      clutchingFiberInl invA evalA eval0 heval0 x z 1 y := rfl

@[simp, grind =] lemma clutchingFiberEquivTwoChart_symm_inr (x : G) (z : D₀) (y : Y) :
    (clutchingFiberEquivTwoChart invA evalA eval0 heval0 x).symm
        (twoChartFiberInr invA (evalA x) z y) =
      clutchingFiberInr invA evalA eval0 heval0 x z 1 y := rfl

end ClutchingFiberIso

/-! ### 2. Topological Borel Fixed-Point Openness Lemma -/

section BorelOpenness

/-- If a group `T` acts on a topological space `X` so that every nonempty closed `T`-invariant
subset contains a `T`-fixed point, then any open `T`-invariant subset `V ⊆ X` containing all
`T`-fixed points equals `Set.univ`. -/
@[to_additive eq_univ_of_isOpen_of_addFixedPoints_subset
  /-- If an additive group `T` acts on a topological space `X` so that every nonempty closed
  `T`-invariant subset contains a `T`-fixed point, then any open `T`-invariant subset `V ⊆ X`
  containing all `T`-fixed points equals `Set.univ`. -/]
theorem eq_univ_of_isOpen_of_fixedPoints_subset {T X : Type*} [Group T] [TopologicalSpace X]
    [MulAction T X]
    (hborel : ∀ Z : Set X, Z.Nonempty → IsClosed Z → (∀ t : T, ∀ x ∈ Z, t • x ∈ Z) →
      (Z ∩ MulAction.fixedPoints T X).Nonempty)
    {V : Set X} (hopen : IsOpen V) (hinv : ∀ t : T, ∀ x ∈ V, t • x ∈ V)
    (hfix : MulAction.fixedPoints T X ⊆ V) : V = Set.univ := by
  by_contra hne
  have hcompl_inv : ∀ t : T, ∀ x ∈ Vᶜ, t • x ∈ Vᶜ := fun t x hx ht ↦
    hx (by simpa only [inv_smul_smul] using hinv t⁻¹ (t • x) ht)
  obtain ⟨x, hxV, hxfix⟩ := hborel Vᶜ (Set.nonempty_compl.mpr hne) hopen.isClosed_compl hcompl_inv
  exact hxV (hfix hxfix)

/-- Left translation of `ℤ` on `ℤ` has no fixed points. -/
theorem addFixedPoints_int_eq_empty : AddAction.fixedPoints ℤ ℤ = ∅ := by
  ext x; simp only [AddAction.mem_fixedPoints, vadd_eq_add, mem_empty_iff_false, iff_false]
  intro h; have h1 := h 1; omega

/-- Sharpness witness for `eq_univ_of_isOpen_of_addFixedPoints_subset` on `ℤ` acting on `ℤ` by
translation under any topology `τ`: `V = ∅` is open, `ℤ`-invariant, and contains all fixed points,
yet `V ≠ Set.univ`. -/
theorem borelOpenness_sharpness_int (τ : TopologicalSpace ℤ) :
    @IsOpen ℤ τ ∅ ∧ (∀ t : ℤ, ∀ x ∈ (∅ : Set ℤ), t +ᵥ x ∈ (∅ : Set ℤ)) ∧
      AddAction.fixedPoints ℤ ℤ ⊆ (∅ : Set ℤ) ∧ (∅ : Set ℤ) ≠ Set.univ :=
  ⟨@isOpen_empty ℤ τ, fun _ _ hx ↦ hx.elim, by rw [addFixedPoints_int_eq_empty], Set.empty_ne_univ⟩

/-- Multiplicative sharpness witness on `Multiplicative ℤ` acting on itself by left
multiplication. -/
theorem borelOpenness_sharpness_multiplicativeInt (τ : TopologicalSpace (Multiplicative ℤ)) :
    @IsOpen (Multiplicative ℤ) τ ∅ ∧
      (∀ t : Multiplicative ℤ, ∀ x ∈ (∅ : Set (Multiplicative ℤ)),
        t • x ∈ (∅ : Set (Multiplicative ℤ))) ∧
      MulAction.fixedPoints (Multiplicative ℤ) (Multiplicative ℤ) ⊆ (∅ : Set (Multiplicative ℤ)) ∧
      (∅ : Set (Multiplicative ℤ)) ≠ Set.univ := by
  refine ⟨@isOpen_empty (Multiplicative ℤ) τ, fun _ _ hx ↦ hx.elim, ?_, Set.empty_ne_univ⟩
  intro x hx
  have hadd := congrArg Multiplicative.toAdd (hx (Multiplicative.ofAdd 1))
  rw [smul_eq_mul, toAdd_mul, toAdd_ofAdd] at hadd; omega

/-- Closed-point topology on `Option (Fin 2)` in which every nonempty closed set contains `none`. -/
@[instance_reducible] def closedNoneTop : TopologicalSpace (Option (Fin 2)) where
  IsOpen s := (none : Option (Fin 2)) ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter _ _ hs ht h := by rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion _ hS := fun ⟨t, htS, h0t⟩ ↦
    Set.eq_univ_of_univ_subset (hS t htS h0t ▸ Set.subset_sUnion_of_mem htS)

/-- `Equiv.Perm (Fin 2)`-action on `Option (Fin 2)` fixing `none` and permuting `some i`. -/
@[instance_reducible] def perm2OptionAction : MulAction (Equiv.Perm (Fin 2)) (Option (Fin 2)) where
  smul σ x := Option.map σ x
  one_smul x := congrFun Option.map_id x
  mul_smul σ τ x := (Option.map_map σ τ x).symm

/-- Nontrivial positive witness for `eq_univ_of_isOpen_of_fixedPoints_subset` on `Option (Fin 2)`
where `fixedPoints = {none} ≠ Set.univ`. -/
theorem borelOpenness_optionFin2_witness :
    @MulAction.fixedPoints (Equiv.Perm (Fin 2)) (Option (Fin 2)) _ perm2OptionAction = {none} ∧
      ∀ V : Set (Option (Fin 2)), @IsOpen _ closedNoneTop V →
        (∀ σ : Equiv.Perm (Fin 2), ∀ x ∈ V, Option.map σ x ∈ V) →
        @MulAction.fixedPoints (Equiv.Perm (Fin 2)) (Option (Fin 2)) _ perm2OptionAction ⊆ V →
          V = Set.univ := by
  let τ : TopologicalSpace (Option (Fin 2)) := closedNoneTop
  let act : MulAction (Equiv.Perm (Fin 2)) (Option (Fin 2)) := perm2OptionAction
  have hfix : MulAction.fixedPoints (Equiv.Perm (Fin 2)) (Option (Fin 2)) = {none} := by
    ext x; simp only [MulAction.mem_fixedPoints, mem_singleton_iff]
    cases x with
    | none => exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    | some i =>
      simp only [reduceCtorEq, iff_false]; intro h
      have hswap := Option.some.inj (h (Equiv.swap 0 1))
      fin_cases i <;> exact absurd hswap (by decide)
  refine ⟨hfix, fun V hopen hinv hsub ↦
    eq_univ_of_isOpen_of_fixedPoints_subset (T := Equiv.Perm (Fin 2)) ?_ hopen hinv hsub⟩
  intro Z hZne hZcl _
  have h0Z : (none : Option (Fin 2)) ∈ Z := by
    by_contra h0; exact hZne.ne_empty (Set.compl_univ_iff.mp (hZcl.isOpen_compl h0))
  exact ⟨none, h0Z, hfix ▸ mem_singleton none⟩
end BorelOpenness

/-! ### 3. Concrete Clutching Fibration Non-Vacuity Witness -/

section ClutchingWitness

/-- Nonzero integers `A = {z : ℤ | z ≠ 0}` as an overlap subset of `ℤ`. -/
def nonzeroIntSet : Set ℤ := {z : ℤ | z ≠ 0}

/-- Sign-negation involution on `nonzeroIntSet`. -/
def negNonzeroInt (z : nonzeroIntSet) : nonzeroIntSet := ⟨-z.1, neg_ne_zero.mpr z.2⟩

@[simp] lemma negNonzeroInt_invol (z : nonzeroIntSet) : negNonzeroInt (negNonzeroInt z) = z :=
  Subtype.ext (neg_neg z.1)

/-- Evaluation homomorphism `(a, b) ↦ (z ↦ a * b^(s * z))` on `ℤ` into `Multiplicative ℤ`. -/
def witnessEvalHom (s : ℤ) :
    (Multiplicative ℤ × Multiplicative ℤ) →* (ℤ → Multiplicative ℤ) where
  toFun p z := p.1 * p.2 ^ (s * z)
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_zpow]; ac_rfl

/-- Annulus evaluation `(a, b) ↦ (z ↦ a * b^z)` on `nonzeroIntSet` into `Multiplicative ℤ`. -/
def witnessEvalA : (Multiplicative ℤ × Multiplicative ℤ) →* (nonzeroIntSet → Multiplicative ℤ) where
  toFun p z := witnessEvalHom 1 p z.1
  map_one' := funext fun z ↦ congrFun (map_one (witnessEvalHom 1)) z.1
  map_mul' p q := funext fun z ↦ congrFun (map_mul (witnessEvalHom 1) p q) z.1

/-- `0`-chart evaluation `(a, b) ↦ (z ↦ a * b^z)` on `ℤ` for `G₀ = ⊤`. -/
def witnessEval0 : (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)) →* (ℤ → Multiplicative ℤ) :=
  (witnessEvalHom 1).comp (⊤ : Subgroup _).subtype

/-- `∞`-chart evaluation `(a, b) ↦ (z ↦ a * b^(-z))` on `ℤ` for `GInf = ⊤`. -/
def witnessEvalInf :
    (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)) →* (ℤ → Multiplicative ℤ) :=
  (witnessEvalHom (-1)).comp (⊤ : Subgroup _).subtype

lemma witnessEval0_eq (g : (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)))
    (z : nonzeroIntSet) : witnessEval0 g z.1 = witnessEvalA g.1 z := rfl

lemma witnessEvalInf_eq (g : (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)))
    (z : nonzeroIntSet) : witnessEvalInf g z.1 = witnessEvalA g.1 (negNonzeroInt z) := by
  simp [witnessEvalInf, witnessEvalA, witnessEvalHom, negNonzeroInt]

/-- Non-vacuity witness for `ClutchingFiber`, `TwoChartFiber`, `clutchingFiberEquivTwoChart`, and
the descended left `GInf`-action `clutchingQuotientLeftAct`. -/
theorem clutchingFiberEquivTwoChart_witness :
    let x : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 2)
    let ψ : (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)) :=
      ⟨(Multiplicative.ofAdd 3, Multiplicative.ofAdd 1), trivial⟩
    let e := clutchingFiberEquivTwoChart (Y := Multiplicative ℤ)
      negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq x
    Nontrivial (TwoChartFiber negNonzeroInt (witnessEvalA x) (Multiplicative ℤ)) ∧
      Nontrivial (ClutchingFiber negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq
        (Multiplicative ℤ) x) ∧
      e (clutchingFiberInl negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq x 1 ψ 1) =
        twoChartFiberInl negNonzeroInt (witnessEvalA x) 1 (Multiplicative.ofAdd 4) ∧
      twoChartFiberInl negNonzeroInt (witnessEvalA x) 1 (1 : Multiplicative ℤ) =
        twoChartFiberInr negNonzeroInt (witnessEvalA x) (-1) (Multiplicative.ofAdd 2) ∧
      clutchingQuotientLeftAct negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq
          witnessEvalInf negNonzeroInt_invol witnessEvalInf_eq ψ
          (clutchingQuotientMk negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq
            (universalClutchingInr negNonzeroInt witnessEvalA 1 x (1 : Multiplicative ℤ))) =
        clutchingQuotientMk negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq
          (universalClutchingInr negNonzeroInt witnessEvalA 1 (ψ.1 * x)
            (Multiplicative.ofAdd 2)) := by
  let x : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 2)
  let ψ : (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)) :=
    ⟨(Multiplicative.ofAdd 3, Multiplicative.ofAdd 1), trivial⟩
  let e := clutchingFiberEquivTwoChart (Y := Multiplicative ℤ)
    negNonzeroInt witnessEvalA witnessEval0 witnessEval0_eq x
  let hzero : TwoChartFiber negNonzeroInt (witnessEvalA x) (Multiplicative ℤ) →
      Option (Multiplicative ℤ) :=
    Quot.lift (fun s ↦ match s with | Sum.inl (z, y) => if z = 0 then some y else none | _ => none)
      (by rintro _ _ ⟨z, _⟩; exact ite_eq_right_iff.mpr fun h ↦ (z.2 h).elim)
  have hnt_two : Nontrivial (TwoChartFiber negNonzeroInt (witnessEvalA x) (Multiplicative ℤ)) := by
    refine ⟨⟨twoChartFiberInl negNonzeroInt (witnessEvalA x) 0 (1 : Multiplicative ℤ),
      twoChartFiberInl negNonzeroInt (witnessEvalA x) 0 (Multiplicative.ofAdd 1), fun h ↦ ?_⟩⟩
    have hopt := congrArg hzero h
    change some (1 : Multiplicative ℤ) = some (Multiplicative.ofAdd 1) at hopt
    have h1 := congrArg Multiplicative.toAdd (Option.some.inj hopt); simp at h1
  have hglue : twoChartFiberInl negNonzeroInt (witnessEvalA x) 1 (1 : Multiplicative ℤ) =
      twoChartFiberInr negNonzeroInt (witnessEvalA x) (-1) (Multiplicative.ofAdd 2) := by
    simpa [negNonzeroInt, witnessEvalA, witnessEvalHom, x] using
      twoChartFiber_glue (Y := Multiplicative ℤ) negNonzeroInt (witnessEvalA x)
        ⟨1, one_ne_zero⟩ (1 : Multiplicative ℤ)
  exact ⟨hnt_two, @Equiv.nontrivial _ _ e hnt_two,
    by rw [clutchingFiberEquivTwoChart_inl]; rfl, hglue,
    by rw [clutchingQuotientLeftAct_mk, universalClutchingLeftAct_inr]; rfl⟩

end ClutchingWitness

end AlgebraicGeometry.LaurentBundle

/-! ### 4. Integer Coroot Pairing, Vertical Tangent Bundle, and Section Class -/

namespace RootPairing

section CorootIntPair
variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- Exact integer pairing `α(μ) ∈ ℤ` between a root `α : ι` and a coroot lattice element
`μ : P.corootSpan ℤ`, defined via Mathlib's `RootPairing.root'In ℤ`. -/
noncomputable def corootIntPair (α : ι) (μ : P.corootSpan ℤ) : ℤ := P.root'In ℤ α μ

lemma corootIntPair_def (α : ι) (μ : P.corootSpan ℤ) :
    P.corootIntPair α μ = P.root'In ℤ α μ := rfl

@[simp, grind =] theorem intCast_corootIntPair (α : ι) (μ : P.corootSpan ℤ) :
    (P.corootIntPair α μ : R) = P.root' α μ.1 := P.algebraMap_root'In_apply ℤ α μ

@[simp] theorem corootIntPair_corootSpanMem (α β : ι) :
    P.corootIntPair α (P.corootSpanMem ℤ β) = P.pairingIn ℤ α β := rfl

@[simp] theorem corootIntPair_neg_coroot (α : ι) (μ : P.corootSpan ℤ) :
    P.corootIntPair α (-μ) = -P.corootIntPair α μ := map_neg (P.root'In ℤ α) μ

@[simp] theorem corootIntPair_reflectionPerm_self (α : ι) (μ : P.corootSpan ℤ) :
    P.corootIntPair (P.reflectionPerm α α) μ = -P.corootIntPair α μ := by
  apply Int.cast_injective (α := R)
  rw [Int.cast_neg, intCast_corootIntPair, intCast_corootIntPair, P.root'_reflectionPerm_self,
    LinearMap.neg_apply]

/-- Loop-quotient root mode index `{ (α, k) ∈ ι × ℤ | k < α(μ) }` at the cocharacter `x_μ`. -/
abbrev LoopQuotientMode (μ : P.corootSpan ℤ) : Type _ :=
  {p : ι × ℤ // p.2 < P.corootIntPair p.1 μ}

end CorootIntPair

section KOrbitSubmodule
variable (R : Type*) [CommRing R] [CharZero R]
  {ι M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- Positive-mode submodule of `LoopQuotientMode P μ →₀ R` spanned by `{e_{(α, k)} | 0 < k}`,
modeling the tangent space to the $\mathcal{K}$-orbit through `x_μ`. -/
noncomputable def kOrbitModeSubmodule (μ : P.corootSpan ℤ) :
    Submodule R (LoopQuotientMode P μ →₀ R) :=
  Submodule.span R ((fun p : LoopQuotientMode P μ ↦ Finsupp.single p (1 : R)) ''
    {p : LoopQuotientMode P μ | 0 < p.1.2})

lemma kOrbitModeSubmodule_def (μ : P.corootSpan ℤ) :
    kOrbitModeSubmodule R P μ =
      Submodule.span R ((fun p : LoopQuotientMode P μ ↦ Finsupp.single p (1 : R)) ''
        {p : LoopQuotientMode P μ | 0 < p.1.2}) := rfl

lemma single_mem_kOrbitModeSubmodule {μ : P.corootSpan ℤ} {p : LoopQuotientMode P μ}
    (hp : 0 < p.1.2) (r : R) : Finsupp.single p r ∈ kOrbitModeSubmodule R P μ := by
  have h1 : Finsupp.single p r = r • Finsupp.single p (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1]; exact Submodule.smul_mem _ r (Submodule.subset_span ⟨p, hp, rfl⟩)

/-- `kOrbitModeSubmodule R P μ` coincides with `Finsupp.supported R R {p | 0 < p.1.2}`. -/
theorem kOrbitModeSubmodule_eq_supported (μ : P.corootSpan ℤ) :
    kOrbitModeSubmodule R P μ =
      Finsupp.supported R R {p : LoopQuotientMode P μ | 0 < p.1.2} := by
  refine le_antisymm ?_ ?_
  · rw [kOrbitModeSubmodule_def, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩; exact Finsupp.single_mem_supported R (1 : R) hp
  · intro f hf; rw [← Finsupp.sum_single f]
    exact Submodule.sum_mem _ fun p hp ↦ single_mem_kOrbitModeSubmodule R P (hf hp) (f p)

@[simp, grind =] theorem mem_kOrbitModeSubmodule_iff {μ : P.corootSpan ℤ}
    {f : LoopQuotientMode P μ →₀ R} :
    f ∈ kOrbitModeSubmodule R P μ ↔ ∀ p ∈ f.support, 0 < p.1.2 := by
  rw [kOrbitModeSubmodule_eq_supported]; rfl

end KOrbitSubmodule

namespace Base

section VerticalTangentBundle
variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Vertical tangent root finset `-v(R⁺ \ R_J⁺)` at the torus-fixed point `v P_J` of `G / P_J`. -/
noncomputable def verticalTangentRoots (J : Set b.support) (v : b.ParabolicCosetRep J) :
    Finset ι :=
  (Set.toFinite
    {α : ι | P.weylGroupToPerm v.1⁻¹ (P.reflectionPerm α α) ∈ b.unipotentRadicalRoots J}).toFinset

lemma verticalTangentRoots_def (J : Set b.support) (v : b.ParabolicCosetRep J) :
    verticalTangentRoots P b J v =
      (Set.toFinite
        {α : ι |
          P.weylGroupToPerm v.1⁻¹ (P.reflectionPerm α α) ∈ b.unipotentRadicalRoots J}).toFinset :=
  rfl

@[simp, grind =] theorem mem_verticalTangentRoots_iff {J : Set b.support}
    {v : b.ParabolicCosetRep J} {α : ι} :
    α ∈ verticalTangentRoots P b J v ↔
      P.weylGroupToPerm v.1⁻¹ (P.reflectionPerm α α) ∈ b.unipotentRadicalRoots J :=
  Set.Finite.mem_toFinset _

/-- Over a linearly ordered field, `verticalTangentRoots P b J v` equals
`{α : ι | α(v(b_J)) < 0}` for any parabolic coweight `b_J` for `J`. -/
theorem verticalTangentRoots_eq_negEvalSet {K M' N' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {P' : RootPairing ι K M' N'} (b' : P'.Base) [P'.IsCrystallographic] [P'.IsReduced]
    {J : Set b'.support} (v : b'.ParabolicCosetRep J) {b_J : N'}
    (hbJ : b'.IsParabolicCoweight J b_J) :
    (verticalTangentRoots P' b' J v : Set ι) =
      {α : ι | P'.root' α (P'.coweightAct v.1 b_J) < 0} := by
  let := P'.indexNeg
  rw [b'.negEvalSet_coweightAct_eq hbJ v.1]; ext α
  simp only [Finset.mem_coe, mem_verticalTangentRoots_iff, mem_image]
  constructor
  · intro hmem
    refine ⟨P'.weylGroupToPerm v.1⁻¹ (P'.reflectionPerm α α), hmem, ?_⟩
    change -(P'.weylGroupToPerm v.1 (P'.weylGroupToPerm v.1⁻¹ (-α))) = α
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, neg_neg]
  · rintro ⟨γ, hγ, rfl⟩
    have hback : P'.weylGroupToPerm v.1⁻¹
        (P'.reflectionPerm (P'.reflectionPerm (P'.weylGroupToPerm v.1 γ) (P'.weylGroupToPerm v.1 γ))
          (P'.reflectionPerm (P'.weylGroupToPerm v.1 γ) (P'.weylGroupToPerm v.1 γ))) = γ := by
      change P'.weylGroupToPerm v.1⁻¹ (-(-(P'.weylGroupToPerm v.1 γ))) = γ
      rw [neg_neg, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rwa [hback]

variable (J : Set b.support) (v : b.ParabolicCosetRep J) (μ : P.corootSpan ℤ)
/-- Integer weight function `α ↦ α(μ)` on `verticalTangentRoots P b J v`. -/
noncomputable def verticalTangentWeight : verticalTangentRoots P b J v → ℤ :=
  fun α ↦ P.corootIntPair α.1 μ

lemma verticalTangentWeight_def :
    verticalTangentWeight P b J v μ = fun α ↦ P.corootIntPair α.1 μ := rfl

@[simp, grind =] lemma verticalTangentWeight_apply (α : verticalTangentRoots P b J v) :
    verticalTangentWeight P b J v μ α = P.corootIntPair α.1 μ := rfl

/-- Diagonal two-chart Laurent transition bundle modeling $u_{\mu, v}^* T^v \simeq
\bigoplus_{\alpha \in -v(R^+ \setminus R_J^+)} \mathcal{O}_{\mathbb{P}^1}(-\alpha(\mu))$. -/
noncomputable def verticalTangentBundle :
    AlgebraicGeometry.LaurentBundle.posChartSubmodule R (verticalTangentRoots P b J v →₀ R) →ₗ[R]
      AlgebraicGeometry.LaurentBundle.LaurentModule (verticalTangentRoots P b J v →₀ R) :=
  AlgebraicGeometry.LaurentBundle.diagonalTransition R (verticalTangentWeight P b J v μ)

lemma verticalTangentBundle_def :
    verticalTangentBundle P b J v μ =
      AlgebraicGeometry.LaurentBundle.diagonalTransition R (verticalTangentWeight P b J v μ) := rfl

/-- First cohomology rank of `verticalTangentBundle P b J v μ` equals the number of positive
obstruction modes `(α, k)` with `0 < k < α(μ)`. -/
theorem finrank_laurentH1_verticalTangentBundle :
    Module.finrank R (AlgebraicGeometry.LaurentBundle.laurentH1 (verticalTangentBundle P b J v μ)) =
      Fintype.card
        (AlgebraicGeometry.LaurentBundle.LaurentObstructionIdx (verticalTangentWeight P b J v μ)) :=
  AlgebraicGeometry.LaurentBundle.finrank_laurentH1_diagonalTransition R
    (verticalTangentWeight P b J v μ)

/-- First Chern number $c_1(u_{\mu, v}^* T^v) = -\sum_{\alpha \in -v(R^+ \setminus R_J^+)}
\alpha(\mu)$ of the vertical tangent bundle along `u_{μ, v}`. -/
noncomputable def verticalTangentFirstChern : ℤ :=
  -∑ α ∈ verticalTangentRoots P b J v, P.corootIntPair α μ

lemma verticalTangentFirstChern_def :
    verticalTangentFirstChern P b J v μ =
      -∑ α ∈ verticalTangentRoots P b J v, P.corootIntPair α μ := rfl
end VerticalTangentBundle

section SectionClass
variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

private lemma exists_corootQuotient_eq_sum_int (J : Set b.support) (c : b.CorootQuotient J) :
    ∃ n : b.support → ℤ,
      c = ∑ i : b.support, n i • b.corootQuotientMk J (P.corootSpanMem ℤ i.1) := by
  classical
  obtain ⟨lam, rfl⟩ := b.corootQuotientMk_surjective J c
  have hmem : lam.1 ∈ Submodule.span ℤ (P.coroot '' b.support) := by
    rw [b.span_int_coroot_support]; exact lam.2
  have hex : ∃ n : b.support → ℤ, lam.1 = ∑ i : b.support, n i • P.coroot i.1 := by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hmem
    · rintro _ ⟨i, hi, rfl⟩; refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rintro _ _ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      exact ⟨n₁ + n₂, by simp_rw [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, ← h₁, ← h₂]⟩
    · rintro k _ _ ⟨n, hn⟩
      exact ⟨k • n, by simp_rw [Pi.smul_apply, smul_eq_mul, mul_zsmul, ← Finset.smul_sum, ← hn]⟩
  obtain ⟨n, hn⟩ := hex; refine ⟨n, ?_⟩
  have hlam : lam = ∑ i : b.support, n i • P.corootSpanMem ℤ i.1 := by
    apply Subtype.ext; rw [hn, Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hlam, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul (b.corootQuotientMk J) (n i) _

variable [CharZero R]
/-- Elements of `b.CorootQuotient J` are separated by integer linear functionals
`b.CorootQuotient J →ₗ[ℤ] ℤ`. -/
theorem corootQuotient_eq_of_forall_linearMap_int (J : Set b.support)
    {c₁ c₂ : b.CorootQuotient J} (h : ∀ ρ : b.CorootQuotient J →ₗ[ℤ] ℤ, ρ c₁ = ρ c₂) :
    c₁ = c₂ := by
  have hsub : ∀ ρ : b.CorootQuotient J →ₗ[ℤ] ℤ, ρ (c₁ - c₂) = 0 := fun ρ ↦ by
    rw [map_sub, h ρ, sub_self]
  obtain ⟨n, hn⟩ := b.exists_corootQuotient_eq_sum_int J (c₁ - c₂)
  refine sub_eq_zero.mp ?_; rw [hn]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ J
  · rw [b.corootQuotientMk_coroot_eq_zero_of_mem hi, smul_zero]
  · have hcoord := hsub (b.corootQuotientCoord hi)
    rw [hn, map_sum, Finset.sum_eq_single i] at hcoord
    · rw [map_zsmul, b.corootQuotientCoord_mk_coroot_self hi, smul_eq_mul, mul_one] at hcoord
      rw [hcoord, zero_smul]
    · intro k _ hki; rw [map_zsmul, b.corootQuotientCoord_mk_coroot_of_ne hi hki, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim

variable [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
/-- Curve class `v⁻¹(μ) + Q_J^∨ ∈ b.CorootQuotient J` of the torus-invariant section `u_{μ, v}`. -/
noncomputable def sectionClassOfTInvariant (J : Set b.support) (v : b.ParabolicCosetRep J)
    (μ : P.corootSpan ℤ) : b.CorootQuotient J :=
  b.corootQuotientMk J ⟨P.coweightAct v.1⁻¹ μ.1, P.coweightAct_mem_corootSpan v.1⁻¹ μ.2⟩

lemma sectionClassOfTInvariant_def (J : Set b.support) (v : b.ParabolicCosetRep J)
    (μ : P.corootSpan ℤ) :
    b.sectionClassOfTInvariant J v μ =
      b.corootQuotientMk J ⟨P.coweightAct v.1⁻¹ μ.1, P.coweightAct_mem_corootSpan v.1⁻¹ μ.2⟩ := rfl

/-- Uniqueness of `sectionClassOfTInvariant` via pairings with all `b.CorootQuotient J →ₗ[ℤ] ℤ`. -/
theorem sectionClassOfTInvariant_unique (J : Set b.support) (v : b.ParabolicCosetRep J)
    (μ : P.corootSpan ℤ) {c : b.CorootQuotient J}
    (hρ : ∀ ρ : b.CorootQuotient J →ₗ[ℤ] ℤ,
      ρ c = ρ (b.corootQuotientMk J
        ⟨P.coweightAct v.1⁻¹ μ.1, P.coweightAct_mem_corootSpan v.1⁻¹ μ.2⟩)) :
    c = b.sectionClassOfTInvariant J v μ :=
  b.corootQuotient_eq_of_forall_linearMap_int J hρ

/-- Parabolic coset reduction of `sectionClassOfTInvariant`: when `w⁻¹ * v ∈ W_J`, the section
class of `u_{w(λ), v}` equals `λ + Q_J^∨`. -/
theorem sectionClassOfTInvariant_coweightAct_eq_of_mem_parabolic {J : Set b.support}
    {v : b.ParabolicCosetRep J} {w : P.weylGroup}
    (hcoset : w⁻¹ * v.1 ∈ (TauCeti.weylCoxeterSystem P b).parabolic J)
    (lam : P.corootSpan ℤ) :
    b.sectionClassOfTInvariant J v
        ⟨P.coweightAct w lam.1, P.coweightAct_mem_corootSpan w lam.2⟩ =
      b.corootQuotientMk J lam :=
  b.corootQuotientMk_coweightAct_inv_eq hcoset lam
end SectionClass

/-! ### 5. Loop-Group $\mathcal{K}$-Orbit Surjectivity and $H^1$ Vanishing -/

section LoopGroupVanishing
variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (J : Set b.support) (v : b.ParabolicCosetRep J) (μ : P.corootSpan ℤ)

/-- Canonical `R`-linear projection from loop-quotient modes `(α, m)` (`m < α(μ)`) to the
vertical-tangent Laurent module `(verticalTangentRoots P b J v →₀ R)[z, z⁻¹]`. -/
noncomputable def loopModeToVerticalLaurent :
    (LoopQuotientMode P μ →₀ R) →ₗ[R]
      AlgebraicGeometry.LaurentBundle.LaurentModule (verticalTangentRoots P b J v →₀ R) :=
  Finsupp.lsum R fun p : LoopQuotientMode P μ ↦
    @dite _ (p.1.1 ∈ verticalTangentRoots P b J v) (Classical.propDecidable _)
      (fun hα ↦
        (Finsupp.lsingle p.1.2).comp (Finsupp.lsingle (⟨p.1.1, hα⟩ : verticalTangentRoots P b J v)))
      (fun _ ↦ 0)

lemma loopModeToVerticalLaurent_single_of_mem (p : LoopQuotientMode P μ)
    (hα : p.1.1 ∈ verticalTangentRoots P b J v) (r : R) :
    loopModeToVerticalLaurent P b J v μ (Finsupp.single p r) =
      Finsupp.single p.1.2 (Finsupp.single (⟨p.1.1, hα⟩ : verticalTangentRoots P b J v) r) := by
  rw [loopModeToVerticalLaurent, Finsupp.lsum_single, dite_eq_left_of_eq_true (eq_true hα)]; rfl

lemma loopModeToVerticalLaurent_single_of_notMem (p : LoopQuotientMode P μ)
    (hα : p.1.1 ∉ verticalTangentRoots P b J v) (r : R) :
    loopModeToVerticalLaurent P b J v μ (Finsupp.single p r) = 0 := by
  rw [loopModeToVerticalLaurent, Finsupp.lsum_single, dite_eq_right_of_eq_false (eq_false hα)]; rfl

@[simp, grind =] lemma loopModeToVerticalLaurent_apply (w : LoopQuotientMode P μ →₀ R) (m : ℤ)
    (α : verticalTangentRoots P b J v) :
    loopModeToVerticalLaurent P b J v μ w m α =
      if hm : m < P.corootIntPair α.1 μ then w ⟨(α.1, m), hm⟩ else 0 := by
  classical
  have hlin : ((Finsupp.lapply (R := R) α).comp (Finsupp.lapply m)).comp
      (loopModeToVerticalLaurent P b J v μ) =
      if hm : m < P.corootIntPair α.1 μ then Finsupp.lapply ⟨(α.1, m), hm⟩ else 0 := by
    refine Finsupp.lhom_ext' fun ⟨⟨β, k⟩, hβk⟩ ↦ LinearMap.ext fun r ↦ ?_
    dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply] at hβk ⊢
    by_cases hm : m < P.corootIntPair α.1 μ
    · rw [dite_eq_left_of_eq_true (eq_true hm), Finsupp.lapply_apply]
      by_cases hβ : β ∈ verticalTangentRoots P b J v
      · rw [loopModeToVerticalLaurent_single_of_mem P b J v μ ⟨(β, k), hβk⟩ hβ r]
        by_cases hk : k = m <;> by_cases hαβ : β = α.1
        · subst hk; subst hαβ; simp
        · subst hk; simp [hαβ, Subtype.ext_iff]
        · simp [hk]
        · simp [hk]
      · rw [loopModeToVerticalLaurent_single_of_notMem P b J v μ ⟨(β, k), hβk⟩ hβ r,
          Finsupp.zero_apply, Finsupp.zero_apply]
        have hne : (⟨(β, k), hβk⟩ : LoopQuotientMode P μ) ≠ ⟨(α.1, m), hm⟩ := fun h ↦
          hβ (by have h1 : β = α.1 := congrArg (fun q ↦ q.1.1) h; rw [h1]; exact α.2)
        rw [Finsupp.single_eq_of_ne hne.symm]
    · rw [dite_eq_right_of_eq_false (eq_false hm), LinearMap.zero_apply]
      by_cases hβ : β ∈ verticalTangentRoots P b J v
      · rw [loopModeToVerticalLaurent_single_of_mem P b J v μ ⟨(β, k), hβk⟩ hβ r]
        by_cases hk : k = m
        · subst hk
          have hne : (⟨β, hβ⟩ : verticalTangentRoots P b J v) ≠ α := fun h ↦
            hm (congrArg Subtype.val h ▸ hβk)
          simp [hne]
        · simp [hk]
      · rw [loopModeToVerticalLaurent_single_of_notMem P b J v μ ⟨(β, k), hβk⟩ hβ r,
          Finsupp.zero_apply, Finsupp.zero_apply]
  have hev := LinearMap.congr_fun hlin w
  by_cases hm : m < P.corootIntPair α.1 μ <;>
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, hm, ↓reduceDIte,
      LinearMap.zero_apply] using hev

section TangentExt
variable {V₂ : Type*} [AddCommGroup V₂] [Module R V₂]

/-- Off-diagonal Laurent extension map `V₂ →ₗ[R] (verticalTangentRoots P b J v →₀ R)[z, z⁻¹]`
induced by a tangent differential `Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)`. -/
noncomputable def clutchingTangentExt (Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)) :
    V₂ →ₗ[R] AlgebraicGeometry.LaurentBundle.LaurentModule (verticalTangentRoots P b J v →₀ R) :=
  (loopModeToVerticalLaurent P b J v μ).comp Df

lemma clutchingTangentExt_def (Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)) :
    clutchingTangentExt P b J v μ Df = (loopModeToVerticalLaurent P b J v μ).comp Df := rfl

@[simp, grind =] lemma clutchingTangentExt_apply (Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R))
    (ζ : V₂) (m : ℤ) (α : verticalTangentRoots P b J v) :
    clutchingTangentExt P b J v μ Df ζ m α =
      if hm : m < P.corootIntPair α.1 μ then Df ζ ⟨(α.1, m), hm⟩ else 0 :=
  loopModeToVerticalLaurent_apply P b J v μ (Df ζ) m α

@[simp] lemma clutchingTangentExt_zero :
    clutchingTangentExt P b J v μ (0 : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)) = 0 := by
  ext ζ m α; simp

/-- Every nonzero Laurent coefficient `(m, α)` of `clutchingTangentExt P b J v μ Df ζ` satisfies
`m < verticalTangentWeight P b J v μ α`. -/
theorem clutchingTangentExt_deg_lt (Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)) (ζ : V₂) (m : ℤ)
    (α : verticalTangentRoots P b J v) (hne : clutchingTangentExt P b J v μ Df ζ m α ≠ 0) :
    m < verticalTangentWeight P b J v μ α := by
  rw [clutchingTangentExt_apply] at hne
  by_contra hnot; exact hne (dite_eq_right_of_eq_false (eq_false hnot))

/-- When `kOrbitModeSubmodule R P μ ≤ LinearMap.range Df`, the truncated obstruction evaluation map
`truncatedEval (verticalTangentWeight P b J v μ) (clutchingTangentExt P b J v μ Df)` is
surjective. -/
theorem surjective_truncatedEval_of_kOrbit_le_range {Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)}
    (hrange : kOrbitModeSubmodule R P μ ≤ LinearMap.range Df) :
    Function.Surjective
      (AlgebraicGeometry.LaurentBundle.truncatedEval
        (verticalTangentWeight P b J v μ) (clutchingTangentExt P b J v μ Df)) := by
  classical
  intro w
  let embed :
      AlgebraicGeometry.LaurentBundle.LaurentObstructionIdx (verticalTangentWeight P b J v μ) →
        LoopQuotientMode P μ := fun idx ↦ ⟨(idx.1.1.1, idx.1.2), idx.2.2⟩
  have hembed : Function.Injective embed := by
    rintro ⟨⟨⟨α₁, _⟩, m₁⟩, _⟩ ⟨⟨⟨α₂, _⟩, m₂⟩, _⟩ h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p : LoopQuotientMode P μ ↦ p.1.1) h))
      (congrArg (fun p : LoopQuotientMode P μ ↦ p.1.2) h))
  let u : LoopQuotientMode P μ →₀ R := Finsupp.mapDomain embed w
  have hu_mem : u ∈ kOrbitModeSubmodule R P μ := by
    rw [mem_kOrbitModeSubmodule_iff]; intro p hp
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp); exact idx.2.1
  obtain ⟨ζ, hζ⟩ := hrange hu_mem
  refine ⟨ζ, ?_⟩; ext j
  have hj2 : j.1.2 < P.corootIntPair j.1.1.1 μ := j.2.2
  rw [AlgebraicGeometry.LaurentBundle.truncatedEval_apply, clutchingTangentExt_apply,
    dite_eq_left_of_eq_true (eq_true hj2), hζ]
  exact Finsupp.mapDomain_apply_of_injective hembed w j

/-- Algebraic core of tangent-obstruction vanishing: if `kOrbitModeSubmodule R P μ ≤ range Df`,
then $H^1$ of the upper-triangular clutching tangent extension vanishes. -/
theorem subsingleton_laurentH1_of_kOrbit_le_range {Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)}
    (hrange : kOrbitModeSubmodule R P μ ≤ LinearMap.range Df) :
    Subsingleton
      (AlgebraicGeometry.LaurentBundle.laurentH1
        (AlgebraicGeometry.LaurentBundle.upperTriangularTransition
          (verticalTangentWeight P b J v μ) (clutchingTangentExt P b J v μ Df))) :=
  AlgebraicGeometry.LaurentBundle.subsingleton_laurentH1_upperTriangularTransition
    (surjective_truncatedEval_of_kOrbit_le_range P b J v μ hrange)

/-- The image of global sections `H^0` of the upper-triangular clutching tangent extension in `V₂`
equals the kernel of `truncatedEval`. -/
theorem range_h0ToBase_clutchingTangentExt_eq_ker (Df : V₂ →ₗ[R] (LoopQuotientMode P μ →₀ R)) :
    LinearMap.range
        (AlgebraicGeometry.LaurentBundle.h0ToBase
          (verticalTangentWeight P b J v μ) (clutchingTangentExt P b J v μ Df)) =
      LinearMap.ker
        (AlgebraicGeometry.LaurentBundle.truncatedEval
          (verticalTangentWeight P b J v μ) (clutchingTangentExt P b J v μ Df)) :=
  AlgebraicGeometry.LaurentBundle.range_h0ToBase_eq_ker_truncatedEval
    (clutchingTangentExt_deg_lt P b J v μ Df)

end TangentExt

/-- Canonical off-diagonal Laurent extension induced by `(kOrbitModeSubmodule R P μ).subtype`. -/
noncomputable def kOrbitExtension :
    kOrbitModeSubmodule R P μ →ₗ[R]
      AlgebraicGeometry.LaurentBundle.LaurentModule (verticalTangentRoots P b J v →₀ R) :=
  clutchingTangentExt P b J v μ (kOrbitModeSubmodule R P μ).subtype

lemma kOrbitExtension_def :
    kOrbitExtension P b J v μ =
      clutchingTangentExt P b J v μ (kOrbitModeSubmodule R P μ).subtype := rfl

/-- First cohomology vanishes for the canonical $\mathcal{K}$-orbit clutching tangent extension. -/
theorem subsingleton_laurentH1_kOrbitExtension :
    Subsingleton
      (AlgebraicGeometry.LaurentBundle.laurentH1
        (AlgebraicGeometry.LaurentBundle.upperTriangularTransition
          (verticalTangentWeight P b J v μ) (kOrbitExtension P b J v μ))) :=
  subsingleton_laurentH1_of_kOrbit_le_range P b J v μ (by rw [Submodule.range_subtype])

end LoopGroupVanishing

end Base

/-! ### 6. Bridge to `parabolicDegreeDefect` and Concrete `A₂` Witnesses -/

namespace AffineCoxeter

section CorootIntPairBridge
variable {ι R M N : Type*} [Field R] [LinearOrder R] [FloorRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- Compatibility between `corootIntPair` and `intRootEval` on Weyl translates `w(λ)`. -/
theorem corootIntPair_coweightAct_eq_intRootEval (w : P.weylGroup) (lam : P.corootSpan ℤ)
    (α : ι) :
    P.corootIntPair α ⟨P.coweightAct w lam.1, P.coweightAct_mem_corootSpan w lam.2⟩ =
      intRootEval P w lam α := by
  apply Int.cast_injective (α := R); rw [intCast_corootIntPair, intCast_intRootEval]

end CorootIntPairBridge

section ParabolicDegreeBridge
variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Exact bridge between `verticalTangentFirstChern` and `parabolicDegreeDefect`: for any parabolic
coweight `b_J`, `ℓ(w t_λ) + ℓ(v) + c₁(u_{w(λ), v}^* T^v) = parabolicDegreeDefect P b b_J w v λ`. -/
theorem verticalTangentFirstChern_eq_parabolicDegreeDefect
    {J : Set b.support} {b_J : N} (hbJ : b.IsParabolicCoweight J b_J)
    (w : P.weylGroup) (v : b.ParabolicCosetRep J) (lam : P.corootSpan ℤ) :
    ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) +
        ((TauCeti.weylCoxeterSystem P b).length v.1 : ℤ) +
        Base.verticalTangentFirstChern P b J v
          ⟨P.coweightAct w lam.1, P.coweightAct_mem_corootSpan w lam.2⟩ =
      parabolicDegreeDefect P b b_J w v.1 lam := by
  classical
  rw [Base.verticalTangentFirstChern_def, parabolicDegreeDefect_def, ← sub_eq_add_neg]; congr 1
  have hfin : Base.verticalTangentRoots P b J v =
      (Finset.univ.filter fun α : ι ↦ P.root' α (P.coweightAct v.1 b_J) < 0) := by
    ext α
    have hset := Set.ext_iff.mp (Base.verticalTangentRoots_eq_negEvalSet b v hbJ) α
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] using hset
  rw [hfin]
  exact Finset.sum_congr rfl fun α _ ↦ corootIntPair_coweightAct_eq_intRootEval P w lam α

end ParabolicDegreeBridge

section ParabolicDegreeBridgeZero
variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Vanishing equivalence for `ℓ(w t_λ) + ℓ(v) + c₁(u_{w(λ), v}^* T^v)` at `w t_λ ∈ W_af⁻`. -/
theorem verticalTangentFirstChern_sum_eq_zero_iff
    {J : Set b.support} {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (v : b.ParabolicCosetRep J) :
    ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) +
        ((TauCeti.weylCoxeterSystem P b).length v.1 : ℤ) +
        Base.verticalTangentFirstChern P b J v
          ⟨P.coweightAct w lam.1, P.coweightAct_mem_corootSpan w lam.2⟩ = 0 ↔
      w⁻¹ * v.1 ∈ (TauCeti.weylCoxeterSystem P b).parabolic J ∧ b.IsParabolicAffine J w lam := by
  let hfin : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b_J, hbJ⟩ := Base.exists_isParabolicCoweight b J
  rw [verticalTangentFirstChern_eq_parabolicDegreeDefect P b hbJ w v lam]
  exact parabolicDegreeDefect_eq_zero_iff P b hu v.2 hbJ

end ParabolicDegreeBridgeZero

section Witnesses
open AlgebraicGeometry.LaurentBundle TauCeti

/-- Concrete `DynkinType.A 2` non-vacuity and sharpness witness for `verticalTangentBundle`,
`sectionClassOfTInvariant`, `subsingleton_laurentH1_kOrbitExtension`, `Df = 0` sharpness, and the
bridge to `parabolicDegreeDefect`. -/
theorem a2_clutchingFibration_tangent_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let e := (DynkinType.A 2).simpleSupportEquiv ht
    let α₀ : b.support := e ⟨0, by decide⟩
    let α₁ : b.support := e ⟨1, by decide⟩
    let J₀ : Set b.support := {α₀}
    let v : b.ParabolicCosetRep J₀ := 1
    let μ : P.corootSpan ℤ := -P.corootSpanMem ℤ α₁.1
    let w := weylGroup.ofIdx P α₀.1
    let hθ_mem : P.coroot α₀.1 + P.coroot α₁.1 ∈ P.corootSpan ℤ :=
      add_mem (subset_span (mem_range_self α₀.1)) (subset_span (mem_range_self α₁.1))
    let lam : P.corootSpan ℤ := ⟨-(P.coroot α₀.1 + P.coroot α₁.1), neg_mem hθ_mem⟩
    (∃ hmem : P.reflectionPerm α₁.1 α₁.1 ∈ Base.verticalTangentRoots P b J₀ v,
      Base.verticalTangentWeight P b J₀ v μ ⟨P.reflectionPerm α₁.1 α₁.1, hmem⟩ = 2) ∧
      0 < Module.finrank ℚ (laurentH1 (Base.verticalTangentBundle P b J₀ v μ)) ∧
      Subsingleton (laurentH1 (upperTriangularTransition
        (Base.verticalTangentWeight P b J₀ v μ) (Base.kOrbitExtension P b J₀ v μ))) ∧
      Nontrivial (laurentH1 (upperTriangularTransition
        (Base.verticalTangentWeight P b J₀ v μ)
        (Base.clutchingTangentExt P b J₀ v μ (0 : ℚ →ₗ[ℚ] (LoopQuotientMode P μ →₀ ℚ))))) ∧
      b.sectionClassOfTInvariant J₀ v μ ≠ 0 ∧
      ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) +
        ((weylCoxeterSystem P b).length v.1 : ℤ) +
        Base.verticalTangentFirstChern P b J₀ v
          ⟨P.coweightAct w lam.1, P.coweightAct_mem_corootSpan w lam.2⟩ = 0 := by
  have ht : (DynkinType.A 2).Valid := by decide
  let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
  let P := (DynkinType.A 2).rationalRootSystem ht
  let b := (DynkinType.A 2).rationalBase ht
  let e := (DynkinType.A 2).simpleSupportEquiv ht
  let α₀ : b.support := e ⟨0, by decide⟩
  let α₁ : b.support := e ⟨1, by decide⟩
  let J₀ : Set b.support := {α₀}
  let v : b.ParabolicCosetRep J₀ := 1
  let μ : P.corootSpan ℤ := -P.corootSpanMem ℤ α₁.1
  let w := weylGroup.ofIdx P α₀.1
  have hθ_mem : P.coroot α₀.1 + P.coroot α₁.1 ∈ P.corootSpan ℤ :=
    add_mem (subset_span (mem_range_self α₀.1)) (subset_span (mem_range_self α₁.1))
  let lam : P.corootSpan ℤ := ⟨-(P.coroot α₀.1 + P.coroot α₁.1), neg_mem hθ_mem⟩
  have hα₁_notMem : α₁ ∉ J₀ := by
    rw [mem_singleton_iff]; intro heq; exact absurd (e.injective heq) (by decide)
  have hmem : P.reflectionPerm α₁.1 α₁.1 ∈ Base.verticalTangentRoots P b J₀ v := by
    rw [Base.mem_verticalTangentRoots_iff]
    have hnn : P.reflectionPerm (P.reflectionPerm α₁.1 α₁.1) (P.reflectionPerm α₁.1 α₁.1) = α₁.1 :=
      P.root.injective (by
        rw [P.root_reflectionPerm, P.reflection_apply_self, P.root_reflectionPerm,
          P.reflection_apply_self, neg_neg])
    have hv1 : v.1 = 1 := rfl
    rw [hv1, inv_one, map_one, Equiv.Perm.one_apply, hnn]
    exact b.mem_unipotentRadicalRoots_of_notMem hα₁_notMem
  have hwt : Base.verticalTangentWeight P b J₀ v μ ⟨P.reflectionPerm α₁.1 α₁.1, hmem⟩ = 2 := by
    rw [Base.verticalTangentWeight_apply]
    change P.corootIntPair (P.reflectionPerm α₁.1 α₁.1) (-P.corootSpanMem ℤ α₁.1) = 2
    rw [P.corootIntPair_neg_coroot, P.corootIntPair_reflectionPerm_self, neg_neg,
      P.corootIntPair_corootSpanMem]
    apply Int.cast_injective (α := ℚ)
    change algebraMap ℤ ℚ (P.pairingIn ℤ α₁.1 α₁.1) = 2
    rw [P.algebraMap_pairingIn ℤ α₁.1 α₁.1, P.pairing_same]
  refine ⟨⟨hmem, hwt⟩, ?_, Base.subsingleton_laurentH1_kOrbitExtension P b J₀ v μ, ?_, ?_, ?_⟩
  · rw [Base.finrank_laurentH1_verticalTangentBundle]
    exact Fintype.card_pos_iff.mpr
      ⟨⟨(⟨P.reflectionPerm α₁.1 α₁.1, hmem⟩, 1),
        ⟨Int.zero_lt_one, lt_of_lt_of_eq (by norm_num) hwt.symm⟩⟩⟩
  · rw [Base.clutchingTangentExt_zero]
    exact nontrivial_laurentH1_upperTriangularTransition_zero
      ⟨⟨P.reflectionPerm α₁.1 α₁.1, hmem⟩, le_of_eq hwt.symm⟩
  · intro h0; have hv1 : v.1 = 1 := rfl; rw [Base.sectionClassOfTInvariant_def] at h0
    have hμ_eq : (⟨P.coweightAct v.1⁻¹ μ.1, P.coweightAct_mem_corootSpan v.1⁻¹ μ.2⟩ :
        P.corootSpan ℤ) = -P.corootSpanMem ℤ α₁.1 := by
      apply Subtype.ext
      change P.coweightAct v.1⁻¹ μ.1 = (-P.corootSpanMem ℤ α₁.1 : P.corootSpan ℤ).1
      rw [hv1, inv_one, P.coweightAct_one_apply]
    rw [hμ_eq, map_neg, neg_eq_zero] at h0
    exact b.corootQuotientMk_coroot_ne_zero_of_notMem hα₁_notMem h0
  · have hbJ : b.IsParabolicCoweight J₀ (P.coroot α₀.1 + 2 • P.coroot α₁.1) :=
      a2_parabolicAffine_grassmannian_witness.2.2.2.2.2.1
    rw [verticalTangentFirstChern_eq_parabolicDegreeDefect P b hbJ w v lam]
    exact a2_alcoveFloorSum_dimensionZero_witness.2.1
end Witnesses
end AffineCoxeter
end RootPairing
