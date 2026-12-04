module

public import PaperLib.AlgebraicGeometry.BridgelandStability.Tilting
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Perversity
public import PaperLib.AlgebraicGeometry.PerverseSheaves.TruncationCompatibility
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.IntermediateExtension

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Tensor
import TauCeti.Algebra.Homology.Semisimple

/-!
# Deligne Single-Step and Iterated Truncation Formulas and Monoidal Pairings

This module develops the Deligne truncation calculus for intermediate extensions across
triangulated recollements and stratified recollement towers, together with the perversity
step-bound condition `(*)`, lax-monoidal truncated pushforward pairings, and authentic
derived-category witnesses over `ℚ`:

* **Perversity step-bound condition `(*)` (`Topology.HasDeligneStepBound`)**:
  A perversity profile `q : ℕ → ℤ` satisfies `Topology.HasDeligneStepBound q` if every step
  `q n - q (n + 1)` lies in `[0, 2]` (equivalently in `({0, 1, 2} : Set ℤ)`). We establish
  antitonicity, multi-step difference bounds `0 ≤ q m - q n ≤ 2 * (n - m)` for `m ≤ n`, closure
  under additive shifts, duality invariance `HasDeligneStepBound (fun n ↦ -(2 * n) - q n) ↔
  HasDeligneStepBound q`, closure on constant functions, `-id`, `-2 * id` (top perversity),
  `algMiddlePerversity`, `lowerMiddlePerversity`, and `upperMiddlePerversity`, specialization
  monotonicity along `ℕ`-valued antitone dimension functions, and sharpness counterexamples
  `fun n ↦ -3 * (n : ℤ)` and `fun n ↦ (n : ℤ)`.
* **Single-step Deligne truncation formula (BBDG Proposition 1.4.23)**:
  Across a triangulated `R : Recollement D_Z D_X D_U` equipped with `(t_Z, t_U)`, glued
  `$t$`-structure `t_X := R.gluedTStructure t_Z t_U`, auxiliary ordinary `$t$`-structures
  `(t_ord, t_U_ord)` for which `R.jStar` is `$t$`-exact, and cutoff `c : ℤ`, if `R.iStar` maps
  `t_ord^{≤ c - 1}` into `t_Z^{≤ -1}` and `R.iShriek` maps `t_ord^{≥ c}` into `t_Z^{≥ 0}` (in
  particular into `t_Z^{≥ 2}`), then for every `F : t_U.heart.FullSubcategory` with
  `t_U_ord.IsLE F.obj (c - 1)`, the truncated pushforward
  `(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)` belongs to `t_X.heart`, satisfies
  `R.HasICStalkCostalkBounds t_Z t_U`, and is canonically and naturally isomorphic to
  `((R.intermediateExtension t_Z t_U).obj F).obj` (giving natural isomorphisms
  `truncLEJLowerStarHeartFunctorIso` in `t_X.heart.FullSubcategory` and
  `truncLEJLowerStarFunctorIsoIntermediateExtension` in `D_X`).
* **Iterated Deligne truncation formula along a stratified recollement tower (`formuleSale`,
  BBDG Proposition 2.1.11 / Ruimy–Tubach Proposition 5.14)**:
  We package an inductive `k`-step chain of triangulated recollements (`StratifiedRecollementTower`)
  and prove by induction on `k` that when each step satisfies the Deligne truncation hypotheses
  (`StratifiedRecollementTower.HasDeligneStepHypotheses`), the `k`-fold iterated ordinary truncated
  pushforward `(τ^{≤ c_0 - 1} j_{1 *}) ∘ ⋯ ∘ (τ^{≤ c_{k-1} - 1} j_{k *})` is canonically naturally
  isomorphic to the composite intermediate extension functor followed by `heart.ι`.
* **Lax-monoidal truncated pushforward pairing (Ruimy–Tubach Corollary 5.15)**:
  In a monoidal pretriangulated category `(D, ⊗, 𝟙_ D)` whose `$t$`-structure `t` satisfies
  subadditivity `t.IsLE X m → t.IsLE Y n → t.IsLE (X ⊗ Y) (m + n)`, we construct the unique,
  bifunctorially natural morphisms `t.truncLETensorMap` (into `m + n`) and `t.truncLETensorMapOfLE`
  (into any `p ≥ m + n`), extend them across any lax monoidal pushforward `J : U ⥤ D`
  (`t.truncLELaxPushforwardPairing`), and iterate along a `k`-step lax-monoidal pushforward tower
  (`LaxMonoidalTruncTower`), specializing directly to the perverse cutoffs
  `(q_i - 1, r_i - 1, q_i + r_i - 1)` via `(q_i - 1) + (r_i - 1) ≤ q_i + r_i - 1`.
* **Authentic `[Nontrivial]` derived-category witnesses over `ℚ`**:
  Concrete witnesses on `Recollement.prod (DerivedCategory (ModuleCat.{0} ℚ))
  (DerivedCategory (ModuleCat.{0} ℚ))` and the localized derived tensor product over `ℚ` verifying
  both the single-step Deligne truncation isomorphism on `ℚ[0]` and non-vanishing of
  `truncLETensorMap` on `ℚ[0] ⊗^L ℚ[0]`.

## Main declarations

* `Topology.HasDeligneStepBound`, `Topology.hasDeligneStepBound_def`,
  `Topology.hasDeligneStepBound_iff`, `Topology.hasDeligneStepBound_iff_mem`,
  `Topology.antitone_of_hasDeligneStepBound`, `Topology.sub_bounds_of_hasDeligneStepBound`,
  `Topology.hasDeligneStepBound_dual_iff`, `Topology.hasDeligneStepBound_const`,
  `Topology.hasDeligneStepBound_zero`, `Topology.hasDeligneStepBound_neg_natCast`,
  `Topology.hasDeligneStepBound_topPerversity`,
  `Topology.hasDeligneStepBound_algMiddlePerversity_natCast`,
  `Topology.hasDeligneStepBound_lowerMiddlePerversity_natCast`,
  `Topology.hasDeligneStepBound_upperMiddlePerversity_natCast`,
  `Topology.IsSpecializationAntitone.isComplementaryPerversity_of_hasDeligneStepBound`,
  `Topology.not_hasDeligneStepBound_neg_three_mul`, `Topology.not_hasDeligneStepBound_natCast`.
* `CategoryTheory.Triangulated.Recollement.jStarHeart_map_injective_of_isLE_iStar_neg_one`,
  `CategoryTheory.Triangulated.Recollement.isIso_jStar_map_truncLEι_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.isGE_iShriek_truncLE_jLowerStar_of_ge_zero`,
  `CategoryTheory.Triangulated.Recollement.isGE_iShriek_truncLE_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.mem_heart_truncLE_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarHeartObj`,
  `CategoryTheory.Triangulated.Recollement.hasICStalkCostalkBounds_truncLE_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.jStarHeartTruncLEJLowerStarIso`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarHeartIsoIntermediateExtension`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarIsoIntermediateExtension`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarHeartFunctor`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarHeartFunctorIso`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarFunctorIsoIntermediateExtension`,
  `CategoryTheory.Triangulated.Recollement.truncLEJLowerStarFunctorIsoOfGeTwo`.
* `CategoryTheory.Triangulated.StratifiedRecollementTower`,
  `CategoryTheory.Triangulated.StratifiedRecollementTower.gluedTStructure`,
  `CategoryTheory.Triangulated.StratifiedRecollementTower.iteratedIntermediateExtension`,
  `CategoryTheory.Triangulated.StratifiedRecollementTower.iteratedTruncatedPushforward`,
  `CategoryTheory.Triangulated.StratifiedRecollementTower.HasDeligneStepHypotheses`,
  `CategoryTheory.Triangulated.StratifiedRecollementTower.iteratedTruncatedPushforwardIso`.
* `CategoryTheory.Triangulated.TStructure.truncLETensorMap`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMap_ι`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMap_eq_of_comp_ι`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMap_naturality`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMapOfLE`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMapOfLE_ι`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMapOfLE_eq_of_comp_ι`,
  `CategoryTheory.Triangulated.TStructure.truncLETensorMapOfLE_naturality`,
  `CategoryTheory.Triangulated.TStructure.truncLELaxPushforwardPairing`,
  `CategoryTheory.Triangulated.TStructure.truncLELaxPushforwardPairing_ι`,
  `CategoryTheory.Triangulated.TStructure.truncLELaxPushforwardPairing_naturality`,
  `CategoryTheory.Triangulated.LaxMonoidalTruncTower`,
  `CategoryTheory.Triangulated.LaxMonoidalTruncTower.iteratedTruncPushforward`,
  `CategoryTheory.Triangulated.LaxMonoidalTruncTower.iteratedPairing`,
  `CategoryTheory.Triangulated.LaxMonoidalTruncTower.iteratedPairing_naturality`,
  `CategoryTheory.Triangulated.LaxMonoidalTruncTower.perverseIteratedPairing`.
* `CategoryTheory.Triangulated.Recollement.rat_prod_deligne_truncation_witness`,
  `CategoryTheory.Triangulated.TStructure.rat_derived_truncLETensorMap_nonzero_witness`.
-/

@[expose] public section

universe v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive
  MonoidalCategory Topology

/-! ### 1. Perversity step-bound condition `(*)` -/

namespace Topology

section DeligneStepBound

/-- A perversity profile `q : ℕ → ℤ` satisfies the **Deligne step-bound condition `(*)`**
(BBDG 2.1.1 / 2.1.11, Ruimy–Tubach §5.4) if for every `n : ℕ`, the consecutive step difference
`q n - q (n + 1)` lies between `0` and `2` inclusive (`q n - q (n + 1) ∈ {0, 1, 2}`). -/
def HasDeligneStepBound (q : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 ≤ q n - q (n + 1) ∧ q n - q (n + 1) ≤ 2

/-- Unfolded definition of `Topology.HasDeligneStepBound`. -/
theorem hasDeligneStepBound_def (q : ℕ → ℤ) :
    HasDeligneStepBound q = ∀ n : ℕ, 0 ≤ q n - q (n + 1) ∧ q n - q (n + 1) ≤ 2 := rfl

/-- Characterization of `Topology.HasDeligneStepBound q` via step inequalities `0 ≤ q n - q (n + 1)`
and `q n - q (n + 1) ≤ 2`. -/
@[grind =]
theorem hasDeligneStepBound_iff {q : ℕ → ℤ} :
    HasDeligneStepBound q ↔ ∀ n : ℕ, 0 ≤ q n - q (n + 1) ∧ q n - q (n + 1) ≤ 2 := Iff.rfl

/-- Equivalent finite-set formulation of `Topology.HasDeligneStepBound`: every step
`q n - q (n + 1)` belongs to `({0, 1, 2} : Set ℤ)`. -/
theorem hasDeligneStepBound_iff_mem {q : ℕ → ℤ} :
    HasDeligneStepBound q ↔ ∀ n : ℕ, q n - q (n + 1) ∈ ({0, 1, 2} : Set ℤ) := by
  rw [hasDeligneStepBound_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Every perversity profile satisfying `HasDeligneStepBound` is antitone (`m ≤ n → q n ≤ q m`). -/
theorem antitone_of_hasDeligneStepBound {q : ℕ → ℤ} (hq : HasDeligneStepBound q) : Antitone q :=
  antitone_nat_of_succ_le fun n ↦ by
    have := (hasDeligneStepBound_iff.mp hq) n
    omega

/-- Multi-step difference bounds: if `HasDeligneStepBound q` holds and `m ≤ n`, then
`0 ≤ q m - q n` and `q m - q n ≤ 2 * ((n : ℤ) - (m : ℤ))`. -/
theorem sub_bounds_of_hasDeligneStepBound {q : ℕ → ℤ} (hq : HasDeligneStepBound q)
    {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ q m - q n ∧ q m - q n ≤ 2 * ((n : ℤ) - (m : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (hasDeligneStepBound_iff.mp hq) (m + k)
    have hih := ih (Nat.le_add_right m k)
    have hcast : ((m + (k + 1) : ℕ) : ℤ) = (m + k : ℕ) + 1 := by push_cast; ring
    rw [hcast]
    have h1 : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1
    rw [h1]
    omega

/-- Adding a constant integer on the right preserves `HasDeligneStepBound`. -/
@[simp]
theorem hasDeligneStepBound_add_const_iff {q : ℕ → ℤ} (c : ℤ) :
    HasDeligneStepBound (fun n ↦ q n + c) ↔ HasDeligneStepBound q := by
  simp only [hasDeligneStepBound_iff, add_sub_add_right_eq_sub]

/-- Adding a constant integer on the left preserves `HasDeligneStepBound`. -/
@[simp]
theorem hasDeligneStepBound_const_add_iff {q : ℕ → ℤ} (c : ℤ) :
    HasDeligneStepBound (fun n ↦ c + q n) ↔ HasDeligneStepBound q := by
  simp only [hasDeligneStepBound_iff, add_sub_add_left_eq_sub]

/-- Complementary duality `q^*(n) = -(2n) - q(n)` preserves `HasDeligneStepBound`. -/
@[simp]
theorem hasDeligneStepBound_dual_iff {q : ℕ → ℤ} :
    HasDeligneStepBound (fun n : ℕ ↦ -(2 * (n : ℤ)) - q n) ↔ HasDeligneStepBound q := by
  rw [hasDeligneStepBound_iff, hasDeligneStepBound_iff]
  refine forall_congr' fun n ↦ ?_
  push_cast
  omega

/-- Constant integer profiles satisfy `HasDeligneStepBound` (step `0`). -/
theorem hasDeligneStepBound_const (c : ℤ) : HasDeligneStepBound (Function.const ℕ c) := by
  rw [hasDeligneStepBound_iff]
  intro n
  simp

/-- The zero profile `0 : ℕ → ℤ` satisfies `HasDeligneStepBound`. -/
theorem hasDeligneStepBound_zero : HasDeligneStepBound (0 : ℕ → ℤ) := by
  rw [hasDeligneStepBound_iff]
  intro n
  simp

/-- The self-dual algebraic middle profile `n ↦ -(n : ℤ)` (`-id`) satisfies `HasDeligneStepBound`
(step `1`). -/
theorem hasDeligneStepBound_neg_natCast : HasDeligneStepBound (fun n : ℕ ↦ -(n : ℤ)) := by
  rw [hasDeligneStepBound_iff]
  intro n
  push_cast
  omega

/-- The top perversity profile `n ↦ -2 * (n : ℤ)` (`-2 * id`) satisfies `HasDeligneStepBound`
(step `2`). -/
theorem hasDeligneStepBound_topPerversity : HasDeligneStepBound (fun n : ℕ ↦ -2 * (n : ℤ)) := by
  rw [hasDeligneStepBound_iff]
  intro n
  push_cast
  omega

/-- `Topology.algMiddlePerversity` applied to `(Nat.cast : ℕ → ℤ)` satisfies
`HasDeligneStepBound`. -/
theorem hasDeligneStepBound_algMiddlePerversity_natCast :
    HasDeligneStepBound (algMiddlePerversity (fun n : ℕ ↦ (n : ℤ))) := by
  rw [hasDeligneStepBound_iff]
  intro n
  simp only [algMiddlePerversity_apply]
  push_cast
  omega

/-- `Topology.lowerMiddlePerversity` applied to `(Nat.cast : ℕ → ℤ)` (`n ↦ ⌊-(n : ℤ) / 2⌋`)
satisfies `HasDeligneStepBound` (alternating steps `1` and `0`). -/
theorem hasDeligneStepBound_lowerMiddlePerversity_natCast :
    HasDeligneStepBound (lowerMiddlePerversity (fun n : ℕ ↦ (n : ℤ))) := by
  rw [hasDeligneStepBound_iff]
  intro n
  simp only [lowerMiddlePerversity_apply, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : ℤ) ≤ 2)]
  push_cast
  omega

/-- `Topology.upperMiddlePerversity` applied to `(Nat.cast : ℕ → ℤ)` (`n ↦ -⌊(n : ℤ) / 2⌋`)
satisfies `HasDeligneStepBound` (alternating steps `0` and `1`). -/
theorem hasDeligneStepBound_upperMiddlePerversity_natCast :
    HasDeligneStepBound (upperMiddlePerversity (fun n : ℕ ↦ (n : ℤ))) := by
  rw [hasDeligneStepBound_iff]
  intro n
  simp only [upperMiddlePerversity_apply, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : ℤ) ≤ 2)]
  push_cast
  omega

/-- Truncated integer half-profile `n ↦ -((n : ℤ) / 2)` satisfies `HasDeligneStepBound`. -/
theorem hasDeligneStepBound_neg_ediv_two :
    HasDeligneStepBound (fun n : ℕ ↦ -((n : ℤ) / 2)) := by
  rw [hasDeligneStepBound_iff]
  intro n
  push_cast
  omega

/-- Sum closure: if `q` and `r` have consecutive steps in `[0, 1]`, then `q + r` satisfies
`HasDeligneStepBound`. -/
theorem hasDeligneStepBound_add_of_step_le_one {q r : ℕ → ℤ}
    (hq : ∀ n : ℕ, 0 ≤ q n - q (n + 1) ∧ q n - q (n + 1) ≤ 1)
    (hr : ∀ n : ℕ, 0 ≤ r n - r (n + 1) ∧ r n - r (n + 1) ≤ 1) :
    HasDeligneStepBound (q + r) := by
  rw [hasDeligneStepBound_iff]
  intro n
  have hqn := hq n
  have hrn := hr n
  simp only [Pi.add_apply]
  omega

/-- Composing a `HasDeligneStepBound` profile `q : ℕ → ℤ` with an antitone `ℕ`-valued dimension
function `δ : S → ℕ` produces a complementary perversity relative to `fun s ↦ 2 * (δ s : ℤ)`. -/
theorem IsSpecializationAntitone.isComplementaryPerversity_of_hasDeligneStepBound
    {S : Type*} [TopologicalSpace S] {δ : S → ℕ}
    (hδ : IsSpecializationAntitone (fun s ↦ (δ s : ℤ)))
    {q : ℕ → ℤ} (hq : HasDeligneStepBound q) :
    IsComplementaryPerversity (fun s ↦ 2 * (δ s : ℤ)) (fun s ↦ q (δ s)) := by
  rw [isComplementaryPerversity_iff]
  intro x y hxy
  have hle_int : (δ y : ℤ) ≤ (δ x : ℤ) := isSpecializationAntitone_iff.mp hδ hxy
  have hle : δ y ≤ δ x := Int.ofNat_le.mp hle_int
  have hb := sub_bounds_of_hasDeligneStepBound hq hle
  omega

/-- **Sharpness witness (excessive step `3 > 2`)**: `n ↦ -3 * (n : ℤ)` does *not* satisfy
`HasDeligneStepBound`. -/
theorem not_hasDeligneStepBound_neg_three_mul :
    ¬ HasDeligneStepBound (fun n : ℕ ↦ -3 * (n : ℤ)) := by
  rw [hasDeligneStepBound_iff]
  intro h
  have h0 := (h 0).2
  norm_num at h0

/-- **Sharpness witness (increasing step `-1 < 0`)**: `n ↦ (n : ℤ)` does *not* satisfy
`HasDeligneStepBound`. -/
theorem not_hasDeligneStepBound_natCast :
    ¬ HasDeligneStepBound (fun n : ℕ ↦ (n : ℤ)) := by
  rw [hasDeligneStepBound_iff]
  intro h
  have h0 := (h 0).1
  norm_num at h0

end DeligneStepBound

end Topology


/-! ### 2. Single-step Deligne truncation formula (BBDG Proposition 1.4.23) -/

namespace CategoryTheory.Triangulated.Recollement

section DeligneSingleStep

variable {D_Z : Type u₁} {D_X : Type u₂} {D_U : Type u₃}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  [Category.{v₃} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U)

section FaithfulnessOnStalkBounded

variable (t_Z : TStructure D_Z) (t_U : TStructure D_U)

private lemma exists_iso_iLowerStarHeart_of_isZero_jStarHeart
    [_root_.CategoryTheory.IsTriangulated D_X]
    {K : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hK : IsZero ((R.jStarHeart t_Z t_U).obj K)) :
    ∃ A : t_Z.heart.FullSubcategory, Nonempty (K ≅ (R.iLowerStarHeart t_Z t_U).obj A) := by
  have : IsIso (R.adjIStarILowerStar.unit.app K.obj) :=
    R.isIso_unit_adjIStarILowerStar_of_isZero_jStar (t_U.heart.ι.map_isZero hK)
  obtain ⟨⟨_, hiStar⟩, ⟨_, hiShriek⟩⟩ := (R.mem_heart_gluedTStructure_iff t_Z t_U K.obj).mp K.2
  have : t_Z.IsGE (R.iShriek.obj K.obj) 0 := hiShriek
  have eU : K.obj ≅ R.iLowerStar.obj (R.iStar.obj K.obj) :=
    asIso (R.adjIStarILowerStar.unit.app K.obj)
  have eZ : R.iShriek.obj K.obj ≅ R.iStar.obj K.obj :=
    R.iShriek.mapIso eU ≪≫ (asIso (R.adjILowerStarIShriek.unit.app (R.iStar.obj K.obj))).symm
  exact ⟨⟨R.iStar.obj K.obj, (t_Z.mem_heart_iff _).mpr ⟨hiStar, t_Z.isGE_of_iso eZ 0⟩⟩,
    ⟨(R.gluedTStructure t_Z t_U).heart.isoMk eU⟩⟩

/-- **Faithfulness of `j^*_♡` out of stalk-bounded glued-heart objects**: if `G₁` lies in the glued
heart and satisfies `t_Z.IsLE (R.iStar.obj G₁.obj) (-1)`, then `R.jStarHeart t_Z t_U` is injective
on morphisms `G₁ ⟶ G₂`. -/
theorem jStarHeart_map_injective_of_isLE_iStar_neg_one
    [_root_.CategoryTheory.IsTriangulated D_Z]
    [_root_.CategoryTheory.IsTriangulated D_X]
    [_root_.CategoryTheory.IsTriangulated D_U]
    {G₁ G₂ : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hG₁ : t_Z.IsLE (R.iStar.obj G₁.obj) (-1)) {f₁ f₂ : G₁ ⟶ G₂}
    (hf : (R.jStarHeart t_Z t_U).map f₁ = (R.jStarHeart t_Z t_U).map f₂) :
    f₁ = f₂ := by
  have hhom := (R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U G₁).mp hG₁
  rw [← sub_eq_zero]
  let d : G₁ ⟶ G₂ := f₁ - f₂
  have hZI : IsZero ((R.jStarHeart t_Z t_U).obj (image d)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((R.jStarHeart t_Z t_U).map (factorThruImage d)),
      ← cancel_mono ((R.jStarHeart t_Z t_U).map (image.ι d)), comp_id, comp_zero, zero_comp,
      ← Functor.map_comp, image.fac, Functor.map_sub, hf, sub_self]
  obtain ⟨A, ⟨eI⟩⟩ := exists_iso_iLowerStarHeart_of_isZero_jStarHeart R t_Z t_U hZI
  have hp0 : factorThruImage d = 0 :=
    (cancel_mono eI.hom).mp ((hhom A (factorThruImage d ≫ eI.hom)).trans zero_comp.symm)
  change d = 0
  rw [← image.fac d, hp0, zero_comp]

end FaithfulnessOnStalkBounded

section SingleStepCostalk

variable (t_Z : TStructure D_Z) (t_ord : TStructure D_X) (c : ℤ)

/-- **Sharp costalk bound for ordinary truncated pushforwards**: if `R.iShriek` maps `t_ord^{≥ c}`
into `t_Z^{≥ 0}`, then for every `B : D_U`, `R.iShriek.obj ((t_ord.truncLE (c - 1)).obj
(R.jLowerStar.obj B))` lies in `t_Z^{≥ 1}` via the truncation triangle and `i^! j_* B = 0`. -/
theorem isGE_iShriek_truncLE_jLowerStar_of_ge_zero
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0) (B : D_U) :
    t_Z.IsGE (R.iShriek.obj ((t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj B))) 1 := by
  let JB : D_X := R.jLowerStar.obj B
  have hT : R.iShriek.mapTriangle.obj ((t_ord.triangleLEGE (c - 1) c (by lia)).obj JB) ∈
      distTriang D_Z :=
    R.iShriek.map_distinguished _ (t_ord.triangleLEGE_distinguished (c - 1) c (by lia) JB)
  have hTinv := inv_rot_of_distTriang _ hT
  have hGE_G : t_Z.IsGE (R.iShriek.obj ((t_ord.truncGE c).obj JB)) 0 :=
    hiShriek ((t_ord.truncGE c).obj JB) inferInstance
  have hGE₁ : t_Z.IsGE ((R.iShriek.obj ((t_ord.truncGE c).obj JB))⟦(-1 : ℤ)⟧) 1 :=
    t_Z.isGE_shift _ 0 (-1) 1 (by lia)
  have hGE₃ : t_Z.IsGE (R.iShriek.obj JB) 1 :=
    t_Z.isGE_of_isZero (R.isZero_iShriek_jLowerStar B) 1
  exact t_Z.isGE₂ _ hTinv 1 hGE₁ hGE₃

/-- Costalk bound under the stronger hypothesis `t_ord^{≥ c} ↦ t_Z^{≥ 2}` (which implies
`t_Z^{≥ 0}`). -/
theorem isGE_iShriek_truncLE_jLowerStar
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 2) (B : D_U) :
    t_Z.IsGE (R.iShriek.obj ((t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj B))) 1 :=
  R.isGE_iShriek_truncLE_jLowerStar_of_ge_zero t_Z t_ord c
    (fun X hX ↦
      have := hiShriek X hX
      t_Z.isGE_of_ge _ 0 2 (by lia))
    B

end SingleStepCostalk

section SingleStepOpenIso

variable (t_ord : TStructure D_X) (t_U_ord : TStructure D_U) (c : ℤ)

/-- If `R.jStar` is `$t$`-exact for `(t_ord, t_U_ord)` and `t_U_ord.IsLE B (c - 1)`, then open
restriction carries `(t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj B)` to an isomorphism in
`D_U`. -/
theorem isIso_jStar_map_truncLEι_jLowerStar [R.jStar.TExact t_ord t_U_ord] {B : D_U}
    (hB : t_U_ord.IsLE B (c - 1)) :
    IsIso (R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj B))) := by
  let JB : D_X := R.jLowerStar.obj B
  have : t_U_ord.IsLE B (c - 1) := hB
  have hT : R.jStar.mapTriangle.obj ((t_ord.triangleLEGE (c - 1) c (by lia)).obj JB) ∈
      distTriang D_U :=
    R.jStar.map_distinguished _ (t_ord.triangleLEGE_distinguished (c - 1) c (by lia) JB)
  have hLE₁ : t_U_ord.IsLE (R.jStar.obj ((t_ord.truncLE (c - 1)).obj JB)) (c - 1) :=
    Functor.RightTExact.isLE_obj R.jStar t_ord t_U_ord _ (c - 1)
  have hGE₃ : t_U_ord.IsGE (R.jStar.obj ((t_ord.truncGE c).obj JB)) c :=
    Functor.LeftTExact.isGE_obj R.jStar t_ord t_U_ord _ c
  let ecounit : R.jStar.obj JB ≅ B :=
    asIso (R.adjJStarJLowerStar.counit.app B : R.jStar.obj JB ⟶ B)
  have hLE₂ : t_U_ord.IsLE (R.jStar.obj JB) (c - 1) :=
    t_U_ord.isLE_of_iso ecounit.symm (c - 1)
  have hLE₁_shift : t_U_ord.IsLE ((R.jStar.obj ((t_ord.truncLE (c - 1)).obj JB))⟦(1 : ℤ)⟧)
      (c - 1) := by
    have := t_U_ord.isLE_shift (R.jStar.obj ((t_ord.truncLE (c - 1)).obj JB)) (c - 1) 1 (c - 2)
      (by lia)
    exact t_U_ord.isLE_of_le _ (c - 2) (c - 1) (by lia)
  have hLE₃ : t_U_ord.IsLE (R.jStar.obj ((t_ord.truncGE c).obj JB)) (c - 1) :=
    t_U_ord.isLE₂ _ (rot_of_distTriang _ hT) (c - 1) hLE₂ hLE₁_shift
  have hZ₃ : IsZero (R.jStar.obj ((t_ord.truncGE c).obj JB)) :=
    t_U_ord.isZero _ (c - 1) c (by lia)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp hZ₃

/-- Canonical open-restriction isomorphism
`R.jStar.obj ((t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj B)) ≅ B` induced by
`R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj B)) ≫ counit`. -/
noncomputable def jStarTruncLEJLowerStarIso [R.jStar.TExact t_ord t_U_ord] {B : D_U}
    (hB : t_U_ord.IsLE B (c - 1)) :
    R.jStar.obj ((t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj B)) ≅ B :=
  have := R.isIso_jStar_map_truncLEι_jLowerStar t_ord t_U_ord c hB
  asIso (R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj B))) ≪≫
    asIso (R.adjJStarJLowerStar.counit.app B)

/-- Forward morphism of `R.jStarTruncLEJLowerStarIso`. -/
@[simp, grind =]
lemma jStarTruncLEJLowerStarIso_hom [R.jStar.TExact t_ord t_U_ord] {B : D_U}
    (hB : t_U_ord.IsLE B (c - 1)) :
    (R.jStarTruncLEJLowerStarIso t_ord t_U_ord c hB).hom =
      R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj B)) ≫
        R.adjJStarJLowerStar.counit.app B := rfl

end SingleStepOpenIso

section SingleStepTruncation

variable (t_Z : TStructure D_Z) (t_U : TStructure D_U)
  (t_ord : TStructure D_X) (t_U_ord : TStructure D_U) (c : ℤ)

section GluedHeartObject

variable [_root_.CategoryTheory.IsTriangulated D_X]

/-- **BBDG Proposition 1.4.23 (heart membership)**: under `$t$`-exactness of `R.jStar` for
`(t_ord, t_U_ord)`, stalk bound `t_ord^{≤ c - 1} ↦ t_Z^{≤ -1}`, costalk bound
`t_ord^{≥ c} ↦ t_Z^{≥ 0}`, and `t_U_ord.IsLE F.obj (c - 1)` for `F` in `t_U.heart`, the truncated
pushforward `(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)` lies in the glued heart
`(R.gluedTStructure t_Z t_U).heart`. -/
theorem mem_heart_truncLE_jLowerStar [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (R.gluedTStructure t_Z t_U).heart
      ((t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)) := by
  let L : D_X := (t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)
  let eU : R.jStar.obj L ≅ F.obj := R.jStarTruncLEJLowerStarIso t_ord t_U_ord c hF_ord
  obtain ⟨hF_le, hF_ge⟩ := (t_U.mem_heart_iff F.obj).mp F.2
  have hU_le : t_U.IsLE (R.jStar.obj L) 0 := t_U.isLE_of_iso eU.symm 0
  have hU_ge : t_U.IsGE (R.jStar.obj L) 0 := t_U.isGE_of_iso eU.symm 0
  have hZ_le_neg : t_Z.IsLE (R.iStar.obj L) (-1) := hiStar L inferInstance
  have hZ_le : t_Z.IsLE (R.iStar.obj L) 0 := t_Z.isLE_of_le _ (-1) 0 (by lia)
  have hZ_ge_one : t_Z.IsGE (R.iShriek.obj L) 1 :=
    R.isGE_iShriek_truncLE_jLowerStar_of_ge_zero t_Z t_ord c hiShriek F.obj
  have hZ_ge : t_Z.IsGE (R.iShriek.obj L) 0 := t_Z.isGE_of_ge _ 0 1 (by lia)
  exact (R.mem_heart_gluedTStructure_iff t_Z t_U L).mpr ⟨⟨hU_le, hZ_le⟩, ⟨hU_ge, hZ_ge⟩⟩

/-- Bundled glued-heart object `(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)`. -/
noncomputable def truncLEJLowerStarHeartObj [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (R.gluedTStructure t_Z t_U).heart.FullSubcategory :=
  ⟨(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj),
    R.mem_heart_truncLE_jLowerStar t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord⟩

/-- Underlying object of `R.truncLEJLowerStarHeartObj`. -/
@[simp, grind =]
lemma truncLEJLowerStarHeartObj_obj [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord).obj =
      (t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj) := rfl

/-- **BBDG Proposition 1.4.23 (Goresky–MacPherson stalk/costalk bounds)**:
`R.truncLEJLowerStarHeartObj` satisfies `R.HasICStalkCostalkBounds t_Z t_U`. -/
theorem hasICStalkCostalkBounds_truncLE_jLowerStar [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    R.HasICStalkCostalkBounds t_Z t_U
      (R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord) := by
  rw [R.hasICStalkCostalkBounds_iff, R.truncLEJLowerStarHeartObj_obj]
  exact ⟨hiStar _ inferInstance,
    R.isGE_iShriek_truncLE_jLowerStar_of_ge_zero t_Z t_ord c hiShriek F.obj⟩

/-- Open-heart restriction isomorphism
`(R.jStarHeart t_Z t_U).obj (R.truncLEJLowerStarHeartObj ... F) ≅ F`. -/
noncomputable def jStarHeartTruncLEJLowerStarIso [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (R.jStarHeart t_Z t_U).obj
      (R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord) ≅ F :=
  t_U.heart.isoMk (R.jStarTruncLEJLowerStarIso t_ord t_U_ord c hF_ord)

/-- Underlying forward morphism of `R.jStarHeartTruncLEJLowerStarIso`. -/
@[simp, grind =]
lemma jStarHeartTruncLEJLowerStarIso_hom_hom [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (R.jStarHeartTruncLEJLowerStarIso t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord).hom.hom =
      R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj F.obj)) ≫
        R.adjJStarJLowerStar.counit.app F.obj := rfl

/-- Bundled functor `t_U.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory`
sending `F` to `(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj)`. -/
noncomputable def truncLEJLowerStarHeartFunctor [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1)) :
    t_U.heart.FullSubcategory ⥤ (R.gluedTStructure t_Z t_U).heart.FullSubcategory where
  obj F := R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F (hF_ord F)
  map f := ObjectProperty.homMk ((t_ord.truncLE (c - 1)).map (R.jLowerStar.map f.hom))

/-- Object evaluation of `R.truncLEJLowerStarHeartFunctor`. -/
@[simp, grind =]
lemma truncLEJLowerStarHeartFunctor_obj [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1))
    (F : t_U.heart.FullSubcategory) :
    (R.truncLEJLowerStarHeartFunctor t_Z t_U t_ord t_U_ord c hiStar hiShriek hF_ord).obj F =
      R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F (hF_ord F) := rfl

/-- Underlying morphism of `R.truncLEJLowerStarHeartFunctor.map f`. -/
@[simp, grind =]
lemma truncLEJLowerStarHeartFunctor_map_hom [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1))
    {F₁ F₂ : t_U.heart.FullSubcategory} (f : F₁ ⟶ F₂) :
    ((R.truncLEJLowerStarHeartFunctor t_Z t_U t_ord t_U_ord c hiStar hiShriek hF_ord).map f).hom =
      (t_ord.truncLE (c - 1)).map (R.jLowerStar.map f.hom) := rfl

end GluedHeartObject

section FullIntermediateExtensionIso

variable [_root_.CategoryTheory.IsTriangulated D_Z]
  [_root_.CategoryTheory.IsTriangulated D_X]
  [_root_.CategoryTheory.IsTriangulated D_U]

/-- **BBDG Proposition 1.4.23 (glued-heart isomorphism)**: canonical isomorphism in
`(R.gluedTStructure t_Z t_U).heart.FullSubcategory` between the truncated pushforward
`R.truncLEJLowerStarHeartObj ... F` and `(R.intermediateExtension t_Z t_U).obj F`. -/
noncomputable def truncLEJLowerStarHeartIsoIntermediateExtension [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    R.truncLEJLowerStarHeartObj t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord ≅
      (R.intermediateExtension t_Z t_U).obj F :=
  R.intermediateExtensionUniqueIso t_Z t_U
    (R.hasICStalkCostalkBounds_truncLE_jLowerStar t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord)
    (R.jStarHeartTruncLEJLowerStarIso t_Z t_U t_ord t_U_ord c hiStar hiShriek F hF_ord)

/-- **BBDG Proposition 1.4.23 (ambient isomorphism in `D_X`)**: canonical isomorphism
`(t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj) ≅
((R.intermediateExtension t_Z t_U).obj F).obj`. -/
noncomputable def truncLEJLowerStarIsoIntermediateExtension [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (F : t_U.heart.FullSubcategory) (hF_ord : t_U_ord.IsLE F.obj (c - 1)) :
    (t_ord.truncLE (c - 1)).obj (R.jLowerStar.obj F.obj) ≅
      ((R.intermediateExtension t_Z t_U).obj F).obj :=
  (R.gluedTStructure t_Z t_U).heart.ι.mapIso
    (R.truncLEJLowerStarHeartIsoIntermediateExtension t_Z t_U t_ord t_U_ord c hiStar hiShriek F
      hF_ord)

/-- **Functorial single-step Deligne truncation isomorphism in the glued heart**:
`R.truncLEJLowerStarHeartFunctor ... ≅ R.intermediateExtension t_Z t_U`. -/
noncomputable def truncLEJLowerStarHeartFunctorIso [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1)) :
    R.truncLEJLowerStarHeartFunctor t_Z t_U t_ord t_U_ord c hiStar hiShriek hF_ord ≅
      R.intermediateExtension t_Z t_U :=
  let G := R.truncLEJLowerStarHeartFunctor t_Z t_U t_ord t_U_ord c hiStar hiShriek hF_ord
  have hB : ∀ F : t_U.heart.FullSubcategory, R.HasICStalkCostalkBounds t_Z t_U (G.obj F) :=
    fun F ↦ R.hasICStalkCostalkBounds_truncLE_jLowerStar t_Z t_U t_ord t_U_ord c hiStar hiShriek F
      (hF_ord F)
  let α : ∀ F : t_U.heart.FullSubcategory, (R.jStarHeart t_Z t_U).obj (G.obj F) ≅ F :=
    fun F ↦ R.jStarHeartTruncLEJLowerStarIso t_Z t_U t_ord t_U_ord c hiStar hiShriek F (hF_ord F)
  NatIso.ofComponents (fun F ↦ R.intermediateExtensionUniqueIso t_Z t_U (hB F) (α F))
    fun {F₁ F₂} f ↦
      R.jStarHeart_map_injective_of_isLE_iStar_neg_one t_Z t_U (hB F₁).1 <| by
        have hnat₂ :
            (R.jStarHeart t_Z t_U).map ((R.intermediateExtension t_Z t_U).map f) ≫
              (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F₂ =
            (R.jStarIntermediateExtensionIso t_Z t_U).hom.app F₁ ≫ f :=
          (R.jStarIntermediateExtensionIso t_Z t_U).hom.naturality f
        rw [← cancel_mono ((R.jStarIntermediateExtensionIso t_Z t_U).hom.app F₂),
          Functor.map_comp, assoc, R.jStarHeart_map_intermediateExtensionUniqueIso_hom,
          Functor.map_comp, assoc, hnat₂, ← assoc,
          R.jStarHeart_map_intermediateExtensionUniqueIso_hom]
        apply ObjectProperty.hom_ext
        change R.jStar.map ((t_ord.truncLE (c - 1)).map (R.jLowerStar.map f.hom)) ≫
            R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj F₂.obj)) ≫
            R.adjJStarJLowerStar.counit.app F₂.obj =
          (R.jStar.map ((t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj F₁.obj)) ≫
            R.adjJStarJLowerStar.counit.app F₁.obj) ≫ f.hom
        have hι : (t_ord.truncLE (c - 1)).map (R.jLowerStar.map f.hom) ≫
            (t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj F₂.obj) =
          (t_ord.truncLEι (c - 1)).app (R.jLowerStar.obj F₁.obj) ≫ R.jLowerStar.map f.hom :=
          (t_ord.truncLEι (c - 1)).naturality (R.jLowerStar.map f.hom)
        have hcounit : R.jStar.map (R.jLowerStar.map f.hom) ≫
            R.adjJStarJLowerStar.counit.app F₂.obj =
          R.adjJStarJLowerStar.counit.app F₁.obj ≫ f.hom :=
          R.adjJStarJLowerStar.counit.naturality f.hom
        rw [← R.jStar.map_comp_assoc, hι, R.jStar.map_comp_assoc, hcounit, assoc]

/-- **BBDG Proposition 1.4.23 (`NatIso` in `D_X`)**: the ordinary truncated pushforward functor
`t_U.heart.ι ⋙ R.jLowerStar ⋙ t_ord.truncLE (c - 1)` is canonically naturally isomorphic to
`R.intermediateExtension t_Z t_U ⋙ (R.gluedTStructure t_Z t_U).heart.ι`. -/
noncomputable def truncLEJLowerStarFunctorIsoIntermediateExtension [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1)) :
    t_U.heart.ι ⋙ R.jLowerStar ⋙ t_ord.truncLE (c - 1) ≅
      R.intermediateExtension t_Z t_U ⋙ (R.gluedTStructure t_Z t_U).heart.ι :=
  NatIso.ofComponents
    (fun F ↦ (R.gluedTStructure t_Z t_U).heart.ι.mapIso
      ((R.truncLEJLowerStarHeartFunctorIso t_Z t_U t_ord t_U_ord c hiStar hiShriek hF_ord).app F))
    fun {F₁ F₂} f ↦ by
      have hnat := (R.truncLEJLowerStarHeartFunctorIso t_Z t_U t_ord t_U_ord c hiStar hiShriek
        hF_ord).hom.naturality f
      exact congrArg (·.hom) hnat

/-- Specialization of `R.truncLEJLowerStarFunctorIsoIntermediateExtension` when `R.iShriek` maps
`t_ord^{≥ c}` into `t_Z^{≥ 2}`. -/
noncomputable def truncLEJLowerStarFunctorIsoOfGeTwo [R.jStar.TExact t_ord t_U_ord]
    (hiStar : ∀ X : D_X, t_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1))
    (hiShriek : ∀ X : D_X, t_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 2)
    (hF_ord : ∀ F : t_U.heart.FullSubcategory, t_U_ord.IsLE F.obj (c - 1)) :
    t_U.heart.ι ⋙ R.jLowerStar ⋙ t_ord.truncLE (c - 1) ≅
      R.intermediateExtension t_Z t_U ⋙ (R.gluedTStructure t_Z t_U).heart.ι :=
  R.truncLEJLowerStarFunctorIsoIntermediateExtension t_Z t_U t_ord t_U_ord c hiStar
    (fun X hX ↦
      have := hiShriek X hX
      t_Z.isGE_of_ge _ 0 2 (by lia))
    hF_ord

end FullIntermediateExtensionIso

end SingleStepTruncation

end DeligneSingleStep

end CategoryTheory.Triangulated.Recollement


/-! ### 3. Iterated Deligne truncation formula along a stratified recollement tower -/

namespace CategoryTheory.Triangulated

/-- An inductive `k`-step chain of triangulated recollements from an innermost open category `D_U`
(`t_U`, `t_U_ord`) to an ambient category `D_X` (`t_X`, `t_X_ord`), modeling a stratified filtration
`U_k ↪ U_{k - 1} ↪ ⋯ ↪ U_0 = X` with closed strata `Z_0, …, Z_{k - 1}` and ordinary truncation
cutoffs `c_0, …, c_{k - 1}` (BBDG Proposition 2.1.11, Ruimy–Tubach Proposition 5.14). -/
inductive StratifiedRecollementTower
    {D_U : Type u₁} [Category.{v₁} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
    [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U] [IsTriangulated D_U]
    (t_U t_U_ord : TStructure D_U) :
    ∀ {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
      [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X],
      TStructure D_X → TStructure D_X → ℕ → Type (max (u₁ + 1) (v₁ + 1)) where
  /-- Zero-step tower (`k = 0`) on `D_U` itself. -/
  | base : StratifiedRecollementTower t_U t_U_ord t_U t_U_ord 0
  /-- Outer recollement step (`k + 1`) gluing `D_Z` (`t_Z`) with the `k`-step open stage `D_M`
  (`t_M`, `t_M_ord`) into `D_X` (`R.gluedTStructure t_Z t_M`, `t_X_ord`) at cutoff `c`. -/
  | step {k : ℕ}
      (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
      [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M] [IsTriangulated D_M]
      (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
      [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [IsTriangulated D_Z]
      {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
      [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
      (t_M t_M_ord : TStructure D_M) (t_Z : TStructure D_Z) (t_X_ord : TStructure D_X)
      (R : Recollement D_Z D_X D_M) (c : ℤ)
      (rest : StratifiedRecollementTower t_U t_U_ord t_M t_M_ord k) :
      StratifiedRecollementTower t_U t_U_ord (R.gluedTStructure t_Z t_M) t_X_ord (k + 1)

namespace StratifiedRecollementTower

section Definitions

variable {D_U : Type u₁} [Category.{v₁} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  [IsTriangulated D_U] {t_U t_U_ord : TStructure D_U}

/-- The ambient glued perverse `$t$`-structure `t_X` carried by `T`. -/
def gluedTStructure
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    {t_X t_X_ord : TStructure D_X} {k : ℕ}
    (_T : StratifiedRecollementTower t_U t_U_ord t_X t_X_ord k) : TStructure D_X :=
  t_X

/-- The `k`-fold composite intermediate extension functor
`t_U.heart.FullSubcategory ⥤ t_X.heart.FullSubcategory` along a stratified recollement tower `T`. -/
noncomputable def iteratedIntermediateExtension
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    {t_X t_X_ord : TStructure D_X} {k : ℕ}
    (T : StratifiedRecollementTower t_U t_U_ord t_X t_X_ord k) :
    t_U.heart.FullSubcategory ⥤ t_X.heart.FullSubcategory :=
  match T with
  | .base => 𝟭 t_U.heart.FullSubcategory
  | @StratifiedRecollementTower.step _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_M _ t_Z _ R _ rest =>
      rest.iteratedIntermediateExtension ⋙ R.intermediateExtension t_Z t_M

/-- Base (`k = 0`) evaluation of `iteratedIntermediateExtension`. -/
@[simp, grind =]
lemma iteratedIntermediateExtension_base :
    (StratifiedRecollementTower.base (t_U := t_U)
      (t_U_ord := t_U_ord)).iteratedIntermediateExtension = 𝟭 t_U.heart.FullSubcategory := rfl

/-- Step (`k + 1`) evaluation of `iteratedIntermediateExtension`. -/
@[simp, grind =]
lemma iteratedIntermediateExtension_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
    [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M] [IsTriangulated D_M]
    (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [IsTriangulated D_Z]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    (t_M t_M_ord : TStructure D_M) (t_Z : TStructure D_Z) (t_X_ord : TStructure D_X)
    (R : Recollement D_Z D_X D_M) (c : ℤ)
    (rest : StratifiedRecollementTower t_U t_U_ord t_M t_M_ord k) :
    (StratifiedRecollementTower.step D_M D_Z t_M t_M_ord t_Z t_X_ord R c
      rest).iteratedIntermediateExtension =
      rest.iteratedIntermediateExtension ⋙ R.intermediateExtension t_Z t_M := rfl

/-- The `k`-fold iterated ordinary truncated pushforward functor `D_U ⥤ D_X`, computing
`(τ^{≤ c_0 - 1}_{ord} j_{1 *}) ∘ ⋯ ∘ (τ^{≤ c_{k-1} - 1}_{ord} j_{k *})`. -/
noncomputable def iteratedTruncatedPushforward
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    {t_X t_X_ord : TStructure D_X} {k : ℕ}
    (T : StratifiedRecollementTower t_U t_U_ord t_X t_X_ord k) : D_U ⥤ D_X :=
  match T with
  | .base => 𝟭 D_U
  | @StratifiedRecollementTower.step _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_X_ord R c rest =>
      rest.iteratedTruncatedPushforward ⋙ R.jLowerStar ⋙ t_X_ord.truncLE (c - 1)

/-- Base (`k = 0`) evaluation of `iteratedTruncatedPushforward`. -/
@[simp, grind =]
lemma iteratedTruncatedPushforward_base :
    (StratifiedRecollementTower.base (t_U := t_U)
      (t_U_ord := t_U_ord)).iteratedTruncatedPushforward = 𝟭 D_U := rfl

/-- Step (`k + 1`) evaluation of `iteratedTruncatedPushforward`. -/
@[simp, grind =]
lemma iteratedTruncatedPushforward_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
    [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M] [IsTriangulated D_M]
    (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [IsTriangulated D_Z]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    (t_M t_M_ord : TStructure D_M) (t_Z : TStructure D_Z) (t_X_ord : TStructure D_X)
    (R : Recollement D_Z D_X D_M) (c : ℤ)
    (rest : StratifiedRecollementTower t_U t_U_ord t_M t_M_ord k) :
    (StratifiedRecollementTower.step D_M D_Z t_M t_M_ord t_Z t_X_ord R c
      rest).iteratedTruncatedPushforward =
      rest.iteratedTruncatedPushforward ⋙ R.jLowerStar ⋙ t_X_ord.truncLE (c - 1) := rfl

/-- Stepwise BBDG 1.4.23 / 2.1.11 truncation hypotheses along a `StratifiedRecollementTower`. -/
def HasDeligneStepHypotheses
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    {t_X t_X_ord : TStructure D_X} {k : ℕ}
    (T : StratifiedRecollementTower t_U t_U_ord t_X t_X_ord k) : Prop :=
  match T with
  | .base => True
  | @StratifiedRecollementTower.step _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_M t_M_ord t_Z t_X_ord R c rest =>
      R.jStar.TExact t_X_ord t_M_ord ∧
        (∀ X, t_X_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1)) ∧
        (∀ X, t_X_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0) ∧
        (∀ G : t_M.heart.FullSubcategory, t_M_ord.IsLE G.obj (c - 1)) ∧
        rest.HasDeligneStepHypotheses

/-- Base (`k = 0`) unfolding of `HasDeligneStepHypotheses`. -/
@[simp, grind =]
lemma hasDeligneStepHypotheses_base :
    (StratifiedRecollementTower.base (t_U := t_U)
      (t_U_ord := t_U_ord)).HasDeligneStepHypotheses ↔ True := Iff.rfl

/-- Step (`k + 1`) unfolding of `HasDeligneStepHypotheses`. -/
@[simp, grind =]
lemma hasDeligneStepHypotheses_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
    [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M] [IsTriangulated D_M]
    (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [IsTriangulated D_Z]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    (t_M t_M_ord : TStructure D_M) (t_Z : TStructure D_Z) (t_X_ord : TStructure D_X)
    (R : Recollement D_Z D_X D_M) (c : ℤ)
    (rest : StratifiedRecollementTower t_U t_U_ord t_M t_M_ord k) :
    (StratifiedRecollementTower.step D_M D_Z t_M t_M_ord t_Z t_X_ord R c
      rest).HasDeligneStepHypotheses ↔
      R.jStar.TExact t_X_ord t_M_ord ∧
        (∀ X, t_X_ord.IsLE X (c - 1) → t_Z.IsLE (R.iStar.obj X) (-1)) ∧
        (∀ X, t_X_ord.IsGE X c → t_Z.IsGE (R.iShriek.obj X) 0) ∧
        (∀ G : t_M.heart.FullSubcategory, t_M_ord.IsLE G.obj (c - 1)) ∧
        rest.HasDeligneStepHypotheses := Iff.rfl

/-- **Iterated Deligne truncation formula (`formuleSale`, BBDG Proposition 2.1.11 /
Ruimy–Tubach Proposition 5.14)**: along any `k`-step `StratifiedRecollementTower` satisfying
`T.HasDeligneStepHypotheses`, the iterated ordinary truncated pushforward
`t_U.heart.ι ⋙ T.iteratedTruncatedPushforward` is canonically naturally isomorphic to
`T.iteratedIntermediateExtension ⋙ t_X.heart.ι`. -/
noncomputable def iteratedTruncatedPushforwardIso
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
    {t_X t_X_ord : TStructure D_X} {k : ℕ}
    (T : StratifiedRecollementTower t_U t_U_ord t_X t_X_ord k)
    (hT : T.HasDeligneStepHypotheses) :
    t_U.heart.ι ⋙ T.iteratedTruncatedPushforward ≅
      T.iteratedIntermediateExtension ⋙ t_X.heart.ι :=
  match T with
  | .base =>
      Functor.rightUnitor t_U.heart.ι ≪≫ (Functor.leftUnitor t_U.heart.ι).symm
  | @StratifiedRecollementTower.step _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_M t_M_ord t_Z t_X_ord R c rest =>
      let ⟨htex, hiStar, hiShriek, hG_ord, hrest⟩ := hT
      let _ : R.jStar.TExact t_X_ord t_M_ord := htex
      (Functor.associator t_U.heart.ι rest.iteratedTruncatedPushforward
          (R.jLowerStar ⋙ t_X_ord.truncLE (c - 1))).symm ≪≫
        Functor.isoWhiskerRight (rest.iteratedTruncatedPushforwardIso hrest)
          (R.jLowerStar ⋙ t_X_ord.truncLE (c - 1)) ≪≫
        Functor.associator rest.iteratedIntermediateExtension t_M.heart.ι
          (R.jLowerStar ⋙ t_X_ord.truncLE (c - 1)) ≪≫
        Functor.isoWhiskerLeft rest.iteratedIntermediateExtension
          (R.truncLEJLowerStarFunctorIsoIntermediateExtension t_Z t_M t_X_ord t_M_ord c hiStar
            hiShriek hG_ord) ≪≫
        (Functor.associator rest.iteratedIntermediateExtension
          (R.intermediateExtension t_Z t_M)
          (R.gluedTStructure t_Z t_M).heart.ι).symm

end Definitions

end StratifiedRecollementTower

end CategoryTheory.Triangulated


/-! ### 4. Lax-monoidal truncated pushforward pairing (Ruimy–Tubach Corollary 5.15) -/

namespace CategoryTheory.Triangulated.TStructure

section MonoidalTruncLETensorMap

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  (t : TStructure D)

/-- **Canonical monoidal truncation morphism**
`truncLETensorMap : (t.truncLE m).obj X ⊗ (t.truncLE n).obj Y ⟶ (t.truncLE (m + n)).obj (X ⊗ Y)`
under subadditivity of `t.IsLE`, uniquely characterized by compatibility with `t.truncLEι`. -/
noncomputable def truncLETensorMap
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : D) (m n : ℤ) :
    (t.truncLE m).obj X ⊗ (t.truncLE n).obj Y ⟶ (t.truncLE (m + n)).obj (X ⊗ Y) :=
  have := htensor ((t.truncLE m).obj X) ((t.truncLE n).obj Y) m n inferInstance inferInstance
  t.liftTruncLE ((t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y) (m + n)

/-- Defining factorization identity for `t.truncLETensorMap`:
`truncLETensorMap ≫ (t.truncLEι (m + n)).app (X ⊗ Y) = (t.truncLEι m).app X ⊗ₘ
(t.truncLEι n).app Y`. -/
@[reassoc (attr := simp)]
theorem truncLETensorMap_ι
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : D) (m n : ℤ) :
    t.truncLETensorMap htensor X Y m n ≫ (t.truncLEι (m + n)).app (X ⊗ Y) =
      (t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y :=
  let _ := htensor ((t.truncLE m).obj X) ((t.truncLE n).obj Y) m n inferInstance inferInstance
  t.liftTruncLE_ι ((t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y) (m + n)

/-- **Uniqueness** of `t.truncLETensorMap` among morphisms into `(t.truncLE (m + n)).obj (X ⊗ Y)`
intertwining `t.truncLEι`. -/
theorem truncLETensorMap_eq_of_comp_ι
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    {X Y : D} {m n : ℤ}
    {φ : (t.truncLE m).obj X ⊗ (t.truncLE n).obj Y ⟶ (t.truncLE (m + n)).obj (X ⊗ Y)}
    (hφ : φ ≫ (t.truncLEι (m + n)).app (X ⊗ Y) = (t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y) :
    φ = t.truncLETensorMap htensor X Y m n := by
  have := htensor ((t.truncLE m).obj X) ((t.truncLE n).obj Y) m n inferInstance inferInstance
  exact t.to_truncLE_obj_ext (hφ.trans (t.truncLETensorMap_ι htensor X Y m n).symm)

/-- **Bifunctorial naturality** of `t.truncLETensorMap` in `X` and `Y`. -/
@[reassoc]
theorem truncLETensorMap_naturality
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (m n : ℤ) :
    ((t.truncLE m).map f ⊗ₘ (t.truncLE n).map g) ≫ t.truncLETensorMap htensor X₂ Y₂ m n =
      t.truncLETensorMap htensor X₁ Y₁ m n ≫ (t.truncLE (m + n)).map (f ⊗ₘ g) := by
  have := htensor ((t.truncLE m).obj X₁) ((t.truncLE n).obj Y₁) m n inferInstance inferInstance
  apply t.to_truncLE_obj_ext
  have hnat₁ := (t.truncLEι m).naturality f
  have hnat₂ := (t.truncLEι n).naturality g
  have hnat₃ := (t.truncLEι (m + n)).naturality (f ⊗ₘ g)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat₁ hnat₂ hnat₃
  rw [assoc, t.truncLETensorMap_ι, tensorHom_comp_tensorHom, hnat₁, hnat₂,
    ← tensorHom_comp_tensorHom, assoc, hnat₃, t.truncLETensorMap_ι_assoc]

/-- Generalized monoidal truncation morphism into degree `p` whenever `m + n ≤ p`, obtained by
composing `t.truncLETensorMap` with `t.natTransTruncLEOfLE`. -/
noncomputable def truncLETensorMapOfLE
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : D) {m n p : ℤ} (hmn : m + n ≤ p) :
    (t.truncLE m).obj X ⊗ (t.truncLE n).obj Y ⟶ (t.truncLE p).obj (X ⊗ Y) :=
  t.truncLETensorMap htensor X Y m n ≫ (t.natTransTruncLEOfLE (m + n) p hmn).app (X ⊗ Y)

/-- Defining factorization identity for `t.truncLETensorMapOfLE`. -/
@[reassoc (attr := simp)]
theorem truncLETensorMapOfLE_ι
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : D) {m n p : ℤ} (hmn : m + n ≤ p) :
    t.truncLETensorMapOfLE htensor X Y hmn ≫ (t.truncLEι p).app (X ⊗ Y) =
      (t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y := by
  change (t.truncLETensorMap htensor X Y m n ≫
      (t.natTransTruncLEOfLE (m + n) p hmn).app (X ⊗ Y)) ≫ (t.truncLEι p).app (X ⊗ Y) = _
  rw [assoc, t.natTransTruncLEOfLE_ι_app (m + n) p hmn (X ⊗ Y), t.truncLETensorMap_ι]

/-- **Uniqueness** of `t.truncLETensorMapOfLE` among morphisms into `(t.truncLE p).obj (X ⊗ Y)`
intertwining `t.truncLEι`. -/
theorem truncLETensorMapOfLE_eq_of_comp_ι
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    {X Y : D} {m n p : ℤ} (hmn : m + n ≤ p)
    {φ : (t.truncLE m).obj X ⊗ (t.truncLE n).obj Y ⟶ (t.truncLE p).obj (X ⊗ Y)}
    (hφ : φ ≫ (t.truncLEι p).app (X ⊗ Y) = (t.truncLEι m).app X ⊗ₘ (t.truncLEι n).app Y) :
    φ = t.truncLETensorMapOfLE htensor X Y hmn := by
  have := htensor ((t.truncLE m).obj X) ((t.truncLE n).obj Y) m n inferInstance inferInstance
  have : t.IsLE ((t.truncLE m).obj X ⊗ (t.truncLE n).obj Y) p :=
    t.isLE_of_le _ (m + n) p hmn
  exact t.to_truncLE_obj_ext (hφ.trans (t.truncLETensorMapOfLE_ι htensor X Y hmn).symm)

/-- **Bifunctorial naturality** of `t.truncLETensorMapOfLE` in `X` and `Y`. -/
@[reassoc]
theorem truncLETensorMapOfLE_naturality
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) {m n p : ℤ} (hmn : m + n ≤ p) :
    ((t.truncLE m).map f ⊗ₘ (t.truncLE n).map g) ≫ t.truncLETensorMapOfLE htensor X₂ Y₂ hmn =
      t.truncLETensorMapOfLE htensor X₁ Y₁ hmn ≫ (t.truncLE p).map (f ⊗ₘ g) := by
  have := htensor ((t.truncLE m).obj X₁) ((t.truncLE n).obj Y₁) m n inferInstance inferInstance
  have : t.IsLE ((t.truncLE m).obj X₁ ⊗ (t.truncLE n).obj Y₁) p :=
    t.isLE_of_le _ (m + n) p hmn
  apply t.to_truncLE_obj_ext
  have hnat₁ := (t.truncLEι m).naturality f
  have hnat₂ := (t.truncLEι n).naturality g
  have hnat₃ := (t.truncLEι p).naturality (f ⊗ₘ g)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat₁ hnat₂ hnat₃
  rw [assoc, t.truncLETensorMapOfLE_ι, tensorHom_comp_tensorHom, hnat₁, hnat₂,
    ← tensorHom_comp_tensorHom, assoc, hnat₃, t.truncLETensorMapOfLE_ι_assoc]

/-- **Single-step lax-monoidal truncated pushforward pairing**: for any lax monoidal functor
`J : U ⥤ D` and `m + n ≤ p`, `(t.truncLE m).obj (J.obj X) ⊗ (t.truncLE n).obj (J.obj Y) ⟶
(t.truncLE p).obj (J.obj (X ⊗ Y))`. -/
noncomputable def truncLELaxPushforwardPairing
    {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U] (J : U ⥤ D) [J.LaxMonoidal]
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : U) {m n p : ℤ} (hmn : m + n ≤ p) :
    (t.truncLE m).obj (J.obj X) ⊗ (t.truncLE n).obj (J.obj Y) ⟶
      (t.truncLE p).obj (J.obj (X ⊗ Y)) :=
  t.truncLETensorMapOfLE htensor (J.obj X) (J.obj Y) hmn ≫
    (t.truncLE p).map (Functor.LaxMonoidal.μ J X Y)

/-- Factorization identity of `t.truncLELaxPushforwardPairing` with `(t.truncLEι p).app`. -/
@[reassoc (attr := simp)]
theorem truncLELaxPushforwardPairing_ι
    {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U] (J : U ⥤ D) [J.LaxMonoidal]
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    (X Y : U) {m n p : ℤ} (hmn : m + n ≤ p) :
    t.truncLELaxPushforwardPairing J htensor X Y hmn ≫ (t.truncLEι p).app (J.obj (X ⊗ Y)) =
      ((t.truncLEι m).app (J.obj X) ⊗ₘ (t.truncLEι n).app (J.obj Y)) ≫
        Functor.LaxMonoidal.μ J X Y := by
  have hnat := (t.truncLEι p).naturality (Functor.LaxMonoidal.μ J X Y)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  change (t.truncLETensorMapOfLE htensor (J.obj X) (J.obj Y) hmn ≫
      (t.truncLE p).map (Functor.LaxMonoidal.μ J X Y)) ≫
      (t.truncLEι p).app (J.obj (X ⊗ Y)) = _
  rw [assoc, hnat, t.truncLETensorMapOfLE_ι_assoc]

/-- **Bifunctorial naturality** of `t.truncLELaxPushforwardPairing` in `X` and `Y`. -/
@[reassoc]
theorem truncLELaxPushforwardPairing_naturality
    {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U] (J : U ⥤ D) [J.LaxMonoidal]
    (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b))
    {X₁ X₂ Y₁ Y₂ : U} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) {m n p : ℤ} (hmn : m + n ≤ p) :
    ((t.truncLE m).map (J.map f) ⊗ₘ (t.truncLE n).map (J.map g)) ≫
        t.truncLELaxPushforwardPairing J htensor X₂ Y₂ hmn =
      t.truncLELaxPushforwardPairing J htensor X₁ Y₁ hmn ≫
        (t.truncLE p).map (J.map (f ⊗ₘ g)) := by
  change ((t.truncLE m).map (J.map f) ⊗ₘ (t.truncLE n).map (J.map g)) ≫
      t.truncLETensorMapOfLE htensor (J.obj X₂) (J.obj Y₂) hmn ≫
      (t.truncLE p).map (Functor.LaxMonoidal.μ J X₂ Y₂) =
    (t.truncLETensorMapOfLE htensor (J.obj X₁) (J.obj Y₁) hmn ≫
      (t.truncLE p).map (Functor.LaxMonoidal.μ J X₁ Y₁)) ≫
      (t.truncLE p).map (J.map (f ⊗ₘ g))
  rw [t.truncLETensorMapOfLE_naturality_assoc, assoc, ← (t.truncLE p).map_comp,
    Functor.LaxMonoidal.μ_natural, (t.truncLE p).map_comp]

end MonoidalTruncLETensorMap

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Triangulated

/-- An inductive `k`-step chain of lax monoidal pushforward functors into monoidal pretriangulated
categories equipped with subadditive `$t$`-structures, used to iterate lax-monoidal truncated
pushforward pairings (Ruimy–Tubach Corollary 5.15). -/
inductive LaxMonoidalTruncTower
    {D_U : Type u₁} [Category.{v₁} D_U] [MonoidalCategory D_U] :
    ∀ {D_X : Type u₁} [Category.{v₁} D_X] [MonoidalCategory D_X],
      ℕ → Type (max (u₁ + 1) (v₁ + 1)) where
  /-- Zero-step tower (`k = 0`) on `D_U`. -/
  | base : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_U) 0
  /-- Outer lax-monoidal pushforward step (`k + 1`) along `J : D_M ⥤ D_X` into `(D_X, t_X)`. -/
  | step {k : ℕ}
      (D_M : Type u₁) [Category.{v₁} D_M] [MonoidalCategory D_M]
      {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
      [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [MonoidalCategory D_X]
      (t_X : TStructure D_X)
      (htensor : ∀ (A B : D_X) (a b : ℤ), t_X.IsLE A a → t_X.IsLE B b → t_X.IsLE (A ⊗ B) (a + b))
      (J : D_M ⥤ D_X) [J.LaxMonoidal]
      (rest : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_M) k) :
      LaxMonoidalTruncTower (D_U := D_U) (D_X := D_X) (k + 1)

namespace LaxMonoidalTruncTower

section IteratedPairing

variable {D_U : Type u₁} [Category.{v₁} D_U] [MonoidalCategory D_U]

/-- The `k`-fold iterated truncated pushforward functor `D_U ⥤ D_X` along a `LaxMonoidalTruncTower`
for a cutoff profile `m : Fin k → ℤ` (indexed from outermost step `0` to innermost step `k - 1`). -/
noncomputable def iteratedTruncPushforward :
    ∀ {D_X : Type u₁} [Category.{v₁} D_X] [MonoidalCategory D_X] {k : ℕ},
      LaxMonoidalTruncTower (D_U := D_U) (D_X := D_X) k → (Fin k → ℤ) → (D_U ⥤ D_X)
  | _, _, _, 0, .base, _ => 𝟭 D_U
  | _, _, _, _ + 1, @LaxMonoidalTruncTower.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_X _ J _ rest, m =>
      rest.iteratedTruncPushforward (fun i ↦ m i.succ) ⋙ J ⋙ t_X.truncLE (m 0)

/-- Base (`k = 0`) evaluation of `iteratedTruncPushforward`. -/
@[simp, grind =]
lemma iteratedTruncPushforward_base (m : Fin 0 → ℤ) :
    (LaxMonoidalTruncTower.base (D_U := D_U)).iteratedTruncPushforward m = 𝟭 D_U := rfl

/-- Step (`k + 1`) evaluation of `iteratedTruncPushforward`. -/
@[simp, grind =]
lemma iteratedTruncPushforward_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [MonoidalCategory D_M]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [MonoidalCategory D_X]
    (t_X : TStructure D_X)
    (htensor : ∀ (A B : D_X) (a b : ℤ), t_X.IsLE A a → t_X.IsLE B b → t_X.IsLE (A ⊗ B) (a + b))
    (J : D_M ⥤ D_X) [J.LaxMonoidal]
    (rest : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_M) k) (m : Fin (k + 1) → ℤ) :
    (LaxMonoidalTruncTower.step D_M t_X htensor J rest).iteratedTruncPushforward m =
      rest.iteratedTruncPushforward (fun i ↦ m i.succ) ⋙ J ⋙ t_X.truncLE (m 0) := rfl

/-- **Iterated lax-monoidal truncated pushforward pairing**: for cutoff profiles
`m n p : Fin k → ℤ` satisfying `∀ i, m i + n i ≤ p i`, constructs the canonical morphism
`(T.iteratedTruncPushforward m).obj X ⊗ (T.iteratedTruncPushforward n).obj Y ⟶
(T.iteratedTruncPushforward p).obj (X ⊗ Y)`. -/
noncomputable def iteratedPairing :
    ∀ {D_X : Type u₁} [Category.{v₁} D_X] [MonoidalCategory D_X] {k : ℕ}
      (T : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_X) k)
      {m n p : Fin k → ℤ}, (∀ i : Fin k, m i + n i ≤ p i) → ∀ (X Y : D_U),
      (T.iteratedTruncPushforward m).obj X ⊗ (T.iteratedTruncPushforward n).obj Y ⟶
        (T.iteratedTruncPushforward p).obj (X ⊗ Y)
  | _, _, _, 0, .base, _, _, _, _, X, Y => 𝟙 (X ⊗ Y)
  | _, _, _, _ + 1,
      @LaxMonoidalTruncTower.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_X htensor J _ rest,
      m, n, p, hmnp, X, Y =>
      t_X.truncLELaxPushforwardPairing J htensor
        ((rest.iteratedTruncPushforward (fun i ↦ m i.succ)).obj X)
        ((rest.iteratedTruncPushforward (fun i ↦ n i.succ)).obj Y) (hmnp 0) ≫
      (t_X.truncLE (p 0)).map
        (J.map (rest.iteratedPairing (fun i ↦ hmnp i.succ) X Y))

/-- Base (`k = 0`) evaluation of `iteratedPairing`. -/
@[simp, grind =]
lemma iteratedPairing_base {m n p : Fin 0 → ℤ} (hmnp : ∀ i : Fin 0, m i + n i ≤ p i)
    (X Y : D_U) :
    (LaxMonoidalTruncTower.base (D_U := D_U)).iteratedPairing hmnp X Y = 𝟙 (X ⊗ Y) := rfl

/-- Step (`k + 1`) evaluation of `iteratedPairing`. -/
@[simp, grind =]
lemma iteratedPairing_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [MonoidalCategory D_M]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [MonoidalCategory D_X]
    (t_X : TStructure D_X)
    (htensor : ∀ (A B : D_X) (a b : ℤ), t_X.IsLE A a → t_X.IsLE B b → t_X.IsLE (A ⊗ B) (a + b))
    (J : D_M ⥤ D_X) [J.LaxMonoidal]
    (rest : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_M) k)
    {m n p : Fin (k + 1) → ℤ} (hmnp : ∀ i : Fin (k + 1), m i + n i ≤ p i) (X Y : D_U) :
    (LaxMonoidalTruncTower.step D_M t_X htensor J rest).iteratedPairing hmnp X Y =
      t_X.truncLELaxPushforwardPairing J htensor
        ((rest.iteratedTruncPushforward (fun i ↦ m i.succ)).obj X)
        ((rest.iteratedTruncPushforward (fun i ↦ n i.succ)).obj Y) (hmnp 0) ≫
      (t_X.truncLE (p 0)).map
        (J.map (rest.iteratedPairing (fun i ↦ hmnp i.succ) X Y)) := rfl

/-- **Bifunctorial naturality** of `LaxMonoidalTruncTower.iteratedPairing` in `X` and `Y`. -/
@[reassoc]
theorem iteratedPairing_naturality :
    ∀ {D_X : Type u₁} [Category.{v₁} D_X] [MonoidalCategory D_X] {k : ℕ}
      (T : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_X) k)
      {m n p : Fin k → ℤ} (hmnp : ∀ i : Fin k, m i + n i ≤ p i)
      {X₁ X₂ Y₁ Y₂ : D_U} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      ((T.iteratedTruncPushforward m).map f ⊗ₘ (T.iteratedTruncPushforward n).map g) ≫
          T.iteratedPairing hmnp X₂ Y₂ =
        T.iteratedPairing hmnp X₁ Y₁ ≫ (T.iteratedTruncPushforward p).map (f ⊗ₘ g)
  | _, _, _, 0, .base, _, _, _, _, _, _, _, _, f, g => by
    dsimp only [iteratedPairing_base, iteratedTruncPushforward_base, Functor.id_obj, Functor.id_map]
    rw [comp_id, id_comp]
  | _, _, _, _ + 1,
      @LaxMonoidalTruncTower.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_X _ J _ rest,
      _, _, p, hmnp, _, _, _, _, f, g => by
    dsimp only [iteratedPairing_step, iteratedTruncPushforward_step, Functor.comp_obj,
      Functor.comp_map]
    rw [t_X.truncLELaxPushforwardPairing_naturality_assoc, assoc,
      ← (t_X.truncLE (p 0)).map_comp, ← J.map_comp,
      rest.iteratedPairing_naturality (fun i ↦ hmnp i.succ) f g,
      J.map_comp, (t_X.truncLE (p 0)).map_comp]

/-- **Ruimy–Tubach Corollary 5.15 perverse cutoff specialization**: for any integer profiles
`q r : Fin k → ℤ`, since `(q i - 1) + (r i - 1) ≤ q i + r i - 1`, `T.iteratedPairing` specializes
to a canonical pairing between the `(q - 1)`-truncated and `(r - 1)`-truncated pushforwards into
the `(q + r - 1)`-truncated pushforward (governing `${}^q j_{!*} \otimes {}^r j_{!*} \to
{}^{q + r} j_{!*}$`). -/
noncomputable def perverseIteratedPairing
    {D_X : Type u₁} [Category.{v₁} D_X] [MonoidalCategory D_X] {k : ℕ}
    (T : LaxMonoidalTruncTower (D_U := D_U) (D_X := D_X) k) (q r : Fin k → ℤ) (X Y : D_U) :
    (T.iteratedTruncPushforward (fun i ↦ q i - 1)).obj X ⊗
        (T.iteratedTruncPushforward (fun i ↦ r i - 1)).obj Y ⟶
      (T.iteratedTruncPushforward (fun i ↦ q i + r i - 1)).obj (X ⊗ Y) :=
  T.iteratedPairing (fun i ↦ by lia) X Y

end IteratedPairing

end LaxMonoidalTruncTower

end CategoryTheory.Triangulated


/-! ### 5. Authentic `[Nontrivial]` derived-category witnesses over `ℚ` -/

namespace CategoryTheory.Triangulated.Recollement

section RatDeligneWitness

/-- **Authentic `[Nontrivial]` derived-category witness for the single-step Deligne truncation
formula (BBDG Proposition 1.4.23)**: on `R := Recollement.prod D D` with
`D := DerivedCategory (ModuleCat.{0} ℚ)`, `t := DerivedCategory.TStructure.t`, cutoff `c = 1`,
and shifted ordinary `$t$`-structure `t_ord := R.gluedTStructure (t.shift 1) t`, the Deligne
hypotheses hold and for `ℚ[0] ∈ t.heart`, `(t_ord.truncLE (1 - 1)).obj (R.jLowerStar.obj ℚ[0])` is
nonzero, satisfies `R.HasICStalkCostalkBounds t t`, and is canonically isomorphic to
`((R.intermediateExtension t t).obj ℚ[0]).obj`. -/
theorem rat_prod_deligne_truncation_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    let R := Recollement.prod D D
    let t_ord : TStructure (D × D) := R.gluedTStructure (t.shift 1) t
    let Q₀ : t.heart.FullSubcategory :=
      ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
        TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
    ∃ (hiStar : ∀ X : D × D, t_ord.IsLE X (1 - 1) → t.IsLE (R.iStar.obj X) (-1))
      (hiShriek : ∀ X : D × D, t_ord.IsGE X 1 → t.IsGE (R.iShriek.obj X) 0)
      (hQ₀ : t.IsLE Q₀.obj (1 - 1)),
      ¬ IsZero ((t_ord.truncLE (1 - 1)).obj (R.jLowerStar.obj Q₀.obj)) ∧
        R.HasICStalkCostalkBounds t t
          (R.truncLEJLowerStarHeartObj t t t_ord t 1 hiStar hiShriek Q₀ hQ₀) ∧
        Nonempty ((t_ord.truncLE (1 - 1)).obj (R.jLowerStar.obj Q₀.obj) ≅
          ((R.intermediateExtension t t).obj Q₀).obj) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let t : TStructure D := DerivedCategory.TStructure.t
  let R := Recollement.prod D D
  let t_ord : TStructure (D × D) := R.gluedTStructure (t.shift 1) t
  let Q₀ : t.heart.FullSubcategory :=
    ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
      TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
  have hiStar : ∀ X : D × D, t_ord.IsLE X (1 - 1) → t.IsLE (R.iStar.obj X) (-1) := by
    intro X hX
    have hmem : (t.shift 1).IsLE (R.iStar.obj X) 0 :=
      ((R.isLE_gluedTStructure_iff (t.shift 1) t X 0).mp hX).2
    rw [← TStructure.le_iff_isLE, TStructure.shift_le_apply] at hmem
    exact (t.le_iff_isLE (R.iStar.obj X) (-1)).mp (by simpa using hmem)
  have hiShriek : ∀ X : D × D, t_ord.IsGE X 1 → t.IsGE (R.iShriek.obj X) 0 := by
    intro X hX
    have hmem : (t.shift 1).IsGE (R.iShriek.obj X) 1 :=
      ((R.isGE_gluedTStructure_iff (t.shift 1) t X 1).mp hX).2
    rw [← TStructure.ge_iff_isGE, TStructure.shift_ge_apply] at hmem
    exact (t.ge_iff_isGE (R.iShriek.obj X) 0).mp (by simpa using hmem)
  have hQ₀ : t.IsLE Q₀.obj (1 - 1) := ((t.mem_heart_iff Q₀.obj).mp Q₀.2).1
  have e : (t_ord.truncLE (1 - 1)).obj (R.jLowerStar.obj Q₀.obj) ≅
      ((R.intermediateExtension t t).obj Q₀).obj :=
    R.truncLEJLowerStarIsoIntermediateExtension t t t_ord t 1 hiStar hiShriek Q₀ hQ₀
  have hNZ_IC : ¬ IsZero (((R.intermediateExtension t t).obj Q₀).obj) := by
    intro hZ
    have hZ_heart : IsZero ((R.intermediateExtension t t).obj Q₀) :=
      IsZero.of_full_of_faithful_of_isZero (R.gluedTStructure t t).heart.ι _ hZ
    exact rat_prod_intermediateExtension_witness.2.2.1 hZ_heart
  refine ⟨hiStar, hiShriek, hQ₀, fun hZ ↦ hNZ_IC (hZ.of_iso e.symm),
    R.hasICStalkCostalkBounds_truncLE_jLowerStar t t t_ord t 1 hiStar hiShriek Q₀ hQ₀, ⟨e⟩⟩

end RatDeligneWitness

end CategoryTheory.Triangulated.Recollement

namespace CategoryTheory.Triangulated.TStructure

section RatDerivedMonoidalWitness

private theorem isKFlat_cochainComplex_rat (K : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    CochainComplex.IsKFlat K := by
  obtain ⟨L, hL0, ⟨e⟩⟩ := HomologicalComplex.exists_homotopyEquiv_d_eq_zero (K := K)
  have : CochainComplex.IsKFlat L := CochainComplex.isKFlat_of_d_eq_zero L hL0
  exact CochainComplex.isKFlat_of_homotopyEquiv e.symm

private theorem isMonoidal_quasiIso_rat :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft X _ _ g hg := by
    have : CochainComplex.IsKFlat X := isKFlat_cochainComplex_rat X
    have : QuasiIso g := hg
    rw [HomologicalComplex.whiskerLeft_eq_mapBifunctorMap]
    exact inferInstanceAs (QuasiIso (HomologicalComplex.tensorHom (𝟙 X) g))
  whiskerRight f hf Y := by
    have : CochainComplex.IsKFlat Y := isKFlat_cochainComplex_rat Y
    have : QuasiIso f := hf
    rw [HomologicalComplex.whiskerRight_eq_mapBifunctorMap]
    exact inferInstanceAs (QuasiIso (HomologicalComplex.tensorHom f (𝟙 Y)))

/-- **Authentic `[Nontrivial]` derived-category monoidal truncation witness over `ℚ`**: equipping
`DerivedCategory (ModuleCat.{0} ℚ)` with its localized derived tensor product `⊗^L` (via
K-flatness of every `ℚ`-cochain complex), the standard `$t$`-structure is subadditive under `⊗^L`,
and `t.truncLETensorMap` on `ℚ[0] ⊗^L ℚ[0]` at degrees `(0, 0)` is an isomorphism on a nonzero
object (in particular nonzero). -/
theorem rat_derived_truncLETensorMap_nonzero_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    let Q₀ : D :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ∃ (_ : MonoidalCategory D)
      (htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b)),
      ¬ IsZero (Q₀ ⊗ Q₀) ∧
        IsIso (t.truncLETensorMap htensor Q₀ Q₀ 0 0) ∧
        t.truncLETensorMap htensor Q₀ Q₀ 0 0 ≠ 0 := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  have : (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).IsMonoidal :=
    isMonoidal_quasiIso_rat
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let Q := DerivedCategory.Q (C := ModuleCat.{0} ℚ)
  let W := HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
  let mD : MonoidalCategory D :=
    (inferInstance : MonoidalCategory (LocalizedMonoidal Q W (Iso.refl _)))
  let _ : MonoidalCategory D := mD
  let L : CochainComplex (ModuleCat.{0} ℚ) ℤ ⥤ LocalizedMonoidal Q W (Iso.refl _) :=
    Localization.Monoidal.toMonoidalCategory Q W (Iso.refl _)
  let t : TStructure D := DerivedCategory.TStructure.t
  have htensor : ∀ (A B : D) (a b : ℤ), t.IsLE A a → t.IsLE B b → t.IsLE (A ⊗ B) (a + b) := by
    intro A B a b hA hB
    have : DerivedCategory.IsLE A a := hA
    have : DerivedCategory.IsLE B b := hB
    obtain ⟨K, hK, ⟨eA⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE A a
    obtain ⟨M, hM, ⟨eB⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE B b
    have hKM_exact : ∀ n : ℤ, a + b < n → IsZero ((K ⊗ M).X n) := by
      intro n hn
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q hpq
      have hpq' : p + q = n := hpq
      rcases lt_or_ge a p with hap | hpa
      · exact ((tensorRight (M.X q)).map_isZero (K.isZero_of_isStrictlyLE a p hap)).eq_of_src _ _
      · have hbq : b < q := by lia
        exact ((tensorLeft (K.X p)).map_isZero (M.isZero_of_isStrictlyLE b q hbq)).eq_of_src _ _
    have hKM_le : t.IsLE (Q.obj (K ⊗ M)) (a + b) := by
      change DerivedCategory.IsLE (Q.obj (K ⊗ M)) (a + b)
      rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
      intro n hn
      exact HomologicalComplex.ExactAt.of_isZero (hKM_exact n hn)
    have eAB : Q.obj (K ⊗ M) ≅ A ⊗ B :=
      (Functor.Monoidal.μIso L K M).symm ≪≫ tensorIso eA.symm eB.symm
    exact t.isLE_of_iso eAB (a + b)
  let Q₀ : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have hQ₀_le : t.IsLE Q₀ 0 := ((t.mem_heart_iff Q₀).mp hmem).1
  have hQ₀_tensor_le : t.IsLE (Q₀ ⊗ Q₀) (0 + 0) := htensor Q₀ Q₀ 0 0 hQ₀_le hQ₀_le
  have hNZ_Q₀ : ¬ IsZero Q₀ := derivedCategory_singleFunctor_zero_self_not_isZero ℚ
  have eUnit : 𝟙_ D ≅ Q₀ :=
    Functor.Monoidal.εIso L ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} ℚ) 0).app (ModuleCat.of ℚ ℚ)).symm
  have eQ₀Q₀ : Q₀ ⊗ Q₀ ≅ Q₀ :=
    tensorIso eUnit.symm (Iso.refl Q₀) ≪≫ λ_ Q₀
  have hNZ_tensor : ¬ IsZero (Q₀ ⊗ Q₀) := fun hZ ↦ hNZ_Q₀ (hZ.of_iso eQ₀Q₀.symm)
  have hι₀ : IsIso ((t.truncLEι 0).app Q₀) := inferInstance
  have hι₀₀ : IsIso ((t.truncLEι (0 + 0)).app (Q₀ ⊗ Q₀)) := inferInstance
  have hIso : IsIso (t.truncLETensorMap htensor Q₀ Q₀ 0 0) := by
    have hfac := t.truncLETensorMap_ι htensor Q₀ Q₀ 0 0
    have hcomp : IsIso (t.truncLETensorMap htensor Q₀ Q₀ 0 0 ≫
        (t.truncLEι (0 + 0)).app (Q₀ ⊗ Q₀)) := by
      rw [hfac]
      infer_instance
    exact IsIso.of_isIso_comp_right (t.truncLETensorMap htensor Q₀ Q₀ 0 0)
      ((t.truncLEι (0 + 0)).app (Q₀ ⊗ Q₀))
  have hne : t.truncLETensorMap htensor Q₀ Q₀ 0 0 ≠ 0 := by
    intro h0
    apply hNZ_tensor
    have h1 : IsZero ((t.truncLE (0 + 0)).obj (Q₀ ⊗ Q₀)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (t.truncLETensorMap htensor Q₀ Q₀ 0 0),
        comp_id, comp_zero, h0]
    exact h1.of_iso (asIso ((t.truncLEι (0 + 0)).app (Q₀ ⊗ Q₀))).symm
  exact ⟨mD, htensor, hNZ_tensor, hIso, hne⟩

end RatDerivedMonoidalWitness

end CategoryTheory.Triangulated.TStructure
