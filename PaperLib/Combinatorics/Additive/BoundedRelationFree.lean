module

public import PaperLib.Combinatorics.Additive.ConvexShell.RadixDigitBox
public import PaperLib.Combinatorics.Additive.ConvexShell.EuclideanShellSlice
public import PaperLib.Combinatorics.Additive.ConvexShell.BarycenterVariance
public import PaperLib.Combinatorics.Additive.ConvexShell.RuzsaGenusObstruction
public import PaperLib.Combinatorics.Additive.ConvexShell.DimensionBalance
public import PaperLib.Combinatorics.Additive.ConvexShell.ModularFiberLift
public import PaperLib.Combinatorics.Additive.ConvexShell.MultiTermConvexity
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Behrend-Ruzsa Bounds for Bounded-Coefficient Linear Relations

This module synthesizes the seven convex-shell pillars (`RadixDigitBox`, `EuclideanShellSlice`,
`BarycenterVariance`, `RuzsaGenusObstruction`, `DimensionBalance`, `ModularFiberLift`, and
`MultiTermConvexity`) to establish the quantitative Behrend-Ruzsa lower bound for subsets of
`{1, ..., N}` avoiding nontrivial solutions to all bounded-coefficient genus-one star equations
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` (`1 ≤ c₁, c₂ ≤ L`), following F. A. Behrend, *Proc. Nat.
Acad. Sci. U.S.A.* **32** (1946), 331-332, and I. Z. Ruzsa, *Acta Arith.* **65** (1993), 259-282.

## Main declarations and results

1. **Unified avoidance interface and structural reductions**
   (`IsBoundedRelationFreeInt`, `IsBoundedRelationFreeNat`,
   `isBoundedRelationFreeInt_iff_avoidsBoundedStarInt`,
   `isBoundedRelationFreeNat_iff_avoidsBoundedStarNat`,
   `isBoundedRelationFreeInt_iff_avoidsMultiBoundedStar`,
   `isBoundedRelationFreeInt_iff_avoidsPairWeights`,
   `isBoundedRelationFreeInt_iff_coprime`,
   `IsBoundedRelationFreeInt.eq_of_zero_sum_triple`):
   exact equivalences across all Stage-1 formulations, GCD compression to coprime weight pairs
   `Nat.Coprime c₁ c₂`, exhaustive sign reduction of arbitrary nonzero zero-sum integer triples
   `u * x + v * y + w * z = 0` (`u + v + w = 0`, `|u|, |v| ≤ L`), affine scale-shift invariance,
   modular fiber quotient pullbacks, universal avoidance for `#S ≤ 2`, and `L = 1` equivalence with
   three-term arithmetic-progression freeness.
2. **Constructive `K`-multiplier convex-shell engine and canonical Behrend-Ruzsa sets**
   (`convexShellMultiplierSet`, `behrendRuzsaSetInt`, `behrendRuzsaSetNat`,
   `convexShellMultiplierSet_subset_Icc`, `card_convexShellMultiplierSet_ge`,
   `avoidsTotalWeightStar_convexShellMultiplierSet`,
   `isBoundedRelationFreeInt_behrendRuzsaSetInt`,
   `isBoundedRelationFreeNat_behrendRuzsaSetNat`):
   explicit two-regime subset in `{1, ..., N}` built from `optShellDim`, `maxFeasibleSide`,
   `optimalShellSlice`, and `rdxEval (K * m)`, bridging Euclidean variance rigidity, carry-free
   radix encoding, and zero-loss pigeonhole shell bounds.
3. **Headline quantitative Behrend-Ruzsa lower bounds and power-saving asymptotics**
   (`behrendRuzsaConst`, `behrendRuzsa_explicit_nat`, `behrendRuzsa_explicit_int`,
   `exists_boundedRelationFreeNat_card_ge`, `exists_boundedRelationFreeInt_card_ge`,
   `behrendRuzsa_unified_one_le_nat`, `behrend_three_ap_free_nat`,
   `multiTerm_behrendRuzsa_int`, `card_behrendRuzsaSetNat_ge_rpow`,
   `no_universal_rpow_upper_bound`):
   explicit constant `C = 14` lower bounds `(N / L) * exp(-14 * √(log N * log L))` for `L ≥ 2`,
   shifted `log (2 * L)` unified bounds for `L ≥ 1` recovering Behrend's 1946 theorem at `L = 1`,
   `rMax`-variable barycenter generalizations at multiplier `K = rMax * L + 1`, and subpolynomial
   dominance `#(behrendRuzsaSetNat N L) ≥ N ^ (1 - ε)` above `powerSavingThreshold 14 ε L`.
4. **Sharpness counterexamples, strict `L`-hierarchy, and genus-two Sidon dichotomy**
   (`card_lt_unshifted_bound_at_three_one_nat`, `not_exists_unshifted_bound_from_one`,
   `strict_coeff_hierarchy_int`, `exists_strict_boundedRelationFreeNat_hierarchy`,
   `genus_two_sphere_obstruction`, `exists_N_behrendRuzsa_gt_any_sidon`,
   `behrendRuzsaSetNat_one_two`, `behrendRuzsaSetNat_two_two`):
   failure of unshifted `√(log N * log L)` at `(N, L) = (3, 1)`, strict separation between `L` and
   `L + 1` for every `L ≥ 1`, strict asymptotic separation of `behrendRuzsaSetInt N L` above every
   Sidon subset of `{1, ..., N}`, fixed-dimension polynomial barriers, and concrete evaluations.
-/

@[expose] public section

open Finset
open scoped BigOperators
open Additive.ConvexShell.RadixDigitBox
open Additive.ConvexShell.EuclideanShellSlice
open Additive.ConvexShell.BarycenterVariance
open Additive.ConvexShell.RuzsaGenusObstruction
open Additive.ConvexShell.DimensionBalance
open Additive.ConvexShell.ModularFiberLift
open Additive.ConvexShell.MultiTermConvexity

namespace Additive.BoundedRelationFree

/-! ### 1. Unified Avoidance Interface Over `ℤ` and `ℕ` and Structural Reductions -/

section AvoidanceInterface

/-- A finite integer set `S : Finset ℤ` is `L`-bounded-relation-free if for all integer weights
`1 ≤ c₁, c₂ ≤ L` and all `s₁, s₂, s₃ ∈ S`, the barycentric linear relation
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` forces `s₁ = s₃ ∧ s₂ = s₃`. -/
def IsBoundedRelationFreeInt (L : ℕ) (S : Finset ℤ) : Prop :=
  ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
      (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ →
        s₁ = s₃ ∧ s₂ = s₃

/-- A finite natural-number set `S : Finset ℕ` is `L`-bounded-relation-free if for all weights
`1 ≤ c₁, c₂ ≤ L` and all `s₁, s₂, s₃ ∈ S`, the barycentric linear relation
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` forces `s₁ = s₃ ∧ s₂ = s₃`. -/
def IsBoundedRelationFreeNat (L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
      c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ →
        s₁ = s₃ ∧ s₂ = s₃

/-- Definitional unfolding of `IsBoundedRelationFreeInt`. -/
lemma isBoundedRelationFreeInt_def (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S =
      (∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃) :=
  rfl

/-- Logical characterization of `IsBoundedRelationFreeInt`. -/
lemma isBoundedRelationFreeInt_iff (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃ :=
  Iff.rfl

/-- Definitional unfolding of `IsBoundedRelationFreeNat`. -/
lemma isBoundedRelationFreeNat_def (L : ℕ) (S : Finset ℕ) :
    IsBoundedRelationFreeNat L S =
      (∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃) :=
  rfl

/-- Logical characterization of `IsBoundedRelationFreeNat`. -/
lemma isBoundedRelationFreeNat_iff (L : ℕ) (S : Finset ℕ) :
    IsBoundedRelationFreeNat L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃ :=
  Iff.rfl

/-- Exact bridge between `IsBoundedRelationFreeInt L S` and `AvoidsBoundedStarInt S L` from
`RuzsaGenusObstruction`. -/
theorem isBoundedRelationFreeInt_iff_avoidsBoundedStarInt (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔ AvoidsBoundedStarInt S L := by
  rw [isBoundedRelationFreeInt_iff, avoidsBoundedStarInt_iff]

/-- Exact bridge between `IsBoundedRelationFreeNat L S` and `AvoidsBoundedStarNat S L` from
`RuzsaGenusObstruction`. -/
theorem isBoundedRelationFreeNat_iff_avoidsBoundedStarNat (L : ℕ) (S : Finset ℕ) :
    IsBoundedRelationFreeNat L S ↔ AvoidsBoundedStarNat S L := by
  rw [isBoundedRelationFreeNat_iff, avoidsBoundedStarNat_iff]

/-- At height `L = 0`, every integer finset vacuously satisfies `IsBoundedRelationFreeInt 0 S`. -/
@[scoped simp]
theorem isBoundedRelationFreeInt_zero (S : Finset ℤ) :
    IsBoundedRelationFreeInt 0 S :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt 0 S).mpr (avoidsBoundedStarInt_zero S)

/-- At height `L = 0`, every natural finset vacuously satisfies `IsBoundedRelationFreeNat 0 S`. -/
@[scoped simp]
theorem isBoundedRelationFreeNat_zero (S : Finset ℕ) :
    IsBoundedRelationFreeNat 0 S :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat 0 S).mpr (avoidsBoundedStarNat_zero S)

/-- The empty integer finset satisfies `IsBoundedRelationFreeInt L ∅` for every `L`. -/
@[scoped simp]
theorem isBoundedRelationFreeInt_empty (L : ℕ) :
    IsBoundedRelationFreeInt L (∅ : Finset ℤ) :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L ∅).mpr (avoidsBoundedStarInt_empty L)

/-- The empty natural finset satisfies `IsBoundedRelationFreeNat L ∅` for every `L`. -/
@[scoped simp]
theorem isBoundedRelationFreeNat_empty (L : ℕ) :
    IsBoundedRelationFreeNat L (∅ : Finset ℕ) :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L ∅).mpr (avoidsBoundedStarNat_empty L)

/-- Every singleton `{x} : Finset ℤ` satisfies `IsBoundedRelationFreeInt L {x}` for all `L`. -/
@[scoped simp]
theorem isBoundedRelationFreeInt_singleton (L : ℕ) (x : ℤ) :
    IsBoundedRelationFreeInt L ({x} : Finset ℤ) :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L {x}).mpr (avoidsBoundedStarInt_singleton x L)

/-- Every singleton `{x} : Finset ℕ` satisfies `IsBoundedRelationFreeNat L {x}` for all `L`. -/
@[scoped simp]
theorem isBoundedRelationFreeNat_singleton (L : ℕ) (x : ℕ) :
    IsBoundedRelationFreeNat L ({x} : Finset ℕ) :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L {x}).mpr (avoidsBoundedStarNat_singleton x L)

/-- Cast equivalence identifying `IsBoundedRelationFreeNat L S` with `IsBoundedRelationFreeInt L`
on `S.image Nat.cast`. -/
theorem isBoundedRelationFreeNat_iff_image_int (L : ℕ) (S : Finset ℕ) :
    IsBoundedRelationFreeNat L S ↔ IsBoundedRelationFreeInt L (S.image Nat.cast) := by
  rw [isBoundedRelationFreeNat_iff_avoidsBoundedStarNat,
    isBoundedRelationFreeInt_iff_avoidsBoundedStarInt, avoidsBoundedStarNat_iff_map_int]

/-- Equivalence between `IsBoundedRelationFreeInt L S` and homogeneous linear relation avoidance
`AvoidsNonconstRel` across all star vectors `![c₁, c₂, -(c₁ + c₂)]` with `1 ≤ c₁, c₂ ≤ L`. -/
theorem isBoundedRelationFreeInt_iff_avoidsNonconstRel (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        AvoidsNonconstRel S ![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)] := by
  rw [isBoundedRelationFreeInt_iff_avoidsBoundedStarInt, avoidsBoundedStarInt_iff_avoidsNonconstRel]

/-- Exact bridge between `IsBoundedRelationFreeInt L S` and the two-term case
`AvoidsMultiBoundedStar S 2 L` from `MultiTermConvexity`. -/
theorem isBoundedRelationFreeInt_iff_avoidsMultiBoundedStar (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔ AvoidsMultiBoundedStar S 2 L := by
  rw [isBoundedRelationFreeInt_iff, avoidsMultiBoundedStar_two_iff]
  constructor
  · intro h c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ s₂ s₃ hs₁ hs₂ hs₃ heq
    refine h c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ ?_
    rwa [Nat.cast_add]
  · intro h c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    refine h hc₁ hc₁L hc₂ hc₂L hs₁ hs₂ hs₃ ?_
    rwa [← Nat.cast_add]

/-- Any integer set avoiding total-weight barycenter relations up to `2 * L` satisfies
`IsBoundedRelationFreeInt L S`. -/
theorem IsBoundedRelationFreeInt.of_avoidsTotalWeightStar {L : ℕ} {S : Finset ℤ}
    (h : AvoidsTotalWeightStar S (2 * L)) :
    IsBoundedRelationFreeInt L S :=
  (isBoundedRelationFreeInt_iff_avoidsMultiBoundedStar L S).mpr h.avoidsMultiBoundedStar

/-- Exact bridge between `IsBoundedRelationFreeInt L S` and simultaneous `AvoidsPairWeights S c₁ c₂`
from `ModularFiberLift` across `1 ≤ c₁, c₂ ≤ L`. -/
theorem isBoundedRelationFreeInt_iff_avoidsPairWeights (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L → AvoidsPairWeights S c₁ c₂ := by
  rw [isBoundedRelationFreeInt_iff]
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ ?_
  rw [avoidsPairWeights_iff]

/-- **Coprime Compression Criterion (`AvoidsPairWeights` form)**: `IsBoundedRelationFreeInt L S`
holds if and only if `S` satisfies `AvoidsPairWeights S c₁ c₂` for all **coprime** weight pairs
`1 ≤ c₁, c₂ ≤ L` with `Nat.Coprime c₁ c₂`. -/
theorem isBoundedRelationFreeInt_iff_coprime_pairWeights (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        Nat.Coprime c₁ c₂ → AvoidsPairWeights S c₁ c₂ := by
  rw [isBoundedRelationFreeInt_iff_avoidsPairWeights]
  constructor
  · intro h c₁ c₂ hc₁ hc₁L hc₂ hc₂L _
    exact h c₁ c₂ hc₁ hc₁L hc₂ hc₂L
  · intro hcop c₁ c₂ hc₁ hc₁L hc₂ hc₂L
    have hc₁_pos : 0 < c₁ := by omega
    have hc₂_pos : 0 < c₂ := by omega
    have hlb := coprimeLeftWeight_bounds hc₁_pos c₂
    have hrb := coprimeRightWeight_bounds c₁ hc₂_pos
    rw [avoidsPairWeights_iff_coprime hc₁_pos hc₂_pos]
    exact hcop (coprimeLeftWeight c₁ c₂) (coprimeRightWeight c₁ c₂)
      hlb.1 (hlb.2.trans hc₁L) hrb.1 (hrb.2.trans hc₂L)
      (coprime_reduced_weights hc₁_pos hc₂_pos)

/-- **Coprime Compression Criterion (explicit equation form)**: `IsBoundedRelationFreeInt L S`
holds if and only if `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` forces `s₁ = s₃ ∧ s₂ = s₃` on `S`
for every **coprime** pair `1 ≤ c₁, c₂ ≤ L` with `Nat.Coprime c₁ c₂`. -/
theorem isBoundedRelationFreeInt_iff_coprime (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L S ↔
      ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L → Nat.Coprime c₁ c₂ →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃ := by
  rw [isBoundedRelationFreeInt_iff_coprime_pairWeights]
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ ?_
  rw [avoidsPairWeights_iff]

/-- **Exhaustive Signed Zero-Sum Triple Corollary**: if `IsBoundedRelationFreeInt L S`, then for
every integer triple `(u, v, w)` with `u + v + w = 0`, `u ≠ 0`, `v ≠ 0`, `w ≠ 0`, `|u| ≤ L`, and
`|v| ≤ L`, any solution `u * x + v * y + w * z = 0` with `x, y, z ∈ S` satisfies `x = z ∧ y = z`. -/
theorem IsBoundedRelationFreeInt.eq_of_zero_sum_triple {L : ℕ} {S : Finset ℤ}
    (hS : IsBoundedRelationFreeInt L S)
    {u v w x y z : ℤ} (hsum : u + v + w = 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu : |u| ≤ (L : ℤ)) (hv : |v| ≤ (L : ℤ))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (heq : u * x + v * y + w * z = 0) :
    x = z ∧ y = z := by
  have hcop := (isBoundedRelationFreeInt_iff_coprime_pairWeights L S).mp hS
  exact zero_sum_triple_eq_of_coprime_avoidance hcop hsum hu0 hv0 hw0 hu hv hx hy hz heq

/-- If `IsBoundedRelationFreeInt L S`, then no nonzero zero-sum integer triple `u + v + w = 0` with
`|u| ≤ L` and `|v| ≤ L` admits a pairwise distinct solution `(x, y, z) ∈ S³`. -/
theorem IsBoundedRelationFreeInt.not_pairwise_distinct_of_zero_sum_triple {L : ℕ} {S : Finset ℤ}
    (hS : IsBoundedRelationFreeInt L S)
    {u v w x y z : ℤ} (hsum : u + v + w = 0) (hnez : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hu : |u| ≤ (L : ℤ)) (hv : |v| ≤ (L : ℤ))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (heq : u * x + v * y + w * z = 0) :
    x = y ∨ x = z ∨ y = z := by
  have hcop := (isBoundedRelationFreeInt_iff_coprime_pairWeights L S).mp hS
  exact zero_sum_triple_not_pairwise_distinct hcop hsum hnez hu hv hx hy hz heq

/-- Subset heredity for `IsBoundedRelationFreeInt`. -/
theorem IsBoundedRelationFreeInt.subset {L : ℕ} {S T : Finset ℤ}
    (hT : IsBoundedRelationFreeInt L T) (hST : S ⊆ T) :
    IsBoundedRelationFreeInt L S :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L S).mpr
    (((isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L T).mp hT).mono_finset hST)

/-- Subset heredity for `IsBoundedRelationFreeNat`. -/
theorem IsBoundedRelationFreeNat.subset {L : ℕ} {S T : Finset ℕ}
    (hT : IsBoundedRelationFreeNat L T) (hST : S ⊆ T) :
    IsBoundedRelationFreeNat L S :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L S).mpr
    (((isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L T).mp hT).mono_finset hST)

/-- Antitonicity of `IsBoundedRelationFreeInt` in the weight bound `L`. -/
theorem IsBoundedRelationFreeInt.anti_left {L₁ L₂ : ℕ} {S : Finset ℤ}
    (hL : L₁ ≤ L₂) (hS : IsBoundedRelationFreeInt L₂ S) :
    IsBoundedRelationFreeInt L₁ S :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L₁ S).mpr
    (((isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L₂ S).mp hS).anti_bound hL)

/-- Antitonicity of `IsBoundedRelationFreeNat` in the weight bound `L`. -/
theorem IsBoundedRelationFreeNat.anti_left {L₁ L₂ : ℕ} {S : Finset ℕ}
    (hL : L₁ ≤ L₂) (hS : IsBoundedRelationFreeNat L₂ S) :
    IsBoundedRelationFreeNat L₁ S :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L₁ S).mpr
    (((isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L₂ S).mp hS).anti_bound hL)

/-- Full affine dilation-shift invariance of `IsBoundedRelationFreeInt` under `x ↦ u * x + b` for
every nonzero integer `u ≠ 0` and shift `b : ℤ`. -/
theorem isBoundedRelationFreeInt_image_affine_iff (L : ℕ) (S : Finset ℤ)
    {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    IsBoundedRelationFreeInt L (S.image fun x ↦ u * x + b) ↔ IsBoundedRelationFreeInt L S := by
  rw [isBoundedRelationFreeInt_iff_avoidsBoundedStarInt,
    isBoundedRelationFreeInt_iff_avoidsBoundedStarInt, avoidsBoundedStarInt_image_affine_iff S L hu]

/-- Invariance of `IsBoundedRelationFreeInt` under `ModularFiberLift.affineScaleShift q r` whenever
`q ≠ 0`. -/
theorem isBoundedRelationFreeInt_affineScaleShift_iff {q : ℤ} (hq : q ≠ 0) (r : ℤ)
    (L : ℕ) (S : Finset ℤ) :
    IsBoundedRelationFreeInt L (affineScaleShift q r S) ↔ IsBoundedRelationFreeInt L S := by
  rw [affineScaleShift_def]
  exact isBoundedRelationFreeInt_image_affine_iff L S hq r

/-- **Uniform Modular Quotient Pullback**: for every modulus `q ≥ 1` and every `L`-relation-free
set `S : Finset ℤ`, there exist a residue `r ∈ Finset.Ico 0 q` and a quotient set `A : Finset ℤ`
recovering `modResidueFiber S q r` via `affineScaleShift q r A` with `#S ≤ q * #A` and
`IsBoundedRelationFreeInt L A`. -/
theorem exists_mod_quotient_pullback_of_isBoundedRelationFreeInt {q L : ℕ} (hq : 1 ≤ q)
    {S : Finset ℤ} (hS : IsBoundedRelationFreeInt L S) :
    ∃ r ∈ Finset.Ico (0 : ℤ) (q : ℤ), ∃ A : Finset ℤ,
      affineScaleShift (q : ℤ) r A = modResidueFiber S q r ∧
        #S ≤ q * #A ∧ IsBoundedRelationFreeInt L A := by
  obtain ⟨r, hr_mem, hr_card⟩ := exists_modResidueFiber_card_ge hq S
  let A : Finset ℤ := (modResidueFiber S q r).image fun x ↦ x / (q : ℤ)
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : 0 < q).ne'
  have hrec : affineScaleShift (q : ℤ) r A = modResidueFiber S q r :=
    affineScaleShift_div_modResidueFiber hq S r
  have hcardA : #A = #(modResidueFiber S q r) := by
    rw [← card_affineScaleShift hqz r A, hrec]
  have hfib : IsBoundedRelationFreeInt L (modResidueFiber S q r) :=
    hS.subset (modResidueFiber_subset S q r)
  have hA : IsBoundedRelationFreeInt L A := by
    rw [← hrec] at hfib
    exact (isBoundedRelationFreeInt_affineScaleShift_iff hqz r L A).mp hfib
  refine ⟨r, hr_mem, A, hrec, ?_, hA⟩
  rwa [hcardA]

/-- Every two-element integer finset `{a, b}` satisfies `IsBoundedRelationFreeInt L {a, b}` for
every height bound `L : ℕ`. -/
theorem isBoundedRelationFreeInt_pair (L : ℕ) (a b : ℤ) :
    IsBoundedRelationFreeInt L ({a, b} : Finset ℤ) :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L {a, b}).mpr (avoidsBoundedStarInt_pair a b L)

/-- Every two-element natural finset `{a, b}` satisfies `IsBoundedRelationFreeNat L {a, b}` for
every height bound `L : ℕ`. -/
theorem isBoundedRelationFreeNat_pair (L : ℕ) (a b : ℕ) :
    IsBoundedRelationFreeNat L ({a, b} : Finset ℕ) :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L {a, b}).mpr (avoidsBoundedStarNat_pair a b L)

/-- Universal avoidance for small sets over `ℤ`: if `#S ≤ 2`, then `IsBoundedRelationFreeInt L S`
holds for every `L : ℕ`. -/
theorem isBoundedRelationFreeInt_of_card_le_two {S : Finset ℤ} (hS : #S ≤ 2) (L : ℕ) :
    IsBoundedRelationFreeInt L S :=
  (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt L S).mpr
    (avoidsBoundedStarInt_of_card_le_two hS L)

/-- Universal avoidance for small sets over `ℕ`: if `#S ≤ 2`, then `IsBoundedRelationFreeNat L S`
holds for every `L : ℕ`. -/
theorem isBoundedRelationFreeNat_of_card_le_two {S : Finset ℕ} (hS : #S ≤ 2) (L : ℕ) :
    IsBoundedRelationFreeNat L S :=
  (isBoundedRelationFreeNat_iff_avoidsBoundedStarNat L S).mpr
    (avoidsBoundedStarNat_of_card_le_two hS L)

/-- At `L = 1`, `IsBoundedRelationFreeInt 1 S` is equivalent to avoidance of nontrivial three-term
arithmetic progressions `s₁ + s₂ = 2 * s₃` over `ℤ`. -/
theorem isBoundedRelationFreeInt_one_iff (S : Finset ℤ) :
    IsBoundedRelationFreeInt 1 S ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  rw [isBoundedRelationFreeInt_iff_avoidsBoundedStarInt, avoidsBoundedStarInt_one_iff]

/-- At `L = 1`, `IsBoundedRelationFreeNat 1 S` is equivalent to avoidance of nontrivial three-term
arithmetic progressions `s₁ + s₂ = 2 * s₃` over `ℕ`. -/
theorem isBoundedRelationFreeNat_one_iff (S : Finset ℕ) :
    IsBoundedRelationFreeNat 1 S ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  rw [isBoundedRelationFreeNat_iff_avoidsBoundedStarNat, avoidsBoundedStarNat_one_iff]

end AvoidanceInterface

/-! ### 2. Constructive `K`-Multiplier Convex-Shell Engine and `behrendRuzsaSet` -/

section MultiplierConvexShellEngine

/-- Exact identification of `EuclideanShellSlice.shellBox d m` with `RadixDigitBox.rdxDigitBox d m`.
-/
theorem shellBox_eq_rdxDigitBox (d m : ℕ) :
    shellBox d m = rdxDigitBox d m := by
  ext v
  rw [mem_shellBox, mem_rdxDigitBox]

/-- Every point of `optimalShellSlice d m` belongs to `rdxDigitBox d m`. -/
theorem optimalShellSlice_subset_rdxDigitBox (d m : ℕ) :
    optimalShellSlice d m ⊆ rdxDigitBox d m := by
  rw [← shellBox_eq_rdxDigitBox]
  exact optimalShellSlice_subset_shellBox d m

/-- **Barycentric Variance Rigidity on `optimalShellSlice`**: any positive-weight
`IsWeightedBarycenter` among lattice vectors in `optimalShellSlice d m` (embedded into `Fin d → ℤ`
via `natToIntVec`) collapses every indexed point to the anchor. -/
theorem isWeightedBarycenter_optimalShellSlice_eq {ι : Type*} [Fintype ι] {d m : ℕ}
    {w : ι → ℤ} (hw : ∀ i : ι, 0 < w i)
    {u : ι → Fin d → ℕ} (hu : ∀ i : ι, u i ∈ optimalShellSlice d m)
    {v : Fin d → ℕ} (hv : v ∈ optimalShellSlice d m)
    (hbary : IsWeightedBarycenter w (fun i ↦ natToIntVec (u i)) (natToIntVec v)) :
    ∀ i : ι, u i = v := by
  have hu_norm : ∀ i : ι, baryNormSq (natToIntVec (u i)) = (optimalShellRadius d m : ℤ) := by
    intro i
    have hi := (mem_optimalShellSlice.mp (hu i)).2
    rw [shellNormSq_def] at hi
    exact baryNormSq_natToIntVec_of_sum_eq hi
  have hv_norm : baryNormSq (natToIntVec v) = (optimalShellRadius d m : ℤ) := by
    have hv' := (mem_optimalShellSlice.mp hv).2
    rw [shellNormSq_def] at hv'
    exact baryNormSq_natToIntVec_of_sum_eq hv'
  have hall := eq_anchor_of_isWeightedBarycenter_sphere hw hbary hu_norm hv_norm
  exact fun i ↦ natToIntVec_injective (hall i)

/-- Exact bridge identifying `(optimalShellSlice d m).image (rdxEval B)` with
`MultiTermConvexity.multiDigitShellImage d m (optimalShellRadius d m) B`. -/
theorem image_rdxEval_optimalShellSlice_eq_multiDigitShellImage (d m B : ℕ) :
    (optimalShellSlice d m).image (rdxEval B) =
      multiDigitShellImage d m (optimalShellRadius d m) B := by
  ext x
  rw [multiDigitShellImage_eq_image, Finset.mem_image, Finset.mem_image]
  refine exists_congr fun v ↦ and_congr ?_ ?_
  · rw [mem_optimalShellSlice, mem_shellBox, shellNormSq_def, Finset.mem_filter,
      Fintype.mem_piFinset]
    simp only [Finset.mem_range]
  · rw [rdxEval_def, rdxEvalHom_def]

/-- Zero-loss bridge between `DimensionBalance.shellPigeonholeQuot d m` and
`#(optimalShellSlice d m)`. -/
theorem shellPigeonholeQuot_le_card_optimalShellSlice (d m : ℕ) :
    shellPigeonholeQuot d m ≤ (#(optimalShellSlice d m) : ℝ) := by
  have hdiv := div_succ_maxShellRadius_le_card_optimalShellSlice d m
  have hden : ((maxShellRadius d m : ℝ) + 1) = (d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1 := by
    rw [maxShellRadius_def]
    push_cast
    rfl
  rw [shellPigeonholeQuot_def, ← hden]
  exact hdiv

/-- When `1 ≤ m`, `max 1 (shellPigeonholeQuot d m)` is bounded above by `#(optimalShellSlice d m)`.
-/
theorem max_one_shellPigeonholeQuot_le_card_optimalShellSlice {d m : ℕ} (hm : 1 ≤ m) :
    max 1 (shellPigeonholeQuot d m) ≤ (#(optimalShellSlice d m) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (#(optimalShellSlice d m) : ℝ) := by
    exact_mod_cast card_optimalShellSlice_pos hm
  exact max_le h1 (shellPigeonholeQuot_le_card_optimalShellSlice d m)

/-- **Constructive Two-Regime `K`-Multiplier Convex-Shell Subset**:
- if `N = 0`, the empty set `∅`;
- if `1 ≤ N` and `m = maxFeasibleSide N K (optShellDim N K) = 0`, the singleton `{1}`;
- if `1 ≤ N` and `1 ≤ m`, the `1`-shifted base-`(K * m)` image of `optimalShellSlice d m` for
  `d = optShellDim N K`. -/
noncomputable def convexShellMultiplierSet (N K : ℕ) : Finset ℤ :=
  if N = 0 then ∅
  else
    let d := optShellDim N K
    let m := maxFeasibleSide N K d
    if m = 0 then {(1 : ℤ)}
    else (optimalShellSlice d m).image (rdxEval (K * m))

/-- Definitional unfolding of `convexShellMultiplierSet`. -/
lemma convexShellMultiplierSet_def (N K : ℕ) :
    convexShellMultiplierSet N K =
      if N = 0 then ∅
      else
        let d := optShellDim N K
        let m := maxFeasibleSide N K d
        if m = 0 then {(1 : ℤ)}
        else (optimalShellSlice d m).image (rdxEval (K * m)) :=
  rfl

/-- At `N = 0`, `convexShellMultiplierSet 0 K = ∅`. -/
@[scoped simp]
theorem convexShellMultiplierSet_zero_left (K : ℕ) :
    convexShellMultiplierSet 0 K = ∅ := by
  rw [convexShellMultiplierSet_def]
  simp

/-- In the small-`N` regime `maxFeasibleSide N K (optShellDim N K) = 0` (`1 ≤ N`),
`convexShellMultiplierSet N K` evaluates to the singleton `{(1 : ℤ)}`. -/
theorem convexShellMultiplierSet_of_maxFeasibleSide_eq_zero {N K : ℕ}
    (hN : 1 ≤ N) (hm : maxFeasibleSide N K (optShellDim N K) = 0) :
    convexShellMultiplierSet N K = {(1 : ℤ)} := by
  have hN0 : N ≠ 0 := by omega
  rw [convexShellMultiplierSet_def]
  simp [hN0, hm]

/-- In the positive-side regime `1 ≤ maxFeasibleSide N K (optShellDim N K)` (`1 ≤ N`),
`convexShellMultiplierSet N K` equals the base-`(K * m)` image of `optimalShellSlice d m`. -/
theorem convexShellMultiplierSet_of_one_le_maxFeasibleSide {N K : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ maxFeasibleSide N K (optShellDim N K)) :
    convexShellMultiplierSet N K =
      (optimalShellSlice (optShellDim N K) (maxFeasibleSide N K (optShellDim N K))).image
        (rdxEval (K * maxFeasibleSide N K (optShellDim N K))) := by
  have hN0 : N ≠ 0 := by omega
  have hm0 : maxFeasibleSide N K (optShellDim N K) ≠ 0 := by omega
  rw [convexShellMultiplierSet_def]
  simp [hN0, hm0]

/-- Whenever `1 ≤ N`, `1 ≤ K`, and `N < K ^ 2`, no positive box side fits in dimension
`optShellDim N K ≥ 2`, so `maxFeasibleSide N K (optShellDim N K) = 0`. -/
theorem maxFeasibleSide_optShellDim_eq_zero_of_lt_sq {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hlt : N < K ^ 2) :
    maxFeasibleSide N K (optShellDim N K) = 0 := by
  set d := optShellDim N K
  have hd2 : 2 ≤ d := two_le_optShellDim N K
  have hd1 : 1 ≤ d := by omega
  by_contra hm_ne
  have hm1 : 1 ≤ maxFeasibleSide N K d := by omega
  have hfeas : (K * 1) ^ d ≤ N := (le_maxFeasibleSide_iff hd1 hK hN).mp hm1
  have hK_pow : K ^ 2 ≤ (K * 1) ^ d := by
    rw [mul_one]
    exact Nat.pow_le_pow_right hK hd2
  omega

/-- Whenever `1 ≤ N`, `1 ≤ K`, and `N < K ^ 2`, `convexShellMultiplierSet N K = {(1 : ℤ)}`. -/
theorem convexShellMultiplierSet_eq_singleton_of_lt_sq {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hlt : N < K ^ 2) :
    convexShellMultiplierSet N K = {(1 : ℤ)} :=
  convexShellMultiplierSet_of_maxFeasibleSide_eq_zero hN
    (maxFeasibleSide_optShellDim_eq_zero_of_lt_sq hN hK hlt)

/-- Tighter Ruzsa headroom upper bound on `convexShellMultiplierSet N K`: in the positive-side
regime `1 ≤ m`, every element is at most `m * (K * m) ^ (d - 1) ≤ (K * m) ^ d ≤ N`. -/
theorem le_mul_pow_pred_of_mem_convexShellMultiplierSet {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hm : 1 ≤ maxFeasibleSide N K (optShellDim N K))
    {x : ℤ} (hx : x ∈ convexShellMultiplierSet N K) :
    x ≤ (maxFeasibleSide N K (optShellDim N K) : ℤ) *
          ((K * maxFeasibleSide N K (optShellDim N K) : ℕ) : ℤ) ^ (optShellDim N K - 1) ∧
      (maxFeasibleSide N K (optShellDim N K) : ℤ) *
          ((K * maxFeasibleSide N K (optShellDim N K) : ℕ) : ℤ) ^ (optShellDim N K - 1) ≤
        (N : ℤ) := by
  set d := optShellDim N K
  set m := maxFeasibleSide N K d
  have hd1 : 1 ≤ d := one_le_optShellDim N K
  have hmB : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
  rw [convexShellMultiplierSet_of_one_le_maxFeasibleSide hN hm] at hx
  obtain ⟨v, hv_opt, rfl⟩ := Finset.mem_image.mp hx
  have hv_box : v ∈ rdxDigitBox d m := optimalShellSlice_subset_rdxDigitBox d m hv_opt
  refine ⟨rdxEval_le_mul_pow_pred hd1 hmB hv_box, ?_⟩
  have hmul_le : m * (K * m) ^ (d - 1) ≤ (K * m) ^ d := by
    have hstep : m * (K * m) ^ (d - 1) ≤ (K * m) * (K * m) ^ (d - 1) :=
      Nat.mul_le_mul_right _ hmB
    have hpow : (K * m) * (K * m) ^ (d - 1) = (K * m) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    omega
  have hfeas : (K * m) ^ d ≤ N := pow_mul_maxFeasibleSide_le hd1 hN
  exact_mod_cast hmul_le.trans hfeas

/-- **Interval Containment**: for all `1 ≤ N` and `1 ≤ K`, every element of
`convexShellMultiplierSet N K` lies in `Finset.Icc (1 : ℤ) (N : ℤ)`. -/
theorem convexShellMultiplierSet_subset_Icc {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    convexShellMultiplierSet N K ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
  set m := maxFeasibleSide N K (optShellDim N K)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [convexShellMultiplierSet_of_maxFeasibleSide_eq_zero hN hm0]
    intro x hx
    rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]
    exact ⟨le_rfl, by exact_mod_cast hN⟩
  · intro x hx
    have hup := le_mul_pow_pred_of_mem_convexShellMultiplierSet hN hK hm_pos hx
    rw [convexShellMultiplierSet_of_one_le_maxFeasibleSide hN hm_pos] at hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨one_le_rdxEval _ v, hup.1.trans hup.2⟩

/-- Whenever `1 ≤ N`, `convexShellMultiplierSet N K` is nonempty. -/
theorem convexShellMultiplierSet_nonempty {N K : ℕ} (hN : 1 ≤ N) :
    (convexShellMultiplierSet N K).Nonempty := by
  rcases Nat.eq_zero_or_pos (maxFeasibleSide N K (optShellDim N K)) with hm0 | hm_pos
  · rw [convexShellMultiplierSet_of_maxFeasibleSide_eq_zero hN hm0]
    exact Finset.singleton_nonempty 1
  · rw [convexShellMultiplierSet_of_one_le_maxFeasibleSide hN hm_pos]
    exact (optimalShellSlice_nonempty hm_pos).image _

/-- Exact cardinality preservation in the positive-side regime (`1 ≤ N`, `1 ≤ K`, `1 ≤ m`). -/
theorem card_convexShellMultiplierSet_of_one_le_side {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hm : 1 ≤ maxFeasibleSide N K (optShellDim N K)) :
    #(convexShellMultiplierSet N K) =
      #(optimalShellSlice (optShellDim N K) (maxFeasibleSide N K (optShellDim N K))) := by
  set d := optShellDim N K
  set m := maxFeasibleSide N K d
  have hmB : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
  rw [convexShellMultiplierSet_of_one_le_maxFeasibleSide hN hm]
  exact (image_rdxEval_subset_Icc_and_card hmB (optimalShellSlice_subset_rdxDigitBox d m)).2

/-- **Quantitative `K`-Multiplier Lower Bound**: for all `1 ≤ N` and `3 ≤ K`,
`(N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log N * Real.log K)) ≤ #(convexShellMultiplierSet N K)`.
-/
theorem card_convexShellMultiplierSet_ge {N K : ℕ} (hN : 1 ≤ N) (hK : 3 ≤ K) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤
      (#(convexShellMultiplierSet N K) : ℝ) := by
  set d := optShellDim N K
  set m := maxFeasibleSide N K d
  have htwo := two_regime_behrend_ruzsa_bound hN hK
  rw [behrendRuzsaExpFactor_def] at htwo
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [convexShellMultiplierSet_of_maxFeasibleSide_eq_zero hN hm0, Finset.card_singleton,
      Nat.cast_one]
    have hq0 : shellPigeonholeQuot d m = 0 := by
      have hd_ne : d ≠ 0 := (optShellDim_pos N K).ne'
      rw [hm0, shellPigeonholeQuot_def, Nat.cast_zero, zero_pow hd_ne, zero_div]
    change (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤
      max 1 (shellPigeonholeQuot d m) at htwo
    rw [hq0, max_eq_left zero_le_one] at htwo
    exact htwo
  · rw [card_convexShellMultiplierSet_of_one_le_side hN (by omega) hm_pos]
    exact htwo.trans (max_one_shellPigeonholeQuot_le_card_optimalShellSlice hm_pos)

/-- **Total-Weight `(K - 1)` Avoidance**: unconditionally for all `N, K : ℕ`,
`convexShellMultiplierSet N K` avoids all nontrivial positive-weight barycenter relations of total
weight at most `K - 1`. -/
theorem avoidsTotalWeightStar_convexShellMultiplierSet (N K : ℕ) :
    AvoidsTotalWeightStar (convexShellMultiplierSet N K) (K - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [convexShellMultiplierSet_zero_left]
    exact avoidsTotalWeightStar_empty (K - 1)
  · rcases Nat.eq_zero_or_pos (maxFeasibleSide N K (optShellDim N K)) with hm0 | hm_pos
    · rw [convexShellMultiplierSet_of_maxFeasibleSide_eq_zero hN hm0]
      exact avoidsTotalWeightStar_singleton 1 (K - 1)
    · rcases Nat.eq_zero_or_pos K with rfl | hK_pos
      · exact avoidsTotalWeightStar_zero _
      · set d := optShellDim N K
        set m := maxFeasibleSide N K d
        rw [convexShellMultiplierSet_of_one_le_maxFeasibleSide hN hm_pos,
          image_rdxEval_optimalShellSlice_eq_multiDigitShellImage]
        have hcarry : (K - 1) * (m - 1) < K * m := by
          have h1 : (K - 1) * (m - 1) ≤ (K - 1) * m :=
            Nat.mul_le_mul_left (K - 1) (Nat.sub_le m 1)
          have h2 : (K - 1) * m + m = K * m := by
            have hk : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
            calc (K - 1) * m + m = (K - 1 + 1) * m := by ring
              _ = K * m := by rw [hk]
          omega
        exact avoidsTotalWeightStar_multiDigitShellImage hm_pos hcarry

/-- Canonical Behrend-Ruzsa integer subset `convexShellMultiplierSet N (2 * L + 1)` avoiding all
bounded star relations up to weight `L`. -/
noncomputable def behrendRuzsaSetInt (N L : ℕ) : Finset ℤ :=
  convexShellMultiplierSet N (2 * L + 1)

/-- Canonical Behrend-Ruzsa natural-number subset in `{1, ..., N}`, obtained via `Int.toNat` from
`behrendRuzsaSetInt N L`. -/
noncomputable def behrendRuzsaSetNat (N L : ℕ) : Finset ℕ :=
  (behrendRuzsaSetInt N L).image Int.toNat

/-- Definitional unfolding of `behrendRuzsaSetInt`. -/
lemma behrendRuzsaSetInt_def (N L : ℕ) :
    behrendRuzsaSetInt N L = convexShellMultiplierSet N (2 * L + 1) :=
  rfl

/-- Definitional unfolding of `behrendRuzsaSetNat`. -/
lemma behrendRuzsaSetNat_def (N L : ℕ) :
    behrendRuzsaSetNat N L = (behrendRuzsaSetInt N L).image Int.toNat :=
  rfl

/-- At `N = 0`, `behrendRuzsaSetInt 0 L = ∅`. -/
@[scoped simp]
theorem behrendRuzsaSetInt_zero_left (L : ℕ) :
    behrendRuzsaSetInt 0 L = ∅ := by
  rw [behrendRuzsaSetInt_def, convexShellMultiplierSet_zero_left]

/-- At `N = 0`, `behrendRuzsaSetNat 0 L = ∅`. -/
@[scoped simp]
theorem behrendRuzsaSetNat_zero_left (L : ℕ) :
    behrendRuzsaSetNat 0 L = ∅ := by
  rw [behrendRuzsaSetNat_def, behrendRuzsaSetInt_zero_left, Finset.image_empty]

/-- For every `1 ≤ N` and every `L : ℕ`, `behrendRuzsaSetInt N L ⊆ Finset.Icc (1 : ℤ) (N : ℤ)`. -/
theorem behrendRuzsaSetInt_subset_Icc {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    behrendRuzsaSetInt N L ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
  convexShellMultiplierSet_subset_Icc hN (by omega : 1 ≤ 2 * L + 1)

/-- Casting `behrendRuzsaSetNat N L` back to `ℤ` recovers `behrendRuzsaSetInt N L` identically for
all `N, L : ℕ`. -/
@[scoped simp]
theorem image_natCast_behrendRuzsaSetNat (N L : ℕ) :
    (behrendRuzsaSetNat N L).image Nat.cast = behrendRuzsaSetInt N L := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · ext x
    rw [behrendRuzsaSetNat_def, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
      have hy_lo : (1 : ℤ) ≤ y := (Finset.mem_Icc.mp (behrendRuzsaSetInt_subset_Icc hN L hy)).1
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
    · intro hx
      have hx_lo : (1 : ℤ) ≤ x := (Finset.mem_Icc.mp (behrendRuzsaSetInt_subset_Icc hN L hx)).1
      exact ⟨x.toNat, Finset.mem_image_of_mem Int.toNat hx,
        Int.toNat_of_nonneg (by omega : 0 ≤ x)⟩

/-- Exact cardinality equality `#(behrendRuzsaSetNat N L) = #(behrendRuzsaSetInt N L)` for all
`N, L : ℕ`. -/
@[scoped simp]
theorem card_behrendRuzsaSetNat (N L : ℕ) :
    #(behrendRuzsaSetNat N L) = #(behrendRuzsaSetInt N L) := by
  rw [← image_natCast_behrendRuzsaSetNat N L,
    Finset.card_image_of_injective _ Nat.cast_injective]

/-- For every `1 ≤ N` and every `L : ℕ`, `behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N`. -/
theorem behrendRuzsaSetNat_subset_Icc {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N := by
  intro n hn
  rw [behrendRuzsaSetNat_def, Finset.mem_image] at hn
  obtain ⟨x, hx, rfl⟩ := hn
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (behrendRuzsaSetInt_subset_Icc hN L hx)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Whenever `1 ≤ N`, `behrendRuzsaSetNat N L` is nonempty. -/
theorem behrendRuzsaSetNat_nonempty {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    (behrendRuzsaSetNat N L).Nonempty :=
  (convexShellMultiplierSet_nonempty hN).image Int.toNat

/-- Unconditional total-weight `2 * L` avoidance for `behrendRuzsaSetInt N L`. -/
theorem avoidsTotalWeightStar_behrendRuzsaSetInt (N L : ℕ) :
    AvoidsTotalWeightStar (behrendRuzsaSetInt N L) (2 * L) := by
  have h := avoidsTotalWeightStar_convexShellMultiplierSet N (2 * L + 1)
  rwa [Nat.add_sub_cancel] at h

/-- Unconditional `(2, L)` multi-bounded avoidance for `behrendRuzsaSetInt N L`. -/
theorem avoidsMultiBoundedStar_behrendRuzsaSetInt (N L : ℕ) :
    AvoidsMultiBoundedStar (behrendRuzsaSetInt N L) 2 L :=
  (avoidsTotalWeightStar_behrendRuzsaSetInt N L).avoidsMultiBoundedStar

/-- `behrendRuzsaSetInt N L` satisfies `IsBoundedRelationFreeInt L` for all `N, L : ℕ`. -/
theorem isBoundedRelationFreeInt_behrendRuzsaSetInt (N L : ℕ) :
    IsBoundedRelationFreeInt L (behrendRuzsaSetInt N L) :=
  IsBoundedRelationFreeInt.of_avoidsTotalWeightStar
    (avoidsTotalWeightStar_behrendRuzsaSetInt N L)

/-- `behrendRuzsaSetNat N L` satisfies `IsBoundedRelationFreeNat L` for all `N, L : ℕ`. -/
theorem isBoundedRelationFreeNat_behrendRuzsaSetNat (N L : ℕ) :
    IsBoundedRelationFreeNat L (behrendRuzsaSetNat N L) := by
  rw [isBoundedRelationFreeNat_iff_image_int, image_natCast_behrendRuzsaSetNat]
  exact isBoundedRelationFreeInt_behrendRuzsaSetInt N L

end MultiplierConvexShellEngine

/-! ### 3. Headline Quantitative Behrend-Ruzsa Lower Bounds and Power-Saving Asymptotics -/

section QuantitativeHeadlineBounds

/-- Explicit absolute exponent constant `C = 14` in the Behrend-Ruzsa lower bound. -/
def behrendRuzsaConst : ℝ := 14

/-- Definitional unfolding of `behrendRuzsaConst`. -/
lemma behrendRuzsaConst_def : behrendRuzsaConst = 14 := rfl

/-- Strict positivity `0 < behrendRuzsaConst`. -/
theorem behrendRuzsaConst_pos : 0 < behrendRuzsaConst := by
  rw [behrendRuzsaConst_def]
  norm_num

/-- Odd-multiplier base lower bound `N * exp(-7 * √(log N * log (2 * L + 1)))` on
`#(behrendRuzsaSetInt N L)` for all `1 ≤ N` and `1 ≤ L`. -/
theorem card_behrendRuzsaSetInt_ge_exp_seven_odd {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L + 1 : ℕ) : ℝ))) ≤
      (#(behrendRuzsaSetInt N L) : ℝ) :=
  card_convexShellMultiplierSet_ge hN (by omega : 3 ≤ 2 * L + 1)

/-- Odd-multiplier base lower bound `N * exp(-7 * √(log N * log (2 * L + 1)))` on
`#(behrendRuzsaSetNat N L)` for all `1 ≤ N` and `1 ≤ L`. -/
theorem card_behrendRuzsaSetNat_ge_exp_seven_odd {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L + 1 : ℕ) : ℝ))) ≤
      (#(behrendRuzsaSetNat N L) : ℝ) := by
  rw [card_behrendRuzsaSetNat]
  exact card_behrendRuzsaSetInt_ge_exp_seven_odd hN hL

/-- Explicit `C = 14` lower bound `N * exp(-14 * √(log N * log L)) ≤ #(behrendRuzsaSetNat N L)`
for all `1 ≤ N` and `2 ≤ L`. -/
theorem card_behrendRuzsaSetNat_ge_exp_fourteen {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
      (#(behrendRuzsaSetNat N L) : ℝ) :=
  (exp_fourteen_le_exp_seven_odd hN hL).trans
    (card_behrendRuzsaSetNat_ge_exp_seven_odd hN (by omega))

/-- Explicit `C = 14` lower bound `(N / L) * exp(-14 * √(log N * log L))` on
`#(behrendRuzsaSetNat N L)` for all `1 ≤ N` and `2 ≤ L`. -/
theorem card_behrendRuzsaSetNat_ge_div_mul_exp_fourteen {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    ((N : ℝ) / (L : ℝ)) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
      (#(behrendRuzsaSetNat N L) : ℝ) :=
  (div_mul_exp_fourteen_le_exp_seven_odd hN hL).trans
    (card_behrendRuzsaSetNat_ge_exp_seven_odd hN (by omega))

/-- **Headline Theorem A1 (Constructive Quantitative Behrend-Ruzsa Theorem Over `ℕ`, `L ≥ 2`)**:
for every `1 ≤ N` and `2 ≤ L`, `behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N` avoids all nontrivial
bounded-coefficient star relations up to `L` and satisfies both
`((N : ℝ) / L) * exp(-behrendRuzsaConst * √(log N * log L)) ≤ #(behrendRuzsaSetNat N L)` and
`(N : ℝ) * exp(-behrendRuzsaConst * √(log N * log L)) ≤ #(behrendRuzsaSetNat N L)`. -/
theorem behrendRuzsa_explicit_nat {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N ∧
      IsBoundedRelationFreeNat L (behrendRuzsaSetNat N L) ∧
      ((N : ℝ) / (L : ℝ)) *
          Real.exp (-behrendRuzsaConst * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
        (#(behrendRuzsaSetNat N L) : ℝ) ∧
      (N : ℝ) *
          Real.exp (-behrendRuzsaConst * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
        (#(behrendRuzsaSetNat N L) : ℝ) := by
  rw [behrendRuzsaConst_def]
  exact ⟨behrendRuzsaSetNat_subset_Icc hN L, isBoundedRelationFreeNat_behrendRuzsaSetNat N L,
    card_behrendRuzsaSetNat_ge_div_mul_exp_fourteen hN hL,
    card_behrendRuzsaSetNat_ge_exp_fourteen hN hL⟩

/-- **Headline Theorem A2 (Constructive Quantitative Behrend-Ruzsa Theorem Over `ℤ`, `L ≥ 2`)**:
for every `1 ≤ N` and `2 ≤ L`, `behrendRuzsaSetInt N L ⊆ Finset.Icc 1 (N : ℤ)` satisfies
`IsBoundedRelationFreeInt L` together with the `behrendRuzsaConst = 14` lower bounds. -/
theorem behrendRuzsa_explicit_int {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    behrendRuzsaSetInt N L ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      IsBoundedRelationFreeInt L (behrendRuzsaSetInt N L) ∧
      ((N : ℝ) / (L : ℝ)) *
          Real.exp (-behrendRuzsaConst * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
        (#(behrendRuzsaSetInt N L) : ℝ) ∧
      (N : ℝ) *
          Real.exp (-behrendRuzsaConst * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
        (#(behrendRuzsaSetInt N L) : ℝ) := by
  obtain ⟨_, _, hdiv, hmul⟩ := behrendRuzsa_explicit_nat hN hL
  rw [card_behrendRuzsaSetNat] at hdiv hmul
  exact ⟨behrendRuzsaSetInt_subset_Icc hN L, isBoundedRelationFreeInt_behrendRuzsaSetInt N L,
    hdiv, hmul⟩

/-- **Headline Theorem A3 (Universal Existential Behrend-Ruzsa Theorem Over `ℕ`)**: there exists an
absolute constant `C > 0` such that for all `1 ≤ N` and `2 ≤ L`, `{1, ..., N}` contains an
`L`-bounded-relation-free subset `S` of size at least `(N / L) * exp(-C * √(log N * log L))`. -/
theorem exists_boundedRelationFreeNat_card_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ N L : ℕ, 1 ≤ N → 2 ≤ L →
        ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
          IsBoundedRelationFreeNat L S ∧
          ((N : ℝ) / (L : ℝ)) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
            (#S : ℝ) := by
  refine ⟨behrendRuzsaConst, behrendRuzsaConst_pos, fun N L hN hL ↦ ?_⟩
  obtain ⟨hsub, hfree, hdiv, _⟩ := behrendRuzsa_explicit_nat hN hL
  exact ⟨behrendRuzsaSetNat N L, hsub, hfree, hdiv⟩

/-- **Headline Theorem A4 (Universal Existential Behrend-Ruzsa Theorem Over `ℤ`)**: there exists an
absolute constant `C > 0` such that for all `1 ≤ N` and `2 ≤ L`, `Finset.Icc (1 : ℤ) N` contains an
`L`-bounded-relation-free subset `S` of size at least `(N / L) * exp(-C * √(log N * log L))`. -/
theorem exists_boundedRelationFreeInt_card_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ N L : ℕ, 1 ≤ N → 2 ≤ L →
        ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
          IsBoundedRelationFreeInt L S ∧
          ((N : ℝ) / (L : ℝ)) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
            (#S : ℝ) := by
  refine ⟨behrendRuzsaConst, behrendRuzsaConst_pos, fun N L hN hL ↦ ?_⟩
  obtain ⟨hsub, hfree, hdiv, _⟩ := behrendRuzsa_explicit_int hN hL
  exact ⟨behrendRuzsaSetInt N L, hsub, hfree, hdiv⟩

/-- **Headline Theorem B1 (Unified `L ≥ 1` Shifted Behrend-Ruzsa Bound Over `ℕ`)**: for all `1 ≤ N`
and `1 ≤ L` (including `L = 1`), `behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N` satisfies
`IsBoundedRelationFreeNat L` together with
`(N / L) * exp(-14 * √(log N * log (2 * L))) ≤ N * exp(-14 * √(log N * log (2 * L)))`
`≤ #(behrendRuzsaSetNat N L)`. -/
theorem behrendRuzsa_unified_one_le_nat {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    behrendRuzsaSetNat N L ⊆ Finset.Icc 1 N ∧
      IsBoundedRelationFreeNat L (behrendRuzsaSetNat N L) ∧
      ((N : ℝ) / (L : ℝ)) *
          Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (2 * (L : ℝ)))) ≤
        (N : ℝ) *
          Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (2 * (L : ℝ)))) ∧
      (N : ℝ) *
          Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (2 * (L : ℝ)))) ≤
        (#(behrendRuzsaSetNat N L) : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hdiv_le : (N : ℝ) / (L : ℝ) ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) hL1
  have hstep1 :=
    mul_le_mul_of_nonneg_right hdiv_le
      (Real.exp_pos (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (2 * (L : ℝ))))).le
  have h2L : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by
    push_cast
    rfl
  have hstep2 :
      (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (2 * (L : ℝ)))) ≤
        (#(behrendRuzsaSetNat N L) : ℝ) := by
    rw [← h2L]
    exact (exp_fourteen_two_mul_le_exp_seven_odd hN hL).trans
      (card_behrendRuzsaSetNat_ge_exp_seven_odd hN hL)
  exact ⟨behrendRuzsaSetNat_subset_Icc hN L, isBoundedRelationFreeNat_behrendRuzsaSetNat N L,
    hstep1, hstep2⟩

/-- **Headline Theorem B2 (Behrend's 1946 Progression-Free Theorem at `L = 1`)**: for every
`1 ≤ N`, `behrendRuzsaSetNat N 1 ⊆ Finset.Icc 1 N` avoids all nontrivial three-term arithmetic
progressions `s₁ + s₂ = 2 * s₃` and satisfies both
`N * exp(-7 * √(log N * log 3)) ≤ #(behrendRuzsaSetNat N 1)` and
`N * exp(-14 * √(log N * log 2)) ≤ #(behrendRuzsaSetNat N 1)`. -/
theorem behrend_three_ap_free_nat {N : ℕ} (hN : 1 ≤ N) :
    behrendRuzsaSetNat N 1 ⊆ Finset.Icc 1 N ∧
      (∀ s₁ ∈ behrendRuzsaSetNat N 1, ∀ s₂ ∈ behrendRuzsaSetNat N 1,
        ∀ s₃ ∈ behrendRuzsaSetNat N 1, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃) ∧
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log 3)) ≤
        (#(behrendRuzsaSetNat N 1) : ℝ) ∧
      (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log 2)) ≤
        (#(behrendRuzsaSetNat N 1) : ℝ) := by
  have hap :=
    (isBoundedRelationFreeNat_one_iff (behrendRuzsaSetNat N 1)).mp
      (isBoundedRelationFreeNat_behrendRuzsaSetNat N 1)
  have h7 := card_behrendRuzsaSetNat_ge_exp_seven_odd (N := N) (L := 1) hN le_rfl
  have h21 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [h21] at h7
  obtain ⟨hsub, _, _, h14⟩ := behrendRuzsa_unified_one_le_nat (N := N) (L := 1) hN le_rfl
  have h21' : 2 * ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h21'] at h14
  exact ⟨hsub, hap, h7, h14⟩

/-- Existential formulation of Behrend's 1946 lower bound for 3-AP-free subsets of `{1, ..., N}`.
-/
theorem exists_three_ap_free_subset_Icc {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃) ∧
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log 3)) ≤ (#S : ℝ) := by
  obtain ⟨hsub, hap, h7, _⟩ := behrend_three_ap_free_nat hN
  exact ⟨behrendRuzsaSetNat N 1, hsub, hap, h7⟩

/-- **Headline Theorem C (Multi-Term `rMax`-Variable Bounded-Coefficient Barycenter Theorem)**:
for all `1 ≤ N`, `2 ≤ rMax`, and `1 ≤ L`, setting `K = rMax * L + 1 ≥ 3` yields
`convexShellMultiplierSet N (rMax * L + 1) ⊆ Finset.Icc 1 (N : ℤ)` avoiding all nontrivial `r`-term
`L`-bounded barycenter relations (`1 ≤ r ≤ rMax`) with cardinality at least
`N * exp(-7 * √(log N * log (rMax * L + 1)))`. -/
theorem multiTerm_behrendRuzsa_int {N rMax L : ℕ}
    (hN : 1 ≤ N) (hr : 2 ≤ rMax) (hL : 1 ≤ L) :
    convexShellMultiplierSet N (rMax * L + 1) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      AvoidsMultiBoundedStar (convexShellMultiplierSet N (rMax * L + 1)) rMax L ∧
      (N : ℝ) *
          Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((rMax * L + 1 : ℕ) : ℝ))) ≤
        (#(convexShellMultiplierSet N (rMax * L + 1)) : ℝ) := by
  have hrL : 2 ≤ rMax * L := by nlinarith
  have hK3 : 3 ≤ rMax * L + 1 := by omega
  have htot := avoidsTotalWeightStar_convexShellMultiplierSet N (rMax * L + 1)
  rw [Nat.add_sub_cancel] at htot
  exact ⟨convexShellMultiplierSet_subset_Icc hN (by omega),
    htot.avoidsMultiBoundedStar, card_convexShellMultiplierSet_ge hN hK3⟩

/-- Existential multi-term bounded-coefficient barycenter lower bound in `Finset.Icc (1 : ℤ) N`. -/
theorem exists_avoidsMultiBoundedStar_subset_Icc {N rMax L : ℕ}
    (hN : 1 ≤ N) (hr : 2 ≤ rMax) (hL : 1 ≤ L) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      AvoidsMultiBoundedStar S rMax L ∧
      (N : ℝ) *
          Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((rMax * L + 1 : ℕ) : ℝ))) ≤
        (#S : ℝ) :=
  ⟨convexShellMultiplierSet N (rMax * L + 1), multiTerm_behrendRuzsa_int hN hr hL⟩

/-- **Power-Saving Dominance Over `ℕ` (Subpolynomial Density Loss)**: for every `2 ≤ L`, every
`ε > 0`, and every `N ≥ powerSavingThreshold behrendRuzsaConst ε L`,
`(N : ℝ) ^ (1 - ε) ≤ (#(behrendRuzsaSetNat N L) : ℝ)`. -/
theorem card_behrendRuzsaSetNat_ge_rpow (ε : ℝ) {N L : ℕ}
    (hL : 2 ≤ L) (hε : 0 < ε) (hN : powerSavingThreshold behrendRuzsaConst ε L ≤ N) :
    (N : ℝ) ^ (1 - ε) ≤ (#(behrendRuzsaSetNat N L) : ℝ) := by
  have hN1 : 1 ≤ N := (one_le_powerSavingThreshold behrendRuzsaConst ε L).trans hN
  have hrpow :=
    rpow_one_sub_le_div_mul_exp behrendRuzsaConst ε behrendRuzsaConst_pos hL hε hN
  exact hrpow.trans (behrendRuzsa_explicit_nat hN1 hL).2.2.1

/-- **Power-Saving Dominance Over `ℤ`**: for every `2 ≤ L`, every `ε > 0`, and every
`N ≥ powerSavingThreshold behrendRuzsaConst ε L`,
`(N : ℝ) ^ (1 - ε) ≤ (#(behrendRuzsaSetInt N L) : ℝ)`. -/
theorem card_behrendRuzsaSetInt_ge_rpow (ε : ℝ) {N L : ℕ}
    (hL : 2 ≤ L) (hε : 0 < ε) (hN : powerSavingThreshold behrendRuzsaConst ε L ≤ N) :
    (N : ℝ) ^ (1 - ε) ≤ (#(behrendRuzsaSetInt N L) : ℝ) := by
  rw [← card_behrendRuzsaSetNat]
  exact card_behrendRuzsaSetNat_ge_rpow ε hL hε hN

/-- Existential threshold packaging subpolynomial density loss for `behrendRuzsaSetNat N L`. -/
theorem exists_threshold_behrendRuzsaSetNat_rpow (L : ℕ) (ε : ℝ)
    (hL : 2 ≤ L) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 - ε) ≤ (#(behrendRuzsaSetNat N L) : ℝ) :=
  ⟨powerSavingThreshold behrendRuzsaConst ε L,
    one_le_powerSavingThreshold behrendRuzsaConst ε L,
    fun _ hN ↦ card_behrendRuzsaSetNat_ge_rpow ε hL hε hN⟩

/-- **Failure of Polynomial Upper Bounds for Genus-One Bounded Star Relations**: for every `2 ≤ L`,
no exponent `1 - ε` (`ε > 0`) can upper-bound `#S` across all `N ≥ 2` and all `L`-relation-free
subsets `S ⊆ Finset.Icc 1 N`. -/
theorem no_universal_rpow_upper_bound {L : ℕ} (hL : 2 ≤ L) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        IsBoundedRelationFreeNat L S → (#S : ℝ) ≤ (N : ℝ) ^ (1 - ε) := by
  rintro ⟨ε, hε, hcap⟩
  have hε_half : 0 < ε / 2 := half_pos hε
  set N : ℕ := max 2 (powerSavingThreshold behrendRuzsaConst (ε / 2) L)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN_thr : powerSavingThreshold behrendRuzsaConst (ε / 2) L ≤ N := le_max_right 2 _
  have hN1 : 1 ≤ N := by omega
  have hlow := card_behrendRuzsaSetNat_ge_rpow (ε / 2) hL hε_half hN_thr
  have hhigh :=
    hcap N hN2 (behrendRuzsaSetNat N L) (behrendRuzsaSetNat_subset_Icc hN1 L)
      (isBoundedRelationFreeNat_behrendRuzsaSetNat N L)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hstrict : (N : ℝ) ^ (1 - ε) < (N : ℝ) ^ (1 - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by linarith)
  linarith

end QuantitativeHeadlineBounds

/-! ### 4. Sharpness Counterexamples, Strict `L`-Hierarchy, and Genus-Two Sidon Dichotomy -/

section SharpnessAndGenusDichotomy

/-- **Sharpness 1a (Necessity of `L ≥ 2` Over `ℤ` at `(N, L) = (3, 1)`)**: for every real constant
`C : ℝ` and every `L = 1` relation-free subset `S ⊆ Finset.Icc (1 : ℤ) 3`, `#S ≤ 2` while the
unshifted formula `(3 / 1) * exp(-C * √(log 3 * log 1))` equals `3`. -/
theorem card_lt_unshifted_bound_at_three_one_int (C : ℝ) {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (1 : ℤ) 3) (hS : IsBoundedRelationFreeInt 1 S) :
    #S ≤ 2 ∧
      (#S : ℝ) < ((3 : ℝ) / (1 : ℝ)) * Real.exp (-C * Real.sqrt (Real.log 3 * Real.log 1)) := by
  have havoid := (isBoundedRelationFreeInt_iff_avoidsBoundedStarInt 1 S).mp hS
  exact ⟨card_le_two_of_subset_Icc_one_three hsub havoid,
    card_lt_unshifted_star_bound_at_three_one C hsub havoid⟩

/-- **Sharpness 1b (Necessity of `L ≥ 2` Over `ℕ` at `(N, L) = (3, 1)`)**: every `L = 1`
relation-free subset `S ⊆ Finset.Icc 1 3` satisfies `#S ≤ 2 < 3 = (3 / 1) * exp(-C * √(log 3 *
log 1))` for every real constant `C : ℝ`. -/
theorem card_lt_unshifted_bound_at_three_one_nat (C : ℝ) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 3) (hS : IsBoundedRelationFreeNat 1 S) :
    #S ≤ 2 ∧
      (#S : ℝ) < ((3 : ℝ) / (1 : ℝ)) * Real.exp (-C * Real.sqrt (Real.log 3 * Real.log 1)) := by
  have himg_sub : S.image (Nat.cast (R := ℤ)) ⊆ Finset.Icc (1 : ℤ) 3 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hn1, hn3⟩ := Finset.mem_Icc.mp (hsub hn)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hn1, by exact_mod_cast hn3⟩
  have himg_free := (isBoundedRelationFreeNat_iff_image_int 1 S).mp hS
  have hcard : #(S.image (Nat.cast (R := ℤ))) = #S :=
    Finset.card_image_of_injective S (Nat.cast_injective (R := ℤ))
  obtain ⟨hle, hlt⟩ := card_lt_unshifted_bound_at_three_one_int C himg_sub himg_free
  rw [hcard] at hle hlt
  exact ⟨hle, hlt⟩

/-- **Sharpness 1c (Impossibility of Unshifted `√(log N * log L)` Across `1 ≤ L`)**: no real
constant `C : ℝ` can make `(N / L) * exp(-C * √(log N * log L)) ≤ #S` hold at `(N, L) = (3, 1)`. -/
theorem not_exists_unshifted_bound_from_one :
    ¬ ∃ C : ℝ, ∀ N L : ℕ, 1 ≤ N → 1 ≤ L →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
        IsBoundedRelationFreeNat L S ∧
        ((N : ℝ) / (L : ℝ)) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
          (#S : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨S, hsub, hfree, hge⟩ := hC 3 1 (by omega) le_rfl
  have hlt := (card_lt_unshifted_bound_at_three_one_nat C hsub hfree).2
  norm_num at hge hlt
  linarith

/-- **Sharpness 2a (Strict Coefficient Hierarchy Over `ℤ` for Every `L ≥ 1`)**: for every `1 ≤ L`,
the three-element geometric set `geomLacunarySet (L + 1) 3 = {1, L + 1, (L + 1) ^ 2}` satisfies
`IsBoundedRelationFreeInt L` while failing `IsBoundedRelationFreeInt (L + 1)`. -/
theorem strict_coeff_hierarchy_int {L : ℕ} (hL : 1 ≤ L) :
    #(geomLacunarySet (L + 1) 3) = 3 ∧
      IsBoundedRelationFreeInt L (geomLacunarySet (L + 1) 3) ∧
      ¬ IsBoundedRelationFreeInt (L + 1) (geomLacunarySet (L + 1) 3) := by
  have hq : 2 ≤ L + 1 := by omega
  rw [isBoundedRelationFreeInt_iff_avoidsMultiBoundedStar,
    isBoundedRelationFreeInt_iff_avoidsMultiBoundedStar,
    avoidsMultiBoundedStar_geomLacunarySet_two_iff hq le_rfl,
    avoidsMultiBoundedStar_geomLacunarySet_two_iff hq le_rfl]
  exact ⟨card_geomLacunarySet hq 3, by omega, by omega⟩

/-- **Sharpness 2b (Strict Coefficient Hierarchy Over `ℕ` for Every `L ≥ 1`)**: for every `1 ≤ L`,
`({1, L + 1, (L + 1) ^ 2} : Finset ℕ)` has cardinality `3`, satisfies `IsBoundedRelationFreeNat L`,
and fails `IsBoundedRelationFreeNat (L + 1)`. -/
theorem exists_strict_boundedRelationFreeNat_hierarchy {L : ℕ} (hL : 1 ≤ L) :
    ∃ S : Finset ℕ,
      #S = 3 ∧ IsBoundedRelationFreeNat L S ∧ ¬ IsBoundedRelationFreeNat (L + 1) S := by
  let S : Finset ℕ := {1, L + 1, (L + 1) ^ 2}
  have himg : S.image Nat.cast = geomLacunarySet (L + 1) 3 := by
    rw [geomLacunarySet_three_eq]
    simp [S]
  obtain ⟨hcard_int, hfree_L, hnot_succ⟩ := strict_coeff_hierarchy_int hL
  have hcard_S : #S = 3 := by
    have hinj := Finset.card_image_of_injective S (Nat.cast_injective (R := ℤ))
    rw [himg, hcard_int] at hinj
    exact hinj.symm
  refine ⟨S, hcard_S, ?_, ?_⟩
  · rw [isBoundedRelationFreeNat_iff_image_int, himg]
    exact hfree_L
  · rw [isBoundedRelationFreeNat_iff_image_int, himg]
    exact hnot_succ

/-- **Sharpness 3a (Ruzsa's Genus-Two Four-Variable Sphere Obstruction)**: for every radix `B ≥ 2`,
Ruzsa's `{0, 1}` sphere vectors on `∑ j : Fin 4, v j ^ 2 = 2` map into `Finset.Icc 1 (B ^ 4)` as a
`4`-element subset `ruzsaSphereFinset B` failing `IsSidonFinsetInt` via `s₀ + s₁ = s₂ + s₃`. -/
theorem genus_two_sphere_obstruction {B : ℕ} (hB : 2 ≤ B) :
    ruzsaSphereFinset B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ 4) ∧
      #(ruzsaSphereFinset B) = 4 ∧
      ¬ IsSidonFinsetInt (ruzsaSphereFinset B) :=
  ⟨ruzsaSphereFinset_subset_Icc hB, card_ruzsaSphereFinset hB,
    not_isSidonFinsetInt_ruzsaSphereFinset hB⟩

/-- Algebraic exponent dominance `2 * √N < N ^ (3 / 4)` for every natural number `N ≥ 17`. -/
private lemma two_mul_sqrt_lt_rpow_three_quarters {N : ℕ} (hN : 17 ≤ N) :
    2 * Real.sqrt (N : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) := by
  set x : ℝ := (N : ℝ)
  have h17 : (17 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_gt16 : (16 : ℝ) < x := by linarith
  have hx_pos : 0 < x := by linarith
  set r : ℝ := x ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  have hr4 : r ^ (4 : ℕ) = x := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hx_pos.le]
    norm_num
  have h2_lt_r : (2 : ℝ) < r := by
    by_contra hle
    have hr_le : r ≤ 2 := not_lt.mp hle
    have hpow := pow_le_pow_left₀ hr_pos.le hr_le 4
    rw [hr4] at hpow
    norm_num at hpow
    linarith
  have hsqrt_eq : Real.sqrt x = r ^ (2 : ℕ) := by
    have hsq : (r ^ (2 : ℕ)) ^ (2 : ℕ) = x := by
      rw [← pow_mul]
      exact hr4
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hr3_eq : r ^ (3 : ℕ) = x ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hr2_pos : 0 < r ^ (2 : ℕ) := pow_pos hr_pos 2
  calc 2 * Real.sqrt x = 2 * r ^ (2 : ℕ) := by rw [hsqrt_eq]
    _ < r * r ^ (2 : ℕ) := mul_lt_mul_of_pos_right h2_lt_r hr2_pos
    _ = r ^ (3 : ℕ) := by ring
    _ = x ^ ((3 : ℝ) / 4) := hr3_eq

/-- Explicit threshold dominance of `behrendRuzsaSetInt N L` over every Sidon subset of
`Finset.Icc (1 : ℤ) N`: for `2 ≤ L` and `N ≥ max 17 (powerSavingThreshold behrendRuzsaConst (1 / 4)
L)`, every Sidon subset `S ⊆ Finset.Icc 1 (N : ℤ)` satisfies `#S < #(behrendRuzsaSetInt N L)`. -/
theorem card_sidon_lt_card_behrendRuzsaSetInt {N L : ℕ} (hL : 2 ≤ L)
    (hN : max 17 (powerSavingThreshold behrendRuzsaConst (1 / 4) L) ≤ N)
    {S : Finset ℤ} (hsub : S ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hSid : IsSidonFinsetInt S) :
    #S < #(behrendRuzsaSetInt N L) := by
  have hN17 : 17 ≤ N := (le_max_left 17 _).trans hN
  have hN_thr : powerSavingThreshold behrendRuzsaConst (1 / 4) L ≤ N := (le_max_right 17 _).trans hN
  have hN1_z : (1 : ℤ) ≤ (N : ℤ) := by omega
  have hsid_le : (#S : ℝ) ≤ 2 * Real.sqrt (N : ℝ) :=
    card_le_two_mul_sqrt_of_isSidonFinsetInt hN1_z hsub hSid
  have hgap : 2 * Real.sqrt (N : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) :=
    two_mul_sqrt_lt_rpow_three_quarters hN17
  have hrpow : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (#(behrendRuzsaSetInt N L) : ℝ) := by
    have h := card_behrendRuzsaSetInt_ge_rpow (1 / 4) hL (by norm_num) hN_thr
    have hexp : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rwa [hexp] at h
  have hlt_real : (#S : ℝ) < (#(behrendRuzsaSetInt N L) : ℝ) :=
    lt_of_le_of_lt hsid_le (lt_of_lt_of_le hgap hrpow)
  exact_mod_cast hlt_real

/-- **Sharpness 3b (Genus-One vs. Genus-Two Sidon Dichotomy)**: for every `2 ≤ L`, there exists an
explicit threshold `N₀ ≥ 1` such that for all `N ≥ N₀`, the genus-one star-avoiding set
`behrendRuzsaSetInt N L ⊆ Finset.Icc (1 : ℤ) N` is strictly larger than *every* genus-two Sidon
subset `S ⊆ Finset.Icc (1 : ℤ) N`. -/
theorem exists_N_behrendRuzsa_gt_any_sidon {L : ℕ} (hL : 2 ≤ L) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        behrendRuzsaSetInt N L ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
          IsBoundedRelationFreeInt L (behrendRuzsaSetInt N L) ∧
          ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) →
            IsSidonFinsetInt S → #S < #(behrendRuzsaSetInt N L) := by
  refine ⟨max 17 (powerSavingThreshold behrendRuzsaConst (1 / 4) L),
    le_trans (by omega : 1 ≤ 17) (le_max_left 17 _), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans (by omega : 1 ≤ 17) (le_max_left 17 _)) hN
  exact ⟨behrendRuzsaSetInt_subset_Icc hN1 L,
    isBoundedRelationFreeInt_behrendRuzsaSetInt N L,
    fun _ hsub hSid ↦ card_sidon_lt_card_behrendRuzsaSetInt hL hN hsub hSid⟩

/-- **Sharpness 3c (Necessity of Growing Shell Dimension `optShellDim`)**: for any fixed dimension
`d ≥ 2` and any weight bound `L ≥ 2`, there exists `N₀ ≥ 2` such that for all `N ≥ N₀`, the
fixed-dimension shell pigeonhole quotient at `(2 * L + 1)` is strictly smaller than
`#(behrendRuzsaSetNat N L)`. -/
theorem fixed_dim_shellQuot_lt_behrendRuzsaSetNat {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        shellPigeonholeQuot d (maxFeasibleSide N (2 * L + 1) d) <
          (#(behrendRuzsaSetNat N L) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ε : ℝ := 1 / (2 * (d : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨max 2 (powerSavingThreshold behrendRuzsaConst ε L), le_max_left 2 _, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  have hN_thr : powerSavingThreshold behrendRuzsaConst ε L ≤ N := (le_max_right 2 _).trans hN
  have hlt := fixed_dim_shellPigeonholeQuot_lt_rpow hd (by omega : 2 ≤ 2 * L + 1) hN2
  have hge := card_behrendRuzsaSetNat_ge_rpow ε hL hε hN_thr
  exact lt_of_lt_of_le hlt hge

/-- In the small-`N` regime `1 ≤ N < (2 * L + 1) ^ 2` (`1 ≤ L`), `behrendRuzsaSetInt N L` evaluates
to the singleton `{(1 : ℤ)}`. -/
theorem behrendRuzsaSetInt_of_lt_odd_sq {N L : ℕ}
    (hN : 1 ≤ N) (hlt : N < (2 * L + 1) ^ 2) :
    behrendRuzsaSetInt N L = {(1 : ℤ)} :=
  convexShellMultiplierSet_eq_singleton_of_lt_sq hN (by omega : 1 ≤ 2 * L + 1) hlt

/-- In the small-`N` regime `1 ≤ N < (2 * L + 1) ^ 2`, `behrendRuzsaSetNat N L = {1}`. -/
theorem behrendRuzsaSetNat_of_lt_odd_sq {N L : ℕ}
    (hN : 1 ≤ N) (hlt : N < (2 * L + 1) ^ 2) :
    behrendRuzsaSetNat N L = {1} := by
  rw [behrendRuzsaSetNat_def, behrendRuzsaSetInt_of_lt_odd_sq hN hlt]
  decide

/-- Concrete evaluation `behrendRuzsaSetInt 1 2 = {1}`. -/
theorem behrendRuzsaSetInt_one_two : behrendRuzsaSetInt 1 2 = {1} :=
  behrendRuzsaSetInt_of_lt_odd_sq le_rfl (by norm_num)

/-- Concrete evaluation `behrendRuzsaSetNat 1 2 = {1}`. -/
theorem behrendRuzsaSetNat_one_two : behrendRuzsaSetNat 1 2 = {1} :=
  behrendRuzsaSetNat_of_lt_odd_sq le_rfl (by norm_num)

/-- Concrete evaluation `behrendRuzsaSetInt 2 2 = {1}`. -/
theorem behrendRuzsaSetInt_two_two : behrendRuzsaSetInt 2 2 = {1} :=
  behrendRuzsaSetInt_of_lt_odd_sq (by omega) (by norm_num)

/-- Concrete evaluation `behrendRuzsaSetNat 2 2 = {1}`. -/
theorem behrendRuzsaSetNat_two_two : behrendRuzsaSetNat 2 2 = {1} :=
  behrendRuzsaSetNat_of_lt_odd_sq (by omega) (by norm_num)

/-- Concrete non-singleton evaluation in the positive-side regime: at `N = 3 ^ 16` and `L = 1`
(`optShellDim (3 ^ 16) 3 = 4`), `behrendRuzsaSetNat (3 ^ 16) 1` contains at least `4` elements. -/
theorem four_le_card_behrendRuzsaSetNat_three_pow_sixteen :
    4 ≤ #(behrendRuzsaSetNat (3 ^ 16) 1) := by
  have hN : 1 ≤ 3 ^ 16 := by norm_num
  have hd : optShellDim (3 ^ 16) 3 = 4 := optShellDim_three_pow_sixteen
  have hm3 : 3 ≤ maxFeasibleSide (3 ^ 16) 3 (optShellDim (3 ^ 16) 3) := by
    rw [hd, le_maxFeasibleSide_iff (by norm_num) (by norm_num) hN]
    norm_num
  rw [card_behrendRuzsaSetNat, behrendRuzsaSetInt_def]
  change 4 ≤ #(convexShellMultiplierSet (3 ^ 16) 3)
  rw [card_convexShellMultiplierSet_of_one_le_side hN (by norm_num) (by omega)]
  have hge :=
    le_card_optimalShellSlice_of_two_le_base (d := optShellDim (3 ^ 16) 3)
      (m := maxFeasibleSide (3 ^ 16) 3 (optShellDim (3 ^ 16) 3)) (by omega)
  exact hd.symm.le.trans hge

/-- Concrete verification on `{1, 2}`: `IsBoundedRelationFreeNat L {1, 2}` holds for all `L : ℕ`.
-/
theorem isBoundedRelationFreeNat_one_two (L : ℕ) :
    IsBoundedRelationFreeNat L ({1, 2} : Finset ℕ) :=
  isBoundedRelationFreeNat_pair L 1 2

/-- Concrete separation on `{1, 2, 4}`: `{1, 2, 4}` avoids `L = 1` relations (3-AP-free) yet fails
`L = 2` via `2 * 1 + 1 * 4 = 3 * 2`. -/
theorem isBoundedRelationFreeNat_one_two_four_iff :
    IsBoundedRelationFreeNat 1 ({1, 2, 4} : Finset ℕ) ∧
      ¬ IsBoundedRelationFreeNat 2 ({1, 2, 4} : Finset ℕ) := by
  refine ⟨(isBoundedRelationFreeNat_iff_avoidsBoundedStarNat 1 _).mpr
    avoidsBoundedStarNat_one_two_four, ?_⟩
  rw [isBoundedRelationFreeNat_iff_image_int]
  have himg : (({1, 2, 4} : Finset ℕ).image Nat.cast : Finset ℤ) = {1, 2, 4} := by decide
  rw [himg, isBoundedRelationFreeInt_iff_avoidsBoundedStarInt]
  exact not_avoidsBoundedStarInt_one_two_four_two

/-- Concrete separation on `{1, 3, 8}`: `{1, 3, 8}` avoids all bounded star relations up to
`L = 4` yet fails `L = 5` via `5 * 1 + 2 * 8 = 7 * 3`. -/
theorem isBoundedRelationFreeNat_one_three_eight_iff :
    IsBoundedRelationFreeNat 4 ({1, 3, 8} : Finset ℕ) ∧
      ¬ IsBoundedRelationFreeNat 5 ({1, 3, 8} : Finset ℕ) := by
  refine ⟨(isBoundedRelationFreeNat_iff_avoidsBoundedStarNat 4 _).mpr
    avoidsBoundedStarNat_one_three_eight, ?_⟩
  rw [isBoundedRelationFreeNat_iff_image_int]
  have himg : (({1, 3, 8} : Finset ℕ).image Nat.cast : Finset ℤ) = {1, 3, 8} := by decide
  rw [himg, isBoundedRelationFreeInt_iff_avoidsBoundedStarInt]
  exact not_avoidsBoundedStarInt_one_three_eight_five

end SharpnessAndGenusDichotomy

end Additive.BoundedRelationFree
