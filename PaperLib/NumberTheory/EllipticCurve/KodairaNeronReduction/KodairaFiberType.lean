/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.MinimalWeierstrassTate
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kodaira–Néron Fiber Types, Ogg–Saito Formula, and Tame Tate Classification

Canonical formalization of the Kodaira–Néron classification of special fibers of minimal regular
models of elliptic curves over discrete valuation rings, the Ogg–Saito formula, the tame Tate
decision table (`char k ≠ 2, 3`), quadratic twist involutions, semistable reduction under ramified
base change, and explicit `p`-adic realizations and sharp counterexamples, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Kodaira–Néron symbols (`KodairaType`: `I₀, Iₙ, II, III, IV, I₀*, Iₙ*, IV*, III*, II*`),
   component count `numComponents`, geometric component group `geomComponentGroup` (`Cyclic n` /
   `KleinFour`), order `geomComponentOrder`, `tameConductorExp`, and `tameDiscVal`.
2. Ogg–Saito formula: unconditional tame identity `v(Δ) = f + m - 1` (`oggSaitoFormula`) and wild
   extension `v(Δ) = (f_tame + δ) + m - 1` with Swan conductor `δ ≥ 0`.
3. Tame Tate decision table (Silverman IV.9.4 Table 4.1): `cappedVal`, `MatchesTameTable`,
   `classifyTameKodaira`, and `tameKodairaType` with uniqueness, discriminant agreement,
   `ReductionType` agreement, and `0 ≤ v(j)` characterization.
4. Quadratic twist involution (`KodairaType.quadTwist`) realized curve-level by twisting with a
   uniformizer `ϖ`, and the exact tame semistable reduction theorem (`T.minSemistableRamDeg ∣ e`,
   `e(T) ∈ {1, 2, 3, 4, 6}`).
5. Explicit `p`-adic realizations (`IsTamePadicRealization`) for all 10 Kodaira types at `p = 5`
   (including split vs nonsplit multiplicative) plus `p = 7, 11`, non-minimal `y² = x³ + 5⁴ x + 5⁶`,
   and wild-conductor counterexamples at `p = 2` and `p = 3`.

## Main definitions

* `KodairaType`, `ComponentGroupType`, `ComponentGroupType.order`, `numComponents`,
  `geomComponentGroup`, `geomComponentOrder`, `tameConductorExp`, `tameDiscVal`,
  `KodairaType.toReductionType`, `KodairaType.isPotentiallyGood`, `KodairaType.quadTwist`,
  `KodairaType.minSemistableRamDeg`, `potGoodOfModTwelve`, `KodairaType.baseChangeTame`,
  `conductorExp`, `oggSaitoDiscVal`, `cappedVal`, `MatchesTameTable`, `classifyTameKodaira`,
  `tameKodairaType`, `IsTamePadicRealization`.

## Main results

* `geomComponentGroup_order`, `oggSaitoFormula`, `oggSaitoFormula_add_one`,
  `oggSaitoDiscVal_eq_tame_add_swan`, `quadTwist_involutive`, `minSemistableRamDeg_mem`,
  `baseChangeTame_isSemistable_iff`, `matchesTameTable_unique`,
  `existsUnique_matchesTameTable_of_minimal`, `tameDiscVal_tameKodairaType`,
  `oggSaito_minimal_shortWeierstrass`, `tameKodairaType_toReductionType`,
  `isPotentiallyGood_tameKodairaType_iff`, `exists_minimal_quadTwist_uniformizer`,
  `exists_semistable_reduction_iff_minRamDeg_dvd`, `counterexample_nonminimal_p5`,
  `counterexample_wild_p2`, `counterexample_wild_p3`.

## References

* K. Kodaira, *On compact analytic surfaces: II*, Ann. of Math. **77** (1963), 563–626.
* A. Néron, *Modèles minimaux des variétés abéliennes sur les corps locaux et globaux*,
  Publ. Math. IHÉS **21** (1964), 5–128.
* A. P. Ogg, *Elliptic curves and wild ramification*, Amer. J. Math. **89** (1967), 1–21.
* J. Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil*,
  Lecture Notes in Math. **476** (1975), 33–52.
* T. Saito, *Conductor, discriminant, and the Noether formula of arithmetic surfaces*,
  Duke Math. J. **57** (1988), 151–173.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151**,
  Springer (1994), Chapter IV §8–§11, ISBN 978-0-387-94328-2.

## Tags

elliptic curve, Kodaira type, Néron model, Tate algorithm, Ogg-Saito formula, Swan conductor,
Tamagawa number, component group, semistable reduction, quadratic twist
-/

public section

open scoped WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing WeierstrassCurve

namespace PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction

/-! ### 1. Kodaira–Néron Fiber Types, Component Groups, and Invariants -/

section KodairaInvariants

/-- The complete Kodaira–Néron classification of special fibers of minimal regular proper models of
elliptic curves over a discrete valuation ring (`n : ℕ+` encodes `n ≥ 1`). -/
inductive KodairaType : Type
  | I0 | In (n : ℕ+) | II | III | IV | I0Star | InStar (n : ℕ+) | IVStar | IIIStar | IIStar
  deriving DecidableEq

/-- Abstract isomorphism type of the geometric component group `Φ(k̄) = ℰ(k̄) / ℰ⁰(k̄)` of the Néron
model of an elliptic curve: cyclic `ℤ/nℤ` (`n ≥ 1`) or the Klein four-group `ℤ/2ℤ × ℤ/2ℤ`. -/
inductive ComponentGroupType : Type
  | cyclic (n : ℕ+) | kleinFour
  deriving DecidableEq

/-- Order of an abstract Néron component group. -/
@[expose] def ComponentGroupType.order : ComponentGroupType → ℕ
  | .cyclic n => n.val | .kleinFour => 4
/-- The order of `ComponentGroupType.cyclic n` equals `Fintype.card (ZMod n)`. -/
theorem ComponentGroupType.order_cyclic_eq_card (n : ℕ+) :
    (ComponentGroupType.cyclic n).order = Fintype.card (ZMod n.val) := by
  have _ : NeZero n.val := ⟨n.ne_zero⟩; simp [ComponentGroupType.order, ZMod.card]
/-- The order of `ComponentGroupType.kleinFour` equals `Fintype.card (ZMod 2 × ZMod 2)`. -/
theorem ComponentGroupType.order_kleinFour_eq_card :
    ComponentGroupType.kleinFour.order = Fintype.card (ZMod 2 × ZMod 2) := by
  simp [ComponentGroupType.order, ZMod.card]
/-- Every Néron component group has positive order. -/
theorem ComponentGroupType.order_pos (G : ComponentGroupType) : 0 < G.order := by
  cases G with | cyclic n => exact n.pos | kleinFour => decide

/-- Number of geometric irreducible components `m` of the special fiber. -/
@[expose] def numComponents : KodairaType → ℕ
  | .I0 | .II => 1
  | .In n => n.val
  | .III => 2
  | .IV => 3
  | .I0Star => 5
  | .InStar n => 5 + n.val
  | .IVStar => 7
  | .IIIStar => 8
  | .IIStar => 9

/-- Geometric Néron component group `Φ(k̄)`: `I₀*`, `I_{2k}*` give `ℤ/2 × ℤ/2`; `I_{2k+1}*` gives
`ℤ/4`. -/
@[expose] def geomComponentGroup : KodairaType → ComponentGroupType
  | .I0 | .II | .IIStar => .cyclic 1
  | .In n => .cyclic n
  | .III | .IIIStar => .cyclic 2
  | .IV | .IVStar => .cyclic 3
  | .I0Star => .kleinFour
  | .InStar n => if Even n.val then .kleinFour else .cyclic 4

/-- Order `c_geom = |Φ(k̄)|` of the geometric Néron component group (simple fiber components). -/
@[expose] def geomComponentOrder : KodairaType → ℕ
  | .I0 | .II | .IIStar => 1
  | .In n => n.val
  | .III | .IIIStar => 2
  | .IV | .IVStar => 3
  | .I0Star | .InStar _ => 4

/-- Tame conductor exponent `f_tame ∈ {0, 1, 2}` (`0` for `I₀`, `1` for `Iₙ`, `2` for additive). -/
@[expose] def tameConductorExp : KodairaType → ℕ
  | .I0 => 0 | .In _ => 1 | _ => 2

/-- Tame minimal discriminant valuation `v_tame(Δ)` in residue characteristic `≠ 2, 3`. -/
@[expose] def tameDiscVal : KodairaType → ℕ
  | .I0 => 0 | .In n => n.val | .II => 2 | .III => 3 | .IV => 4
  | .I0Star => 6 | .InStar n => 6 + n.val | .IVStar => 8 | .IIIStar => 9 | .IIStar => 10

/-- Coarse reduction type associated to a Kodaira fiber type. -/
@[expose] def KodairaType.toReductionType : KodairaType → ReductionType
  | .I0 => .good | .In _ => .multiplicative | _ => .additive

/-- Predicate identifying potentially good Kodaira types (all types except `Iₙ` and `Iₙ*`). -/
@[expose] def KodairaType.isPotentiallyGood : KodairaType → Prop
  | .In _ | .InStar _ => False | _ => True

/-- Quadratic twist by a uniformizer (`I₀ ↔ I₀*`, `Iₙ ↔ Iₙ*`, `II ↔ IV*`, `III ↔ III*`,
`IV ↔ II*`). -/
@[expose] def KodairaType.quadTwist : KodairaType → KodairaType
  | .I0 => .I0Star | .In n => .InStar n | .II => .IVStar | .III => .IIIStar | .IV => .IIStar
  | .I0Star => .I0 | .InStar n => .In n | .IVStar => .II | .IIIStar => .III | .IIStar => .IV

/-- Minimal ramification degree `e(T) ∈ {1, 2, 3, 4, 6}` achieving tame semistable reduction. -/
@[expose] def KodairaType.minSemistableRamDeg : KodairaType → ℕ
  | .I0 | .In _ => 1 | .I0Star | .InStar _ => 2
  | .IV | .IVStar => 3 | .III | .IIIStar => 4 | .II | .IIStar => 6

/-- Potentially good Kodaira type determined by `v(Δ) mod 12 ∈ {0, 2, 3, 4, 6, 8, 9, 10}`. -/
@[expose] def potGoodOfModTwelve : ℕ → KodairaType
  | 2 => .II | 3 => .III | 4 => .IV | 6 => .I0Star
  | 8 => .IVStar | 9 => .IIIStar | 10 => .IIStar | _ => .I0

/-- Kodaira fiber type after a tame ramified base change of ramification index `e ≥ 1`. -/
@[expose] def KodairaType.baseChangeTame (T : KodairaType) (e : ℕ+) : KodairaType :=
  match T with
  | .I0 => .I0
  | .In n => .In (e * n)
  | .InStar n => if 2 ∣ e.val then .In (e * n) else .InStar (e * n)
  | _ => potGoodOfModTwelve ((e.val * tameDiscVal T) % 12)

/-- Every special fiber has at least one irreducible component (`1 ≤ numComponents T`). -/
theorem numComponents_pos (T : KodairaType) : 1 ≤ numComponents T := by
  cases T with | In n => exact n.pos | InStar n => simp only [numComponents]; omega | _ => decide

/-- The order of `geomComponentGroup T` equals `geomComponentOrder T` for every Kodaira type. -/
theorem geomComponentGroup_order (T : KodairaType) :
    (geomComponentGroup T).order = geomComponentOrder T := by
  cases T with
  | InStar n => simp only [geomComponentGroup, geomComponentOrder]; split_ifs <;> rfl
  | _ => rfl

/-- Every Kodaira type has positive geometric component group order. -/
theorem geomComponentOrder_pos (T : KodairaType) : 1 ≤ geomComponentOrder T := by
  rw [← geomComponentGroup_order]; exact (geomComponentGroup T).order_pos

/-- The geometric component group order never exceeds the total number of fiber components. -/
theorem geomComponentOrder_le_numComponents (T : KodairaType) :
    geomComponentOrder T ≤ numComponents T := by
  cases T with
  | In n => exact le_rfl | InStar n => simp only [geomComponentOrder, numComponents]; omega
  | _ => decide

/-- Every additive Kodaira type has geometric component group order at most `4`. -/
theorem geomComponentOrder_le_four_of_additive {T : KodairaType}
    (hadd : T.toReductionType = .additive) : geomComponentOrder T ≤ 4 := by
  cases T <;> simp_all [KodairaType.toReductionType, geomComponentOrder]

/-- `tameConductorExp T = 0` iff `T = .I0` (good reduction). -/
theorem tameConductorExp_eq_zero_iff (T : KodairaType) : tameConductorExp T = 0 ↔ T = .I0 := by
  cases T <;> simp [tameConductorExp]
/-- `tameConductorExp T = 1` iff `T = .In n` for some `n : ℕ+` (multiplicative reduction). -/
theorem tameConductorExp_eq_one_iff (T : KodairaType) :
    tameConductorExp T = 1 ↔ ∃ n : ℕ+, T = .In n := by cases T <;> simp [tameConductorExp]
/-- `tameConductorExp T = 2` iff `T.toReductionType = .additive`. -/
theorem tameConductorExp_eq_two_iff (T : KodairaType) :
    tameConductorExp T = 2 ↔ T.toReductionType = .additive := by
  cases T <;> simp [tameConductorExp, KodairaType.toReductionType]
/-- `tameDiscVal T = 0` iff `T = .I0`. -/
theorem tameDiscVal_eq_zero_iff (T : KodairaType) : tameDiscVal T = 0 ↔ T = .I0 := by
  cases T with | In n => simp [tameDiscVal, n.ne_zero] | _ => simp [tameDiscVal]
/-- Quadratic twisting by a uniformizer is an involution on `KodairaType`. -/
theorem quadTwist_involutive (T : KodairaType) : T.quadTwist.quadTwist = T := by cases T <;> rfl
/-- Quadratic twisting by a uniformizer is a bijection on `KodairaType`. -/
theorem quadTwist_bijective : Function.Bijective KodairaType.quadTwist :=
  Function.Involutive.bijective quadTwist_involutive
/-- Quadratic twisting preserves potential good reduction. -/
theorem isPotentiallyGood_quadTwist (T : KodairaType) :
    T.quadTwist.isPotentiallyGood ↔ T.isPotentiallyGood := by
  cases T <;> simp [KodairaType.quadTwist, KodairaType.isPotentiallyGood]
/-- Quadratic twisting shifts `tameDiscVal` by `6` modulo `12` for every Kodaira type. -/
theorem tameDiscVal_quadTwist_mod_twelve (T : KodairaType) :
    tameDiscVal T.quadTwist % 12 = (tameDiscVal T + 6) % 12 := by
  cases T with
  | In n => simp [KodairaType.quadTwist, tameDiscVal, add_comm]
  | InStar n => simp [KodairaType.quadTwist, tameDiscVal]; omega
  | _ => decide
/-- The minimal semistable ramification degree always lies in `{1, 2, 3, 4, 6}`. -/
theorem minSemistableRamDeg_mem (T : KodairaType) :
    T.minSemistableRamDeg ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  cases T <;> simp [KodairaType.minSemistableRamDeg]
/-- The minimal semistable ramification degree always divides `12`. -/
theorem minSemistableRamDeg_dvd_twelve (T : KodairaType) : T.minSemistableRamDeg ∣ 12 := by
  cases T <;> simp [KodairaType.minSemistableRamDeg]

/-- For every potentially good Kodaira type, `12 ∣ e * tameDiscVal T ↔ T.minSemistableRamDeg ∣ e`.
-/
theorem twelve_dvd_mul_tameDiscVal_iff {T : KodairaType} (hpg : T.isPotentiallyGood) (e : ℕ) :
    12 ∣ e * tameDiscVal T ↔ T.minSemistableRamDeg ∣ e := by
  cases T <;> simp only [KodairaType.isPotentiallyGood, KodairaType.minSemistableRamDeg,
    tameDiscVal] at hpg ⊢ <;> omega

private lemma potGoodOfModTwelve_semistable_iff {r : ℕ}
    (hr : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10) :
    ((potGoodOfModTwelve r).toReductionType = .good ∨
        (potGoodOfModTwelve r).toReductionType = .multiplicative) ↔ r = 0 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [potGoodOfModTwelve, KodairaType.toReductionType]

/-- Under a tame ramified base change of index `e`, `T.baseChangeTame e` is semistable (`I₀` or
`I_{e n}`) if and only if `T.minSemistableRamDeg ∣ e`. -/
theorem baseChangeTame_isSemistable_iff (T : KodairaType) (e : ℕ+) :
    ((T.baseChangeTame e).toReductionType = .good ∨
        (T.baseChangeTame e).toReductionType = .multiplicative) ↔
      T.minSemistableRamDeg ∣ e.val := by
  cases T with
  | I0 => simp [KodairaType.baseChangeTame, KodairaType.toReductionType,
      KodairaType.minSemistableRamDeg]
  | In n => simp [KodairaType.baseChangeTame, KodairaType.toReductionType,
      KodairaType.minSemistableRamDeg]
  | InStar n =>
    simp only [KodairaType.baseChangeTame, KodairaType.minSemistableRamDeg]
    split_ifs with h2 <;> simp [KodairaType.toReductionType, h2]
  | II | III | IV | I0Star | IVStar | IIIStar | IIStar =>
    simp only [KodairaType.baseChangeTame, KodairaType.minSemistableRamDeg, tameDiscVal]
    rw [potGoodOfModTwelve_semistable_iff (by omega)]; omega

/-- After base change of index `e = T.minSemistableRamDeg`, potentially good types become `I₀` and
`Iₙ` / `Iₙ*` become `I_{e n}`. -/
theorem baseChangeTame_at_minRamDeg (T : KodairaType) :
    let e : ℕ+ := ⟨T.minSemistableRamDeg, by cases T <;> simp [KodairaType.minSemistableRamDeg]⟩
    match T with
    | .In n => T.baseChangeTame e = .In (e * n)
    | .InStar n => T.baseChangeTame e = .In (e * n)
    | _ => T.baseChangeTame e = .I0 := by
  cases T <;> simp [KodairaType.baseChangeTame, KodairaType.minSemistableRamDeg, tameDiscVal,
    potGoodOfModTwelve]

end KodairaInvariants

/-! ### 2. The Ogg–Saito Conductor–Discriminant Formula (Tame and Wild) -/

section OggSaito

/-- **Tame Ogg–Saito Formula** (Ogg 1967, Saito 1988, Silverman IV.11.1): unconditionally for every
Kodaira fiber type `T`, `v_tame(Δ) = f_tame + m - 1`. -/
theorem oggSaitoFormula (T : KodairaType) :
    tameDiscVal T = tameConductorExp T + numComponents T - 1 := by
  cases T with
  | In n => simp [tameDiscVal, tameConductorExp, numComponents]
  | InStar n => simp [tameDiscVal, tameConductorExp, numComponents]; omega
  | _ => decide

/-- Addition form of the tame Ogg–Saito formula without subtraction: `v_tame(Δ) + 1 = f_tame + m`.
-/
theorem oggSaitoFormula_add_one (T : KodairaType) :
    tameDiscVal T + 1 = tameConductorExp T + numComponents T := by
  have := numComponents_pos T; have := oggSaitoFormula T; omega

/-- General conductor exponent `f = f_tame + δ` with wild Swan conductor `δ ≥ 0`. -/
@[expose] def conductorExp (T : KodairaType) (δ : ℕ) : ℕ := tameConductorExp T + δ
/-- General Ogg–Saito discriminant valuation `v(Δ) = f + m - 1 = (f_tame + δ) + m - 1`. -/
@[expose] def oggSaitoDiscVal (T : KodairaType) (δ : ℕ) : ℕ :=
  conductorExp T δ + numComponents T - 1

/-- In the general wild case, `oggSaitoDiscVal T δ = tameDiscVal T + δ`. -/
theorem oggSaitoDiscVal_eq_tame_add_swan (T : KodairaType) (δ : ℕ) :
    oggSaitoDiscVal T δ = tameDiscVal T + δ := by
  have := oggSaitoFormula_add_one T; have := numComponents_pos T
  unfold oggSaitoDiscVal conductorExp; omega

/-- Addition form of the general Ogg–Saito formula: `v(Δ) + 1 = f + m`. -/
theorem oggSaitoDiscVal_add_one (T : KodairaType) (δ : ℕ) :
    oggSaitoDiscVal T δ + 1 = conductorExp T δ + numComponents T := by
  have := numComponents_pos T; unfold oggSaitoDiscVal; omega

/-- When the Swan conductor vanishes (`δ = 0`), `oggSaitoDiscVal` reduces to `tameDiscVal`. -/
@[simp] theorem oggSaitoDiscVal_zero (T : KodairaType) : oggSaitoDiscVal T 0 = tameDiscVal T := by
  rw [oggSaitoDiscVal_eq_tame_add_swan, add_zero]
/-- The wild Swan conductor `δ` equals the excess `v(Δ) - v_tame(Δ)` over the tame formula. -/
theorem swan_eq_sub_tameDiscVal {T : KodairaType} {δ vD : ℕ} (h : vD = oggSaitoDiscVal T δ) :
    δ = vD - tameDiscVal T := by rw [h, oggSaitoDiscVal_eq_tame_add_swan]; omega
/-- Tame discriminant valuation always lower-bounds the wild Ogg–Saito discriminant valuation. -/
theorem tameDiscVal_le_oggSaitoDiscVal (T : KodairaType) (δ : ℕ) :
    tameDiscVal T ≤ oggSaitoDiscVal T δ := by
  rw [oggSaitoDiscVal_eq_tame_add_swan]; exact Nat.le_add_right _ _
/-- The total conductor exponent vanishes iff the curve has good reduction (`I₀`) and `δ = 0`. -/
theorem conductorExp_eq_zero_iff (T : KodairaType) (δ : ℕ) :
    conductorExp T δ = 0 ↔ T = .I0 ∧ δ = 0 := by
  unfold conductorExp; rw [Nat.add_eq_zero_iff, tameConductorExp_eq_zero_iff]

end OggSaito

/-! ### 3. Complete Tame Tate Algorithm Decision Table (`char k ≠ 2, 3`) -/

section TameTateTable

/-- Truncates an `ℕ∞` valuation at `cap`, mapping `⊤ ↦ cap` and `(n : ℕ) ↦ min n cap`, preserving
all comparisons `< cap` and `≥ cap` needed by Silverman's Table 4.1 even when `A = 0` or `B = 0`. -/
@[expose] def cappedVal (x : ℕ∞) (cap : ℕ) : ℕ :=
  match x with | ⊤ => cap | (n : ℕ) => min n cap

/-- `cappedVal ⊤ cap = cap`. -/
@[simp] theorem cappedVal_top (cap : ℕ) : cappedVal ⊤ cap = cap := rfl
/-- `cappedVal (n : ℕ) cap = min n cap`. -/
@[simp] theorem cappedVal_coe (n cap : ℕ) : cappedVal (n : ℕ∞) cap = min n cap := rfl
/-- `cappedVal x cap` never exceeds `cap`. -/
theorem cappedVal_le_cap (x : ℕ∞) (cap : ℕ) : cappedVal x cap ≤ cap := by
  cases x with | top => exact le_rfl | coe n => exact min_le_right n cap
/-- For `k < cap`, `cappedVal x cap = k ↔ x = k`. -/
theorem cappedVal_eq_iff_of_lt {x : ℕ∞} {k cap : ℕ} (hk : k < cap) :
    cappedVal x cap = k ↔ x = (k : ℕ∞) := by
  cases x with
  | top => simp [cappedVal_top, hk.ne']
  | coe n =>
    simp only [cappedVal_coe, Nat.cast_inj]
    exact ⟨fun h => by omega, fun h => by rw [h]; exact min_eq_left hk.le⟩
/-- For `k ≤ cap`, `k ≤ cappedVal x cap ↔ (k : ℕ∞) ≤ x`. -/
theorem le_cappedVal_iff {x : ℕ∞} {k cap : ℕ} (hk : k ≤ cap) :
    k ≤ cappedVal x cap ↔ (k : ℕ∞) ≤ x := by
  cases x with
  | top => simp [cappedVal_top, hk]
  | coe n => simp only [cappedVal_coe, le_min_iff, Nat.cast_le]; exact and_iff_left hk
/-- For `k ≤ cap`, `cappedVal x cap < k ↔ x < k`. -/
theorem cappedVal_lt_iff {x : ℕ∞} {k cap : ℕ} (hk : k ≤ cap) :
    cappedVal x cap < k ↔ x < (k : ℕ∞) := by rw [← not_le, ← not_le, le_cappedVal_iff hk]

/-- Declarative row specification of Silverman's Table 4.1 (IV.9.4) for a minimal short Weierstrass
model `y² = x³ + A x + B` over a DVR with residue characteristic `≠ 2, 3`, expressed in terms of
`(vA, vB, vD)` where `vA = cappedVal (addVal R A) 4`, `vB = cappedVal (addVal R B) 6`, and
`vD = natAddVal R Δ`. -/
@[expose] def MatchesTameTable (T : KodairaType) (vA vB vD : ℕ) : Prop :=
  match T with
  | .I0 => vD = 0 ∧ (vA = 0 ∨ vB = 0)
  | .In n => vA = 0 ∧ vB = 0 ∧ vD = n.val
  | .II => 1 ≤ vA ∧ vB = 1 ∧ vD = 2
  | .III => vA = 1 ∧ 2 ≤ vB ∧ vD = 3
  | .IV => 2 ≤ vA ∧ vB = 2 ∧ vD = 4
  | .I0Star => 2 ≤ vA ∧ 3 ≤ vB ∧ (vA = 2 ∨ vB = 3) ∧ vD = 6
  | .InStar n => vA = 2 ∧ vB = 3 ∧ vD = 6 + n.val
  | .IVStar => 3 ≤ vA ∧ vB = 4 ∧ vD = 8
  | .IIIStar => vA = 3 ∧ 5 ≤ vB ∧ vD = 9
  | .IIStar => 4 ≤ vA ∧ vB = 5 ∧ vD = 10

/-- Decision function implementing Silverman's Table 4.1 directly from `(vA, vB, vD)`. -/
@[expose] def classifyTameKodaira (vA vB vD : ℕ) : KodairaType :=
  if h0 : vD = 0 then .I0
  else if vA = 0 ∧ vB = 0 then .In ⟨vD, Nat.pos_of_ne_zero h0⟩
  else if vB = 1 then .II
  else if vA = 1 then .III
  else if vB = 2 then .IV
  else if vD = 6 then .I0Star
  else if hgt : 6 < vD ∧ vA = 2 ∧ vB = 3 then .InStar ⟨vD - 6, Nat.sub_pos_of_lt hgt.1⟩
  else if vB = 4 then .IVStar
  else if vA = 3 then .IIIStar
  else .IIStar

/-- Every row of `MatchesTameTable` implies `vD = tameDiscVal T`. -/
theorem matchesTameTable_discVal {T : KodairaType} {vA vB vD : ℕ}
    (h : MatchesTameTable T vA vB vD) : vD = tameDiscVal T := by
  cases T <;> simp_all [MatchesTameTable, tameDiscVal]

/-- Whenever `(vA, vB, vD)` matches a Kodaira type `T`, `classifyTameKodaira` returns `T`. -/
theorem classifyTameKodaira_eq_of_matches {T : KodairaType} {vA vB vD : ℕ}
    (h : MatchesTameTable T vA vB vD) : classifyTameKodaira vA vB vD = T := by
  cases T with
  | I0 => simp [classifyTameKodaira, h.1]
  | In n =>
    rcases h with ⟨hA, hB, hD⟩
    simp only [classifyTameKodaira, show vD ≠ 0 by rw [hD]; exact n.ne_zero, ↓reduceDIte,
      hA, hB, and_self, ↓reduceIte]; exact congrArg KodairaType.In (Subtype.ext hD)
  | InStar n =>
    rcases h with ⟨hA, hB, hD⟩; have hn : 0 < n.val := n.pos
    simp only [classifyTameKodaira, show vD ≠ 0 by omega, ↓reduceDIte, hA, hB,
      OfNat.ofNat_ne_zero, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, show vD ≠ 6 by omega, show 6 < vD by omega, and_self]
    exact congrArg KodairaType.InStar (Subtype.ext (show vD - 6 = n.val by omega))
  | II => rcases h with ⟨hA, hB, hD⟩; simp [classifyTameKodaira, hD, hB, show vA ≠ 0 by omega]
  | III => rcases h with ⟨hA, hB, hD⟩; simp [classifyTameKodaira, hD, hA, show vB ≠ 1 by omega]
  | IV =>
    rcases h with ⟨hA, hB, hD⟩
    simp [classifyTameKodaira, hD, hB, show vA ≠ 0 by omega, show vA ≠ 1 by omega]
  | I0Star =>
    rcases h with ⟨hA, hB, _, hD⟩
    simp [classifyTameKodaira, hD, show vA ≠ 0 by omega, show vA ≠ 1 by omega,
      show vB ≠ 1 by omega, show vB ≠ 2 by omega]
  | IVStar =>
    rcases h with ⟨hA, hB, hD⟩
    simp [classifyTameKodaira, hD, hB, show vA ≠ 0 by omega, show vA ≠ 1 by omega,
      show vA ≠ 2 by omega]
  | IIIStar =>
    rcases h with ⟨hA, hB, hD⟩
    simp [classifyTameKodaira, hD, hA, show vB ≠ 1 by omega, show vB ≠ 2 by omega,
      show vB ≠ 4 by omega]
  | IIStar =>
    rcases h with ⟨hA, hB, hD⟩
    simp [classifyTameKodaira, hD, hB, show vA ≠ 0 by omega, show vA ≠ 1 by omega,
      show vA ≠ 2 by omega, show vA ≠ 3 by omega]

/-- Pairwise disjointness and uniqueness of Silverman's Table 4.1: any `(vA, vB, vD)` triple matches
at most one Kodaira type. -/
theorem matchesTameTable_unique {T₁ T₂ : KodairaType} {vA vB vD : ℕ}
    (h₁ : MatchesTameTable T₁ vA vB vD) (h₂ : MatchesTameTable T₂ vA vB vD) : T₁ = T₂ :=
  (classifyTameKodaira_eq_of_matches h₁).symm.trans (classifyTameKodaira_eq_of_matches h₂)

/-- Pure arithmetic completeness of Silverman's Table 4.1: any triple `(vA, vB, vD)` satisfying the
minimality bound `vA < 4 ∨ vB < 6` and the ultrametric constraints of `4 A³ + 27 B²` matches a
unique Kodaira type. -/
theorem existsUnique_matchesTameTable_arith {vA vB vD : ℕ}
    (hAcap : vA ≤ 4) (hBcap : vB ≤ 6) (hmin : vA < 4 ∨ vB < 6)
    (h1 : 3 * vA < 2 * vB → vD = 3 * vA)
    (h2 : 2 * vB < 3 * vA → vD = 2 * vB)
    (h3 : 3 * vA = 2 * vB → 3 * vA ≤ vD) :
    ∃! T : KodairaType, MatchesTameTable T vA vB vD := by
  suffices ∃ T : KodairaType, MatchesTameTable T vA vB vD by
    rcases this with ⟨T, hT⟩; exact ⟨T, hT, fun T' hT' => matchesTameTable_unique hT' hT⟩
  by_cases hA0 : vA = 0
  · by_cases hB0 : vB = 0
    · by_cases hD0 : vD = 0
      · exact ⟨.I0, hD0, Or.inl hA0⟩
      · exact ⟨.In ⟨vD, Nat.pos_of_ne_zero hD0⟩, hA0, hB0, rfl⟩
    · exact ⟨.I0, by have := h1 (by omega); omega, Or.inl hA0⟩
  · by_cases hB0 : vB = 0
    · exact ⟨.I0, by have := h2 (by omega); omega, Or.inr hB0⟩
    · by_cases hB1 : vB = 1
      · exact ⟨.II, by omega, hB1, by have := h2 (by omega); omega⟩
      · by_cases hA1 : vA = 1
        · exact ⟨.III, hA1, by omega, by have := h1 (by omega); omega⟩
        · by_cases hB2 : vB = 2
          · exact ⟨.IV, by omega, hB2, by have := h2 (by omega); omega⟩
          · by_cases hA2 : vA = 2
            · by_cases hB3 : vB = 3
              · have hge : 6 ≤ vD := by have := h3 (by omega); omega
                by_cases hD6 : vD = 6
                · exact ⟨.I0Star, by omega, by omega, Or.inl hA2, hD6⟩
                · exact ⟨.InStar ⟨vD - 6, by omega⟩, hA2, hB3, by dsimp; omega⟩
              · exact ⟨.I0Star, by omega, by omega, Or.inl hA2, by have := h1 (by omega); omega⟩
            · by_cases hB3 : vB = 3
              · exact ⟨.I0Star, by omega, by omega, Or.inr hB3, by have := h2 (by omega); omega⟩
              · by_cases hB4 : vB = 4
                · exact ⟨.IVStar, by omega, hB4, by have := h2 (by omega); omega⟩
                · by_cases hA3 : vA = 3
                  · exact ⟨.IIIStar, hA3, by omega, by have := h1 (by omega); omega⟩
                  · exact ⟨.IIStar, by omega, by omega, by have := h2 (by omega); omega⟩

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The Kodaira fiber type of a minimal short Weierstrass curve `y² = x³ + A x + B` over a DVR `R`
with residue characteristic `≠ 2, 3`, computed via Silverman's Table 4.1. -/
@[expose] noncomputable def tameKodairaType (A B : R) : KodairaType :=
  classifyTameKodaira
    (cappedVal (IsDiscreteValuationRing.addVal R A) 4)
    (cappedVal (IsDiscreteValuationRing.addVal R B) 6)
    (natAddVal R (shortWeierstrass A B).Δ)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma shortWeierstrass_Δ_ne_zero {K : Type*} [Field K] [Algebra R K]
    (A B : R) [hE : ((shortWeierstrass A B)⁄K).IsElliptic] :
    (shortWeierstrass A B).Δ ≠ 0 := fun h0 => by
  have hmap : ((shortWeierstrass A B)⁄K).Δ = algebraMap R K (shortWeierstrass A B).Δ := by
    simp [WeierstrassCurve.baseChange]
  rw [h0, map_zero] at hmap; exact hE.isUnit.ne_zero hmap

private lemma capped_ultrametric_bounds (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) (hΔ : (shortWeierstrass A B).Δ ≠ 0) :
    let vA := cappedVal (IsDiscreteValuationRing.addVal R A) 4
    let vB := cappedVal (IsDiscreteValuationRing.addVal R B) 6
    let vD := natAddVal R (shortWeierstrass A B).Δ
    (3 * vA < 2 * vB → vD = 3 * vA) ∧
      (2 * vB < 3 * vA → vD = 2 * vB) ∧
      (3 * vA = 2 * vB → 3 * vA ≤ vD) := by
  obtain ⟨h4, _, h27, _, _, _, _⟩ := isUnit_tame_constants R h2 h3
  have h4A : IsDiscreteValuationRing.addVal R (4 * A ^ 3) =
      3 • IsDiscreteValuationRing.addVal R A := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr h4,
      zero_add, IsDiscreteValuationRing.addVal_pow]
  have h27B : IsDiscreteValuationRing.addVal R (27 * B ^ 2) =
      2 • IsDiscreteValuationRing.addVal R B := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr h27,
      zero_add, IsDiscreteValuationRing.addVal_pow]
  have hvalD : IsDiscreteValuationRing.addVal R (4 * A ^ 3 + 27 * B ^ 2) =
      (natAddVal R (shortWeierstrass A B).Δ : ℕ∞) := by
    rw [← (addVal_shortWeierstrass_invariants R h2 h3 A B).2.2, addVal_eq_coe_natAddVal R hΔ]
  set vA := cappedVal (IsDiscreteValuationRing.addVal R A) 4
  set vB := cappedVal (IsDiscreteValuationRing.addVal R B) 6
  set vD := natAddVal R (shortWeierstrass A B).Δ
  have hvA4 : vA ≤ 4 := cappedVal_le_cap _ 4; have hvB6 : vB ≤ 6 := cappedVal_le_cap _ 6
  have hA_ge : (vA : ℕ∞) ≤ IsDiscreteValuationRing.addVal R A := (le_cappedVal_iff hvA4).mp le_rfl
  have hB_ge : (vB : ℕ∞) ≤ IsDiscreteValuationRing.addVal R B := (le_cappedVal_iff hvB6).mp le_rfl
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => ?_⟩
  · have hA_ex : IsDiscreteValuationRing.addVal R A = (vA : ℕ∞) :=
      (cappedVal_eq_iff_of_lt (by omega : vA < 4)).mp rfl
    have hlt_e : IsDiscreteValuationRing.addVal R (4 * A ^ 3) <
        IsDiscreteValuationRing.addVal R (27 * B ^ 2) := by
      rw [h4A, h27B, hA_ex]
      calc 3 • (vA : ℕ∞) = ((3 * vA : ℕ) : ℕ∞) := by simp
        _ < ((2 * vB : ℕ) : ℕ∞) := by exact_mod_cast hlt
        _ = 2 • (vB : ℕ∞) := by simp
        _ ≤ 2 • IsDiscreteValuationRing.addVal R B := nsmul_le_nsmul_right hB_ge 2
    have hmin_eq := addVal_add_eq_min R hlt_e.ne
    rw [min_eq_left hlt_e.le, hvalD, h4A, hA_ex] at hmin_eq
    exact Nat.cast_inj.mp (by simpa using hmin_eq : ((vD : ℕ) : ℕ∞) = ((3 * vA : ℕ) : ℕ∞))
  · have hB_ex : IsDiscreteValuationRing.addVal R B = (vB : ℕ∞) :=
      (cappedVal_eq_iff_of_lt (by omega : vB < 6)).mp rfl
    have hlt_e : IsDiscreteValuationRing.addVal R (27 * B ^ 2) <
        IsDiscreteValuationRing.addVal R (4 * A ^ 3) := by
      rw [h4A, h27B, hB_ex]
      calc 2 • (vB : ℕ∞) = ((2 * vB : ℕ) : ℕ∞) := by simp
        _ < ((3 * vA : ℕ) : ℕ∞) := by exact_mod_cast hlt
        _ = 3 • (vA : ℕ∞) := by simp
        _ ≤ 3 • IsDiscreteValuationRing.addVal R A := nsmul_le_nsmul_right hA_ge 3
    have hmin_eq := addVal_add_eq_min R hlt_e.ne'
    rw [min_eq_right hlt_e.le, hvalD, h27B, hB_ex] at hmin_eq
    exact Nat.cast_inj.mp (by simpa using hmin_eq : ((vD : ℕ) : ℕ∞) = ((2 * vB : ℕ) : ℕ∞))
  · have hstep := IsDiscreteValuationRing.addVal_add (R := R) (a := 4 * A ^ 3) (b := 27 * B ^ 2)
    rw [hvalD, h4A, h27B] at hstep
    exact Nat.cast_le.mp ((le_min (by simpa using nsmul_le_nsmul_right hA_ge 3)
      (by rw [heq]; simpa using nsmul_le_nsmul_right hB_ge 2)).trans hstep)

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Completeness and Uniqueness of the Tame Tate Table (Silverman IV.9.4 Table 4.1)**: for every
minimal short Weierstrass elliptic curve `y² = x³ + A x + B` over a DVR `R` with `2, 3 ∈ Rˣ`, its
valuation triple `(cappedVal v(A) 4, cappedVal v(B) 6, v(Δ))` matches a unique `KodairaType`. -/
theorem existsUnique_matchesTameTable_of_minimal (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [hmin : ((shortWeierstrass A B)⁄K).IsMinimal R] :
    ∃! T : KodairaType,
      MatchesTameTable T
        (cappedVal (IsDiscreteValuationRing.addVal R A) 4)
        (cappedVal (IsDiscreteValuationRing.addVal R B) 6)
        (natAddVal R (shortWeierstrass A B).Δ) := by
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  have hminCap : cappedVal (IsDiscreteValuationRing.addVal R A) 4 < 4 ∨
      cappedVal (IsDiscreteValuationRing.addVal R B) 6 < 6 := by
    rw [cappedVal_lt_iff le_rfl, cappedVal_lt_iff le_rfl]
    exact (shortWeierstrass_isMinimal_iff_addVal R (K := K) h2 h3 A B).mp hmin
  obtain ⟨h1, h2', h3'⟩ := capped_ultrametric_bounds R h2 h3 A B hΔ
  exact existsUnique_matchesTameTable_arith (cappedVal_le_cap _ 4) (cappedVal_le_cap _ 6)
    hminCap h1 h2' h3'

/-- The computed `tameKodairaType R A B` is the unique Kodaira type matching Silverman's Table 4.1
for a minimal short Weierstrass curve over `char k ≠ 2, 3`. -/
theorem tameKodairaType_matchesTameTable (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    MatchesTameTable (tameKodairaType R A B)
      (cappedVal (IsDiscreteValuationRing.addVal R A) 4)
      (cappedVal (IsDiscreteValuationRing.addVal R B) 6)
      (natAddVal R (shortWeierstrass A B).Δ) := by
  obtain ⟨T, hT, _⟩ := existsUnique_matchesTameTable_of_minimal R (K := K) h2 h3 A B
  rwa [show tameKodairaType R A B = T from classifyTameKodaira_eq_of_matches hT]

/-- Exact discriminant agreement: for every minimal short Weierstrass elliptic curve over a DVR with
`2, 3 ∈ Rˣ`, `natAddVal R Δ = tameDiscVal (tameKodairaType R A B)`. -/
theorem tameDiscVal_tameKodairaType (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    natAddVal R (shortWeierstrass A B).Δ = tameDiscVal (tameKodairaType R A B) :=
  matchesTameTable_discVal (tameKodairaType_matchesTameTable R (K := K) h2 h3 A B)

/-- Curve-level minimal discriminant agreement:
`minimalDiscVal R ((shortWeierstrass A B)⁄K) = tameDiscVal (tameKodairaType R A B)`. -/
theorem minimalDiscVal_shortWeierstrass_eq_tameDiscVal (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    minimalDiscVal R ((shortWeierstrass A B)⁄K) = tameDiscVal (tameKodairaType R A B) := by
  rw [minimalDiscVal_eq_of_isMinimal, integralModel_baseChange_R]
  exact tameDiscVal_tameKodairaType R (K := K) h2 h3 A B

/-- **Curve-level Tame Ogg–Saito Formula**: for every minimal short Weierstrass elliptic curve over
a DVR with `2, 3 ∈ Rˣ`, `v(Δ_min) = f_tame(T) + m(T) - 1`. -/
theorem oggSaito_minimal_shortWeierstrass (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    minimalDiscVal R ((shortWeierstrass A B)⁄K) =
      tameConductorExp (tameKodairaType R A B) + numComponents (tameKodairaType R A B) - 1 := by
  rw [minimalDiscVal_shortWeierstrass_eq_tameDiscVal R (K := K) h2 h3 A B]
  exact oggSaitoFormula (tameKodairaType R A B)

/-- Exact agreement with `HasGoodReduction`: `tameKodairaType R A B = .I0` iff good reduction. -/
theorem tameKodairaType_eq_I0_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    tameKodairaType R A B = .I0 ↔ ((shortWeierstrass A B)⁄K).HasGoodReduction R := by
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  rw [hasGoodReduction_iff_dvrOrder,
    show ((shortWeierstrass A B)⁄K).Δ = algebraMap R K (shortWeierstrass A B).Δ by
      simp [WeierstrassCurve.baseChange],
    dvrOrder_algebraMap_of_ne_zero R hΔ, ← WithTop.coe_zero, WithTop.coe_eq_coe,
    Int.natCast_eq_zero, tameDiscVal_tameKodairaType R (K := K) h2 h3 A B, tameDiscVal_eq_zero_iff]

/-- Exact agreement with `HasMultiplicativeReduction`: `tameKodairaType R A B = .In n` for some
`n : ℕ+` iff multiplicative reduction. -/
theorem tameKodairaType_eq_In_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    (∃ n : ℕ+, tameKodairaType R A B = .In n) ↔
      ((shortWeierstrass A B)⁄K).HasMultiplicativeReduction R := by
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  set vA := cappedVal (IsDiscreteValuationRing.addVal R A) 4
  set vB := cappedVal (IsDiscreteValuationRing.addVal R B) 6
  set vD := natAddVal R (shortWeierstrass A B).Δ
  have hmatch : MatchesTameTable (tameKodairaType R A B) vA vB vD :=
    tameKodairaType_matchesTameTable R (K := K) h2 h3 A B
  have hc₄_val : dvrOrder R ((shortWeierstrass A B)⁄K).c₄ = 0 ↔ vA = 0 := by
    rw [show ((shortWeierstrass A B)⁄K).c₄ = algebraMap R K (shortWeierstrass A B).c₄ by
      simp [WeierstrassCurve.baseChange], dvrOrder_algebraMap,
      (addVal_shortWeierstrass_invariants R h2 h3 A B).1,
      cappedVal_eq_iff_of_lt (by decide : 0 < 4)]
    cases IsDiscreteValuationRing.addVal R A with
    | top => simp
    | coe n =>
      simp only [ENat.recTopCoe_natCast, ← WithTop.coe_zero, WithTop.coe_eq_coe,
        Int.natCast_eq_zero]; exact Nat.cast_eq_zero.symm
  have hΔ_pos : 0 < dvrOrder R ((shortWeierstrass A B)⁄K).Δ ↔ 0 < vD := by
    rw [show ((shortWeierstrass A B)⁄K).Δ = algebraMap R K (shortWeierstrass A B).Δ by
      simp [WeierstrassCurve.baseChange], dvrOrder_algebraMap_of_ne_zero R hΔ,
      ← WithTop.coe_zero, WithTop.coe_lt_coe, Int.natCast_pos]
  rw [hasMultiplicativeReduction_iff_dvrOrder, hΔ_pos, hc₄_val]
  cases hT : tameKodairaType R A B with
  | I0 =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    simp [hmatch.1]
  | In n =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    simp [hmatch.1, hmatch.2.2, n.pos]
  | II | III | IV | I0Star | InStar _ | IVStar | IIIStar | IIStar =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    simp only [reduceCtorEq, exists_false, false_iff, not_and]; intro _; omega

/-- Exact agreement of `tameKodairaType` with `ReductionType` (`I₀ ↔ good`, `Iₙ ↔ multiplicative`,
all remaining types `↔ additive`). -/
theorem tameKodairaType_toReductionType (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    (tameKodairaType R A B).toReductionType = reductionType R ((shortWeierstrass A B)⁄K) := by
  have hgood := tameKodairaType_eq_I0_iff R (K := K) h2 h3 A B
  have hmult := tameKodairaType_eq_In_iff R (K := K) h2 h3 A B
  cases hred : reductionType R ((shortWeierstrass A B)⁄K) with
  | good => rw [hgood.mpr ((reductionType_eq_good_iff R _).mp hred)]; rfl
  | multiplicative =>
    obtain ⟨n, hn⟩ := hmult.mpr ((reductionType_eq_multiplicative_iff R _).mp hred); rw [hn]; rfl
  | additive =>
    have hadd := (reductionType_eq_additive_iff R _).mp hred
    cases hT : tameKodairaType R A B with
    | I0 =>
      have hg := (hasGoodReduction_iff_dvrOrder R _).mp (hgood.mp hT)
      have ha := ((hasAdditiveReduction_iff_dvrOrder R _).mp hadd).1
      rw [hg] at ha; exact (lt_irrefl _ ha).elim
    | In n =>
      have hm := ((hasMultiplicativeReduction_iff_dvrOrder R _).mp (hmult.mp ⟨n, hT⟩)).2
      have ha := ((hasAdditiveReduction_iff_dvrOrder R _).mp hadd).2
      rw [hm] at ha; exact (lt_irrefl _ ha).elim
    | _ => rfl

/-- Exact agreement with `HasAdditiveReduction`: the 8 additive Kodaira types correspond precisely
to additive reduction. -/
theorem tameKodairaType_additive_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    (tameKodairaType R A B).toReductionType = .additive ↔
      ((shortWeierstrass A B)⁄K).HasAdditiveReduction R := by
  rw [tameKodairaType_toReductionType R (K := K) h2 h3 A B, reductionType_eq_additive_iff]

private lemma nsmul_coe_int (n : ℕ) (z : ℤ) :
    n • (z : WithTop ℤ) = (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring

/-- Exact `j`-invariant criterion on Kodaira types: `tameKodairaType R A B` is potentially good
(`I₀, II, III, IV, I₀*, IV*, III*, II*`) if and only if `0 ≤ dvrOrder R W.j`. -/
theorem isPotentiallyGood_tameKodairaType_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    (tameKodairaType R A B).isPotentiallyGood ↔
      0 ≤ dvrOrder R ((shortWeierstrass A B)⁄K).j := by
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  set vA := cappedVal (IsDiscreteValuationRing.addVal R A) 4
  set vB := cappedVal (IsDiscreteValuationRing.addVal R B) 6
  set vD := natAddVal R (shortWeierstrass A B).Δ
  have hmatch : MatchesTameTable (tameKodairaType R A B) vA vB vD :=
    tameKodairaType_matchesTameTable R (K := K) h2 h3 A B
  rw [dvrOrder_j_nonneg_iff,
    show ((shortWeierstrass A B)⁄K).Δ = algebraMap R K (shortWeierstrass A B).Δ by
      simp [WeierstrassCurve.baseChange],
    show ((shortWeierstrass A B)⁄K).c₄ = algebraMap R K (shortWeierstrass A B).c₄ by
      simp [WeierstrassCurve.baseChange],
    dvrOrder_algebraMap_of_ne_zero R hΔ, dvrOrder_algebraMap,
    (addVal_shortWeierstrass_invariants R h2 h3 A B).1]
  have hle_iff : (((vD : ℤ) : WithTop ℤ) ≤
      3 • ENat.recTopCoe ⊤ (fun m : ℕ => ((m : ℤ) : WithTop ℤ))
        (IsDiscreteValuationRing.addVal R A)) ↔
      (vD : ℕ∞) ≤ 3 • IsDiscreteValuationRing.addVal R A := by
    cases IsDiscreteValuationRing.addVal R A with
    | top =>
      simp only [ENat.recTopCoe_top]
      rw [show (3 : ℕ) • (⊤ : WithTop ℤ) = ⊤ by simp [succ_nsmul],
        show (3 : ℕ) • (⊤ : ℕ∞) = ⊤ by simp]
      simp
    | coe m =>
      simp only [ENat.recTopCoe_natCast, nsmul_coe_int, WithTop.coe_le_coe]
      rw [show (3 : ℕ) • (m : ℕ∞) = ((3 * m : ℕ) : ℕ∞) by simp, Nat.cast_le]
      omega
  rw [hle_iff]
  have hge_of_cap : vD ≤ 3 * vA → (vD : ℕ∞) ≤ 3 • IsDiscreteValuationRing.addVal R A := fun h => by
    have hA_ge : (vA : ℕ∞) ≤ IsDiscreteValuationRing.addVal R A :=
      (le_cappedVal_iff (cappedVal_le_cap _ 4)).mp le_rfl
    calc (vD : ℕ∞) ≤ ((3 * vA : ℕ) : ℕ∞) := by exact_mod_cast h
      _ = 3 • (vA : ℕ∞) := by simp
      _ ≤ 3 • IsDiscreteValuationRing.addVal R A := nsmul_le_nsmul_right hA_ge 3
  cases hT : tameKodairaType R A B with
  | In n =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    have hA0 : IsDiscreteValuationRing.addVal R A = (0 : ℕ∞) :=
      (cappedVal_eq_iff_of_lt (by decide : 0 < 4)).mp hmatch.1
    rw [hA0]; simp only [KodairaType.isPotentiallyGood, nsmul_zero, false_iff]
    intro hle; have hle' : vD ≤ 0 := by exact_mod_cast hle
    have := n.pos; omega
  | InStar n =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    have hA2 : IsDiscreteValuationRing.addVal R A = (2 : ℕ∞) :=
      (cappedVal_eq_iff_of_lt (by decide : 2 < 4)).mp hmatch.1
    rw [hA2, show (3 : ℕ) • (2 : ℕ∞) = (6 : ℕ∞) by decide]
    simp only [KodairaType.isPotentiallyGood, false_iff]
    intro hle; have hle' : vD ≤ 6 := by exact_mod_cast hle
    have := n.pos; omega
  | I0 | II | III | IV | I0Star | IVStar | IIIStar | IIStar =>
    rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
    simp only [KodairaType.isPotentiallyGood, true_iff]
    exact hge_of_cap (by omega)

end TameTateTable

/-! ### 4. Quadratic Twist Law and Semistable Reduction Theorem -/

section TwistsAndSemistable

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma addVal_mul_pow_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) (x : R) :
    IsDiscreteValuationRing.addVal R (ϖ ^ k * x) =
      (k : ℕ∞) + IsDiscreteValuationRing.addVal R x := by
  rw [IsDiscreteValuationRing.addVal_mul, hϖ.addVal_pow]

private lemma cappedVal_add_shift (x : ℕ∞) (k cap : ℕ) :
    cappedVal ((k : ℕ∞) + x) cap = min (k + cappedVal x cap) cap := by
  cases x with
  | top =>
    simp only [add_top, cappedVal_top]
    exact (min_eq_right (Nat.le_add_left cap k)).symm
  | coe n => simp only [← Nat.cast_add, cappedVal_coe]; omega

private lemma quadTwist_matches_unscaled {T : KodairaType} {vA vB vD : ℕ}
    (h : MatchesTameTable T vA vB vD) (hlow : vA < 2 ∨ vB < 3) :
    MatchesTameTable T.quadTwist (min (2 + vA) 4) (min (3 + vB) 6) (vD + 6) := by
  cases T <;> simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢ <;> omega

private lemma quadTwist_matches_scaled {T : KodairaType} {vA vB vD vA' vB' : ℕ}
    (h : MatchesTameTable T vA vB vD) (hhigh : 2 ≤ vA ∧ 3 ≤ vB)
    (hAcap : vA ≤ 4) (hBcap : vB ≤ 6)
    (hA_lo : vA < 4 → vA' = vA - 2) (hA_hi : vA = 4 → 2 ≤ vA')
    (hB_lo : vB < 6 → vB' = vB - 3) (hB_hi : vB = 6 → 3 ≤ vB') :
    MatchesTameTable T.quadTwist vA' vB' (vD - 6) := by
  have hA1 : 3 ≤ vA → 1 ≤ vA' := fun h3 => by
    by_cases h4 : vA = 4
    · have := hA_hi h4; omega
    · have := hA_lo (by omega); omega
  have hB2 : 5 ≤ vB → 2 ≤ vB' := fun h5 => by
    by_cases h6 : vB = 6
    · have := hB_hi h6; omega
    · have := hB_lo (by omega); omega
  cases T with
  | I0 | In _ | II | III | IV => simp only [MatchesTameTable] at h; omega
  | I0Star =>
    simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢
    refine ⟨by omega, ?_⟩
    rcases h.2.2.1 with rfl | rfl
    · left; exact hA_lo (by decide)
    · right; exact hB_lo (by decide)
  | InStar n =>
    simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢
    exact ⟨by rw [hA_lo (by omega)]; omega, by rw [hB_lo (by omega)]; omega, by omega⟩
  | IVStar =>
    simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢
    exact ⟨hA1 h.1, by rw [hB_lo (by omega)]; omega, by omega⟩
  | IIIStar =>
    simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢
    exact ⟨by rw [hA_lo (by omega)]; omega, hB2 h.2.1, by omega⟩
  | IIStar =>
    simp only [MatchesTameTable, KodairaType.quadTwist] at h ⊢
    exact ⟨hA_hi (by omega), by rw [hB_lo (by omega)]; omega, by omega⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma shortWeierstrass_isElliptic_of_Δ_ne_zero (A B : R)
    (hΔ : (shortWeierstrass A B).Δ ≠ 0) : ((shortWeierstrass A B)⁄K).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero,
    show ((shortWeierstrass A B)⁄K).Δ = algebraMap R K (shortWeierstrass A B).Δ by
      simp [WeierstrassCurve.baseChange],
    ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]
  exact hΔ

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma scale_shortWeierstrass_eq {u : R} (huK : algebraMap R K u ≠ 0) (A' B' : R) :
    (VariableChange.mk (Units.mk0 (algebraMap R K u) huK) 0 0 0) •
      ((shortWeierstrass (u ^ 4 * A') (u ^ 6 * B'))⁄K) = (shortWeierstrass A' B')⁄K := by
  ext
  · simp [variableChange_a₁, WeierstrassCurve.baseChange]
  · simp [variableChange_a₂, WeierstrassCurve.baseChange]
  · simp [variableChange_a₃, WeierstrassCurve.baseChange]
  · simp only [variableChange_a₄, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, shortWeierstrass_a₄, map_zero,
      mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow]; field_simp [huK]
  · simp only [variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF,
      shortWeierstrass_a₄, shortWeierstrass_a₆, map_zero, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), Units.val_inv_eq_inv_val,
      Units.val_mk0, map_mul, map_pow]; field_simp [huK]

/-- **Curve-level Quadratic Twist Involution on Kodaira Types**: over a DVR `R` with `2, 3 ∈ Rˣ`
and uniformizer `ϖ`, the minimal model of the quadratic twist `quadTwistShort ϖ A B` of a minimal
short Weierstrass elliptic curve `y² = x³ + A x + B` has Kodaira type
`(tameKodairaType R A B).quadTwist` (`I₀ ↔ I₀*`, `Iₙ ↔ Iₙ*`, `II ↔ IV*`, `III ↔ III*`,
`IV ↔ II*`). -/
theorem exists_minimal_quadTwist_uniformizer (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {ϖ : R} (hϖ : Irreducible ϖ) (A B : R)
    [((shortWeierstrass A B)⁄K).IsElliptic] [((shortWeierstrass A B)⁄K).IsMinimal R] :
    ∃ (A' B' : R) (C : VariableChange K),
      C • ((quadTwistShort ϖ A B)⁄K) = (shortWeierstrass A' B')⁄K ∧
      ((shortWeierstrass A' B')⁄K).IsElliptic ∧
      ((shortWeierstrass A' B')⁄K).IsMinimal R ∧
      tameKodairaType R A' B' = (tameKodairaType R A B).quadTwist := by
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  have hmatch := tameKodairaType_matchesTameTable R (K := K) h2 h3 A B
  have hΔtwist : (quadTwistShort ϖ A B).Δ ≠ 0 := by
    rw [(quadTwistShort_invariants ϖ A B).2.2]; exact mul_ne_zero (pow_ne_zero 6 hϖ.ne_zero) hΔ
  have hΔtwS : (shortWeierstrass (ϖ ^ 2 * A) (ϖ ^ 3 * B)).Δ ≠ 0 := by rwa [← quadTwistShort_eq]
  have hnat_twist : natAddVal R (shortWeierstrass (ϖ ^ 2 * A) (ϖ ^ 3 * B)).Δ =
      natAddVal R (shortWeierstrass A B).Δ + 6 := by
    have hval : ((natAddVal R (shortWeierstrass (ϖ ^ 2 * A) (ϖ ^ 3 * B)).Δ : ℕ) : ℕ∞) =
        ((natAddVal R (shortWeierstrass A B).Δ + 6 : ℕ) : ℕ∞) := by
      rw [← addVal_eq_coe_natAddVal R hΔtwS, ← quadTwistShort_eq,
        (quadTwistShort_invariants ϖ A B).2.2, addVal_mul_pow_uniformizer R hϖ 6,
        addVal_eq_coe_natAddVal R hΔ, Nat.cast_add, add_comm]
    exact Nat.cast_inj.mp hval
  by_cases hlow : cappedVal (IsDiscreteValuationRing.addVal R A) 4 < 2 ∨
      cappedVal (IsDiscreteValuationRing.addVal R B) 6 < 3
  · have hE := shortWeierstrass_isElliptic_of_Δ_ne_zero R (K := K) _ _ hΔtwS
    refine ⟨ϖ ^ 2 * A, ϖ ^ 3 * B, 1, by rw [one_smul, quadTwistShort_eq], hE, ?_, ?_⟩
    · rw [shortWeierstrass_isMinimal_iff_addVal R (K := K) h2 h3]
      rcases hlow with hA | hB
      · left; have hlt := (cappedVal_lt_iff (by decide : 2 ≤ 4)).mp hA
        rw [addVal_mul_pow_uniformizer R hϖ 2]
        cases hAv : IsDiscreteValuationRing.addVal R A with
        | top => simp [hAv] at hlt
        | coe n =>
          rw [hAv] at hlt; have hn : n < 2 := by exact_mod_cast hlt
          rw [← Nat.cast_add]; exact_mod_cast (by omega : 2 + n < 4)
      · right; have hlt := (cappedVal_lt_iff (by decide : 3 ≤ 6)).mp hB
        rw [addVal_mul_pow_uniformizer R hϖ 3]
        cases hBv : IsDiscreteValuationRing.addVal R B with
        | top => simp [hBv] at hlt
        | coe n =>
          rw [hBv] at hlt; have hn : n < 3 := by exact_mod_cast hlt
          rw [← Nat.cast_add]; exact_mod_cast (by omega : 3 + n < 6)
    · unfold tameKodairaType
      rw [addVal_mul_pow_uniformizer R hϖ 2, cappedVal_add_shift _ 2 4,
        addVal_mul_pow_uniformizer R hϖ 3, cappedVal_add_shift _ 3 6, hnat_twist]
      exact classifyTameKodaira_eq_of_matches (quadTwist_matches_unscaled hmatch hlow)
  · push Not at hlow; rcases hlow with ⟨hA2, hB3⟩
    obtain ⟨A', hA'⟩ := (pow_uniformizer_dvd_iff R hϖ 2 A).mpr
      ((le_cappedVal_iff (by decide : 2 ≤ 4)).mp hA2)
    obtain ⟨B', hB'⟩ := (pow_uniformizer_dvd_iff R hϖ 3 B).mpr
      ((le_cappedVal_iff (by decide : 3 ≤ 6)).mp hB3)
    have hϖK : algebraMap R K ϖ ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]; exact hϖ.ne_zero
    let C : VariableChange K := ⟨Units.mk0 (algebraMap R K ϖ) hϖK, 0, 0, 0⟩
    have hCW : C • ((quadTwistShort ϖ A B)⁄K) = (shortWeierstrass A' B')⁄K := by
      rw [quadTwistShort_eq, show ϖ ^ 2 * A = ϖ ^ 4 * A' by rw [hA']; ring,
        show ϖ ^ 3 * B = ϖ ^ 6 * B' by rw [hB']; ring]
      exact scale_shortWeierstrass_eq R hϖK A' B'
    have hΔ'eq : (shortWeierstrass A B).Δ = ϖ ^ 6 * (shortWeierstrass A' B').Δ := by
      rw [(shortWeierstrass_invariants A B).2.2, (shortWeierstrass_invariants A' B').2.2, hA', hB']
      ring
    have hΔ'ne : (shortWeierstrass A' B').Δ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hΔ'eq; exact hΔ hΔ'eq
    have hnat' : natAddVal R (shortWeierstrass A' B').Δ =
        natAddVal R (shortWeierstrass A B).Δ - 6 := by
      have hval : ((natAddVal R (shortWeierstrass A B).Δ : ℕ) : ℕ∞) =
          ((6 + natAddVal R (shortWeierstrass A' B').Δ : ℕ) : ℕ∞) := by
        rw [← addVal_eq_coe_natAddVal R hΔ, hΔ'eq, addVal_mul_pow_uniformizer R hϖ 6,
          addVal_eq_coe_natAddVal R hΔ'ne, Nat.cast_add]
      have := Nat.cast_inj.mp hval; omega
    have hA'val : IsDiscreteValuationRing.addVal R A =
        ((2 : ℕ) : ℕ∞) + IsDiscreteValuationRing.addVal R A' := by
      rw [hA', addVal_mul_pow_uniformizer R hϖ 2]
    have hB'val : IsDiscreteValuationRing.addVal R B =
        ((3 : ℕ) : ℕ∞) + IsDiscreteValuationRing.addVal R B' := by
      rw [hB', addVal_mul_pow_uniformizer R hϖ 3]
    have hE' := shortWeierstrass_isElliptic_of_Δ_ne_zero R (K := K) A' B' hΔ'ne
    have hmin' : ((shortWeierstrass A' B')⁄K).IsMinimal R := by
      rw [shortWeierstrass_isMinimal_iff_addVal R (K := K) h2 h3]
      rcases (shortWeierstrass_isMinimal_iff_addVal R (K := K) h2 h3 A B).mp inferInstance with
        hAlt | hBlt
      · left; rw [hA'val] at hAlt
        cases hAv : IsDiscreteValuationRing.addVal R A' with
        | top => simp [hAv] at hAlt
        | coe n =>
          rw [hAv, ← Nat.cast_add] at hAlt; have : 2 + n < 4 := by exact_mod_cast hAlt
          exact_mod_cast (by omega : n < 4)
      · right; rw [hB'val] at hBlt
        cases hBv : IsDiscreteValuationRing.addVal R B' with
        | top => simp [hBv] at hBlt
        | coe n =>
          rw [hBv, ← Nat.cast_add] at hBlt; have : 3 + n < 6 := by exact_mod_cast hBlt
          exact_mod_cast (by omega : n < 6)
    have hshift_lo : ∀ {x : ℕ∞} {k cap : ℕ}, k ≤ cap →
        cappedVal ((k : ℕ∞) + x) cap < cap →
        cappedVal x cap = cappedVal ((k : ℕ∞) + x) cap - k := fun {x k cap} _ hlt => by
      cases x with
      | top => rw [add_top, cappedVal_top] at hlt; exact (lt_irrefl _ hlt).elim
      | coe n => simp only [← Nat.cast_add, cappedVal_coe] at hlt ⊢; omega
    have hshift_hi : ∀ {x : ℕ∞} {k cap : ℕ}, k ≤ cap →
        cappedVal ((k : ℕ∞) + x) cap = cap →
        cap - k ≤ cappedVal x cap := fun {x k cap} _ heq => by
      cases x with
      | top => rw [cappedVal_top]; omega
      | coe n => simp only [← Nat.cast_add, cappedVal_coe] at heq ⊢; omega
    have hm' := quadTwist_matches_scaled (vA' := cappedVal (IsDiscreteValuationRing.addVal R A') 4)
      (vB' := cappedVal (IsDiscreteValuationRing.addVal R B') 6)
      hmatch ⟨hA2, hB3⟩ (cappedVal_le_cap _ 4) (cappedVal_le_cap _ 6)
      (fun hlt => by rw [hA'val] at hlt ⊢; exact hshift_lo (by decide) hlt)
      (fun heq => by rw [hA'val] at heq; exact hshift_hi (by decide) heq)
      (fun hlt => by rw [hB'val] at hlt ⊢; exact hshift_lo (by decide) hlt)
      (fun heq => by rw [hB'val] at heq; exact hshift_hi (by decide) heq)
    refine ⟨A', B', C, hCW, hE', hmin', ?_⟩
    unfold tameKodairaType; rw [hnat']; exact classifyTameKodaira_eq_of_matches hm'

/-- **Exact Tame Semistable Reduction Theorem (Silverman VII.5.4–5.5 & IV.9.4)**: over a DVR `R`
with `2, 3 ∈ Rˣ`, a minimal short Weierstrass elliptic curve `W = (shortWeierstrass A B)⁄K` of
Kodaira type `T = tameKodairaType R A B` acquires semistable (good or multiplicative) reduction
over a ramified extension `(R', K')` of ramification index `e ≥ 1` if and only if
`T.minSemistableRamDeg ∣ e`. -/
theorem exists_semistable_reduction_iff_minRamDeg_dvd {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic]
    [((shortWeierstrass A B)⁄K).IsMinimal R] :
    (∃ C' : VariableChange K',
        (C' • ((shortWeierstrass A B)⁄K).map f).HasGoodReduction R' ∨
          (C' • ((shortWeierstrass A B)⁄K).map f).HasMultiplicativeReduction R') ↔
      (tameKodairaType R A B).minSemistableRamDeg ∣ e := by
  set W := (shortWeierstrass A B)⁄K; set T := tameKodairaType R A B
  have hΔ := shortWeierstrass_Δ_ne_zero R (K := K) A B
  have hmatch : MatchesTameTable T (cappedVal (IsDiscreteValuationRing.addVal R A) 4)
      (cappedVal (IsDiscreteValuationRing.addVal R B) 6)
      (natAddVal R (shortWeierstrass A B).Δ) :=
    tameKodairaType_matchesTameTable R (K := K) h2 h3 A B
  have hΔval : intOrder R W.Δ = (tameDiscVal T : ℤ) := by
    have h1 : dvrOrder R W.Δ = ((natAddVal R (shortWeierstrass A B).Δ : ℤ) : WithTop ℤ) := by
      rw [show W.Δ = algebraMap R K (shortWeierstrass A B).Δ by
        simp [W, WeierstrassCurve.baseChange], dvrOrder_algebraMap_of_ne_zero R hΔ]
    rw [dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero, tameDiscVal_tameKodairaType R (K := K) h2 h3]
      at h1
    exact WithTop.coe_injective h1
  have _ : (W.map f).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map f
  constructor
  · rintro ⟨C', hgood | hmult⟩
    · have hj := @dvrOrder_j_nonneg_of_ramified_good R _ _ _ K _ _ _
        R' K' _ _ _ _ _ _ f e hram W _ C' hgood
      have hpg : T.isPotentiallyGood :=
        (isPotentiallyGood_tameKodairaType_iff R (K := K) h2 h3 A B).mpr hj
      have _ : (C' • W.map f).IsMinimal R' := inferInstance
      have hΔ0 := (hasGoodReduction_iff_dvrOrder R' (C' • W.map f)).mp hgood
      rw [dvrOrder_variableChange_Δ, WeierstrassCurve.map_Δ, hram.2,
        dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero, hΔval, nsmul_coe_int, ← WithTop.coe_add,
        ← WithTop.coe_zero, WithTop.coe_eq_coe] at hΔ0
      exact (twelve_dvd_mul_tameDiscVal_iff hpg e).mp
        (Int.ofNat_dvd.mp ⟨uOrder R' C', by push_cast; linarith⟩)
    · have hj := @dvrOrder_j_neg_of_ramified_multiplicative R _ _ _ K _ _ _
        R' K' _ _ _ _ _ _ f e hram W _ C' hmult
      have hnotpg : ¬T.isPotentiallyGood := fun hpg =>
        hj.not_ge ((isPotentiallyGood_tameKodairaType_iff R (K := K) h2 h3 A B).mp hpg)
      cases hT : T with
      | In _ => simp [KodairaType.minSemistableRamDeg]
      | InStar n =>
        rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
        have hA2 : IsDiscreteValuationRing.addVal R A = (2 : ℕ∞) :=
          (cappedVal_eq_iff_of_lt (by decide : 2 < 4)).mp hmatch.1
        have hc₄_ord : dvrOrder R W.c₄ = (2 : ℤ) := by
          rw [show W.c₄ = algebraMap R K (shortWeierstrass A B).c₄ by
            simp [W, WeierstrassCurve.baseChange], dvrOrder_algebraMap,
            (addVal_shortWeierstrass_invariants R h2 h3 A B).1, hA2]; rfl
        have _ : (C' • W.map f).IsMinimal R' := inferInstance
        have hc₄_0 := ((hasMultiplicativeReduction_iff_dvrOrder R' (C' • W.map f)).mp hmult).2
        rw [dvrOrder_variableChange_c₄, WeierstrassCurve.map_c₄, hram.2, hc₄_ord, nsmul_coe_int,
          ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hc₄_0
        simpa [KodairaType.minSemistableRamDeg] using
          Int.ofNat_dvd.mp (⟨uOrder R' C', by linarith⟩ : (2 : ℤ) ∣ (e : ℤ))
      | _ => rw [hT] at hnotpg; exact (hnotpg trivial).elim
  · intro hdvd
    by_cases hpg : T.isPotentiallyGood
    · have hj := (isPotentiallyGood_tameKodairaType_iff R (K := K) h2 h3 A B).mp hpg
      have hdivZ : (12 : ℤ) ∣ (e : ℤ) * intOrder R W.Δ := by
        rw [hΔval]; exact_mod_cast (twelve_dvd_mul_tameDiscVal_iff hpg e).mpr hdvd
      obtain ⟨C', hgood⟩ := exists_good_reduction_of_dvrOrder_j_nonneg R h2 h3 hram W hj hdivZ
      exact ⟨C', Or.inl hgood⟩
    · cases hT : T with
      | In n =>
        rw [hT] at hmatch; simp only [MatchesTameTable] at hmatch
        have hA0 : IsDiscreteValuationRing.addVal R A = (0 : ℕ∞) :=
          (cappedVal_eq_iff_of_lt (by decide : 0 < 4)).mp hmatch.1
        have hInt' : (W.map f).IsIntegral R' := by
          rw [isIntegral_iff_dvrOrder_nonneg]
          obtain ⟨h1, h2a, h3a, h4a, h6a⟩ := (isIntegral_iff_dvrOrder_nonneg R W).mp
            (isIntegral_baseChange_R R (shortWeierstrass A B))
          have hlift : ∀ x : K, 0 ≤ dvrOrder R x → 0 ≤ dvrOrder R' (f x) := fun x hx => by
            rw [hram.2]; simpa using nsmul_le_nsmul_right hx e
          exact ⟨hlift _ h1, hlift _ h2a, hlift _ h3a, hlift _ h4a, hlift _ h6a⟩
        have hc₄' : dvrOrder R' (W.map f).c₄ = 0 := by
          rw [WeierstrassCurve.map_c₄, hram.2,
            show W.c₄ = algebraMap R K (shortWeierstrass A B).c₄ by
              simp [W, WeierstrassCurve.baseChange], dvrOrder_algebraMap,
            (addVal_shortWeierstrass_invariants R h2 h3 A B).1, hA0]; simp
        have hΔ' : 0 < dvrOrder R' (W.map f).Δ := by
          rw [WeierstrassCurve.map_Δ, hram.2, dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero,
            hΔval, hT, nsmul_coe_int, ← WithTop.coe_zero, WithTop.coe_lt_coe]
          have he : (0 : ℤ) < e := by exact_mod_cast hram.1
          have hn : (0 : ℤ) < n.val := by exact_mod_cast n.pos
          simpa [tameDiscVal] using mul_pos he hn
        have hMin' := @isMinimal_of_dvrOrder_c₄_lt_four R' _ _ _ K' _ _ _ (W.map f) hInt'
          (by rw [hc₄']; norm_cast)
        exact ⟨1, Or.inr (by
          rw [one_smul]
          exact (@hasMultiplicativeReduction_iff_dvrOrder R' _ _ _ K' _ _ _ (W.map f) hMin').mpr
            ⟨hΔ', hc₄'⟩)⟩
      | InStar n =>
        rw [hT] at hdvd; simp only [KodairaType.minSemistableRamDeg] at hdvd
        have hj : dvrOrder R W.j < 0 := by
          by_contra hge; push Not at hge
          exact hpg ((isPotentiallyGood_tameKodairaType_iff R (K := K) h2 h3 A B).mpr hge)
        obtain ⟨C', hmult⟩ :=
          exists_multiplicative_reduction_of_dvrOrder_j_neg R h2 h3 hram hdvd W hj
        exact ⟨C', Or.inr hmult⟩
      | _ => rw [hT] at hpg; exact (hpg trivial).elim

end TwistsAndSemistable

/-! ### 5. Concrete `p`-adic Realizations and Sharp Counterexamples -/

section ConcreteRealizations

/-- Primality fact for `3`, enabling concrete `ℤ_[3]` and `ℚ_[3]` curves. -/
scoped instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Primality fact for `5`, enabling concrete `ℤ_[5]` and `ℚ_[5]` curves. -/
scoped instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Primality fact for `7`, enabling concrete `ℤ_[7]` and `ℚ_[7]` curves. -/
scoped instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Primality fact for `11`, enabling concrete `ℤ_[11]` and `ℚ_[11]` curves. -/
scoped instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Bundles ellipticity, minimality, Kodaira type `T`, discriminant valuation `v_p(Δ) = v_tame(T)`,
and the tame Ogg–Saito identity for `y² = x³ + A x + B` over `ℤ_[p]`. -/
@[expose] def IsTamePadicRealization (p : ℕ) [Fact p.Prime] (A B : ℤ) (T : KodairaType) : Prop :=
  ((shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p]))⁄ℚ_[p]).IsElliptic ∧
    ((shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p]))⁄ℚ_[p]).IsMinimal ℤ_[p] ∧
    tameKodairaType ℤ_[p] (A : ℤ_[p]) (B : ℤ_[p]) = T ∧
    natAddVal ℤ_[p] (shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p])).Δ = tameDiscVal T ∧
    tameDiscVal T = tameConductorExp T + numComponents T - 1

private lemma padicValInt_pow_self (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero n hp0) hp0, ih, padicValInt.self hp.out.one_lt]

private lemma padicValInt_eq_of_eq_mul_pow (p : ℕ) [hp : Fact p.Prime] {z q : ℤ} {k : ℕ}
    (hq : ¬((p : ℤ) ∣ q)) (heq : z = q * (p : ℤ) ^ k) : padicValInt p z = k := by
  have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [heq, padicValInt.mul hq0 (pow_ne_zero k hp0), padicValInt.eq_zero_of_not_dvd hq, zero_add,
    padicValInt_pow_self]

private lemma padic_capped_eq (p : ℕ) [hp : Fact p.Prime] {z q : ℤ} {k cap : ℕ}
    (hq : ¬((p : ℤ) ∣ q)) (heq : z = q * (p : ℤ) ^ k) :
    (if z = 0 then cap else min (padicValInt p z) cap) = min k cap := by
  have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hz0 : z ≠ 0 := by rw [heq]; exact mul_ne_zero hq0 (pow_ne_zero k hp0)
  simp [hz0, padicValInt_eq_of_eq_mul_pow p hq heq]

private lemma padic_shortWeierstrass_spec (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (A B : ℤ) (hDne : (4 * A ^ 3 + 27 * B ^ 2 : ℤ) ≠ 0) (T : KodairaType) (vA vB vD : ℕ)
    (hA : (if A = 0 then 4 else min (padicValInt p A) 4) = vA)
    (hB : (if B = 0 then 6 else min (padicValInt p B) 6) = vB)
    (hD : padicValInt p (4 * A ^ 3 + 27 * B ^ 2) = vD)
    (hmatch : MatchesTameTable T vA vB vD) :
    IsTamePadicRealization p A B T := by
  have h2 := isUnit_two_padicInt p hp2; have h3 := isUnit_three_padicInt p hp3
  have hinner_ne : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℤ_[p]) ≠ 0 :=
    fun h0 => hDne ((PadicInt.intCast_eq _ 0).mp h0)
  have hΔ_eq : (shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p])).Δ =
      (-16 : ℤ_[p]) * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℤ_[p]) := by
    rw [(shortWeierstrass_invariants (A : ℤ_[p]) (B : ℤ_[p])).2.2]; push_cast; rfl
  have hm16 : IsUnit (-16 : ℤ_[p]) := (isUnit_tame_constants ℤ_[p] h2 h3).2.2.2.2.2.1
  have hΔne : (shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p])).Δ ≠ 0 := by
    rw [hΔ_eq]; exact mul_ne_zero hm16.ne_zero hinner_ne
  have hE := shortWeierstrass_isElliptic_of_Δ_ne_zero ℤ_[p] (K := ℚ_[p])
    (A : ℤ_[p]) (B : ℤ_[p]) hΔne
  have hcapA : cappedVal (IsDiscreteValuationRing.addVal ℤ_[p] (A : ℤ_[p])) 4 = vA := by
    rw [← hA]; by_cases hA0 : A = 0 <;> simp [hA0, addVal_padicInt_intCast p]
  have hcapB : cappedVal (IsDiscreteValuationRing.addVal ℤ_[p] (B : ℤ_[p])) 6 = vB := by
    rw [← hB]; by_cases hB0 : B = 0 <;> simp [hB0, addVal_padicInt_intCast p]
  have hnatD : natAddVal ℤ_[p] (shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p])).Δ = vD := by
    have h1 := addVal_eq_coe_natAddVal ℤ_[p] hΔne
    rw [(addVal_shortWeierstrass_invariants ℤ_[p] h2 h3 (A : ℤ_[p]) (B : ℤ_[p])).2.2,
      show (4 * (A : ℤ_[p]) ^ 3 + 27 * (B : ℤ_[p]) ^ 2 : ℤ_[p]) =
        ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℤ_[p]) by push_cast; rfl,
      addVal_padicInt_intCast p hDne, hD] at h1
    exact (Nat.cast_inj.mp h1).symm
  have hT : tameKodairaType ℤ_[p] (A : ℤ_[p]) (B : ℤ_[p]) = T := by
    unfold tameKodairaType; rw [hcapA, hcapB, hnatD]
    exact classifyTameKodaira_eq_of_matches hmatch
  have hminCap : cappedVal (IsDiscreteValuationRing.addVal ℤ_[p] (A : ℤ_[p])) 4 < 4 ∨
      cappedVal (IsDiscreteValuationRing.addVal ℤ_[p] (B : ℤ_[p])) 6 < 6 := by
    rw [hcapA, hcapB]; cases T <;> simp only [MatchesTameTable] at hmatch <;> omega
  have hmin : ((shortWeierstrass (A : ℤ_[p]) (B : ℤ_[p]))⁄ℚ_[p]).IsMinimal ℤ_[p] := by
    rw [shortWeierstrass_isMinimal_iff_addVal ℤ_[p] (K := ℚ_[p]) h2 h3]
    rwa [cappedVal_lt_iff le_rfl, cappedVal_lt_iff le_rfl] at hminCap
  exact ⟨hE, hmin, hT, by rw [hnatD]; exact matchesTameTable_discVal hmatch, oggSaitoFormula T⟩

/-- Realization of type `I₀` at `p = 5`: `y² = x³ + x + 1` (`v₅(Δ) = 0`, `m = 1, f = 0, c = 1`). -/
theorem realization_I0_p5 : IsTamePadicRealization 5 1 1 .I0 :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 1 1 (by norm_num) .I0 0 0 0
    (padic_capped_eq 5 (q := 1) (k := 0) (by omega) (by norm_num))
    (padic_capped_eq 5 (q := 1) (k := 0) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 31) (k := 0) (by omega) (by norm_num))
    (by simp [MatchesTameTable])

private lemma p5_reduction_c4_c6 (A B : ℤ_[5]) [((shortWeierstrass A B)⁄ℚ_[5]).IsMinimal ℤ_[5]] :
    (((shortWeierstrass A B)⁄ℚ_[5]).reduction ℤ_[5]).c₄ =
        IsLocalRing.residue ℤ_[5] (-48 * A) ∧
      (((shortWeierstrass A B)⁄ℚ_[5]).reduction ℤ_[5]).c₆ =
        IsLocalRing.residue ℤ_[5] (-864 * B) ∧
      (96 : ResidueField ℤ_[5]) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [WeierstrassCurve.reduction, integralModel_baseChange_R, WeierstrassCurve.map_c₄,
      (shortWeierstrass_invariants A B).1]
  · rw [WeierstrassCurve.reduction, integralModel_baseChange_R, WeierstrassCurve.map_c₆,
      (shortWeierstrass_invariants A B).2.1]
  · rw [← map_ofNat (IsLocalRing.residue ℤ_[5]) 96, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact (isUnit_intCast_padicInt_iff 5 (z := 96)).mpr (by omega)

/-- Realization of split multiplicative type `I₁` at `p = 5`: `y² = x³ - 2x + 1`
(`v₅(Δ) = 1`, `m = 1, f = 1, c = 1`, and `-c₆/c₄ = 9 = 3²`). -/
theorem realization_I1_split_p5 :
    IsTamePadicRealization 5 (-2) 1 (.In 1) ∧
      ((shortWeierstrass (-2 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5]).HasSplitMultiplicativeReduction
        ℤ_[5] := by
  have hR : IsTamePadicRealization 5 (-2) 1 (.In 1) :=
    padic_shortWeierstrass_spec 5 (by decide) (by decide) (-2) 1 (by norm_num) (.In 1) 0 0 1
      (padic_capped_eq 5 (q := -2) (k := 0) (by omega) (by norm_num))
      (padic_capped_eq 5 (q := 1) (k := 0) (by omega) (by norm_num))
      (padicValInt_eq_of_eq_mul_pow 5 (q := -1) (k := 1) (by omega) (by norm_num))
      (by simp [MatchesTameTable])
  obtain ⟨hE, hmin, hT, _, _⟩ := id hR; push_cast at hE hmin hT
  have h2 := isUnit_two_padicInt 5 (by decide); have h3 := isUnit_three_padicInt 5 (by decide)
  have _ : ((shortWeierstrass (-2 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5]).HasMultiplicativeReduction ℤ_[5] :=
    (tameKodairaType_eq_In_iff ℤ_[5] (K := ℚ_[5]) h2 h3 (-2 : ℤ_[5]) (1 : ℤ_[5])).mp ⟨1, hT⟩
  have h2res : (2 : ResidueField ℤ_[5]) ≠ 0 := ((isUnit_two_three_iff_residue ℤ_[5]).mp ⟨h2, h3⟩).1
  obtain ⟨hc4, hc6, h96⟩ := p5_reduction_c4_c6 (-2 : ℤ_[5]) (1 : ℤ_[5])
  refine ⟨hR, (hasSplitMultiplicativeReduction_iff_isSquare ℤ_[5] _ h2res).mpr ⟨3, ?_⟩⟩
  rw [hc4, hc6, show (-48 : ℤ_[5]) * (-2) = (96 : ℤ_[5]) by norm_num,
    show (-864 : ℤ_[5]) * 1 = -(864 : ℤ_[5]) by norm_num, map_neg, map_ofNat, map_ofNat]
  field_simp [h96]; norm_num

/-- Realization of nonsplit multiplicative type `I₂` at `p = 5`: `y² = x³ + 2x + 3`
(`v₅(Δ) = 2`, `m = 2, f = 1, c = 2`, and `-c₆/c₄ = -27 ≡ 3 (mod 5)` is a nonsquare). -/
theorem realization_I2_nonsplit_p5 :
    IsTamePadicRealization 5 2 3 (.In 2) ∧
      ¬((shortWeierstrass (2 : ℤ_[5]) (3 : ℤ_[5]))⁄ℚ_[5]).HasSplitMultiplicativeReduction
        ℤ_[5] := by
  have hR : IsTamePadicRealization 5 2 3 (.In 2) :=
    padic_shortWeierstrass_spec 5 (by decide) (by decide) 2 3 (by norm_num) (.In 2) 0 0 2
      (padic_capped_eq 5 (q := 2) (k := 0) (by omega) (by norm_num))
      (padic_capped_eq 5 (q := 3) (k := 0) (by omega) (by norm_num))
      (padicValInt_eq_of_eq_mul_pow 5 (q := 11) (k := 2) (by omega) (by norm_num))
      (by simp [MatchesTameTable])
  obtain ⟨hE, hmin, hT, _, _⟩ := id hR; push_cast at hE hmin hT
  have h2 := isUnit_two_padicInt 5 (by decide); have h3 := isUnit_three_padicInt 5 (by decide)
  have _ : ((shortWeierstrass (2 : ℤ_[5]) (3 : ℤ_[5]))⁄ℚ_[5]).HasMultiplicativeReduction ℤ_[5] :=
    (tameKodairaType_eq_In_iff ℤ_[5] (K := ℚ_[5]) h2 h3 (2 : ℤ_[5]) (3 : ℤ_[5])).mp ⟨2, hT⟩
  have h2res : (2 : ResidueField ℤ_[5]) ≠ 0 := ((isUnit_two_three_iff_residue ℤ_[5]).mp ⟨h2, h3⟩).1
  obtain ⟨hc4, hc6, h96⟩ := p5_reduction_c4_c6 (2 : ℤ_[5]) (3 : ℤ_[5])
  refine ⟨hR, ?_⟩
  rw [hasSplitMultiplicativeReduction_iff_isSquare ℤ_[5] _ h2res]; rintro ⟨s, hs⟩
  rw [hc4, hc6, show (-48 : ℤ_[5]) * 2 = -(96 : ℤ_[5]) by norm_num,
    show (-864 : ℤ_[5]) * 3 = -(2592 : ℤ_[5]) by norm_num, map_neg, map_neg, map_ofNat, map_ofNat]
    at hs
  have h27 : (-27 : ResidueField ℤ_[5]) = s * s :=
    (show -(-2592 : ResidueField ℤ_[5]) / -96 = -27 by field_simp [h96]; norm_num).symm.trans hs
  have hz := congrArg (PadicInt.residueField (p := 5)) h27
  simp only [map_neg, map_ofNat, map_mul] at hz
  exact (by decide : ∀ x : ZMod 5, (-27 : ZMod 5) ≠ x * x) _ hz

/-- Realization of type `I₅` at `p = 5`: `y² = x³ - 3x + 3127` (`v₅(Δ) = 5`, `m = 5, f = 1`). -/
theorem realization_I5_p5 : IsTamePadicRealization 5 (-3) 3127 (.In 5) :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) (-3) 3127 (by norm_num) (.In 5) 0 0 5
    (padic_capped_eq 5 (q := -3) (k := 0) (by omega) (by norm_num))
    (padic_capped_eq 5 (q := 3127) (k := 0) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 84483) (k := 5) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `II` at `p = 5`: `y² = x³ + 5` (`v₅(Δ) = 2`, `m = 1, f = 2, c = 1`). -/
theorem realization_II_p5 : IsTamePadicRealization 5 0 5 .II :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 0 5 (by norm_num) .II 4 1 2 rfl
    (padic_capped_eq 5 (q := 1) (k := 1) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 27) (k := 2) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `III` at `p = 5`: `y² = x³ + 5x` (`v₅(Δ) = 3`, `m = 2, f = 2, c = 2`). -/
theorem realization_III_p5 : IsTamePadicRealization 5 5 0 .III :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 5 0 (by norm_num) .III 1 6 3
    (padic_capped_eq 5 (q := 1) (k := 1) (by omega) (by norm_num)) rfl
    (padicValInt_eq_of_eq_mul_pow 5 (q := 4) (k := 3) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `IV` at `p = 5`: `y² = x³ + 25` (`v₅(Δ) = 4`, `m = 3, f = 2, c = 3`). -/
theorem realization_IV_p5 : IsTamePadicRealization 5 0 25 .IV :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 0 25 (by norm_num) .IV 4 2 4 rfl
    (padic_capped_eq 5 (q := 1) (k := 2) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 27) (k := 4) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `I₀*` at `p = 5`: `y² = x³ + 25x + 125` (`v₅(Δ) = 6`, `Φ ≅ (ℤ/2)²`). -/
theorem realization_I0Star_p5 :
    IsTamePadicRealization 5 25 125 .I0Star ∧ geomComponentGroup .I0Star = .kleinFour :=
  ⟨padic_shortWeierstrass_spec 5 (by decide) (by decide) 25 125 (by norm_num) .I0Star 2 3 6
      (padic_capped_eq 5 (q := 1) (k := 2) (by omega) (by norm_num))
      (padic_capped_eq 5 (q := 1) (k := 3) (by omega) (by norm_num))
      (padicValInt_eq_of_eq_mul_pow 5 (q := 31) (k := 6) (by omega) (by norm_num))
      (by simp [MatchesTameTable]), rfl⟩
/-- Realization of type `I₁*` at `p = 5`: `y² = x³ - 50x + 125` (`v₅(Δ) = 7`, `Φ ≅ ℤ/4ℤ`). -/
theorem realization_I1Star_p5 :
    IsTamePadicRealization 5 (-50) 125 (.InStar 1) ∧
      geomComponentGroup (.InStar 1) = .cyclic 4 :=
  ⟨padic_shortWeierstrass_spec 5 (by decide) (by decide) (-50) 125 (by norm_num) (.InStar 1) 2 3 7
      (padic_capped_eq 5 (q := -2) (k := 2) (by omega) (by norm_num))
      (padic_capped_eq 5 (q := 1) (k := 3) (by omega) (by norm_num))
      (padicValInt_eq_of_eq_mul_pow 5 (q := -1) (k := 7) (by omega) (by norm_num))
      (by simp [MatchesTameTable]), by decide⟩
/-- Realization of type `I₂*` at `p = 5`: `y² = x³ + 50x + 375` (`v₅(Δ) = 8`, `Φ ≅ (ℤ/2)²`). -/
theorem realization_I2Star_p5 :
    IsTamePadicRealization 5 50 375 (.InStar 2) ∧
      geomComponentGroup (.InStar 2) = .kleinFour :=
  ⟨padic_shortWeierstrass_spec 5 (by decide) (by decide) 50 375 (by norm_num) (.InStar 2) 2 3 8
      (padic_capped_eq 5 (q := 2) (k := 2) (by omega) (by norm_num))
      (padic_capped_eq 5 (q := 3) (k := 3) (by omega) (by norm_num))
      (padicValInt_eq_of_eq_mul_pow 5 (q := 11) (k := 8) (by omega) (by norm_num))
      (by simp [MatchesTameTable]), by decide⟩
/-- Realization of type `IV*` at `p = 5`: `y² = x³ + 625` (`v₅(Δ) = 8`, `m = 7, f = 2, c = 3`). -/
theorem realization_IVStar_p5 : IsTamePadicRealization 5 0 625 .IVStar :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 0 625 (by norm_num) .IVStar 4 4 8 rfl
    (padic_capped_eq 5 (q := 1) (k := 4) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 27) (k := 8) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `III*` at `p = 5`: `y² = x³ + 125x` (`v₅(Δ) = 9`, `m = 8, f = 2, c = 2`). -/
theorem realization_IIIStar_p5 : IsTamePadicRealization 5 125 0 .IIIStar :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 125 0 (by norm_num) .IIIStar 3 6 9
    (padic_capped_eq 5 (q := 1) (k := 3) (by omega) (by norm_num)) rfl
    (padicValInt_eq_of_eq_mul_pow 5 (q := 4) (k := 9) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `II*` at `p = 5`: `y² = x³ + 3125` (`v₅(Δ) = 10`, `m = 9, f = 2, c = 1`). -/
theorem realization_IIStar_p5 : IsTamePadicRealization 5 0 3125 .IIStar :=
  padic_shortWeierstrass_spec 5 (by decide) (by decide) 0 3125 (by norm_num) .IIStar 4 5 10 rfl
    (padic_capped_eq 5 (q := 1) (k := 5) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 5 (q := 27) (k := 10) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `I₁` at `p = 7`: `y² = x³ + x + 2` (`v₇(Δ) = 1`, `m = 1, f = 1, c = 1`). -/
theorem realization_I1_p7 : IsTamePadicRealization 7 1 2 (.In 1) :=
  padic_shortWeierstrass_spec 7 (by decide) (by decide) 1 2 (by norm_num) (.In 1) 0 0 1
    (padic_capped_eq 7 (q := 1) (k := 0) (by omega) (by norm_num))
    (padic_capped_eq 7 (q := 2) (k := 0) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 7 (q := 16) (k := 1) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `I₁*` at `p = 7`: `y² = x³ + 49x + 686` (`v₇(Δ) = 7`, `m = 6, f = 2`). -/
theorem realization_I1Star_p7 : IsTamePadicRealization 7 49 686 (.InStar 1) :=
  padic_shortWeierstrass_spec 7 (by decide) (by decide) 49 686 (by norm_num) (.InStar 1) 2 3 7
    (padic_capped_eq 7 (q := 1) (k := 2) (by omega) (by norm_num))
    (padic_capped_eq 7 (q := 2) (k := 3) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 7 (q := 16) (k := 7) (by omega) (by norm_num))
    (by simp [MatchesTameTable])
/-- Realization of type `I₁` at `p = 11`: `y² = x³ + 2x + 3` (`v₁₁(Δ) = 1`, `m = 1, f = 1`). -/
theorem realization_I1_p11 : IsTamePadicRealization 11 2 3 (.In 1) :=
  padic_shortWeierstrass_spec 11 (by decide) (by decide) 2 3 (by norm_num) (.In 1) 0 0 1
    (padic_capped_eq 11 (q := 2) (k := 0) (by omega) (by norm_num))
    (padic_capped_eq 11 (q := 3) (k := 0) (by omega) (by norm_num))
    (padicValInt_eq_of_eq_mul_pow 11 (q := 25) (k := 1) (by omega) (by norm_num))
    (by simp [MatchesTameTable])

/-- **Sharp Counterexample 1 (Non-minimality)**: `y² = x³ + 5⁴ x + 5⁶` over `ℤ_[5]` has
`v₅(Δ) = 12`, is non-minimal, and scales via `u = 5` to the minimal good-reduction (`I₀`) curve
`y² = x³ + x + 1` with `minimalDiscVal = 0`. Minimality cannot be dropped from Tate's table. -/
theorem counterexample_nonminimal_p5 :
    natAddVal ℤ_[5] (shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5])).Δ = 12 ∧
      ((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]).IsElliptic ∧
      ¬((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]).IsMinimal ℤ_[5] ∧
      ∃ C : VariableChange ℚ_[5],
        C • ((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]) =
          (shortWeierstrass (1 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5] ∧
        minimalDiscVal ℤ_[5] ((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]) = 0 := by
  have h2 := isUnit_two_padicInt 5 (by decide); have h3 := isUnit_three_padicInt 5 (by decide)
  have hDval : padicValInt 5 (4 * (625 : ℤ) ^ 3 + 27 * (15625 : ℤ) ^ 2) = 12 :=
    padicValInt_eq_of_eq_mul_pow 5 (q := 31) (k := 12) (by omega) (by norm_num)
  have hDne : (shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5])).Δ ≠ 0 := by
    rw [(shortWeierstrass_invariants (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5])).2.2,
      show (-16 : ℤ_[5]) * (4 * ((5 : ℤ_[5]) ^ 4) ^ 3 + 27 * ((5 : ℤ_[5]) ^ 6) ^ 2) =
        ((-16 * (4 * (625 : ℤ) ^ 3 + 27 * (15625 : ℤ) ^ 2) : ℤ) : ℤ_[5]) by norm_num]
    intro h0; have := (PadicInt.intCast_eq _ 0).mp h0; norm_num at this
  have hnat : natAddVal ℤ_[5] (shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5])).Δ = 12 := by
    have h1 := addVal_eq_coe_natAddVal ℤ_[5] hDne
    rw [(addVal_shortWeierstrass_invariants ℤ_[5] h2 h3 _ _).2.2,
      show (4 * ((5 : ℤ_[5]) ^ 4) ^ 3 + 27 * ((5 : ℤ_[5]) ^ 6) ^ 2 : ℤ_[5]) =
        ((4 * (625 : ℤ) ^ 3 + 27 * (15625 : ℤ) ^ 2 : ℤ) : ℤ_[5]) by norm_num,
      addVal_padicInt_intCast 5 (by norm_num), hDval] at h1
    exact (Nat.cast_inj.mp h1).symm
  have hE := shortWeierstrass_isElliptic_of_Δ_ne_zero ℤ_[5] (K := ℚ_[5]) _ _ hDne
  have hnotmin : ¬((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]).IsMinimal ℤ_[5] := by
    rw [shortWeierstrass_isMinimal_iff_not_dvd ℤ_[5] (K := ℚ_[5]) h2 h3 PadicInt.irreducible_p]
    push Not; exact ⟨dvd_refl _, dvd_refl _⟩
  have h5K : algebraMap ℤ_[5] ℚ_[5] (5 : ℤ_[5]) ≠ 0 := by
    rw [map_ofNat]; norm_num
  let C : VariableChange ℚ_[5] := ⟨Units.mk0 (algebraMap ℤ_[5] ℚ_[5] (5 : ℤ_[5])) h5K, 0, 0, 0⟩
  have hCW : C • ((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]) =
      (shortWeierstrass (1 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5] := by
    simpa [C, mul_one] using
      scale_shortWeierstrass_eq ℤ_[5] (K := ℚ_[5]) h5K (1 : ℤ_[5]) (1 : ℤ_[5])
  obtain ⟨hE1, hmin1, _, hnat1, _⟩ := realization_I0_p5
  push_cast at hE1 hmin1 hnat1
  have hmindisc :
      minimalDiscVal ℤ_[5] ((shortWeierstrass (5 ^ 4 : ℤ_[5]) (5 ^ 6 : ℤ_[5]))⁄ℚ_[5]) = 0 := by
    rw [← minimalDiscVal_variableChange ℤ_[5] C, hCW, minimalDiscVal_eq_of_isMinimal,
      integralModel_baseChange_R]; simpa [tameDiscVal] using hnat1
  exact ⟨hnat, hE, hnotmin, C, hCW, hmindisc⟩

private lemma wild_zero_A_minimal_additive (p : ℕ) [Fact p.Prime] (B : ℤ_[p]) (d q : ℤ) (k : ℕ)
    (hk0 : 0 < k) (hk12 : k < 12) (hq : ¬((p : ℤ) ∣ q)) (hd : d = q * (p : ℤ) ^ k)
    (hΔeq : (shortWeierstrass (0 : ℤ_[p]) B).Δ = (d : ℤ_[p])) :
    ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).IsElliptic ∧
      ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).IsMinimal ℤ_[p] ∧
      ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).HasAdditiveReduction ℤ_[p] ∧
      natAddVal ℤ_[p] (shortWeierstrass (0 : ℤ_[p]) B).Δ = k := by
  have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero hq0 (pow_ne_zero k hp0)
  have hΔne : (shortWeierstrass (0 : ℤ_[p]) B).Δ ≠ 0 := by
    rw [hΔeq]; intro h0; exact hd0 ((PadicInt.intCast_eq d 0).mp h0)
  have hnat : natAddVal ℤ_[p] (shortWeierstrass (0 : ℤ_[p]) B).Δ = k := by
    rw [hΔeq, natAddVal_padicInt_intCast p hd0, padicValInt_eq_of_eq_mul_pow p hq hd]
  have hE := shortWeierstrass_isElliptic_of_Δ_ne_zero ℤ_[p] (K := ℚ_[p]) (0 : ℤ_[p]) B hΔne
  have _ := isIntegral_baseChange_R ℤ_[p] (K := ℚ_[p]) (shortWeierstrass (0 : ℤ_[p]) B)
  have hΔord : dvrOrder ℤ_[p] ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).Δ = (k : ℤ) := by
    rw [show ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).Δ =
      algebraMap ℤ_[p] ℚ_[p] (shortWeierstrass (0 : ℤ_[p]) B).Δ by
        simp [WeierstrassCurve.baseChange], dvrOrder_algebraMap_of_ne_zero ℤ_[p] hΔne, hnat]
  have hmin := isMinimal_of_dvrOrder_Δ_lt_twelve ℤ_[p] _ (by rw [hΔord]; exact_mod_cast hk12)
  have hadd : ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).HasAdditiveReduction ℤ_[p] := by
    rw [hasAdditiveReduction_iff_dvrOrder]
    refine ⟨by rw [hΔord]; exact_mod_cast hk0, ?_⟩
    rw [show ((shortWeierstrass (0 : ℤ_[p]) B)⁄ℚ_[p]).c₄ = 0 by simp [WeierstrassCurve.baseChange],
      dvrOrder_zero]
    exact WithTop.coe_lt_top 0
  exact ⟨hE, hmin, hadd, hnat⟩

/-- **Sharp Counterexample 2 (Wild ramification at `p = 2`)**: `y² = x³ + 2` over `ℤ_[2]` has
`Δ = -27 · 2⁶`, so it is minimal (`v₂(Δ) = 6 < 12`) with additive reduction, yet
`v₂(Δ) = 6 > 2 = tameDiscVal .II`. The tame hypothesis `char k ≠ 2` is sharp due to wild Swan
conductor `δ > 0`. -/
theorem counterexample_wild_p2 :
    ((shortWeierstrass (0 : ℤ_[2]) (2 : ℤ_[2]))⁄ℚ_[2]).IsElliptic ∧
      ((shortWeierstrass (0 : ℤ_[2]) (2 : ℤ_[2]))⁄ℚ_[2]).IsMinimal ℤ_[2] ∧
      ((shortWeierstrass (0 : ℤ_[2]) (2 : ℤ_[2]))⁄ℚ_[2]).HasAdditiveReduction ℤ_[2] ∧
      natAddVal ℤ_[2] (shortWeierstrass (0 : ℤ_[2]) (2 : ℤ_[2])).Δ = 6 ∧
      tameDiscVal .II < natAddVal ℤ_[2] (shortWeierstrass (0 : ℤ_[2]) (2 : ℤ_[2])).Δ := by
  obtain ⟨hE, hmin, hadd, hnat⟩ := wild_zero_A_minimal_additive 2 (2 : ℤ_[2]) (-1728) (-27) 6
    (by decide) (by decide) (by omega) (by norm_num)
    (by rw [(shortWeierstrass_invariants (0 : ℤ_[2]) (2 : ℤ_[2])).2.2]; norm_num)
  exact ⟨hE, hmin, hadd, hnat, by rw [hnat]; decide⟩

/-- **Sharp Counterexample 3 (Wild ramification at `p = 3`)**: `y² = x³ + 3` over `ℤ_[3]` has
`Δ = -16 · 3⁵`, so it is minimal (`v₃(Δ) = 5 < 12`) with additive reduction, yet
`v₃(Δ) = 5 > 2 = tameDiscVal .II`. Similarly, `y² = x³ + 1` over `ℤ_[3]` has `Δ = -16 · 3³`,
minimal additive reduction with `v₃(Δ) = 3 > 0 = tameDiscVal .I0`. The tame hypothesis `char k ≠ 3`
is sharp. -/
theorem counterexample_wild_p3 :
    ((shortWeierstrass (0 : ℤ_[3]) (3 : ℤ_[3]))⁄ℚ_[3]).IsElliptic ∧
      ((shortWeierstrass (0 : ℤ_[3]) (3 : ℤ_[3]))⁄ℚ_[3]).IsMinimal ℤ_[3] ∧
      ((shortWeierstrass (0 : ℤ_[3]) (3 : ℤ_[3]))⁄ℚ_[3]).HasAdditiveReduction ℤ_[3] ∧
      natAddVal ℤ_[3] (shortWeierstrass (0 : ℤ_[3]) (3 : ℤ_[3])).Δ = 5 ∧
      tameDiscVal .II < natAddVal ℤ_[3] (shortWeierstrass (0 : ℤ_[3]) (3 : ℤ_[3])).Δ ∧
      ((shortWeierstrass (0 : ℤ_[3]) (1 : ℤ_[3]))⁄ℚ_[3]).IsMinimal ℤ_[3] ∧
      ((shortWeierstrass (0 : ℤ_[3]) (1 : ℤ_[3]))⁄ℚ_[3]).HasAdditiveReduction ℤ_[3] ∧
      natAddVal ℤ_[3] (shortWeierstrass (0 : ℤ_[3]) (1 : ℤ_[3])).Δ = 3 := by
  obtain ⟨hE3, hmin3, hadd3, hnat3⟩ := wild_zero_A_minimal_additive 3 (3 : ℤ_[3]) (-3888) (-16) 5
    (by decide) (by decide) (by omega) (by norm_num)
    (by rw [(shortWeierstrass_invariants (0 : ℤ_[3]) (3 : ℤ_[3])).2.2]; norm_num)
  obtain ⟨_, hmin1, hadd1, hnat1⟩ := wild_zero_A_minimal_additive 3 (1 : ℤ_[3]) (-432) (-16) 3
    (by decide) (by decide) (by omega) (by norm_num)
    (by rw [(shortWeierstrass_invariants (0 : ℤ_[3]) (1 : ℤ_[3])).2.2]; norm_num)
  exact ⟨hE3, hmin3, hadd3, hnat3, by rw [hnat3]; decide, hmin1, hadd1, hnat1⟩

end ConcreteRealizations

end PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
