module

public import PaperLib.Computability.CommunicationComplexity.NonlocalBox
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Depth-2 Wirings of Binary Nonlocal Boxes, Closure Properties, and Orbits

This module formalizes deterministic and mixed depth-2 bipartite box wirings (Allcock--Brunner--
Linden--Popescu--Skrzypczyk--Vértesi 2009), the induced multilinear box product on `BinaryBox`,
convex decomposition of mixed wirings into deterministic wirings, and closure of $\mathcal{NS}$
and $\mathcal{L}$ under arbitrary wirings. It also defines the canonical Brunner--Skrzypczyk
(2009) distillation wiring (`bsWiring`, cf. Forster--Winkler--Wolf 2009 and Brunner--Skrzypczyk
2009), finite-depth wiring orbits (`orbitDepth`, `tiltedOrbit`, `rightPowBox`), Catalan and
$2^{k-1}$ orbit-size bounds, and the open Dyck paths orbit conjecture
(`dyckPathsOrbitConjecture`) under standard Lean axioms.

## Main declarations

- `CommunicationComplexity.DeterministicWiring`, `CommunicationComplexity.MixedWiring`,
  `CommunicationComplexity.toMixedWiring`, `CommunicationComplexity.MixedWiring.toVec`,
  `CommunicationComplexity.MixedWiringSet`, `CommunicationComplexity.isClosed_mixedWiringSet`,
  `CommunicationComplexity.isCompact_mixedWiringSet`,
  `CommunicationComplexity.not_convex_mixedWiringSet`.
- `CommunicationComplexity.detBoxProduct`, `CommunicationComplexity.boxProduct`,
  `CommunicationComplexity.boxProduct_detWiring`,
  `CommunicationComplexity.exists_convexComb_detBoxProduct_eq`,
  `CommunicationComplexity.continuous_boxProduct`.
- `CommunicationComplexity.detBoxProduct_mem_noSignalingSet`,
  `CommunicationComplexity.boxProduct_mem_noSignalingSet`,
  `CommunicationComplexity.detBoxProduct_mem_localCorrelations`,
  `CommunicationComplexity.boxProduct_mem_localCorrelations`,
  `CommunicationComplexity.IsClosedUnderWirings`,
  `CommunicationComplexity.isClosedUnderWirings_noSignalingSet`,
  `CommunicationComplexity.isClosedUnderWirings_localCorrelations`.
- `CommunicationComplexity.bsWiring`, `CommunicationComplexity.rightPowBox`,
  `CommunicationComplexity.orbitDepth`, `CommunicationComplexity.boxOrbit`,
  `CommunicationComplexity.tiltedOrbit`, `CommunicationComplexity.ncard_orbitDepth_le_catalan`,
  `CommunicationComplexity.ncard_tiltedOrbit_le_two_pow`,
  `CommunicationComplexity.dyckPathsOrbitConjecture`.
-/

public section

noncomputable section

namespace CommunicationComplexity

section WiringSpaces

/-- A **deterministic depth-2 wiring** of two binary nonlocal boxes `P` and `Q`, routing inputs
and intermediate bits via `f₁, f₂, g₁, g₂` and outputs via `f₃, g₃`, subject to noncyclicity on
Alice's and Bob's sides. -/
@[ext] structure DeterministicWiring : Type where
  /-- Alice's input-routing function for the first box `P`. -/
  f₁ : Bool → Bool → Bool
  /-- Alice's input-routing function for the second box `Q`. -/
  f₂ : Bool → Bool → Bool
  /-- Bob's input-routing function for the first box `P`. -/
  g₁ : Bool → Bool → Bool
  /-- Bob's input-routing function for the second box `Q`. -/
  g₂ : Bool → Bool → Bool
  /-- Alice's output-combining function. -/
  f₃ : Bool → Bool → Bool → Bool
  /-- Bob's output-combining function. -/
  g₃ : Bool → Bool → Bool → Bool
  noncyclic_left : ∀ x : Bool, f₁ x false = f₁ x true ∨ f₂ x false = f₂ x true
  noncyclic_right : ∀ y : Bool, g₁ y false = g₁ y true ∨ g₂ y false = g₂ y true

/-- A **mixed depth-2 wiring** of two binary nonlocal boxes, parameterized by probability weights in
`[0, 1]` satisfying bilinear noncyclicity constraints on both sides. -/
@[ext] structure MixedWiring : Type where
  /-- Alice's probability weight for feeding input `1` to the first box `P`. -/
  f₁ : Bool → Bool → ℝ
  /-- Alice's probability weight for feeding input `1` to the second box `Q`. -/
  f₂ : Bool → Bool → ℝ
  /-- Bob's probability weight for feeding input `1` to the first box `P`. -/
  g₁ : Bool → Bool → ℝ
  /-- Bob's probability weight for feeding input `1` to the second box `Q`. -/
  g₂ : Bool → Bool → ℝ
  /-- Alice's probability weight for outputting `1`. -/
  f₃ : Bool → Bool → Bool → ℝ
  /-- Bob's probability weight for outputting `1`. -/
  g₃ : Bool → Bool → Bool → ℝ
  f₁_mem : ∀ x a₂, f₁ x a₂ ∈ Set.Icc (0 : ℝ) 1
  f₂_mem : ∀ x a₁, f₂ x a₁ ∈ Set.Icc (0 : ℝ) 1
  g₁_mem : ∀ y b₂, g₁ y b₂ ∈ Set.Icc (0 : ℝ) 1
  g₂_mem : ∀ y b₁, g₂ y b₁ ∈ Set.Icc (0 : ℝ) 1
  f₃_mem : ∀ x a₁ a₂, f₃ x a₁ a₂ ∈ Set.Icc (0 : ℝ) 1
  g₃_mem : ∀ y b₁ b₂, g₃ y b₁ b₂ ∈ Set.Icc (0 : ℝ) 1
  noncyclic_left : ∀ x : Bool, (f₁ x false - f₁ x true) * (f₂ x false - f₂ x true) = 0
  noncyclic_right : ∀ y : Bool, (g₁ y false - g₁ y true) * (g₂ y false - g₂ y true) = 0

/-- Embed a deterministic wiring `W` into `MixedWiring` via `false ↦ 0`, `true ↦ 1`. -/
def toMixedWiring (W : DeterministicWiring) : MixedWiring where
  f₁ x a₂ := if W.f₁ x a₂ then 1 else 0
  f₂ x a₁ := if W.f₂ x a₁ then 1 else 0
  g₁ y b₂ := if W.g₁ y b₂ then 1 else 0
  g₂ y b₁ := if W.g₂ y b₁ then 1 else 0
  f₃ x a₁ a₂ := if W.f₃ x a₁ a₂ then 1 else 0
  g₃ y b₁ b₂ := if W.g₃ y b₁ b₂ then 1 else 0
  f₁_mem _ _ := by split_ifs <;> norm_num
  f₂_mem _ _ := by split_ifs <;> norm_num
  g₁_mem _ _ := by split_ifs <;> norm_num
  g₂_mem _ _ := by split_ifs <;> norm_num
  f₃_mem _ _ _ := by split_ifs <;> norm_num
  g₃_mem _ _ _ := by split_ifs <;> norm_num
  noncyclic_left x := by rcases W.noncyclic_left x with h | h <;> simp [h]
  noncyclic_right y := by rcases W.noncyclic_right y with h | h <;> simp [h]

/-- Definitional unfolding of `toMixedWiring` across its six tables. -/
theorem toMixedWiring_def (W : DeterministicWiring) :
    (toMixedWiring W).f₁ = (fun x a₂ ↦ if W.f₁ x a₂ then 1 else 0) ∧
      (toMixedWiring W).f₂ = (fun x a₁ ↦ if W.f₂ x a₁ then 1 else 0) ∧
      (toMixedWiring W).g₁ = (fun y b₂ ↦ if W.g₁ y b₂ then 1 else 0) ∧
      (toMixedWiring W).g₂ = (fun y b₁ ↦ if W.g₂ y b₁ then 1 else 0) ∧
      (toMixedWiring W).f₃ = (fun x a₁ a₂ ↦ if W.f₃ x a₁ a₂ then 1 else 0) ∧
      (toMixedWiring W).g₃ = (fun y b₁ b₂ ↦ if W.g₃ y b₁ b₂ then 1 else 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem toMixedWiring_f₁ (W : DeterministicWiring) (x a₂ : Bool) :
    (toMixedWiring W).f₁ x a₂ = if W.f₁ x a₂ then 1 else 0 := by rfl

@[simp, grind =] theorem toMixedWiring_f₂ (W : DeterministicWiring) (x a₁ : Bool) :
    (toMixedWiring W).f₂ x a₁ = if W.f₂ x a₁ then 1 else 0 := by rfl

@[simp, grind =] theorem toMixedWiring_g₁ (W : DeterministicWiring) (y b₂ : Bool) :
    (toMixedWiring W).g₁ y b₂ = if W.g₁ y b₂ then 1 else 0 := by rfl

@[simp, grind =] theorem toMixedWiring_g₂ (W : DeterministicWiring) (y b₁ : Bool) :
    (toMixedWiring W).g₂ y b₁ = if W.g₂ y b₁ then 1 else 0 := by rfl

@[simp, grind =] theorem toMixedWiring_f₃ (W : DeterministicWiring) (x a₁ a₂ : Bool) :
    (toMixedWiring W).f₃ x a₁ a₂ = if W.f₃ x a₁ a₂ then 1 else 0 := by rfl

@[simp, grind =] theorem toMixedWiring_g₃ (W : DeterministicWiring) (y b₁ b₂ : Bool) :
    (toMixedWiring W).g₃ y b₁ b₂ = if W.g₃ y b₁ b₂ then 1 else 0 := by rfl

private def pick2 (f : Bool → Bool → ℝ) : ℕ → ℝ
  | 0 => f false false | 1 => f false true | 2 => f true false | _ => f true true

private def pick3 (f : Bool → Bool → Bool → ℝ) : ℕ → ℝ
  | 0 => f false false false | 1 => f false false true | 2 => f false true false
  | 3 => f false true true  | 4 => f true false false  | 5 => f true false true
  | 6 => f true true false  | _ => f true true true

/-- Coordinate representation of `W : MixedWiring` in `Fin 32 → ℝ` (`0..15` for `f₁, f₂, g₁, g₂`
in blocks of `4`; `16..31` for `f₃, g₃` in blocks of `8`). -/
def MixedWiring.toVec (W : MixedWiring) (i : Fin 32) : ℝ :=
  if i.1 < 4 then pick2 W.f₁ i.1
  else if i.1 < 8 then pick2 W.f₂ (i.1 - 4)
  else if i.1 < 12 then pick2 W.g₁ (i.1 - 8)
  else if i.1 < 16 then pick2 W.g₂ (i.1 - 12)
  else if i.1 < 24 then pick3 W.f₃ (i.1 - 16)
  else pick3 W.g₃ (i.1 - 24)

/-- `MixedWiring.toVec` is injective. -/
theorem MixedWiring.toVec_injective : Function.Injective MixedWiring.toVec := by
  intro W₁ W₂ h
  apply MixedWiring.ext
  · funext x a₂; cases x <;> cases a₂ <;> first
      | exact congr_fun h 0 | exact congr_fun h 1 | exact congr_fun h 2 | exact congr_fun h 3
  · funext x a₁; cases x <;> cases a₁ <;> first
      | exact congr_fun h 4 | exact congr_fun h 5 | exact congr_fun h 6 | exact congr_fun h 7
  · funext y b₂; cases y <;> cases b₂ <;> first
      | exact congr_fun h 8 | exact congr_fun h 9 | exact congr_fun h 10 | exact congr_fun h 11
  · funext y b₁; cases y <;> cases b₁ <;> first
      | exact congr_fun h 12 | exact congr_fun h 13 | exact congr_fun h 14 | exact congr_fun h 15
  · funext x a₁ a₂; cases x <;> cases a₁ <;> cases a₂ <;> first
      | exact congr_fun h 16 | exact congr_fun h 17 | exact congr_fun h 18 | exact congr_fun h 19
      | exact congr_fun h 20 | exact congr_fun h 21 | exact congr_fun h 22 | exact congr_fun h 23
  · funext y b₁ b₂; cases y <;> cases b₁ <;> cases b₂ <;> first
      | exact congr_fun h 24 | exact congr_fun h 25 | exact congr_fun h 26 | exact congr_fun h 27
      | exact congr_fun h 28 | exact congr_fun h 29 | exact congr_fun h 30 | exact congr_fun h 31

/-- The parameter set of mixed wirings in `Fin 32 → ℝ`. -/
def MixedWiringSet : Set (Fin 32 → ℝ) :=
  Set.range MixedWiring.toVec

theorem mixedWiringSet_def : MixedWiringSet = Set.range MixedWiring.toVec := by rfl

/-- Membership characterization of `MixedWiringSet` via `[0, 1]` bounds and the four noncyclicity
equations. -/
theorem mem_mixedWiringSet_iff {v : Fin 32 → ℝ} :
    v ∈ MixedWiringSet ↔
      (∀ i : Fin 32, v i ∈ Set.Icc (0 : ℝ) 1) ∧
        (v 0 - v 1) * (v 4 - v 5) = 0 ∧ (v 2 - v 3) * (v 6 - v 7) = 0 ∧
        (v 8 - v 9) * (v 12 - v 13) = 0 ∧ (v 10 - v 11) * (v 14 - v 15) = 0 := by
  constructor
  · rintro ⟨W, rfl⟩
    refine ⟨fun i ↦ ?_, W.noncyclic_left false, W.noncyclic_left true,
      W.noncyclic_right false, W.noncyclic_right true⟩
    fin_cases i <;> first
      | exact W.f₁_mem _ _ | exact W.f₂_mem _ _ | exact W.g₁_mem _ _ | exact W.g₂_mem _ _
      | exact W.f₃_mem _ _ _ | exact W.g₃_mem _ _ _
  · rintro ⟨hmem, hL0, hL1, hR0, hR1⟩
    let W : MixedWiring :=
      { f₁ := fun x a₂ ↦ v ⟨2 * x.toNat + a₂.toNat, by cases x <;> cases a₂ <;> decide⟩
        f₂ := fun x a₁ ↦ v ⟨4 + 2 * x.toNat + a₁.toNat, by cases x <;> cases a₁ <;> decide⟩
        g₁ := fun y b₂ ↦ v ⟨8 + 2 * y.toNat + b₂.toNat, by cases y <;> cases b₂ <;> decide⟩
        g₂ := fun y b₁ ↦ v ⟨12 + 2 * y.toNat + b₁.toNat, by cases y <;> cases b₁ <;> decide⟩
        f₃ := fun x a₁ a₂ ↦
          v ⟨16 + 4 * x.toNat + 2 * a₁.toNat + a₂.toNat,
            by cases x <;> cases a₁ <;> cases a₂ <;> decide⟩
        g₃ := fun y b₁ b₂ ↦
          v ⟨24 + 4 * y.toNat + 2 * b₁.toNat + b₂.toNat,
            by cases y <;> cases b₁ <;> cases b₂ <;> decide⟩
        f₁_mem := fun _ _ ↦ hmem _
        f₂_mem := fun _ _ ↦ hmem _
        g₁_mem := fun _ _ ↦ hmem _
        g₂_mem := fun _ _ ↦ hmem _
        f₃_mem := fun _ _ _ ↦ hmem _
        g₃_mem := fun _ _ _ ↦ hmem _
        noncyclic_left := fun x ↦ by cases x <;> [exact hL0; exact hL1]
        noncyclic_right := fun y ↦ by cases y <;> [exact hR0; exact hR1] }
    exact ⟨W, by ext i; fin_cases i <;> rfl⟩

/-- `MixedWiringSet` is closed in `Fin 32 → ℝ`. -/
theorem isClosed_mixedWiringSet : IsClosed MixedWiringSet := by
  have heq : MixedWiringSet =
      (⋂ i : Fin 32, {v : Fin 32 → ℝ | v i ∈ Set.Icc (0 : ℝ) 1}) ∩
      {v : Fin 32 → ℝ | (v 0 - v 1) * (v 4 - v 5) = 0} ∩
      {v : Fin 32 → ℝ | (v 2 - v 3) * (v 6 - v 7) = 0} ∩
      {v : Fin 32 → ℝ | (v 8 - v 9) * (v 12 - v 13) = 0} ∩
      {v : Fin 32 → ℝ | (v 10 - v 11) * (v 14 - v 15) = 0} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_mixedWiringSet_iff, and_assoc]
  rw [heq]
  have hpoly (a b c d : Fin 32) : IsClosed {v : Fin 32 → ℝ | (v a - v b) * (v c - v d) = 0} :=
    isClosed_eq
      (((continuous_apply a).sub (continuous_apply b)).mul
        ((continuous_apply c).sub (continuous_apply d))) continuous_const
  exact ((((isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)).inter
    (hpoly 0 1 4 5)).inter (hpoly 2 3 6 7)).inter (hpoly 8 9 12 13)).inter (hpoly 10 11 14 15)

/-- `MixedWiringSet` is compact in `Fin 32 → ℝ`. -/
theorem isCompact_mixedWiringSet : IsCompact MixedWiringSet :=
  (isCompact_univ_pi fun _ : Fin 32 ↦ isCompact_Icc).of_isClosed_subset isClosed_mixedWiringSet
    fun _ hv i _ ↦ (mem_mixedWiringSet_iff.mp hv).1 i

/-- `MixedWiringSet` is not convex. -/
theorem not_convex_mixedWiringSet : ¬ Convex ℝ MixedWiringSet := by
  intro hconv
  let v₁ : Fin 32 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let v₂ : Fin 32 → ℝ := fun i ↦ if i = 4 then 1 else 0
  have hv₁ : v₁ ∈ MixedWiringSet := mem_mixedWiringSet_iff.mpr
    ⟨fun i ↦ by dsimp [v₁]; split_ifs <;> norm_num, by norm_num [v₁], by norm_num [v₁],
      by norm_num [v₁], by norm_num [v₁]⟩
  have hv₂ : v₂ ∈ MixedWiringSet := mem_mixedWiringSet_iff.mpr
    ⟨fun i ↦ by dsimp [v₂]; split_ifs <;> norm_num, by norm_num [v₂], by norm_num [v₂],
      by norm_num [v₂], by norm_num [v₂]⟩
  have hmid : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ ∈ MixedWiringSet :=
    hconv hv₁ hv₂ (by norm_num) (by norm_num) (by norm_num)
  have hnc := (mem_mixedWiringSet_iff.mp hmid).2.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, v₂] at hnc
  norm_num at hnc

end WiringSpaces

section BoxProducts

/-- Deterministic box product `detBoxProduct W P Q`. -/
def detBoxProduct (W : DeterministicWiring) (P Q : BinaryBox) : BinaryBox :=
  fun x y a b ↦ ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
    P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
      (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0)

theorem detBoxProduct_def (W : DeterministicWiring) (P Q : BinaryBox) :
    detBoxProduct W P Q = fun x y a b ↦ ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
        (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0) := by
  rfl

@[simp, grind =] theorem detBoxProduct_apply (W : DeterministicWiring) (P Q : BinaryBox)
    (x y a b : Bool) :
    detBoxProduct W P Q x y a b = ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
        (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0) := by
  rfl

private def evalMarginBox (B : BinaryBox) (p q : ℝ) (a b : Bool) : ℝ :=
  B false false a b * (1 - p) * (1 - q) + B false true a b * (1 - p) * q +
    B true false a b * p * (1 - q) + B true true a b * p * q

private def bitWeight (p : ℝ) (c : Bool) : ℝ :=
  if c then p else 1 - p

/-- Multilinear box product `boxProduct W P Q` induced by a mixed wiring `W : MixedWiring`. -/
def boxProduct (W : MixedWiring) (P Q : BinaryBox) : BinaryBox :=
  fun x y a b ↦ ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
    evalMarginBox P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ *
      evalMarginBox Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
      bitWeight (W.f₃ x a₁ a₂) a * bitWeight (W.g₃ y b₁ b₂) b

theorem boxProduct_def (W : MixedWiring) (P Q : BinaryBox) :
    boxProduct W P Q = fun x y a b ↦ ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (P false false a₁ b₁ * (1 - W.f₁ x a₂) * (1 - W.g₁ y b₂) +
        P false true a₁ b₁ * (1 - W.f₁ x a₂) * W.g₁ y b₂ +
        P true false a₁ b₁ * W.f₁ x a₂ * (1 - W.g₁ y b₂) +
        P true true a₁ b₁ * W.f₁ x a₂ * W.g₁ y b₂) *
      (Q false false a₂ b₂ * (1 - W.f₂ x a₁) * (1 - W.g₂ y b₁) +
        Q false true a₂ b₂ * (1 - W.f₂ x a₁) * W.g₂ y b₁ +
        Q true false a₂ b₂ * W.f₂ x a₁ * (1 - W.g₂ y b₁) +
        Q true true a₂ b₂ * W.f₂ x a₁ * W.g₂ y b₁) *
      (if a then W.f₃ x a₁ a₂ else 1 - W.f₃ x a₁ a₂) *
      (if b then W.g₃ y b₁ b₂ else 1 - W.g₃ y b₁ b₂) := by
  rfl

@[simp, grind =] theorem boxProduct_apply (W : MixedWiring) (P Q : BinaryBox)
    (x y a b : Bool) :
    boxProduct W P Q x y a b = ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (P false false a₁ b₁ * (1 - W.f₁ x a₂) * (1 - W.g₁ y b₂) +
        P false true a₁ b₁ * (1 - W.f₁ x a₂) * W.g₁ y b₂ +
        P true false a₁ b₁ * W.f₁ x a₂ * (1 - W.g₁ y b₂) +
        P true true a₁ b₁ * W.f₁ x a₂ * W.g₁ y b₂) *
      (Q false false a₂ b₂ * (1 - W.f₂ x a₁) * (1 - W.g₂ y b₁) +
        Q false true a₂ b₂ * (1 - W.f₂ x a₁) * W.g₂ y b₁ +
        Q true false a₂ b₂ * W.f₂ x a₁ * (1 - W.g₂ y b₁) +
        Q true true a₂ b₂ * W.f₂ x a₁ * W.g₂ y b₁) *
      (if a then W.f₃ x a₁ a₂ else 1 - W.f₃ x a₁ a₂) *
      (if b then W.g₃ y b₁ b₂ else 1 - W.g₃ y b₁ b₂) := by
  rfl

private lemma boxProduct_eval_eq (W : MixedWiring) (P Q : BinaryBox) (x y a b : Bool) :
    boxProduct W P Q x y a b = ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      evalMarginBox P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ *
        evalMarginBox Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
        bitWeight (W.f₃ x a₁ a₂) a * bitWeight (W.g₃ y b₁ b₂) b := rfl

private lemma evalMarginBox_bool (B : BinaryBox) (u v a b : Bool) :
    evalMarginBox B (if u then 1 else 0) (if v then 1 else 0) a b = B u v a b := by
  cases u <;> cases v <;> simp [evalMarginBox]

private lemma bitWeight_bool (c a : Bool) :
    bitWeight (if c then (1 : ℝ) else 0) a = if a = c then 1 else 0 := by
  cases c <;> cases a <;> simp [bitWeight]

/-- Evaluating `boxProduct` at an embedded deterministic wiring recovers `detBoxProduct`. -/
theorem boxProduct_detWiring (W : DeterministicWiring) (P Q : BinaryBox) :
    boxProduct (toMixedWiring W) P Q = detBoxProduct W P Q := by
  ext x y a b
  rw [boxProduct_eval_eq, detBoxProduct_apply]
  simp only [toMixedWiring_f₁, toMixedWiring_f₂, toMixedWiring_g₁, toMixedWiring_g₂,
    toMixedWiring_f₃, toMixedWiring_g₃, evalMarginBox_bool, bitWeight_bool]

private lemma bitWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (c : Bool) :
    0 ≤ bitWeight p c := by
  cases c <;> simp only [bitWeight, ↓reduceIte, Bool.false_eq_true]
  · linarith [hp.1, hp.2]
  · exact hp.1

private lemma sum_bitWeight (p : ℝ) : ∑ c : Bool, bitWeight p c = 1 := by simp [bitWeight]

private def wirePick1 (p₀ p₁ : ℝ) (a₂ : Bool) (t : Bool × Bool × Bool) : Bool :=
  if p₀ = p₁ then t.1 else if a₂ then t.2.1 else t.1

private def wirePick2 (p₀ p₁ : ℝ) (a₁ : Bool) (t : Bool × Bool × Bool) : Bool :=
  if p₀ = p₁ then (if a₁ then t.2.2 else t.2.1) else t.2.2

private def wirePickWeight (p q : Bool → ℝ) (t : Bool × Bool × Bool) : ℝ :=
  if p false = p true then
    bitWeight (p false) t.1 * bitWeight (q false) t.2.1 * bitWeight (q true) t.2.2
  else
    bitWeight (p false) t.1 * bitWeight (p true) t.2.1 * bitWeight (q false) t.2.2

private lemma wirePick_noncyclic (p₀ p₁ : ℝ) (t : Bool × Bool × Bool) :
    wirePick1 p₀ p₁ false t = wirePick1 p₀ p₁ true t ∨
      wirePick2 p₀ p₁ false t = wirePick2 p₀ p₁ true t := by
  by_cases h : p₀ = p₁
  · exact Or.inl (by simp [wirePick1, h])
  · exact Or.inr (by simp [wirePick2, h])

private lemma wirePickWeight_nonneg {p q : Bool → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ b, q b ∈ Set.Icc (0 : ℝ) 1)
    (t : Bool × Bool × Bool) : 0 ≤ wirePickWeight p q t := by
  by_cases h : p false = p true <;> simp only [wirePickWeight, h, ↓reduceIte]
  · exact mul_nonneg (mul_nonneg (bitWeight_nonneg (hp _) _) (bitWeight_nonneg (hq _) _))
      (bitWeight_nonneg (hq _) _)
  · exact mul_nonneg (mul_nonneg (bitWeight_nonneg (hp _) _) (bitWeight_nonneg (hp _) _))
      (bitWeight_nonneg (hq _) _)

private lemma sum_wirePickWeight (p q : Bool → ℝ) :
    ∑ t : Bool × Bool × Bool, wirePickWeight p q t = 1 := by
  by_cases h : p false = p true <;>
    simp only [wirePickWeight, h, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, bitWeight] <;> ring

private lemma sum_wirePickWeight_mul (p q : Bool → ℝ)
    (hnc : (p false - p true) * (q false - q true) = 0)
    (a₁ a₂ : Bool) (F : Bool → Bool → ℝ) :
    ∑ t : Bool × Bool × Bool, wirePickWeight p q t *
        F (wirePick1 (p false) (p true) a₂ t) (wirePick2 (p false) (p true) a₁ t) =
      ∑ u₁ : Bool, ∑ u₂ : Bool, bitWeight (p a₂) u₁ * bitWeight (q a₁) u₂ * F u₁ u₂ := by
  by_cases hp : p false = p true
  · cases a₁ <;> cases a₂ <;>
      simp only [wirePickWeight, wirePick1, wirePick2, hp, ↓reduceIte, Fintype.sum_prod_type,
        Fintype.sum_bool, Bool.false_eq_true, bitWeight] <;> ring
  · have hq : q false = q true :=
      (mul_eq_zero.mp hnc).elim (fun h ↦ (hp (sub_eq_zero.mp h)).elim) sub_eq_zero.mp
    cases a₁ <;> cases a₂ <;>
      simp only [wirePickWeight, wirePick1, wirePick2, hp, hq, ↓reduceIte, Fintype.sum_prod_type,
        Fintype.sum_bool, Bool.false_eq_true, bitWeight] <;> ring

private lemma sum_pi_prod_mul_eval {U T : Type*} [Fintype U] [DecidableEq U] [Fintype T]
    (w : U → T → ℝ) (hw : ∀ u, ∑ t : T, w u t = 1) (u₀ : U) (G : T → ℝ) :
    ∑ c : U → T, (∏ u : U, w u (c u)) * G (c u₀) = ∑ t : T, w u₀ t * G t := by
  have hfac (c : U → T) :
      (∏ u : U, w u (c u)) * G (c u₀) =
        ∏ u : U, (if u = u₀ then w u (c u) * G (c u) else w u (c u)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ w u (c u)) (Finset.mem_univ u₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun u ↦ if u = u₀ then w u (c u) * G (c u) else w u (c u)) (Finset.mem_univ u₀)]
    simp only [↓reduceIte]
    have heq : ∏ x ∈ Finset.univ.erase u₀, (if x = u₀ then w x (c x) * G (c x) else w x (c x)) =
        ∏ x ∈ Finset.univ.erase u₀, w x (c x) :=
      Finset.prod_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
    rw [heq]; ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun u t ↦ if u = u₀ then w u t * G t else w u t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
  simp only [↓reduceIte]
  have hone : ∏ x ∈ Finset.univ.erase u₀, ∑ t : T, (if x = u₀ then w x t * G t else w x t) = 1 :=
    Finset.prod_eq_one fun u hu ↦ by simp [Finset.ne_of_mem_erase hu, hw u]
  rw [hone, mul_one]

private def wireTableWeight (p q : Bool → Bool → ℝ) (c : Bool → Bool × Bool × Bool) : ℝ :=
  ∏ x : Bool, wirePickWeight (p x) (q x) (c x)

private def outTableWeight (f : Bool → Bool → Bool → ℝ)
    (c : (Bool × Bool × Bool) → Bool) : ℝ :=
  ∏ u : Bool × Bool × Bool, bitWeight (f u.1 u.2.1 u.2.2) (c u)

private lemma sum_wireTableWeight (p q : Bool → Bool → ℝ) :
    ∑ c : Bool → Bool × Bool × Bool, wireTableWeight p q c = 1 := by
  simp_rw [wireTableWeight]
  rw [← Fintype.prod_sum (fun x t ↦ wirePickWeight (p x) (q x) t)]
  exact Finset.prod_eq_one fun x _ ↦ sum_wirePickWeight _ _

private lemma sum_outTableWeight (f : Bool → Bool → Bool → ℝ) :
    ∑ c : (Bool × Bool × Bool) → Bool, outTableWeight f c = 1 := by
  simp_rw [outTableWeight]
  rw [← Fintype.prod_sum (fun (u : Bool × Bool × Bool) (b : Bool) ↦
    bitWeight (f u.1 u.2.1 u.2.2) b)]
  exact Finset.prod_eq_one fun u _ ↦ sum_bitWeight _

private lemma sum_outTableWeight_mul_ite (f : Bool → Bool → Bool → ℝ)
    (u₀ : Bool × Bool × Bool) (a : Bool) :
    ∑ c : (Bool × Bool × Bool) → Bool, outTableWeight f c * (if a = c u₀ then 1 else 0) =
      bitWeight (f u₀.1 u₀.2.1 u₀.2.2) a := by
  simp_rw [outTableWeight]
  rw [sum_pi_prod_mul_eval (fun (u : Bool × Bool × Bool) (b : Bool) ↦
      bitWeight (f u.1 u.2.1 u.2.2) b) (fun u ↦ sum_bitWeight _) u₀
    (fun b ↦ if a = b then 1 else 0)]
  cases a <;> simp

private lemma sum_wireTableWeight_mul (p q : Bool → Bool → ℝ)
    (hnc : ∀ x, (p x false - p x true) * (q x false - q x true) = 0)
    (x a₁ a₂ : Bool) (F : Bool → Bool → ℝ) :
    ∑ c : Bool → Bool × Bool × Bool, wireTableWeight p q c *
        F (wirePick1 (p x false) (p x true) a₂ (c x))
          (wirePick2 (p x false) (p x true) a₁ (c x)) =
      ∑ u₁ : Bool, ∑ u₂ : Bool, bitWeight (p x a₂) u₁ * bitWeight (q x a₁) u₂ * F u₁ u₂ := by
  simp_rw [wireTableWeight]
  rw [sum_pi_prod_mul_eval (fun x' t ↦ wirePickWeight (p x') (q x') t)
    (fun x' ↦ sum_wirePickWeight _ _) x
    (fun t ↦ F (wirePick1 (p x false) (p x true) a₂ t)
      (wirePick2 (p x false) (p x true) a₁ t))]
  exact sum_wirePickWeight_mul (p x) (q x) (hnc x) a₁ a₂ F

/-- Every mixed wiring realizes a convex combination of deterministic wirings: `boxProduct W P Q`
is a convex combination of `detBoxProduct (d i) P Q` with weights `w i` independent of `P, Q`. -/
theorem exists_convexComb_detBoxProduct_eq (W : MixedWiring) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (d : ι → DeterministicWiring),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ P Q : BinaryBox, boxProduct W P Q = ∑ i, w i • detBoxProduct (d i) P Q := by
  let w : (Bool → Bool × Bool × Bool) × (Bool → Bool × Bool × Bool) ×
      ((Bool × Bool × Bool) → Bool) × ((Bool × Bool × Bool) → Bool) → ℝ := fun i ↦
    wireTableWeight W.f₁ W.f₂ i.1 * wireTableWeight W.g₁ W.g₂ i.2.1 *
      outTableWeight W.f₃ i.2.2.1 * outTableWeight W.g₃ i.2.2.2
  let d : (Bool → Bool × Bool × Bool) × (Bool → Bool × Bool × Bool) ×
      ((Bool × Bool × Bool) → Bool) × ((Bool × Bool × Bool) → Bool) → DeterministicWiring :=
    fun i ↦
      { f₁ := fun x a₂ ↦ wirePick1 (W.f₁ x false) (W.f₁ x true) a₂ (i.1 x)
        f₂ := fun x a₁ ↦ wirePick2 (W.f₁ x false) (W.f₁ x true) a₁ (i.1 x)
        g₁ := fun y b₂ ↦ wirePick1 (W.g₁ y false) (W.g₁ y true) b₂ (i.2.1 y)
        g₂ := fun y b₁ ↦ wirePick2 (W.g₁ y false) (W.g₁ y true) b₁ (i.2.1 y)
        f₃ := fun x a₁ a₂ ↦ i.2.2.1 (x, a₁, a₂)
        g₃ := fun y b₁ b₂ ↦ i.2.2.2 (y, b₁, b₂)
        noncyclic_left := fun x ↦ wirePick_noncyclic _ _ (i.1 x)
        noncyclic_right := fun y ↦ wirePick_noncyclic _ _ (i.2.1 y) }
  refine ⟨_, inferInstance, w, d, fun i ↦ ?_, ?_, fun P Q ↦ ?_⟩
  · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
    · exact Finset.prod_nonneg fun x _ ↦ wirePickWeight_nonneg (W.f₁_mem x) (W.f₂_mem x) (i.1 x)
    · exact Finset.prod_nonneg fun y _ ↦ wirePickWeight_nonneg (W.g₁_mem y) (W.g₂_mem y) (i.2.1 y)
    · exact Finset.prod_nonneg fun u _ ↦ bitWeight_nonneg (W.f₃_mem u.1 u.2.1 u.2.2) (i.2.2.1 u)
    · exact Finset.prod_nonneg fun v _ ↦ bitWeight_nonneg (W.g₃_mem v.1 v.2.1 v.2.2) (i.2.2.2 v)
  · dsimp only [w]
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_outTableWeight, mul_one]
    simp_rw [← Finset.mul_sum, sum_outTableWeight, mul_one]
    simp_rw [← Finset.mul_sum, sum_wireTableWeight, mul_one]
    exact sum_wireTableWeight _ _
  · ext x y a b
    rw [boxProduct_eval_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detBoxProduct_apply]
    have hswap :
        ∑ i, w i * ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            P ((d i).f₁ x a₂) ((d i).g₁ y b₂) a₁ b₁ *
              Q ((d i).f₂ x a₁) ((d i).g₂ y b₁) a₂ b₂ *
              (if a = (d i).f₃ x a₁ a₂ then 1 else 0) *
              (if b = (d i).g₃ y b₁ b₂ then 1 else 0) =
          ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ i,
            w i * (P ((d i).f₁ x a₂) ((d i).g₁ y b₂) a₁ b₁ *
              Q ((d i).f₂ x a₁) ((d i).g₂ y b₁) a₂ b₂ *
              (if a = (d i).f₃ x a₁ a₂ then 1 else 0) *
              (if b = (d i).g₃ y b₁ b₂ then 1 else 0)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hsplit :
        (∑ i, w i * (P ((d i).f₁ x a₂) ((d i).g₁ y b₂) a₁ b₁ *
            Q ((d i).f₂ x a₁) ((d i).g₂ y b₁) a₂ b₂ *
            (if a = (d i).f₃ x a₁ a₂ then 1 else 0) *
            (if b = (d i).g₃ y b₁ b₂ then 1 else 0))) =
          (∑ cA, wireTableWeight W.f₁ W.f₂ cA * ∑ cB, wireTableWeight W.g₁ W.g₂ cB *
              (P (wirePick1 (W.f₁ x false) (W.f₁ x true) a₂ (cA x))
                  (wirePick1 (W.g₁ y false) (W.g₁ y true) b₂ (cB y)) a₁ b₁ *
                Q (wirePick2 (W.f₁ x false) (W.f₁ x true) a₁ (cA x))
                  (wirePick2 (W.g₁ y false) (W.g₁ y true) b₁ (cB y)) a₂ b₂)) *
            (∑ cF3, outTableWeight W.f₃ cF3 * (if a = cF3 (x, a₁, a₂) then 1 else 0)) *
            (∑ cG3, outTableWeight W.g₃ cG3 * (if b = cG3 (y, b₁, b₂) then 1 else 0)) := by
      let PQ : (Bool → Bool × Bool × Bool) → (Bool → Bool × Bool × Bool) → ℝ := fun cA cB ↦
        P (wirePick1 (W.f₁ x false) (W.f₁ x true) a₂ (cA x))
            (wirePick1 (W.g₁ y false) (W.g₁ y true) b₂ (cB y)) a₁ b₁ *
          Q (wirePick2 (W.f₁ x false) (W.f₁ x true) a₁ (cA x))
            (wirePick2 (W.g₁ y false) (W.g₁ y true) b₁ (cB y)) a₂ b₂
      dsimp only [w, d]
      simp only [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cA _ ↦ ?_
      have hcB : wireTableWeight W.f₁ W.f₂ cA *
            (∑ cB, wireTableWeight W.g₁ W.g₂ cB * PQ cA cB) =
          ∑ cB, wireTableWeight W.f₁ W.f₂ cA * (wireTableWeight W.g₁ W.g₂ cB * PQ cA cB) :=
        Finset.mul_sum _ _ _
      dsimp only [PQ] at hcB
      rw [hcB, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cB _ ↦ ?_
      have hcF3 : (wireTableWeight W.f₁ W.f₂ cA * (wireTableWeight W.g₁ W.g₂ cB * PQ cA cB)) *
            (∑ cF3, outTableWeight W.f₃ cF3 * (if a = cF3 (x, a₁, a₂) then 1 else 0)) =
          ∑ cF3, (wireTableWeight W.f₁ W.f₂ cA * (wireTableWeight W.g₁ W.g₂ cB * PQ cA cB)) *
            (outTableWeight W.f₃ cF3 * (if a = cF3 (x, a₁, a₂) then 1 else 0)) :=
        Finset.mul_sum _ _ _
      dsimp only [PQ] at hcF3
      rw [hcF3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cF3 _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun cG3 _ ↦ by ring
    rw [hsplit, sum_outTableWeight_mul_ite W.f₃ (x, a₁, a₂) a,
      sum_outTableWeight_mul_ite W.g₃ (y, b₁, b₂) b]
    have hB (u₁ u₂ : Bool) :
        ∑ cB, wireTableWeight W.g₁ W.g₂ cB *
            (P u₁ (wirePick1 (W.g₁ y false) (W.g₁ y true) b₂ (cB y)) a₁ b₁ *
              Q u₂ (wirePick2 (W.g₁ y false) (W.g₁ y true) b₁ (cB y)) a₂ b₂) =
          ∑ v₁ : Bool, ∑ v₂ : Bool, bitWeight (W.g₁ y b₂) v₁ * bitWeight (W.g₂ y b₁) v₂ *
            (P u₁ v₁ a₁ b₁ * Q u₂ v₂ a₂ b₂) :=
      sum_wireTableWeight_mul W.g₁ W.g₂ W.noncyclic_right y b₁ b₂
        (fun v₁ v₂ ↦ P u₁ v₁ a₁ b₁ * Q u₂ v₂ a₂ b₂)
    simp_rw [hB]
    rw [sum_wireTableWeight_mul W.f₁ W.f₂ W.noncyclic_left x a₁ a₂
      (fun u₁ u₂ ↦ ∑ v₁ : Bool, ∑ v₂ : Bool, bitWeight (W.g₁ y b₂) v₁ * bitWeight (W.g₂ y b₁) v₂ *
        (P u₁ v₁ a₁ b₁ * Q u₂ v₂ a₂ b₂))]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, bitWeight, evalMarginBox]; ring

private lemma evalMarginBox_add (P₁ P₂ : BinaryBox) (p q : ℝ) (a b : Bool) :
    evalMarginBox (P₁ + P₂) p q a b = evalMarginBox P₁ p q a b + evalMarginBox P₂ p q a b := by
  simp only [evalMarginBox, Pi.add_apply]; ring

private lemma evalMarginBox_smul (c : ℝ) (P : BinaryBox) (p q : ℝ) (a b : Bool) :
    evalMarginBox (c • P) p q a b = c * evalMarginBox P p q a b := by
  simp only [evalMarginBox, Pi.smul_apply, smul_eq_mul]; ring

/-- Left additivity of `boxProduct`. -/
theorem boxProduct_add_left (W : MixedWiring) (P₁ P₂ Q : BinaryBox) :
    boxProduct W (P₁ + P₂) Q = boxProduct W P₁ Q + boxProduct W P₂ Q := by
  ext x y a b
  simp only [Pi.add_apply]
  rw [boxProduct_eval_eq, boxProduct_eval_eq, boxProduct_eval_eq]
  simp_rw [evalMarginBox_add, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `boxProduct`. -/
theorem boxProduct_add_right (W : MixedWiring) (P Q₁ Q₂ : BinaryBox) :
    boxProduct W P (Q₁ + Q₂) = boxProduct W P Q₁ + boxProduct W P Q₂ := by
  ext x y a b
  simp only [Pi.add_apply]
  rw [boxProduct_eval_eq, boxProduct_eval_eq, boxProduct_eval_eq]
  simp_rw [evalMarginBox_add, mul_add, add_mul, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `boxProduct`. -/
theorem boxProduct_smul_left (W : MixedWiring) (c : ℝ) (P Q : BinaryBox) :
    boxProduct W (c • P) Q = c • boxProduct W P Q := by
  ext x y a b
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [boxProduct_eval_eq, boxProduct_eval_eq]
  simp_rw [evalMarginBox_smul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of `boxProduct`. -/
theorem boxProduct_smul_right (W : MixedWiring) (c : ℝ) (P Q : BinaryBox) :
    boxProduct W P (c • Q) = c • boxProduct W P Q := by
  ext x y a b
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [boxProduct_eval_eq, boxProduct_eval_eq]
  simp_rw [evalMarginBox_smul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_evalBox (x y a b : Bool) : Continuous fun P : BinaryBox ↦ P x y a b :=
  (continuous_apply b).comp
    ((continuous_apply a).comp ((continuous_apply y).comp (continuous_apply x)))

/-- For every fixed `W : MixedWiring`, `(P, Q) ↦ boxProduct W P Q` is continuous. -/
theorem continuous_boxProduct (W : MixedWiring) :
    Continuous (fun p : BinaryBox × BinaryBox ↦ boxProduct W p.1 p.2) := by
  refine continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [boxProduct_apply]
  refine continuous_finset_sum_real _ _ fun a₁ _ ↦ continuous_finset_sum_real _ _ fun a₂ _ ↦
    continuous_finset_sum_real _ _ fun b₁ _ ↦ continuous_finset_sum_real _ _ fun b₂ _ ↦ ?_
  have h1 (u v : Bool) : Continuous fun p : BinaryBox × BinaryBox ↦ p.1 u v a₁ b₁ :=
    (continuous_evalBox u v a₁ b₁).comp continuous_fst
  have h2 (u v : Bool) : Continuous fun p : BinaryBox × BinaryBox ↦ p.2 u v a₂ b₂ :=
    (continuous_evalBox u v a₂ b₂).comp continuous_snd
  have hm1 : Continuous fun p : BinaryBox × BinaryBox ↦
      (p.1 false false a₁ b₁ * (1 - W.f₁ x a₂) * (1 - W.g₁ y b₂) +
        p.1 false true a₁ b₁ * (1 - W.f₁ x a₂) * W.g₁ y b₂ +
        p.1 true false a₁ b₁ * W.f₁ x a₂ * (1 - W.g₁ y b₂) +
        p.1 true true a₁ b₁ * W.f₁ x a₂ * W.g₁ y b₂) :=
    ((((((h1 false false).mul continuous_const).mul continuous_const).add
      (((h1 false true).mul continuous_const).mul continuous_const)).add
      (((h1 true false).mul continuous_const).mul continuous_const)).add
      (((h1 true true).mul continuous_const).mul continuous_const))
  have hm2 : Continuous fun p : BinaryBox × BinaryBox ↦
      (p.2 false false a₂ b₂ * (1 - W.f₂ x a₁) * (1 - W.g₂ y b₁) +
        p.2 false true a₂ b₂ * (1 - W.f₂ x a₁) * W.g₂ y b₁ +
        p.2 true false a₂ b₂ * W.f₂ x a₁ * (1 - W.g₂ y b₁) +
        p.2 true true a₂ b₂ * W.f₂ x a₁ * W.g₂ y b₁) :=
    ((((((h2 false false).mul continuous_const).mul continuous_const).add
      (((h2 false true).mul continuous_const).mul continuous_const)).add
      (((h2 true false).mul continuous_const).mul continuous_const)).add
      (((h2 true true).mul continuous_const).mul continuous_const))
  exact ((hm1.mul hm2).mul continuous_const).mul continuous_const

end BoxProducts

section ClosureProperties

private lemma sum_bool_swap5_left (f : Bool → Bool → Bool → Bool → Bool → ℝ) :
    ∑ b : Bool, ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, f b a₁ a₂ b₁ b₂ =
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b : Bool, f b a₁ a₂ b₁ b₂ := by
  simp only [Fintype.sum_bool]; ring

private lemma sum_bool_swap5_right (f : Bool → Bool → Bool → Bool → Bool → ℝ) :
    ∑ a : Bool, ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, f a a₁ a₂ b₁ b₂ =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a : Bool, f a a₁ a₂ b₁ b₂ := by
  simp only [Fintype.sum_bool]; ring

private lemma sum_bool_ns_pair (f g : Bool → Bool) (hfg : f false = f true ∨ g false = g true)
    (A B : Bool → Bool → Bool → ℝ)
    (hA : ∀ x₁ x₂ a, ∑ b : Bool, A x₁ a b = ∑ b : Bool, A x₂ a b)
    (hB : ∀ x₁ x₂ a, ∑ b : Bool, B x₁ a b = ∑ b : Bool, B x₂ a b) (a₁ a₂ : Bool) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, A (f b₂) a₁ b₁ * B (g b₁) a₂ b₂ =
      (∑ b₁ : Bool, A false a₁ b₁) * (∑ b₂ : Bool, B false a₂ b₂) := by
  rcases hfg with hf | hg
  · have hfa (b₂ : Bool) : f b₂ = f false := by cases b₂ <;> simp [hf]
    calc ∑ b₁ : Bool, ∑ b₂ : Bool, A (f b₂) a₁ b₁ * B (g b₁) a₂ b₂
        = ∑ b₁ : Bool, A (f false) a₁ b₁ * ∑ b₂ : Bool, B (g b₁) a₂ b₂ :=
            Finset.sum_congr rfl fun b₁ _ ↦ by simp_rw [hfa, ← Finset.mul_sum]
      _ = (∑ b₁ : Bool, A (f false) a₁ b₁) * (∑ b₂ : Bool, B false a₂ b₂) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b₁ _ ↦ congrArg _ (hB (g b₁) false a₂)
      _ = (∑ b₁ : Bool, A false a₁ b₁) * (∑ b₂ : Bool, B false a₂ b₂) := by
            rw [hA (f false) false a₁]
  · have hgb (b₁ : Bool) : g b₁ = g false := by cases b₁ <;> simp [hg]
    calc ∑ b₁ : Bool, ∑ b₂ : Bool, A (f b₂) a₁ b₁ * B (g b₁) a₂ b₂
        = ∑ b₂ : Bool, (∑ b₁ : Bool, A (f b₂) a₁ b₁) * B (g false) a₂ b₂ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b₂ _ ↦ by simp_rw [hgb, ← Finset.sum_mul]
      _ = (∑ b₁ : Bool, A false a₁ b₁) * (∑ b₂ : Bool, B (g false) a₂ b₂) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b₂ _ ↦ congrArg (· * _) (hA (f b₂) false a₁)
      _ = (∑ b₁ : Bool, A false a₁ b₁) * (∑ b₂ : Bool, B false a₂ b₂) := by
            rw [hB (g false) false a₂]

private lemma detBoxProduct_marginal_left (W : DeterministicWiring) {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool)
    (x y a : Bool) :
    ∑ b : Bool, detBoxProduct W P Q x y a b =
      ∑ a₁ : Bool, ∑ a₂ : Bool, (if a = W.f₃ x a₁ a₂ then 1 else 0) *
        (∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) *
        (∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂) := by
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP hQ
  simp only [detBoxProduct_apply]
  rw [sum_bool_swap5_left]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  have hinner :
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b : Bool,
          P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
            (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0) =
        (if a = W.f₃ x a₁ a₂ then 1 else 0) *
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by simp [mul_comm]
  rw [hinner, sum_bool_ns_pair (W.g₁ y) (W.g₂ y) (W.noncyclic_right y)
    (fun y' a₁' b₁' ↦ P (W.f₁ x a₂) y' a₁' b₁') (fun y' a₂' b₂' ↦ Q (W.f₂ x a₁) y' a₂' b₂')
    (fun y₁ y₂ _ ↦ hP.2.2.1 _ y₁ y₂ _) (fun y₁ y₂ _ ↦ hQ.2.2.1 _ y₁ y₂ _) a₁ a₂]
  ring

private lemma detBoxProduct_marginal_right (W : DeterministicWiring) {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool)
    (x y b : Bool) :
    ∑ a : Bool, detBoxProduct W P Q x y a b =
      ∑ b₁ : Bool, ∑ b₂ : Bool, (if b = W.g₃ y b₁ b₂ then 1 else 0) *
        (∑ a₁ : Bool, P false (W.g₁ y b₂) a₁ b₁) *
        (∑ a₂ : Bool, Q false (W.g₂ y b₁) a₂ b₂) := by
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP hQ
  simp only [detBoxProduct_apply]
  rw [sum_bool_swap5_right]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hinner :
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a : Bool,
          P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
            (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0) =
        (if b = W.g₃ y b₁ b₂ then 1 else 0) *
          ∑ a₁ : Bool, ∑ a₂ : Bool,
            P (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ * Q (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by simp [mul_comm]
  rw [hinner, sum_bool_ns_pair (W.f₁ x) (W.f₂ x) (W.noncyclic_left x)
    (fun x' b₁' a₁' ↦ P x' (W.g₁ y b₂) a₁' b₁') (fun x' b₂' a₂' ↦ Q x' (W.g₂ y b₁) a₂' b₂')
    (fun x₁ x₂ _ ↦ hP.2.2.2 x₁ x₂ _ _) (fun x₁ x₂ _ ↦ hQ.2.2.2 x₁ x₂ _ _) b₁ b₂]
  ring

/-- The no-signaling polytope $\mathcal{NS}$ is closed under deterministic wirings. -/
theorem detBoxProduct_mem_noSignalingSet (W : DeterministicWiring) {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool) :
    detBoxProduct W P Q ∈ NoSignalingSet Bool Bool Bool Bool := by
  have hP' := isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hP)
  have hQ' := isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hQ)
  rw [mem_noSignalingSet_iff, isNoSignaling_iff]
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_, fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · simp only [detBoxProduct_apply]
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    refine mul_nonneg (mul_nonneg (mul_nonneg (hP'.1 _ _ _ _) (hQ'.1 _ _ _ _)) ?_) ?_ <;>
      split_ifs <;> norm_num
  · simp_rw [detBoxProduct_marginal_left W hP hQ x y]
    rw [Finset.sum_comm]
    have h1 :
        ∑ a₁ : Bool, ∑ a : Bool, ∑ a₂ : Bool, (if a = W.f₃ x a₁ a₂ then 1 else 0) *
            (∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) *
            (∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂) =
          ∑ a₁ : Bool, ∑ a₂ : Bool,
            (∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) * (∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂) :=
      Finset.sum_congr rfl fun a₁ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₂ _ ↦ by simp
    rw [h1]
    rcases W.noncyclic_left x with hx | hx
    · have hxa (a₂ : Bool) : W.f₁ x a₂ = W.f₁ x false := by cases a₂ <;> simp [hx]
      calc ∑ a₁ : Bool, ∑ a₂ : Bool,
              (∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) * (∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂)
          = ∑ a₁ : Bool, (∑ b₁ : Bool, P (W.f₁ x false) false a₁ b₁) *
              ∑ a₂ : Bool, ∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂ :=
              Finset.sum_congr rfl fun a₁ _ ↦ by simp_rw [hxa, ← Finset.mul_sum]
        _ = ∑ a₁ : Bool, (∑ b₁ : Bool, P (W.f₁ x false) false a₁ b₁) * 1 :=
              Finset.sum_congr rfl fun a₁ _ ↦ congrArg _ (hQ'.2.1 (W.f₂ x a₁) false)
        _ = 1 := by simp_rw [mul_one]; exact hP'.2.1 (W.f₁ x false) false
    · have hxa (a₁ : Bool) : W.f₂ x a₁ = W.f₂ x false := by cases a₁ <;> simp [hx]
      calc ∑ a₁ : Bool, ∑ a₂ : Bool,
              (∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) * (∑ b₂ : Bool, Q (W.f₂ x a₁) false a₂ b₂)
          = ∑ a₂ : Bool, (∑ a₁ : Bool, ∑ b₁ : Bool, P (W.f₁ x a₂) false a₁ b₁) *
              (∑ b₂ : Bool, Q (W.f₂ x false) false a₂ b₂) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a₂ _ ↦ by simp_rw [hxa, ← Finset.sum_mul]
        _ = ∑ a₂ : Bool, 1 * (∑ b₂ : Bool, Q (W.f₂ x false) false a₂ b₂) :=
              Finset.sum_congr rfl fun a₂ _ ↦ congrArg (· * _) (hP'.2.1 (W.f₁ x a₂) false)
        _ = 1 := by simp_rw [one_mul]; exact hQ'.2.1 (W.f₂ x false) false
  · rw [detBoxProduct_marginal_left W hP hQ x y₁ a, detBoxProduct_marginal_left W hP hQ x y₂ a]
  · rw [detBoxProduct_marginal_right W hP hQ x₁ y b, detBoxProduct_marginal_right W hP hQ x₂ y b]

/-- The no-signaling polytope $\mathcal{NS}$ is closed under mixed wirings. -/
theorem boxProduct_mem_noSignalingSet (W : MixedWiring) {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hQ : Q ∈ NoSignalingSet Bool Bool Bool Bool) :
    boxProduct W P Q ∈ NoSignalingSet Bool Bool Bool Bool := by
  rcases exists_convexComb_detBoxProduct_eq W with ⟨ι, _, w, d, hw0, hw1, hbox⟩
  rw [hbox P Q]
  exact (convex_noSignalingSet Bool Bool Bool Bool).sum_mem
    (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ detBoxProduct_mem_noSignalingSet (d i) hP hQ)

private lemma detBoxProduct_add_left (W : DeterministicWiring) (P₁ P₂ Q : BinaryBox) :
    detBoxProduct W (P₁ + P₂) Q = detBoxProduct W P₁ Q + detBoxProduct W P₂ Q := by
  rw [← boxProduct_detWiring, boxProduct_add_left, boxProduct_detWiring, boxProduct_detWiring]

private lemma detBoxProduct_add_right (W : DeterministicWiring) (P Q₁ Q₂ : BinaryBox) :
    detBoxProduct W P (Q₁ + Q₂) = detBoxProduct W P Q₁ + detBoxProduct W P Q₂ := by
  rw [← boxProduct_detWiring, boxProduct_add_right, boxProduct_detWiring, boxProduct_detWiring]

private lemma detBoxProduct_smul_left (W : DeterministicWiring) (c : ℝ) (P Q : BinaryBox) :
    detBoxProduct W (c • P) Q = c • detBoxProduct W P Q := by
  rw [← boxProduct_detWiring, boxProduct_smul_left, boxProduct_detWiring]

private lemma detBoxProduct_smul_right (W : DeterministicWiring) (c : ℝ) (P Q : BinaryBox) :
    detBoxProduct W P (c • Q) = c • detBoxProduct W P Q := by
  rw [← boxProduct_detWiring, boxProduct_smul_right, boxProduct_detWiring]

private lemma bool_noncyclic_unique (f g α β : Bool → Bool)
    (hfg : f false = f true ∨ g false = g true) (a₁ a₂ : Bool) :
    (a₁ = α (f a₂) ∧ a₂ = β (g a₁)) ↔
      (a₁ = (if f false = f true then α (f false) else α (f (β (g false)))) ∧
       a₂ = (if f false = f true then β (g (α (f false))) else β (g false))) := by
  by_cases hf : f false = f true
  · have hfa (z : Bool) : f z = f false := by cases z <;> simp [hf]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hf).elim), ite_eq_left_iff.mpr (fun h ↦ (h hf).elim),
      hfa a₂]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · have hg : g false = g true := hfg.resolve_left hf
    have hgb (z : Bool) : g z = g false := by cases z <;> simp [hg]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hf h).elim), ite_eq_right_iff.mpr (fun h ↦ (hf h).elim),
      hgb a₁]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩

private lemma detBoxProduct_localDetBox (W : DeterministicWiring) (α₁ β₁ α₂ β₂ : Bool → Bool) :
    ∃ α β : Bool → Bool,
      detBoxProduct W (localDetBox α₁ β₁) (localDetBox α₂ β₂) = localDetBox α β := by
  classical
  let a₁Star : Bool → Bool := fun x ↦
    if W.f₁ x false = W.f₁ x true then α₁ (W.f₁ x false) else α₁ (W.f₁ x (α₂ (W.f₂ x false)))
  let a₂Star : Bool → Bool := fun x ↦
    if W.f₁ x false = W.f₁ x true then α₂ (W.f₂ x (α₁ (W.f₁ x false))) else α₂ (W.f₂ x false)
  let b₁Star : Bool → Bool := fun y ↦
    if W.g₁ y false = W.g₁ y true then β₁ (W.g₁ y false) else β₁ (W.g₁ y (β₂ (W.g₂ y false)))
  let b₂Star : Bool → Bool := fun y ↦
    if W.g₁ y false = W.g₁ y true then β₂ (W.g₂ y (β₁ (W.g₁ y false))) else β₂ (W.g₂ y false)
  let α : Bool → Bool := fun x ↦ W.f₃ x (a₁Star x) (a₂Star x)
  let β : Bool → Bool := fun y ↦ W.g₃ y (b₁Star y) (b₂Star y)
  refine ⟨α, β, ?_⟩
  have hA (x a₁ a₂ : Bool) :=
    bool_noncyclic_unique (W.f₁ x) (W.f₂ x) α₁ α₂ (W.noncyclic_left x) a₁ a₂
  have hB (y b₁ b₂ : Bool) :=
    bool_noncyclic_unique (W.g₁ y) (W.g₂ y) β₁ β₂ (W.noncyclic_right y) b₁ b₂
  ext x y a b
  rw [detBoxProduct_apply, localDetBox_apply]
  have hterm (a₁ a₂ b₁ b₂ : Bool) :
      localDetBox α₁ β₁ (W.f₁ x a₂) (W.g₁ y b₂) a₁ b₁ *
          localDetBox α₂ β₂ (W.f₂ x a₁) (W.g₂ y b₁) a₂ b₂ *
          (if a = W.f₃ x a₁ a₂ then 1 else 0) * (if b = W.g₃ y b₁ b₂ then 1 else 0) =
        if (a₁ = a₁Star x ∧ a₂ = a₂Star x) ∧ (b₁ = b₁Star y ∧ b₂ = b₂Star y) then
          if a = α x ∧ b = β y then (1 : ℝ) else 0
        else 0 := by
    simp only [localDetBox_apply]
    by_cases hAB : (a₁ = a₁Star x ∧ a₂ = a₂Star x) ∧ (b₁ = b₁Star y ∧ b₂ = b₂Star y)
    · have hA'' := (hA x a₁ a₂).mpr hAB.1
      have hB'' := (hB y b₁ b₂).mpr hAB.2
      have h1 : a₁ = α₁ (W.f₁ x a₂) ∧ b₁ = β₁ (W.g₁ y b₂) := ⟨hA''.1, hB''.1⟩
      have h2 : a₂ = α₂ (W.f₂ x a₁) ∧ b₂ = β₂ (W.g₂ y b₁) := ⟨hA''.2, hB''.2⟩
      rw [show (if a₁ = α₁ (W.f₁ x a₂) ∧ b₁ = β₁ (W.g₁ y b₂) then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        show (if a₂ = α₂ (W.f₂ x a₁) ∧ b₂ = β₂ (W.g₂ y b₁) then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
        show (if (a₁ = a₁Star x ∧ a₂ = a₂Star x) ∧ (b₁ = b₁Star y ∧ b₂ = b₂Star y) then
            (if a = α x ∧ b = β y then (1 : ℝ) else 0) else 0) =
            (if a = α x ∧ b = β y then (1 : ℝ) else 0) from
          ite_eq_left_iff.mpr (fun h ↦ (h hAB).elim)]
      rw [hAB.1.1, hAB.1.2, hAB.2.1, hAB.2.2]
      dsimp only [α, β]
      by_cases ha : a = W.f₃ x (a₁Star x) (a₂Star x) <;>
        by_cases hb : b = W.g₃ y (b₁Star y) (b₂Star y) <;> simp [ha, hb]
    · rw [show (if (a₁ = a₁Star x ∧ a₂ = a₂Star x) ∧ (b₁ = b₁Star y ∧ b₂ = b₂Star y) then
            (if a = α x ∧ b = β y then (1 : ℝ) else 0) else 0) = 0 from
          ite_eq_right_iff.mpr (fun h ↦ (hAB h).elim)]
      by_cases h1 : a₁ = α₁ (W.f₁ x a₂) ∧ b₁ = β₁ (W.g₁ y b₂)
      · have h2 : ¬ (a₂ = α₂ (W.f₂ x a₁) ∧ b₂ = β₂ (W.g₂ y b₁)) :=
          fun h2 ↦ hAB ⟨(hA x a₁ a₂).mp ⟨h1.1, h2.1⟩, (hB y b₁ b₂).mp ⟨h1.2, h2.2⟩⟩
        rw [show (if a₂ = α₂ (W.f₂ x a₁) ∧ b₂ = β₂ (W.g₂ y b₁) then (1 : ℝ) else 0) = 0 from
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
        simp only [mul_zero, zero_mul]
      · rw [show (if a₁ = α₁ (W.f₁ x a₂) ∧ b₁ = β₁ (W.g₁ y b₂) then (1 : ℝ) else 0) = 0 from
            ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        simp only [zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (a₁Star x) (fun a₁ _ ha₁ ↦ Finset.sum_eq_zero fun a₂ _ ↦
    Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha₁])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (a₂Star x) (fun a₂ _ ha₂ ↦ Finset.sum_eq_zero fun b₁ _ ↦
    Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha₂]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (b₁Star y) (fun b₁ _ hb₁ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by simp [hb₁])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (b₂Star y) (fun b₂ _ hb₂ ↦ by simp [hb₂])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- The local polytope $\mathcal{L}$ is closed under deterministic wirings. -/
theorem detBoxProduct_mem_localCorrelations (W : DeterministicWiring) {P Q : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool)
    (hQ : Q ∈ LocalCorrelations Bool Bool Bool Bool) :
    detBoxProduct W P Q ∈ LocalCorrelations Bool Bool Bool Bool := by
  have hleft (α₂ β₂ : Bool → Bool) :
      detBoxProduct W P (localDetBox α₂ β₂) ∈ LocalCorrelations Bool Bool Bool Bool := by
    have hconv : Convex ℝ {R : BinaryBox |
        detBoxProduct W R (localDetBox α₂ β₂) ∈ LocalCorrelations Bool Bool Bool Bool} := by
      rintro R₁ hR₁ R₂ hR₂ s t hs ht hst
      simp only [Set.mem_ofPred_eq] at hR₁ hR₂ ⊢
      rw [detBoxProduct_add_left, detBoxProduct_smul_left, detBoxProduct_smul_left]
      exact (convex_localCorrelations Bool Bool Bool Bool) hR₁ hR₂ hs ht hst
    rw [mem_localCorrelations_iff] at hP
    refine convexHull_min (fun R hR ↦ ?_) hconv hP
    rcases hR with ⟨α₁, β₁, rfl⟩
    rcases detBoxProduct_localDetBox W α₁ β₁ α₂ β₂ with ⟨α, β, heq⟩
    simp only [Set.mem_ofPred_eq, heq, mem_localCorrelations_iff]
    exact subset_convexHull ℝ _ ⟨α, β, rfl⟩
  have hconvR : Convex ℝ {R : BinaryBox |
      detBoxProduct W P R ∈ LocalCorrelations Bool Bool Bool Bool} := by
    rintro R₁ hR₁ R₂ hR₂ s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hR₁ hR₂ ⊢
    rw [detBoxProduct_add_right, detBoxProduct_smul_right, detBoxProduct_smul_right]
    exact (convex_localCorrelations Bool Bool Bool Bool) hR₁ hR₂ hs ht hst
  rw [mem_localCorrelations_iff] at hQ
  refine convexHull_min (fun R hR ↦ ?_) hconvR hQ
  rcases hR with ⟨α₂, β₂, rfl⟩
  exact hleft α₂ β₂

/-- The local polytope $\mathcal{L}$ is closed under mixed wirings. -/
theorem boxProduct_mem_localCorrelations (W : MixedWiring) {P Q : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool)
    (hQ : Q ∈ LocalCorrelations Bool Bool Bool Bool) :
    boxProduct W P Q ∈ LocalCorrelations Bool Bool Bool Bool := by
  rcases exists_convexComb_detBoxProduct_eq W with ⟨ι, _, w, d, hw0, hw1, hbox⟩
  rw [hbox P Q]
  exact (convex_localCorrelations Bool Bool Bool Bool).sum_mem
    (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ detBoxProduct_mem_localCorrelations (d i) hP hQ)

/-- A set `S : Set BinaryBox` is **closed under wirings** if it lies in $\mathcal{NS}$ and is
closed under `boxProduct W` for every `W : MixedWiring`. -/
def IsClosedUnderWirings (S : Set BinaryBox) : Prop :=
  S ⊆ NoSignalingSet Bool Bool Bool Bool ∧
    ∀ (W : MixedWiring) {P Q : BinaryBox}, P ∈ S → Q ∈ S → boxProduct W P Q ∈ S

theorem isClosedUnderWirings_def (S : Set BinaryBox) :
    IsClosedUnderWirings S =
      (S ⊆ NoSignalingSet Bool Bool Bool Bool ∧
        ∀ (W : MixedWiring) {P Q : BinaryBox}, P ∈ S → Q ∈ S → boxProduct W P Q ∈ S) := by
  rfl

@[simp, grind =] theorem isClosedUnderWirings_iff {S : Set BinaryBox} :
    IsClosedUnderWirings S ↔
      S ⊆ NoSignalingSet Bool Bool Bool Bool ∧
        ∀ (W : MixedWiring) {P Q : BinaryBox}, P ∈ S → Q ∈ S → boxProduct W P Q ∈ S := by
  rfl

/-- $\mathcal{NS}$ is closed under wirings. -/
theorem isClosedUnderWirings_noSignalingSet :
    IsClosedUnderWirings (NoSignalingSet Bool Bool Bool Bool) :=
  ⟨Set.Subset.rfl, fun W _ _ hP hQ ↦ boxProduct_mem_noSignalingSet W hP hQ⟩

/-- $\mathcal{L}$ is closed under wirings. -/
theorem isClosedUnderWirings_localCorrelations :
    IsClosedUnderWirings (LocalCorrelations Bool Bool Bool Bool) :=
  ⟨localCorrelations_subset_noSignalingSet Bool Bool Bool Bool,
    fun W _ _ hP hQ ↦ boxProduct_mem_localCorrelations W hP hQ⟩

end ClosureProperties

section BS09WiringAndOrbits

/-- Canonical Brunner--Skrzypczyk (2009) deterministic wiring: `f₁(x, a₂) = x`,
`f₂(x, a₁) = x ∧ a₁`, `g₁(y, b₂) = y`, `g₂(y, b₁) = y ∧ b₁`, `f₃ = a₁ ⊕ a₂`, `g₃ = b₁ ⊕ b₂`. -/
def bsWiring : DeterministicWiring where
  f₁ x _ := x
  f₂ x a₁ := x && a₁
  g₁ y _ := y
  g₂ y b₁ := y && b₁
  f₃ _ a₁ a₂ := xor a₁ a₂
  g₃ _ b₁ b₂ := xor b₁ b₂
  noncyclic_left _ := Or.inl rfl
  noncyclic_right _ := Or.inl rfl

theorem bsWiring_def :
    bsWiring =
      { f₁ := fun x _ ↦ x
        f₂ := fun x a₁ ↦ x && a₁
        g₁ := fun y _ ↦ y
        g₂ := fun y b₁ ↦ y && b₁
        f₃ := fun _ a₁ a₂ ↦ xor a₁ a₂
        g₃ := fun _ b₁ b₂ ↦ xor b₁ b₂
        noncyclic_left := fun _ ↦ Or.inl rfl
        noncyclic_right := fun _ ↦ Or.inl rfl } := by
  rfl

@[simp] theorem bsWiring_f₁ (x a₂ : Bool) : bsWiring.f₁ x a₂ = x := by rfl

@[simp] theorem bsWiring_f₂ (x a₁ : Bool) : bsWiring.f₂ x a₁ = (x && a₁) := by rfl

@[simp] theorem bsWiring_g₁ (y b₂ : Bool) : bsWiring.g₁ y b₂ = y := by rfl

@[simp] theorem bsWiring_g₂ (y b₁ : Bool) : bsWiring.g₂ y b₁ = (y && b₁) := by rfl

@[simp] theorem bsWiring_f₃ (x a₁ a₂ : Bool) : bsWiring.f₃ x a₁ a₂ = xor a₁ a₂ := by rfl

@[simp] theorem bsWiring_g₃ (y b₁ b₂ : Bool) : bsWiring.g₃ y b₁ b₂ = xor b₁ b₂ := by rfl

/-- Right-associated depth-`k` wiring power of `P` under `W` (`rightPowBox W P 1 = P`). -/
def rightPowBox (W : MixedWiring) (P : BinaryBox) : ℕ → BinaryBox
  | 0 => P
  | 1 => P
  | n + 2 => boxProduct W (rightPowBox W P (n + 1)) P

@[simp] theorem rightPowBox_one (W : MixedWiring) (P : BinaryBox) :
    rightPowBox W P 1 = P := by rfl

@[simp] theorem rightPowBox_succ (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    rightPowBox W P (k + 1) = boxProduct W (rightPowBox W P k) P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

/-- All binary boxes attainable by parenthesized depth-`k` wirings of `k` copies of `P` under
`W`. -/
def orbitDepth (W : MixedWiring) (P : BinaryBox) : ℕ → Set BinaryBox
  | 0 => ∅
  | 1 => {P}
  | k + 2 =>
      ⋃ l ∈ Finset.Icc 1 (k + 1),
        Set.image2 (boxProduct W) (orbitDepth W P l) (orbitDepth W P (k + 2 - l))
termination_by n => n
decreasing_by
  all_goals simp_all only [Finset.mem_Icc]; omega

@[simp] theorem orbitDepth_zero (W : MixedWiring) (P : BinaryBox) :
    orbitDepth W P 0 = ∅ := by rw [orbitDepth.eq_1]

@[simp] theorem orbitDepth_one (W : MixedWiring) (P : BinaryBox) :
    orbitDepth W P 1 = {P} := by rw [orbitDepth.eq_2]

theorem orbitDepth_succ (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    orbitDepth W P (k + 1) =
      ⋃ l ∈ Finset.Icc 1 k,
        Set.image2 (boxProduct W) (orbitDepth W P l) (orbitDepth W P (k + 1 - l)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [orbitDepth.eq_3]

/-- Full wiring orbit `boxOrbit W P := ⋃ k ≥ 1, orbitDepth W P k`. -/
def boxOrbit (W : MixedWiring) (P : BinaryBox) : Set BinaryBox :=
  ⋃ k ≥ 1, orbitDepth W P k

theorem boxOrbit_def (W : MixedWiring) (P : BinaryBox) :
    boxOrbit W P = ⋃ k ≥ 1, orbitDepth W P k := by rfl

@[simp, grind =] theorem mem_boxOrbit_iff {W : MixedWiring} {P Q : BinaryBox} :
    Q ∈ boxOrbit W P ↔ ∃ k ≥ 1, Q ∈ orbitDepth W P k := by
  simp [boxOrbit_def]

/-- Depth-`k` tilted (comb-tree) orbit generated by wiring a single copy of `P` on the left or
right at each step. -/
def tiltedOrbit (W : MixedWiring) (P : BinaryBox) : ℕ → Set BinaryBox
  | 0 => ∅
  | 1 => {P}
  | k + 2 =>
      (boxProduct W P '' tiltedOrbit W P (k + 1)) ∪
        ((fun Q ↦ boxProduct W Q P) '' tiltedOrbit W P (k + 1))

@[simp] theorem tiltedOrbit_zero (W : MixedWiring) (P : BinaryBox) :
    tiltedOrbit W P 0 = ∅ := by rfl

@[simp] theorem tiltedOrbit_one (W : MixedWiring) (P : BinaryBox) :
    tiltedOrbit W P 1 = {P} := by rfl

theorem tiltedOrbit_succ (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    tiltedOrbit W P (k + 1) =
      (boxProduct W P '' tiltedOrbit W P k) ∪
        ((fun Q ↦ boxProduct W Q P) '' tiltedOrbit W P k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

/-- Every tilted orbit is contained in the full depth-`k` orbit. -/
theorem tiltedOrbit_subset_orbitDepth (W : MixedWiring) (P : BinaryBox) (k : ℕ) :
    tiltedOrbit W P k ⊆ orbitDepth W P k := by
  induction k with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [tiltedOrbit_succ W P (by omega), orbitDepth_succ W P (by omega)]
          rintro Q (⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩)
          · refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
              P, (by rw [orbitDepth_one]; exact Set.mem_singleton P), R, ih hR, rfl⟩
          · have h1 : P ∈ orbitDepth W P (m + 1 + 1 - (m + 1)) := by
              rw [show m + 1 + 1 - (m + 1) = 1 from by omega, orbitDepth_one]
              exact Set.mem_singleton P
            exact Set.mem_iUnion₂.mpr ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
              R, ih hR, P, h1, rfl⟩

/-- `rightPowBox W P k` lies in `tiltedOrbit W P k` for `k ≥ 1`. -/
theorem rightPowBox_mem_tiltedOrbit (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    rightPowBox W P k ∈ tiltedOrbit W P k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [rightPowBox_succ W P (by omega), tiltedOrbit_succ W P (by omega)]
          exact Or.inr ⟨rightPowBox W P (m + 1), ih (by omega), rfl⟩

/-- `rightPowBox W P k` lies in `orbitDepth W P k` for `k ≥ 1`. -/
theorem rightPowBox_mem_orbitDepth (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    rightPowBox W P k ∈ orbitDepth W P k :=
  tiltedOrbit_subset_orbitDepth W P k (rightPowBox_mem_tiltedOrbit W P hk)

/-- Every depth-`k` orbit of a no-signaling box remains inside $\mathcal{NS}$. -/
theorem orbitDepth_subset_noSignalingSet (W : MixedWiring) {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (k : ℕ) :
    orbitDepth W P k ⊆ NoSignalingSet Bool Bool Bool Bool := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp
      | succ k =>
          cases k with
          | zero => simpa using hP
          | succ m =>
              rw [orbitDepth_succ W P (by omega)]
              rintro Q hQ
              rcases Set.mem_iUnion₂.mp hQ with ⟨l, hl, A, hA, B, hB, rfl⟩
              rw [Finset.mem_Icc] at hl
              exact boxProduct_mem_noSignalingSet W
                (ih l (by omega) hA) (ih (m + 2 - l) (by omega) hB)

/-- Every full wiring orbit of a no-signaling box remains inside $\mathcal{NS}$. -/
theorem boxOrbit_subset_noSignalingSet (W : MixedWiring) {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    boxOrbit W P ⊆ NoSignalingSet Bool Bool Bool Bool := by
  rintro Q hQ
  rcases mem_boxOrbit_iff.mp hQ with ⟨k, _, hk⟩
  exact orbitDepth_subset_noSignalingSet W hP k hk

/-- Every depth-`k` wiring orbit is finite. -/
theorem finite_orbitDepth (W : MixedWiring) (P : BinaryBox) (k : ℕ) :
    (orbitDepth W P k).Finite := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp
      | succ k =>
          cases k with
          | zero => simp
          | succ m =>
              rw [orbitDepth_succ W P (by omega)]
              refine (Finset.Icc 1 (m + 1)).finite_toSet.biUnion fun l hl ↦ ?_
              rw [Finset.mem_coe, Finset.mem_Icc] at hl
              exact Set.Finite.image2 (boxProduct W)
                (ih l (by omega)) (ih (m + 2 - l) (by omega))

/-- For `k ≥ 1`, `(orbitDepth W P k).ncard ≤ catalan (k - 1)`. -/
theorem ncard_orbitDepth_le_catalan (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    (orbitDepth W P k).ncard ≤ catalan (k - 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases k with
          | zero => simp
          | succ m =>
              rw [orbitDepth_succ W P (by omega)]
              have hunion := Finset.set_ncard_biUnion_le (Finset.Icc 1 (m + 1)) fun l ↦
                Set.image2 (boxProduct W) (orbitDepth W P l) (orbitDepth W P (m + 1 + 1 - l))
              have hterm (l : ℕ) (hl : l ∈ Finset.Icc 1 (m + 1)) :
                  (Set.image2 (boxProduct W) (orbitDepth W P l)
                      (orbitDepth W P (m + 1 + 1 - l))).ncard ≤
                    catalan (l - 1) * catalan (m + 1 - l) := by
                rw [Finset.mem_Icc] at hl
                have hfin := (finite_orbitDepth W P l).prod
                  (finite_orbitDepth W P (m + 1 + 1 - l))
                rw [← Set.image_uncurry_prod]
                refine le_trans (Set.ncard_image_le hfin) ?_
                rw [Set.ncard_prod]
                have h2 := ih (m + 1 + 1 - l) (by omega) (by omega)
                rw [show m + 1 + 1 - l - 1 = m + 1 - l from by omega] at h2
                exact Nat.mul_le_mul (ih l (by omega) hl.1) h2
              have hcat :
                  ∑ l ∈ Finset.Icc 1 (m + 1), catalan (l - 1) * catalan (m + 1 - l) =
                    catalan (m + 1) := by
                rw [catalan_succ m]; symm
                refine Finset.sum_bij (fun i _ ↦ (i : ℕ) + 1)
                  (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (by omega))
                  (fun l hl ↦ ⟨⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩,
                    Finset.mem_univ _, by dsimp; rw [Finset.mem_Icc] at hl; omega⟩)
                  (fun i _ ↦ by
                    rw [show (i : ℕ) + 1 - 1 = (i : ℕ) from by omega,
                      show m + 1 - ((i : ℕ) + 1) = m - (i : ℕ) from by omega])
              exact hunion.trans ((Finset.sum_le_sum hterm).trans hcat.le)

/-- Every depth-`k` tilted orbit is finite. -/
theorem finite_tiltedOrbit (W : MixedWiring) (P : BinaryBox) (k : ℕ) :
    (tiltedOrbit W P k).Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [tiltedOrbit_succ W P (by omega)]
          exact (ih.image _).union (ih.image _)

/-- For `k ≥ 1`, `(tiltedOrbit W P k).ncard ≤ 2 ^ (k - 1)`. -/
theorem ncard_tiltedOrbit_le_two_pow (W : MixedWiring) (P : BinaryBox) {k : ℕ} (hk : 1 ≤ k) :
    (tiltedOrbit W P k).ncard ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [tiltedOrbit_succ W P (by omega)]
          have hfin := finite_tiltedOrbit W P (m + 1)
          have hle1 := Set.ncard_image_le (f := boxProduct W P) hfin
          have hle2 := Set.ncard_image_le (f := fun Q ↦ boxProduct W Q P) hfin
          have ih' := ih (by omega)
          calc (boxProduct W P '' tiltedOrbit W P (m + 1) ∪
                  (fun Q ↦ boxProduct W Q P) '' tiltedOrbit W P (m + 1)).ncard
              ≤ (boxProduct W P '' tiltedOrbit W P (m + 1)).ncard +
                  ((fun Q ↦ boxProduct W Q P) '' tiltedOrbit W P (m + 1)).ncard :=
                Set.ncard_union_le _ _
            _ ≤ (tiltedOrbit W P (m + 1)).ncard + (tiltedOrbit W P (m + 1)).ncard :=
                Nat.add_le_add hle1 hle2
            _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih' ih'
            _ = 2 ^ (m + 1) := by ring

/-- **Dyck paths orbit conjecture** for Brunner--Skrzypczyk wirings: for every box `P` in the
upper CHSH triangle inside $\mathrm{Conv}\{\mathrm{PR}, \mathrm{SR}, \mathrm{I}\}$ with
`CHSH(P) ≥ 3 / 4` and any `k ≥ 2` whose `(k - 1)`-orbit under `bsWiring` distills the
`CHSH` value, the maximum `CHSH` value over `orbitDepth (toMixedWiring bsWiring) P k` is
achieved by the right-associated product `rightPowBox (toMixedWiring bsWiring) P k`. -/
def dyckPathsOrbitConjecture : Prop :=
  ∀ P : BinaryBox,
    P ∈ convexHull ℝ ({prBox, sharedRandBox, fullyMixedBox} : Set BinaryBox) →
    (3 / 4 : ℝ) ≤ chshWinProb P →
    ∀ k : ℕ, 2 ≤ k →
    (∃ R ∈ orbitDepth (toMixedWiring bsWiring) P (k - 1), chshWinProb P ≤ chshWinProb R) →
    ∀ Q ∈ orbitDepth (toMixedWiring bsWiring) P k,
      chshWinProb Q ≤ chshWinProb (rightPowBox (toMixedWiring bsWiring) P k)

theorem dyckPathsOrbitConjecture_def :
    dyckPathsOrbitConjecture =
      (∀ P : BinaryBox,
        P ∈ convexHull ℝ ({prBox, sharedRandBox, fullyMixedBox} : Set BinaryBox) →
        (3 / 4 : ℝ) ≤ chshWinProb P →
        ∀ k : ℕ, 2 ≤ k →
        (∃ R ∈ orbitDepth (toMixedWiring bsWiring) P (k - 1), chshWinProb P ≤ chshWinProb R) →
        ∀ Q ∈ orbitDepth (toMixedWiring bsWiring) P k,
          chshWinProb Q ≤ chshWinProb (rightPowBox (toMixedWiring bsWiring) P k)) := by
  rfl

@[grind =] theorem dyckPathsOrbitConjecture_iff :
    dyckPathsOrbitConjecture ↔
      ∀ P : BinaryBox,
        P ∈ convexHull ℝ ({prBox, sharedRandBox, fullyMixedBox} : Set BinaryBox) →
        (3 / 4 : ℝ) ≤ chshWinProb P →
        ∀ k : ℕ, 2 ≤ k →
        (∃ R ∈ orbitDepth (toMixedWiring bsWiring) P (k - 1), chshWinProb P ≤ chshWinProb R) →
        ∀ Q ∈ orbitDepth (toMixedWiring bsWiring) P k,
          chshWinProb Q ≤ chshWinProb (rightPowBox (toMixedWiring bsWiring) P k) := by
  rfl

end BS09WiringAndOrbits

end CommunicationComplexity

end
