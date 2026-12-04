/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Mathlib.Computability.RE

import Mathlib.Computability.Halting
import Mathlib.Data.List.GetD
import TauCeti.Computability.Primrec.List

/-!
# Computable Trees with Only Computable Paths and Isolated Path Listings

This module develops computable binary trees with no dead ends whose infinite paths are all
computable (*PAC trees*), their isolated paths, guided path selection on Cantor space, density
of isolated paths in PAC trees, and the Goncharov–Nurtazin–Millar–Hirschfeldt construction of a
nonempty PAC tree whose isolated paths admit no computable listing.

## Main declarations

- `PaperLib.Computability.HasNoDeadEnds`, `PaperLib.Computability.IsPACTree`,
  `PaperLib.Computability.IsIsolatedPath`, `PaperLib.Computability.isolatedPaths`,
  `PaperLib.Computability.IsComputableListing`,
  `PaperLib.Computability.HasComputableListing`: core definitions and `_def`/`_iff` APIs.
- `PaperLib.Computability.isIsolatedPath_iff_exists_unique_ext`,
  `PaperLib.Computability.IsBinaryTree.hasNoDeadEnds_isIsolatedPath_iff_no_splitting_above`,
  `PaperLib.Computability.countable_isolatedPaths`: characterizations and countability of isolated
  paths.
- `PaperLib.Computability.guidedPathStep`, `PaperLib.Computability.guidedNode`,
  `PaperLib.Computability.guidedPath`, `PaperLib.Computability.guidedNodeOfBits`,
  `PaperLib.Computability.computable_guidedNodeOfBits`,
  `PaperLib.Computability.guidedNodeOfBits_eq_guidedNode`,
  `PaperLib.Computability.continuous_guidedPath`,
  `PaperLib.Computability.IsPACTree.guidedPath_mem_isolatedPaths_of_not_computable`,
  `PaperLib.Computability.IsPACTree.exists_isolatedPath_mem_wordCylinder`,
  `PaperLib.Computability.IsPACTree.dense_isolatedPaths`: guided path selection and density of
  isolated paths in PAC trees.
- `PaperLib.Computability.exists_isPACTree_not_hasComputableListing`,
  `PaperLib.Computability.exists_isPACTree_hasComputableListing`,
  `PaperLib.Computability.exists_not_isPACTree`: the Goncharov–Nurtazin–Millar–Hirschfeldt
  theorem and separation witnesses.

## References

- C. G. Jockusch Jr. and R. I. Soare, *$\Pi^0_1$ classes and degrees of theories*,
  Transactions of the American Mathematical Society **173** (1972), 33–56,
  doi:10.1090/s0002-9947-1972-0316227-0.
- S. S. Goncharov and A. T. Nurtazin, *Constructive models of complete solvable theories*,
  Algebra and Logic **12** (1973), 67–77, doi:10.1007/bf02219289.
- C. J. Ash and J. F. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Elsevier, 2000, doi:10.1016/s0049-237x(00)x8001-9.
- D. R. Hirschfeldt, *Slicing the Truth*, World Scientific, 2014, doi:10.1142/9208.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Trees without dead ends, PAC trees, isolated paths, and computable listings -/

section BasicDefs

/-- A set of finite binary words `T` has no dead ends if every node `σ ∈ T` has at least one
immediate child `σ ++ [false] ∈ T` or `σ ++ [true] ∈ T`. -/
def HasNoDeadEnds (T : Set (List Bool)) : Prop :=
  ∀ σ ∈ T, σ ++ [false] ∈ T ∨ σ ++ [true] ∈ T

/-- Definitional equality for `HasNoDeadEnds`. -/
theorem hasNoDeadEnds_def (T : Set (List Bool)) :
    HasNoDeadEnds T = ∀ σ ∈ T, σ ++ [false] ∈ T ∨ σ ++ [true] ∈ T := by rfl

/-- Unfolding equivalence for `HasNoDeadEnds`. -/
@[grind =]
theorem hasNoDeadEnds_iff {T : Set (List Bool)} :
    HasNoDeadEnds T ↔ ∀ σ ∈ T, σ ++ [false] ∈ T ∨ σ ++ [true] ∈ T := Iff.rfl

/-- A set of finite binary words `T` is a *PAC tree* if it is a computable binary tree with no
dead ends in which every infinite path is computable. -/
def IsPACTree (T : Set (List Bool)) : Prop :=
  IsBinaryTree T ∧ ComputablePred (· ∈ T) ∧ HasNoDeadEnds T ∧
    ∀ p ∈ infinitePaths T, Computable p

/-- Definitional equality for `IsPACTree`. -/
theorem isPACTree_def (T : Set (List Bool)) :
    IsPACTree T =
      (IsBinaryTree T ∧ ComputablePred (· ∈ T) ∧ HasNoDeadEnds T ∧
        ∀ p ∈ infinitePaths T, Computable p) := by rfl

/-- Unfolding equivalence for `IsPACTree`. -/
@[grind =]
theorem isPACTree_iff {T : Set (List Bool)} :
    IsPACTree T ↔
      IsBinaryTree T ∧ ComputablePred (· ∈ T) ∧ HasNoDeadEnds T ∧
        ∀ p ∈ infinitePaths T, Computable p := Iff.rfl

/-- An infinite path `p` through `T` is *isolated* if some finite prefix of `p` distinguishes it
from every other infinite path through `T`. -/
def IsIsolatedPath (T : Set (List Bool)) (p : ℕ → Bool) : Prop :=
  p ∈ infinitePaths T ∧ ∃ n : ℕ, ∀ q ∈ infinitePaths T, prefixWord q n = prefixWord p n → q = p

/-- Definitional equality for `IsIsolatedPath`. -/
theorem isIsolatedPath_def (T : Set (List Bool)) (p : ℕ → Bool) :
    IsIsolatedPath T p =
      (p ∈ infinitePaths T ∧
        ∃ n : ℕ, ∀ q ∈ infinitePaths T, prefixWord q n = prefixWord p n → q = p) := by rfl

/-- Unfolding equivalence for `IsIsolatedPath`. -/
@[grind =]
theorem isIsolatedPath_iff {T : Set (List Bool)} {p : ℕ → Bool} :
    IsIsolatedPath T p ↔
      p ∈ infinitePaths T ∧
        ∃ n : ℕ, ∀ q ∈ infinitePaths T, prefixWord q n = prefixWord p n → q = p := Iff.rfl

/-- The set of all isolated infinite paths through `T`. -/
def isolatedPaths (T : Set (List Bool)) : Set (ℕ → Bool) := {p | IsIsolatedPath T p}

/-- Definitional equality for `isolatedPaths`. -/
theorem isolatedPaths_def (T : Set (List Bool)) :
    isolatedPaths T = {p | IsIsolatedPath T p} := by rfl

/-- Membership characterization for `isolatedPaths T`. -/
@[simp, grind =]
theorem mem_isolatedPaths_iff {T : Set (List Bool)} {p : ℕ → Bool} :
    p ∈ isolatedPaths T ↔ IsIsolatedPath T p := Iff.rfl

/-- Every isolated path through `T` is an infinite path through `T`. -/
theorem isolatedPaths_subset_infinitePaths (T : Set (List Bool)) :
    isolatedPaths T ⊆ infinitePaths T := fun _ hp ↦ hp.1

/-- A function `g : ℕ → ℕ → Bool` is a *computable listing* of `S : Set (ℕ → Bool)` if `g` is
computable in two variables and its range equals `S`. -/
def IsComputableListing (S : Set (ℕ → Bool)) (g : ℕ → ℕ → Bool) : Prop :=
  Computable₂ g ∧ Set.range g = S

/-- Definitional equality for `IsComputableListing`. -/
theorem isComputableListing_def (S : Set (ℕ → Bool)) (g : ℕ → ℕ → Bool) :
    IsComputableListing S g = (Computable₂ g ∧ Set.range g = S) := by rfl

/-- Unfolding equivalence for `IsComputableListing`. -/
@[grind =]
theorem isComputableListing_iff {S : Set (ℕ → Bool)} {g : ℕ → ℕ → Bool} :
    IsComputableListing S g ↔ Computable₂ g ∧ Set.range g = S := Iff.rfl

/-- A set `S : Set (ℕ → Bool)` *has a computable listing* if there exists a computable two-variable
function `g : ℕ → ℕ → Bool` whose range is `S`. -/
def HasComputableListing (S : Set (ℕ → Bool)) : Prop :=
  ∃ g : ℕ → ℕ → Bool, IsComputableListing S g

/-- Definitional equality for `HasComputableListing`. -/
theorem hasComputableListing_def (S : Set (ℕ → Bool)) :
    HasComputableListing S = ∃ g : ℕ → ℕ → Bool, IsComputableListing S g := by rfl

/-- Unfolding equivalence for `HasComputableListing`. -/
@[grind =]
theorem hasComputableListing_iff {S : Set (ℕ → Bool)} :
    HasComputableListing S ↔ ∃ g : ℕ → ℕ → Bool, IsComputableListing S g := Iff.rfl

/-- Bridge characterizing membership in `infinitePaths T` via `prefixWord`. -/
theorem mem_infinitePaths_iff_prefixWord {T : Set (List Bool)} {p : ℕ → Bool} :
    p ∈ infinitePaths T ↔ ∀ n : ℕ, prefixWord p n ∈ T := by
  simp only [mem_infinitePaths_iff, prefixWord_def]

/-- A path `p ∈ infinitePaths T` is isolated if and only if some node `σ ∈ T` with
`p ∈ PiNat.wordCylinder σ` has `p` as its unique extension in `infinitePaths T`. -/
theorem isIsolatedPath_iff_exists_unique_ext {T : Set (List Bool)} {p : ℕ → Bool} :
    IsIsolatedPath T p ↔
      p ∈ infinitePaths T ∧
        ∃ σ ∈ T, p ∈ PiNat.wordCylinder σ ∧
          ∀ q ∈ infinitePaths T, q ∈ PiNat.wordCylinder σ → q = p := by
  refine ⟨fun ⟨hp, n, hn⟩ ↦ ⟨hp, prefixWord p n, mem_infinitePaths_iff_prefixWord.mp hp n,
      by simp, fun q hq hqσ ↦ hn q hq (by simpa [mem_wordCylinder_iff_prefixWord] using hqσ)⟩,
    fun ⟨hp, σ, _, hpσ, huniq⟩ ↦ ⟨hp, σ.length, fun q hq hqp ↦ huniq q hq ?_⟩⟩
  rw [mem_wordCylinder_iff_prefixWord, hqp]; exact mem_wordCylinder_iff_prefixWord.mp hpσ

/-- For every `T : Set (List Bool)`, the set of isolated paths `isolatedPaths T` is countable. -/
theorem countable_isolatedPaths (T : Set (List Bool)) : (isolatedPaths T).Countable := by
  classical
  refine Set.countable_coe_iff.mp
    (Function.Injective.countable (f := fun p : isolatedPaths T ↦ prefixWord p.1 (Nat.find p.2.2))
      fun ⟨p, hp⟩ ⟨q, hq⟩ hEq ↦ Subtype.ext ?_)
  have hlen : Nat.find hp.2 = Nat.find hq.2 := by simpa using congr_arg List.length hEq
  have hEq' : prefixWord q (Nat.find hq.2) = prefixWord p (Nat.find hp.2) := hEq.symm
  rw [← hlen] at hEq'; exact (Nat.find_spec hp.2 q hq.1 hEq').symm

end BasicDefs

/-! ### Guided path selection and density of isolated paths -/

section GuidedPath

/-- One step of the guided path-selection process through `T` using guidance stream `X`.
At state `(τ, k)`, if `τ` splits in `T` it follows bit `X k` and increments `k`; otherwise it
takes `false` if `τ ++ [false] ∈ T`, and `true` otherwise, leaving `k` unchanged. -/
noncomputable def guidedPathStep (T : Set (List Bool)) (X : ℕ → Bool) :
    List Bool × ℕ → List Bool × ℕ :=
  let _ := Classical.decPred (· ∈ T)
  fun s ↦
    if s.1 ++ [false] ∈ T ∧ s.1 ++ [true] ∈ T then (s.1 ++ [X s.2], s.2 + 1)
    else if s.1 ++ [false] ∈ T then (s.1 ++ [false], s.2)
    else (s.1 ++ [true], s.2)

/-- Definitional equality for `guidedPathStep`. -/
theorem guidedPathStep_def (T : Set (List Bool)) (X : ℕ → Bool) (s : List Bool × ℕ) :
    guidedPathStep T X s =
      let _ := Classical.decPred (· ∈ T)
      if s.1 ++ [false] ∈ T ∧ s.1 ++ [true] ∈ T then (s.1 ++ [X s.2], s.2 + 1)
      else if s.1 ++ [false] ∈ T then (s.1 ++ [false], s.2)
      else (s.1 ++ [true], s.2) := by rfl

/-- The `m`-th node reached by `guidedPathStep T X` starting from `(σ, 0)`. -/
noncomputable def guidedNode (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) (m : ℕ) :
    List Bool := ((guidedPathStep T X)^[m] (σ, 0)).1

/-- Definitional equality for `guidedNode`. -/
theorem guidedNode_def (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) (m : ℕ) :
    guidedNode T σ X m = ((guidedPathStep T X)^[m] (σ, 0)).1 := by rfl

/-- The infinite binary sequence determined by `guidedNode T σ X`. -/
noncomputable def guidedPath (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) (n : ℕ) : Bool :=
  (guidedNode T σ X (n + 1)).getD n false

/-- Definitional equality for `guidedPath`. -/
theorem guidedPath_def (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) (n : ℕ) :
    guidedPath T σ X n = (guidedNode T σ X (n + 1)).getD n false := by rfl

/-- Effective finite-prefix counterpart of `guidedNode`: given a Boolean decider `decT` for `T`,
starting node `σ`, and a finite list `w` of guidance bits, performs `w.length` guided steps
consuming bits of `w` at splitting nodes. -/
def guidedNodeOfBits (decT : List Bool → Bool) (σ : List Bool) (w : List Bool) : List Bool :=
  let step : List Bool × ℕ → List Bool × ℕ := fun s ↦
    if decT (s.1 ++ [false]) && decT (s.1 ++ [true]) then (s.1 ++ [w.getD s.2 false], s.2 + 1)
    else if decT (s.1 ++ [false]) then (s.1 ++ [false], s.2)
    else (s.1 ++ [true], s.2)
  (step^[w.length] (σ, 0)).1

/-- Definitional equality for `guidedNodeOfBits`. -/
theorem guidedNodeOfBits_def (decT : List Bool → Bool) (σ : List Bool) (w : List Bool) :
    guidedNodeOfBits decT σ w =
      ((fun s : List Bool × ℕ ↦
        if decT (s.1 ++ [false]) && decT (s.1 ++ [true]) then (s.1 ++ [w.getD s.2 false], s.2 + 1)
        else if decT (s.1 ++ [false]) then (s.1 ++ [false], s.2)
        else (s.1 ++ [true], s.2))^[w.length] (σ, 0)).1 := by rfl

private lemma guidedPathStep_props (T : Set (List Bool)) (X : ℕ → Bool) (s : List Bool × ℕ) :
    (∃ b, (guidedPathStep T X s).1 = s.1 ++ [b]) ∧ (guidedPathStep T X s).2 ≤ s.2 + 1 := by
  classical
  rw [guidedPathStep_def]; dsimp only; split_ifs <;> exact ⟨⟨_, rfl⟩, by omega⟩

private lemma guidedNode_props (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) :
    (∀ m, ((guidedPathStep T X)^[m] (σ, 0)).2 ≤ m) ∧
      (∀ m, (guidedNode T σ X m).length = σ.length + m) ∧
      (∀ {m₁ m₂}, m₁ ≤ m₂ → guidedNode T σ X m₁ <+: guidedNode T σ X m₂) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun {m₁ m₂} h ↦ ?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']; exact (guidedPathStep_props T X _).2.trans (by omega)
  · induction m with
    | zero => rfl
    | succ m ih =>
      obtain ⟨b, hb⟩ := (guidedPathStep_props T X ((guidedPathStep T X)^[m] (σ, 0))).1
      rw [guidedNode_def, Function.iterate_succ_apply', hb, List.length_append,
        List.length_singleton, ← guidedNode_def, ih]; omega
  · induction m₂, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ k _ ih =>
      obtain ⟨b, hb⟩ := (guidedPathStep_props T X ((guidedPathStep T X)^[k] (σ, 0))).1
      exact ih.trans (by
        rw [guidedNode_def, guidedNode_def, Function.iterate_succ_apply', hb]
        exact List.prefix_append _ _)

private lemma prefixWord_guidedPath_add (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool)
    (m : ℕ) : prefixWord (guidedPath T σ X) (σ.length + m) = guidedNode T σ X m := by
  have ⟨_, hlen, hpref⟩ := guidedNode_props T σ X
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  have hi : i < σ.length + m := by simpa using hi₁
  have hlt1 : i < (guidedNode T σ X (i + 1)).length := by rw [hlen]; omega
  rw [getElem_prefixWord, guidedPath_def, List.getD_eq_getElem _ _ hlt1]
  rcases le_or_gt (i + 1) m with hle | hgt
  · exact (hpref hle).getElem hlt1
  · exact ((hpref hgt.le).getElem (by rw [hlen]; omega)).symm

/-- Below `σ.length`, `guidedPath T σ X` agrees with the starting word `σ`. -/
theorem guidedPath_prefix (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool)
    {n : ℕ} (hn : n < σ.length) : guidedPath T σ X n = σ[n] := by
  have ⟨_, hlen, hpref⟩ := guidedNode_props T σ X
  rw [guidedPath_def, List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact ((hpref (Nat.zero_le (n + 1))).getElem hn).symm

/-- `guidedPath T σ X` always lies in the word cylinder of `σ`. -/
theorem guidedPath_mem_wordCylinder (T : Set (List Bool)) (σ : List Bool) (X : ℕ → Bool) :
    guidedPath T σ X ∈ PiNat.wordCylinder σ :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hn ↦ guidedPath_prefix T σ X hn

/-- If `T` is a binary tree with no dead ends and `σ ∈ T`, then `guidedPath T σ X` is an infinite
path through `T`. -/
theorem guidedPath_mem_infinitePaths {T : Set (List Bool)} (hT : IsBinaryTree T)
    (hnd : HasNoDeadEnds T) {σ : List Bool} (hσ : σ ∈ T) (X : ℕ → Bool) :
    guidedPath T σ X ∈ infinitePaths T := by
  have hmem : ∀ m, guidedNode T σ X m ∈ T := fun m ↦ by
    induction m with
    | zero => exact hσ
    | succ m ih =>
      classical
      rw [guidedNode_def, Function.iterate_succ_apply', guidedPathStep_def]
      split_ifs with h1 h2
      · cases X _ <;> [exact h1.1; exact h1.2]
      · exact h2
      · exact (hnd _ ih).resolve_left h2
  exact mem_infinitePaths_iff_prefixWord.mpr fun n ↦
    isBinaryTree_iff.mp hT (by
      rw [← prefixWord_guidedPath_add T σ X n]; exact prefixWord_isPrefix_iff.mpr (by omega))
      (hmem n)

/-- In a binary tree `T` with no dead ends, an infinite path `p ∈ infinitePaths T` is isolated if
and only if `p` eventually stops passing through splitting nodes of `T`. -/
theorem IsBinaryTree.hasNoDeadEnds_isIsolatedPath_iff_no_splitting_above {T : Set (List Bool)}
    (hT : IsBinaryTree T) (hnd : HasNoDeadEnds T) {p : ℕ → Bool} :
    p ∈ isolatedPaths T ↔
      p ∈ infinitePaths T ∧
        ∃ n : ℕ, ∀ m ≥ n, ¬ (prefixWord p m ++ [false] ∈ T ∧ prefixWord p m ++ [true] ∈ T) := by
  rw [mem_isolatedPaths_iff, isIsolatedPath_iff]
  refine ⟨fun ⟨hp, n, hn⟩ ↦ ⟨hp, n, fun m hm ⟨hf, ht⟩ ↦ ?_⟩, fun ⟨hp, n, hn⟩ ↦ ⟨hp, n, ?_⟩⟩
  · have hother : prefixWord p m ++ [!p m] ∈ T := by cases p m <;> [exact ht; exact hf]
    let q := guidedPath T (prefixWord p m ++ [!p m]) (fun _ ↦ false)
    have hq_cyl := guidedPath_mem_wordCylinder T (prefixWord p m ++ [!p m]) (fun _ ↦ false)
    have hqp_n : prefixWord q n = prefixWord p n := by
      have h2 := congr_arg (List.take m) (mem_wordCylinder_iff_prefixWord.mp hq_cyl)
      rw [List.length_append, List.length_singleton, length_prefixWord,
        take_prefixWord q (Nat.le_succ m), List.take_left' (length_prefixWord p m)] at h2
      rw [← take_prefixWord q hm, h2, take_prefixWord p hm]
    have hqm : q m = !p m := by simpa using PiNat.mem_wordCylinder_iff.mp hq_cyl m (by simp)
    rw [hn q (guidedPath_mem_infinitePaths hT hnd hother _) hqp_n] at hqm
    cases hpm : p m <;> simp [hpm] at hqm
  · intro q hq hqp; ext k; by_contra hne
    have hex : ∃ m : ℕ, q m ≠ p m := ⟨k, hne⟩
    classical
    let m := Nat.find hex
    have hm_ge : n ≤ m := by
      by_contra hlt
      have h1 := congr_arg (fun l : List Bool ↦ l.getD m false) hqp
      rw [getD_prefixWord q (not_le.mp hlt), getD_prefixWord p (not_le.mp hlt)] at h1
      exact Nat.find_spec hex h1
    have hpref : prefixWord q m = prefixWord p m :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        rw [getElem_prefixWord, getElem_prefixWord]
        exact not_not.mp (Nat.find_min hex (show i < m by simpa using hi₁))
    have hp_m : prefixWord p m ++ [p m] ∈ T :=
      prefixWord_succ p m ▸ mem_infinitePaths_iff_prefixWord.mp hp (m + 1)
    have hq_m : prefixWord p m ++ [q m] ∈ T :=
      hpref ▸ prefixWord_succ q m ▸ mem_infinitePaths_iff_prefixWord.mp hq (m + 1)
    have hm_ne : q m ≠ p m := Nat.find_spec hex
    apply hn m hm_ge; cases hpm : p m <;> cases hqm : q m <;> simp_all

/-- If `p ∈ infinitePaths T` is the unique infinite path through `T` extending `σ`, then
`guidedPath T σ X = p` for every guidance stream `X`. -/
theorem guidedPath_eq_of_unique_ext {T : Set (List Bool)} (hT : IsBinaryTree T)
    (hnd : HasNoDeadEnds T) {σ : List Bool} (hσ : σ ∈ T) {p : ℕ → Bool}
    (huniq : ∀ q ∈ infinitePaths T, q ∈ PiNat.wordCylinder σ → q = p) (X : ℕ → Bool) :
    guidedPath T σ X = p :=
  huniq _ (guidedPath_mem_infinitePaths hT hnd hσ X) (guidedPath_mem_wordCylinder T σ X)

/-- The `n`-th bit of `guidedPath T σ X` depends only on `prefixWord X (n + 1)`. -/
theorem guidedPath_eq_of_prefixWord_eq (T : Set (List Bool)) (σ : List Bool) {X Y : ℕ → Bool}
    {n : ℕ} (hXY : prefixWord X (n + 1) = prefixWord Y (n + 1)) :
    guidedPath T σ X n = guidedPath T σ Y n := by
  have hiter : ∀ k ≤ n + 1, (guidedPathStep T X)^[k] (σ, 0) = (guidedPathStep T Y)^[k] (σ, 0) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      have hidx := Nat.lt_of_le_of_lt ((guidedNode_props T σ Y).1 k) hk
      have hbit : X ((guidedPathStep T Y)^[k] (σ, 0)).2 =
          Y ((guidedPathStep T Y)^[k] (σ, 0)).2 := by
        have h := congr_arg
          (fun l : List Bool ↦ l.getD ((guidedPathStep T Y)^[k] (σ, 0)).2 false) hXY
        rwa [getD_prefixWord X hidx, getD_prefixWord Y hidx] at h
      classical
      rw [guidedPathStep_def, guidedPathStep_def, hbit]
  rw [guidedPath_def, guidedPath_def, guidedNode_def, guidedNode_def, hiter (n + 1) le_rfl]

/-- The guided path map `X ↦ guidedPath T σ X` is continuous on Cantor space `ℕ → Bool`. -/
theorem continuous_guidedPath (T : Set (List Bool)) (σ : List Bool) :
    Continuous (fun X : ℕ → Bool ↦ guidedPath T σ X) := by
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun X ↦ ?_
  rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
  filter_upwards [(PiNat.isOpen_wordCylinder (prefixWord X (n + 1))).mem_nhds (by simp)] with Y hY
  exact guidedPath_eq_of_prefixWord_eq T σ (by simpa [mem_wordCylinder_iff_prefixWord] using hY)

/-- When `decT` decides membership in `T` and `prefixWord X m = w`, the effective finite-prefix
computation `guidedNodeOfBits decT σ w` agrees with `guidedNode T σ X m`. -/
theorem guidedNodeOfBits_eq_guidedNode {T : Set (List Bool)} {decT : List Bool → Bool}
    (hdec : ∀ τ : List Bool, decT τ = true ↔ τ ∈ T) (σ : List Bool) (X : ℕ → Bool)
    {w : List Bool} {m : ℕ} (hw : prefixWord X m = w) :
    guidedNodeOfBits decT σ w = guidedNode T σ X m := by
  let stepB : List Bool × ℕ → List Bool × ℕ := fun s ↦
    if decT (s.1 ++ [false]) && decT (s.1 ++ [true]) then (s.1 ++ [w.getD s.2 false], s.2 + 1)
    else if decT (s.1 ++ [false]) then (s.1 ++ [false], s.2)
    else (s.1 ++ [true], s.2)
  have hiter : ∀ k ≤ m, stepB^[k] (σ, 0) = (guidedPathStep T X)^[k] (σ, 0) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      have hidx := Nat.lt_of_le_of_lt ((guidedNode_props T σ X).1 k) hk
      have hbit : w.getD ((guidedPathStep T X)^[k] (σ, 0)).2 false =
          X ((guidedPathStep T X)^[k] (σ, 0)).2 := by rw [← hw, getD_prefixWord _ hidx]
      classical
      dsimp only [stepB]; rw [guidedPathStep_def, hbit]
      by_cases hf : ((guidedPathStep T X)^[k] (σ, 0)).1 ++ [false] ∈ T <;>
        by_cases ht : ((guidedPathStep T X)^[k] (σ, 0)).1 ++ [true] ∈ T <;>
        simp [hf, ht, hdec]
  rw [guidedNodeOfBits_def, guidedNode_def, show w.length = m by rw [← hw, length_prefixWord]]
  exact congr_arg Prod.fst (hiter m le_rfl)

/-- If `decT` is computable, then `guidedNodeOfBits decT` is computable in `(σ, w)`. -/
theorem computable_guidedNodeOfBits {decT : List Bool → Bool} (hdec : Computable decT) :
    Computable₂ (guidedNodeOfBits decT) := by
  have hcur : Computable fun r : (List Bool × List Bool) × (ℕ × (List Bool × ℕ)) ↦ r.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hidx : Computable fun r : (List Bool × List Bool) × (ℕ × (List Bool × ℕ)) ↦ r.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hdf := hdec.comp (Computable.list_concat.comp hcur (Computable.const false))
  have hdt := hdec.comp (Computable.list_concat.comp hcur (Computable.const true))
  have hbit := (Primrec.list_getD false).to_comp.comp (Computable.snd.comp Computable.fst) hidx
  have hstep : Computable₂ fun (p : List Bool × List Bool) (q : ℕ × (List Bool × ℕ)) ↦
      if decT (q.2.1 ++ [false]) && decT (q.2.1 ++ [true]) then
        (q.2.1 ++ [p.2.getD q.2.2 false], q.2.2 + 1)
      else if decT (q.2.1 ++ [false]) then (q.2.1 ++ [false], q.2.2)
      else (q.2.1 ++ [true], q.2.2) := Computable₂.mk <|
    (Computable.cond (Primrec.and.to_comp.comp hdf hdt)
      ((Computable.list_concat.comp hcur hbit).pair (Computable.succ.comp hidx))
      (Computable.cond hdf
        ((Computable.list_concat.comp hcur (Computable.const false)).pair hidx)
        ((Computable.list_concat.comp hcur (Computable.const true)).pair hidx))).of_eq fun r ↦ by
      cases decT (r.2.2.1 ++ [false]) <;> cases decT (r.2.2.1 ++ [true]) <;> rfl
  refine Computable₂.mk <| (Computable.fst.comp (Computable.nat_rec
    (Computable.list_length.comp Computable.snd)
    (Computable.fst.pair (Computable.const 0)) hstep)).of_eq fun ⟨σ, w⟩ ↦ ?_
  rw [guidedNodeOfBits_def]; congr 1
  generalize w.length = m
  induction m with
  | zero => rfl
  | succ m ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', ← ih]

/-- If `T` is a PAC tree, `σ ∈ T`, and `X : ℕ → Bool` is not computable, then `guidedPath T σ X`
is an isolated path of `T`. -/
theorem IsPACTree.guidedPath_mem_isolatedPaths_of_not_computable {T : Set (List Bool)}
    (hT : IsPACTree T) {σ : List Bool} (hσ : σ ∈ T) {X : ℕ → Bool} (hX : ¬ Computable X) :
    guidedPath T σ X ∈ isolatedPaths T := by
  obtain ⟨hbin, hcompT, hnd, hall⟩ := hT
  have hp_mem := guidedPath_mem_infinitePaths hbin hnd hσ X
  have hp_comp := hall _ hp_mem
  rw [IsBinaryTree.hasNoDeadEnds_isIsolatedPath_iff_no_splitting_above hbin hnd]
  refine ⟨hp_mem, ?_⟩
  by_contra hsplit; push Not at hsplit
  let p := guidedPath T σ X; let cnt : ℕ → ℕ := fun m ↦ ((guidedPathStep T X)^[m] (σ, 0)).2
  let sp : ℕ → Prop := fun m ↦
    guidedNode T σ X m ++ [false] ∈ T ∧ guidedNode T σ X m ++ [true] ∈ T
  have hsp_step : ∀ m, sp m → cnt (m + 1) = cnt m + 1 ∧ p (σ.length + m) = X (cnt m) :=
    fun m hm ↦ by
    have hstep : (guidedPathStep T X)^[m + 1] (σ, 0) =
        (guidedNode T σ X m ++ [X (cnt m)], cnt m + 1) := by
      classical
      rw [Function.iterate_succ_apply', guidedPathStep_def]
      split_ifs with h1 _ <;> first | rfl | exact (h1 hm).elim
    refine ⟨congr_arg Prod.snd hstep, ?_⟩
    have hpref := prefixWord_guidedPath_add T σ X (m + 1)
    rw [show guidedNode T σ X (m + 1) = guidedNode T σ X m ++ [X (cnt m)] from
      congr_arg Prod.fst hstep, ← Nat.add_assoc, prefixWord_succ,
      prefixWord_guidedPath_add T σ X m] at hpref
    exact List.singleton_inj.mp (List.append_cancel_left hpref)
  have hnosp_step : ∀ m, ¬ sp m → cnt (m + 1) = cnt m := fun m hm ↦ by
    classical
    rw [show cnt (m + 1) = (guidedPathStep T X ((guidedPathStep T X)^[m] (σ, 0))).2 from
      congr_arg Prod.snd (Function.iterate_succ_apply' (guidedPathStep T X) m (σ, 0)),
      guidedPathStep_def]
    split_ifs with h1 _ <;> first | exact (hm h1).elim | rfl
  have hsp_inf : ∀ k, ∃ m ≥ k, sp m := fun k ↦ by
    obtain ⟨M, hM_ge, hM_sp⟩ := hsplit (σ.length + k)
    refine ⟨M - σ.length, by omega, ?_⟩
    have hadd : σ.length + (M - σ.length) = M := by omega
    dsimp only [sp]; rwa [← prefixWord_guidedPath_add T σ X (M - σ.length), hadd]
  have hcnt_surj : ∀ k, ∃ m, cnt m = k ∧ sp m := fun k ↦ by
    have hmono : ∀ {a b}, a ≤ b → cnt a ≤ cnt b := fun {a b} hab ↦ by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ r _ ihr =>
        by_cases hr : sp r <;> [rw [(hsp_step r hr).1]; rw [hnosp_step r hr]] <;> omega
    have hex_ge : ∃ m, k ≤ cnt m := by
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨m₀, hm₀⟩ := ih; obtain ⟨m₁, hm₁_ge, hm₁_sp⟩ := hsp_inf m₀
        have := hmono hm₁_ge; exact ⟨m₁ + 1, by rw [(hsp_step m₁ hm₁_sp).1]; omega⟩
    classical
    let m := Nat.find hex_ge; have hm_ge : k ≤ cnt m := Nat.find_spec hex_ge
    have hcnt_eq : cnt m = k := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have : cnt m = 0 := by rw [hm0]; rfl
        omega
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
        have hr_lt : cnt r < k := not_le.mp (Nat.find_min hex_ge (by omega))
        have hr_step : cnt (r + 1) ≤ cnt r + 1 := by
          rw [show cnt (r + 1) = (guidedPathStep T X ((guidedPathStep T X)^[r] (σ, 0))).2 from
            congr_arg Prod.snd (Function.iterate_succ_apply' (guidedPathStep T X) r (σ, 0))]
          exact (guidedPathStep_props T X _).2
        have : cnt m = cnt (r + 1) := congr_arg cnt hr
        omega
    obtain ⟨m₁, hm₁_ge, hm₁_sp⟩ := hsp_inf m
    let hex_sp : ∃ r, m ≤ r ∧ sp r := ⟨m₁, hm₁_ge, hm₁_sp⟩
    let r := Nat.find hex_sp; have hr_spec := Nat.find_spec hex_sp
    refine ⟨r, ?_, hr_spec.2⟩
    suffices ∀ j, m ≤ j → j ≤ r → cnt j = k from this r hr_spec.1 le_rfl
    intro j hmj hjr; induction j, hmj using Nat.le_induction with
    | base => exact hcnt_eq
    | succ t hmt iht =>
      rw [hnosp_step t fun h ↦ Nat.find_min hex_sp (Nat.lt_of_succ_le hjr) ⟨hmt, h⟩,
        iht (Nat.le_of_succ_le hjr)]
  obtain ⟨decT, hdec_comp, hdec_eq⟩ := ComputablePred.computable_iff.mp hcompT
  have hdec_iff : ∀ τ, decT τ = true ↔ τ ∈ T := fun τ ↦ (eq_iff_iff.mp (congr_fun hdec_eq τ)).symm
  let isSp : ℕ → Bool := fun m ↦
    decT (prefixWord p (σ.length + m) ++ [false]) && decT (prefixWord p (σ.length + m) ++ [true])
  have hisSp : ∀ m, isSp m = true ↔ sp m := fun m ↦ by
    dsimp only [isSp, sp]
    rw [prefixWord_guidedPath_add T σ X m, Bool.and_eq_true, hdec_iff, hdec_iff]
  have hisSp_comp : Computable isSp :=
    have hpw := (computable_prefixWord hp_comp).comp
      (Primrec.nat_add.to_comp.comp (Computable.const σ.length) Computable.id)
    Primrec.and.to_comp.comp
      (hdec_comp.comp (Computable.list_concat.comp hpw (Computable.const false)))
      (hdec_comp.comp (Computable.list_concat.comp hpw (Computable.const true)))
  let cntC : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun r (ih : ℕ) ↦ if isSp r then ih + 1 else ih) m
  have hcntC_eq : ∀ m, cntC m = cnt m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [cntC] at ih ⊢; rw [ih]; by_cases h : sp m
      · simp [(hisSp m).mpr h, (hsp_step m h).1]
      · simp [Bool.eq_false_iff.mpr (mt (hisSp m).mp h), hnosp_step m h]
  have hcntC_comp : Computable cntC := by
    have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) ↦
        if isSp q.1 = true then q.2 + 1 else q.2) := Computable₂.mk <|
      (Computable.cond (hisSp_comp.comp (Computable.fst.comp Computable.snd))
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by cases isSp q.2.1 <;> rfl
    exact (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq fun _ ↦ rfl
  let P : ℕ → ℕ → Prop := fun k m ↦ cntC m = k ∧ isSp m = true
  have hP_ex : ∀ k, ∃ m, P k m := fun k ↦
    let ⟨m, hcm, hsp⟩ := hcnt_surj k; ⟨m, hcntC_eq m ▸ hcm, (hisSp m).mpr hsp⟩
  let fP : ℕ × ℕ → Bool := fun q ↦ (cntC q.2 == q.1) && isSp q.2
  have hP_comp : ComputablePred fun q : ℕ × ℕ ↦ P q.1 q.2 :=
    ComputablePred.computable_iff.mpr
      ⟨fP, (Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (hcntC_comp.comp Computable.snd) Computable.fst)
        (hisSp_comp.comp Computable.snd)).of_eq fun _ ↦ rfl,
      funext fun q ↦ propext (by dsimp only [P, fP]; simp)⟩
  let inst : ∀ k, DecidablePred (P k) :=
    fun k m ↦ decidable_of_iff' (fP (k, m) = true) (by dsimp only [P, fP]; simp)
  have hfind : Computable fun k : ℕ ↦ @Nat.find (P k) (inst k) (hP_ex k) :=
    @Computable.find ℕ _ P inst hP_comp hP_ex
  exact hX <| (hp_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const σ.length) hfind)).of_eq
    fun k ↦ by
      obtain ⟨hcm, hsp⟩ := @Nat.find_spec (P k) (inst k) (hP_ex k); rw [hcntC_eq] at hcm
      have hbit := (hsp_step (@Nat.find (P k) (inst k) (hP_ex k)) ((hisSp _).mp hsp)).2
      rwa [hcm] at hbit

private lemma exists_not_computable_bool : ∃ X : ℕ → Bool, ¬ Computable X := by
  classical
  let X : ℕ → Bool := fun n ↦
    decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)
  exact ⟨X, fun hX ↦ ComputablePred.halting_problem 0 <| ComputablePred.computable_iff.mpr
    ⟨fun c ↦ X (Encodable.encode c), hX.comp Computable.encode,
      funext fun c ↦ propext (by simp [X])⟩⟩

/-- Every node `σ` of a PAC tree `T` extends to an isolated infinite path of `T`. -/
theorem IsPACTree.exists_isolatedPath_mem_wordCylinder {T : Set (List Bool)} (hT : IsPACTree T)
    {σ : List Bool} (hσ : σ ∈ T) : ∃ p ∈ isolatedPaths T, p ∈ PiNat.wordCylinder σ := by
  obtain ⟨X, hX⟩ := exists_not_computable_bool
  exact ⟨guidedPath T σ X, hT.guidedPath_mem_isolatedPaths_of_not_computable hσ hX,
    guidedPath_mem_wordCylinder T σ X⟩

/-- In every PAC tree `T`, the isolated paths are dense in `infinitePaths T`. -/
theorem IsPACTree.dense_isolatedPaths {T : Set (List Bool)} (hT : IsPACTree T) :
    infinitePaths T ⊆ closure (isolatedPaths T) := by
  intro p hp; rw [mem_closure_iff]; intro U hU hpU
  obtain ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset hU hpU
  obtain ⟨q, hq_iso, hq_cyl⟩ :=
    hT.exists_isolatedPath_mem_wordCylinder (mem_infinitePaths_iff_prefixWord.mp hp n)
  exact ⟨q, hn hq_cyl, hq_iso⟩

end GuidedPath

/-! ### Goncharov–Nurtazin–Millar–Hirschfeldt Theorem -/

section NoComputableListing

/-- Finite-stage state `(phase, witness, splitBase, live0, live1, frozen)` for subtree `T_e`. -/
private abbrev PacState : Type :=
  Bool × ℕ × List Bool × List Bool × List Bool × List (List Bool)

private def pacCheckPrefix (e s n : ℕ) : Bool :=
  (List.range (e + 1)).all fun j ↦
    (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair n j) ==
      some (if j < e then Encodable.encode true else Encodable.encode false)

private def pacStep (e s : ℕ) (st : PacState) : PacState :=
  let (ph, wit, base, l0, l1, frz) := st
  if !ph then
    let cur := List.replicate s false
    match (List.range (s + 1)).find? (pacCheckPrefix e s) with
    | none => (false, 0, cur ++ [false], [], [], [])
    | some n => (true, n, cur, cur ++ [false], cur ++ [true], [])
  else
    match (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair wit (e + 1 + base.length)) with
    | none => (true, wit, base, l0 ++ [false], l1 ++ [false], frz.map (· ++ [false]))
    | some v =>
      let kept := cond (v == Encodable.encode true) l1 l0
      let killed := cond (v == Encodable.encode true) l0 l1
      (true, wit, kept, kept ++ [false], kept ++ [true], (killed :: frz).map (· ++ [false]))

private def pacStage (e : ℕ) : ℕ → PacState
  | 0 => (false, 0, [], [], [], [])
  | s + 1 => pacStep e s (pacStage e s)

private def pacActive (st : PacState) : List (List Bool) :=
  let (ph, _, base, l0, l1, frz) := st; if !ph then [base] else l0 :: l1 :: frz

private def pacSubtree (e : ℕ) : Set (List Bool) :=
  {ρ : List Bool | ρ ∈ pacActive (pacStage e ρ.length)}

private def pacDecompose : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: ρ => some (0, ρ)
  | true :: σ => (pacDecompose σ).map fun p ↦ (p.1 + 1, p.2)

private def pacTree : Set (List Bool) :=
  {σ : List Bool | match pacDecompose σ with | none => True | some (e, ρ) => ρ ∈ pacSubtree e}

private lemma pacActive_false (w : ℕ) (b l0 l1 : List Bool) (f : List (List Bool)) :
    pacActive (false, w, b, l0, l1, f) = [b] := rfl

private lemma pacActive_true (w : ℕ) (b l0 l1 : List Bool) (f : List (List Bool)) :
    pacActive (true, w, b, l0, l1, f) = l0 :: l1 :: f := rfl

private lemma pacStep_false (e s w : ℕ) (b l0 l1 : List Bool) (f : List (List Bool)) :
    pacStep e s (false, w, b, l0, l1, f) =
      match (List.range (s + 1)).find? (pacCheckPrefix e s) with
      | none => (false, 0, List.replicate s false ++ [false], [], [], [])
      | some n =>
        (true, n, List.replicate s false, List.replicate s false ++ [false],
          List.replicate s false ++ [true], []) := rfl

private lemma pacStep_true (e s w : ℕ) (b l0 l1 : List Bool) (f : List (List Bool)) :
    pacStep e s (true, w, b, l0, l1, f) =
      match (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair w (e + 1 + b.length)) with
      | none => (true, w, b, l0 ++ [false], l1 ++ [false], f.map (· ++ [false]))
      | some v =>
        let kept := cond (v == Encodable.encode true) l1 l0
        let killed := cond (v == Encodable.encode true) l0 l1
        (true, w, kept, kept ++ [false], kept ++ [true], (killed :: f).map (· ++ [false])) := rfl

private lemma pacDecompose_stem (e : ℕ) (ρ : List Bool) :
    pacDecompose (List.replicate e true ++ [false] ++ ρ) = some (e, ρ) := by
  induction e with
  | zero => simp [pacDecompose]
  | succ e ih => rw [List.replicate_succ, List.cons_append, List.cons_append, pacDecompose, ih]; rfl

private lemma pacDecompose_none_iff {σ : List Bool} :
    pacDecompose σ = none ↔ σ = List.replicate σ.length true := by
  induction σ with
  | nil => simp [pacDecompose]
  | cons b σ ih => cases b <;> simp [pacDecompose, ih, List.replicate_succ]

private lemma pacDecompose_some_iff {σ : List Bool} {e : ℕ} {ρ : List Bool} :
    pacDecompose σ = some (e, ρ) ↔ σ = List.replicate e true ++ [false] ++ ρ := by
  induction σ generalizing e with
  | nil => simp [pacDecompose]
  | cons b σ ih =>
    cases b
    · simp only [pacDecompose, Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨he, hρ⟩ ↦ by subst he; subst hρ; simp, fun h ↦ by
        cases e with | zero => simpa using h | succ e => simp [List.replicate_succ] at h⟩
    · simp only [pacDecompose, Option.map_eq_some_iff, Prod.mk.injEq]
      refine ⟨fun ⟨⟨e', ρ'⟩, hdec, h1, h2⟩ ↦ by
          subst h1; subst h2; rw [ih.mp hdec]; simp [List.replicate_succ], fun h ↦ ?_⟩
      cases e with
      | zero => simp at h
      | succ e =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        exact ⟨(e, ρ), ih.mpr h, rfl, rfl⟩

private lemma primrec_rep (b : Bool) : Primrec (fun n : ℕ ↦ List.replicate n b) :=
  (Primrec.list_map Primrec.list_range (Primrec.const b).to₂).of_eq fun n ↦ by
    simp [List.map_const']

private lemma primrec_pacStage : Primrec₂ pacStage := by
  have hchk : Primrec fun q : (ℕ × ℕ) × ℕ ↦ pacCheckPrefix q.1.1 q.1.2 q.2 := by
    let he : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hs : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let heval := Nat.Partrec.Code.primrec_evaln.comp
      ((hs.pair ((Primrec.ofNat Nat.Partrec.Code).comp he)).pair
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    let hexp := Primrec.option_some.comp (Primrec.ite (Primrec.nat_lt.comp Primrec.snd he)
      (Primrec.const (Encodable.encode true)) (Primrec.const (Encodable.encode false)))
    have hrel : PrimrecRel fun (j : ℕ) (q : (ℕ × ℕ) × ℕ) ↦
        (Denumerable.ofNat Nat.Partrec.Code q.1.1).evaln q.1.2 (Nat.pair q.2 j) =
          some (if j < q.1.1 then Encodable.encode true else Encodable.encode false) :=
      (Primrec.eq.comp (heval.comp (Primrec.snd.pair Primrec.fst))
        (hexp.comp (Primrec.snd.pair Primrec.fst))).primrecRel
    exact ((PrimrecRel.forall_mem_list hrel).comp
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.id).decide.of_eq fun q ↦ Bool.eq_iff_iff.mpr (by simp [pacCheckPrefix])
  have hstep : Primrec fun r : ℕ × (ℕ × PacState) ↦ pacStep r.1 r.2.1 r.2.2 := by
    let he : Primrec fun r : ℕ × (ℕ × PacState) ↦ r.1 := Primrec.fst
    let hs : Primrec fun r : ℕ × (ℕ × PacState) ↦ r.2.1 := Primrec.fst.comp Primrec.snd
    let hst : Primrec fun r : ℕ × (ℕ × PacState) ↦ r.2.2 := Primrec.snd.comp Primrec.snd
    let hw := Primrec.fst.comp (Primrec.snd.comp hst)
    let hb := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
    let h0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))
    let h1 := Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst))))
    let hf := Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst))))
    let hcur := (primrec_rep false).comp hs
    let hph0 := Primrec.option_casesOn
      (Primrec.list_find? (Primrec.list_range.comp (Primrec.succ.comp hs))
        (hchk.comp ((he.pair hs).comp Primrec.fst |>.pair Primrec.snd)).to₂)
      ((Primrec.const false).pair <| (Primrec.const 0).pair <|
        (Primrec.list_concat.comp hcur (Primrec.const false)).pair <|
          (Primrec.const ([] : List Bool)).pair <|
            (Primrec.const ([] : List Bool)).pair (Primrec.const ([] : List (List Bool))))
      (((Primrec.const true).pair <| Primrec.snd.pair <| (hcur.comp Primrec.fst).pair <|
        (Primrec.list_concat.comp (hcur.comp Primrec.fst) (Primrec.const false)).pair <|
          (Primrec.list_concat.comp (hcur.comp Primrec.fst) (Primrec.const true)).pair
            (Primrec.const ([] : List (List Bool)))).to₂)
    let heval1 := Nat.Partrec.Code.primrec_evaln.comp
      ((hs.pair ((Primrec.ofNat Nat.Partrec.Code).comp he)).pair
        (Primrec₂.natPair.comp hw
          (Primrec.nat_add.comp (Primrec.succ.comp he) (Primrec.list_length.comp hb))))
    let hbeq : Primrec fun q : (ℕ × (ℕ × PacState)) × ℕ ↦ q.2 == Encodable.encode true :=
      (Primrec.eq.decide.comp Primrec.snd (Primrec.const (Encodable.encode true))).of_eq fun _ ↦ rfl
    let hkept := Primrec.cond hbeq (h1.comp Primrec.fst) (h0.comp Primrec.fst)
    let hkill := Primrec.cond hbeq (h0.comp Primrec.fst) (h1.comp Primrec.fst)
    let hph1 := Primrec.option_casesOn heval1
      ((Primrec.const true).pair <| hw.pair <| hb.pair <|
        (Primrec.list_concat.comp h0 (Primrec.const false)).pair <|
          (Primrec.list_concat.comp h1 (Primrec.const false)).pair
            (Primrec.list_map hf (Primrec.list_concat.comp Primrec.snd (Primrec.const false)).to₂))
      (((Primrec.const true).pair <| (hw.comp Primrec.fst).pair <| hkept.pair <|
        (Primrec.list_concat.comp hkept (Primrec.const false)).pair <|
          (Primrec.list_concat.comp hkept (Primrec.const true)).pair
            (Primrec.list_map (Primrec.list_cons.comp hkill (hf.comp Primrec.fst))
              (Primrec.list_concat.comp Primrec.snd (Primrec.const false)).to₂)).to₂)
    refine (Primrec.cond (Primrec.fst.comp hst) hph1 hph0).of_eq fun r ↦ ?_
    rcases r with ⟨e, s, ph, wit, base, l0, l1, frz⟩; cases ph
    · rw [pacStep_false]; cases (List.range (s + 1)).find? (pacCheckPrefix e s) <;> rfl
    · rw [pacStep_true]
      cases (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair wit (e + 1 + base.length)) <;>
        rfl
  refine Primrec₂.mk <| (Primrec.nat_rec' (α := ℕ × ℕ) Primrec.snd
    (Primrec.const ((false, 0, [], [], [], []) : PacState))
    (hstep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq fun ⟨e, s⟩ ↦ ?_
  induction s with | zero => rfl | succ s ih => dsimp only at ih ⊢; rw [ih]; rfl

private lemma computablePred_pacTree : ComputablePred (· ∈ pacTree) := by
  have hact : Primrec pacActive := by
    let idS : Primrec (id : PacState → PacState) := Primrec.id
    let hb := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp idS))
    let h0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp idS)))
    let h1 := Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp idS))))
    let hf := Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp idS))))
    exact (Primrec.cond (Primrec.fst.comp idS)
      (Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 hf))
      (Primrec.list_cons.comp hb (Primrec.const ([] : List (List Bool))))).of_eq fun st ↦ by
        rcases st with ⟨ph, _, _, _, _, _⟩; cases ph <;> rfl
  have hdecomp : Primrec pacDecompose := by
    have hstep : Primrec fun p : List Bool × (Bool × (List Bool × Option (ℕ × List Bool))) ↦
        if p.2.1 then p.2.2.2.map fun q ↦ (q.1 + 1, q.2) else some (0, p.2.2.1) :=
      (Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.snd.comp Primrec.snd)).to₂)
        (Primrec.option_some.comp
          ((Primrec.const 0).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).of_eq
        fun p ↦ by cases p.2.1 <;> rfl
    refine (Primrec.list_rec Primrec.id (Primrec.const (none : Option (ℕ × List Bool)))
      hstep.to₂).of_eq fun σ ↦ ?_
    suffices ∀ τ, List.rec (none : Option (ℕ × List Bool))
        (fun b l ih ↦ if b then ih.map fun q ↦ (q.1 + 1, q.2) else some (0, l)) τ =
        pacDecompose τ from this σ
    intro τ; induction τ with | nil => rfl | cons b τ ih => cases b <;> simp [pacDecompose, ih]
  have hmem : PrimrecPred fun p : List Bool × List (List Bool) ↦ p.1 ∈ p.2 :=
    ((PrimrecRel.exists_mem_list (Primrec.eq (α := List Bool)).primrecRel).comp
      Primrec.snd Primrec.fst).of_eq fun p ↦ by simp
  have hsub : PrimrecPred fun q : ℕ × List Bool ↦ q.2 ∈ pacActive (pacStage q.1 q.2.length) :=
    hmem.comp (Primrec.snd.pair (hact.comp (primrec_pacStage.comp Primrec.fst
      (Primrec.list_length.comp Primrec.snd))))
  let decTree : List Bool → Bool := fun σ ↦
    match pacDecompose σ with
    | none => true
    | some q => decide (q.2 ∈ pacActive (pacStage q.1 q.2.length))
  have hdec : Primrec decTree :=
    (Primrec.option_casesOn hdecomp (Primrec.const true) (hsub.decide.comp Primrec.snd).to₂).of_eq
      fun σ ↦ by dsimp only [decTree]; cases pacDecompose σ <;> rfl
  refine ComputablePred.computable_iff.mpr ⟨decTree, hdec.to_comp, funext fun σ ↦ propext ?_⟩
  dsimp only [pacTree, Set.mem_ofPred_eq, decTree, pacSubtree]; cases pacDecompose σ <;> simp

private lemma pacStage_phase_false (e s : ℕ) (hph : (pacStage e s).1 = false) :
    pacStage e s = (false, 0, List.replicate s false, [], [], []) := by
  cases s with
  | zero => rfl
  | succ s =>
    have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
    rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩; rw [hst] at hstep; cases ph
    · rw [pacStep_false] at hstep
      cases hfind : (List.range (s + 1)).find? (pacCheckPrefix e s) with
      | none => rw [hfind] at hstep; rw [hstep, List.replicate_succ']
      | some _ => rw [hfind] at hstep; rw [hstep] at hph; simp at hph
    · rw [pacStep_true] at hstep
      cases heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
          (Nat.pair wit (e + 1 + base.length)) <;>
        (rw [heval] at hstep; rw [hstep] at hph; simp at hph)

private lemma pacStage_phase_witness (e : ℕ) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (hph : (pacStage e s₁).1 = true) :
    (pacStage e s₂).1 = true ∧ (pacStage e s₂).2.1 = (pacStage e s₁).2.1 := by
  induction s₂, hle using Nat.le_induction with
  | base => exact ⟨hph, rfl⟩
  | succ s _ ih =>
    rcases ih with ⟨ih1, ih2⟩; have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
    rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
    rw [hst] at ih1 ih2 hstep; subst ih1; rw [hstep, pacStep_true]
    cases (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair wit (e + 1 + base.length)) <;>
      exact ⟨rfl, ih2⟩

private lemma pacActive_props (e s : ℕ) :
    (∀ ρ ∈ pacActive (pacStage e s), ρ.length = s) ∧
      (∀ ρ ∈ pacActive (pacStage e s),
        ρ ++ [false] ∈ pacActive (pacStage e (s + 1)) ∨
          ρ ++ [true] ∈ pacActive (pacStage e (s + 1))) ∧
      (∀ ρ b, ρ ++ [b] ∈ pacActive (pacStage e (s + 1)) → ρ ∈ pacActive (pacStage e s)) := by
  have hlen : ∀ t, ∀ ρ ∈ pacActive (pacStage e t), ρ.length = t := fun t ↦ by
    induction t with
    | zero =>
      intro ρ hρ; simp only [pacStage, pacActive_false, List.mem_singleton] at hρ; subst hρ; rfl
    | succ t ih =>
      have hstep : pacStage e (t + 1) = pacStep e t (pacStage e t) := rfl
      rcases hst : pacStage e t with ⟨ph, wit, base, l0, l1, frz⟩
      rw [hst] at ih hstep; rw [hstep]; cases ph
      · rw [pacStep_false]
        cases (List.range (t + 1)).find? (pacCheckPrefix e t)
        · intro ρ hρ; simp only [pacActive_false, List.mem_singleton] at hρ; subst hρ; simp
        · intro ρ hρ; simp only [pacActive_true, List.mem_cons, List.not_mem_nil, or_false] at hρ
          rcases hρ with rfl | rfl <;> simp
      · have hl0 := ih l0 (by simp [pacActive_true]); have hl1 := ih l1 (by simp [pacActive_true])
        have hfrz : ∀ u ∈ frz, u.length = t := fun u hu ↦ ih u (by simp [pacActive_true, hu])
        rw [pacStep_true]
        cases (Denumerable.ofNat Nat.Partrec.Code e).evaln t
            (Nat.pair wit (e + 1 + base.length)) with
        | none =>
          intro ρ hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
          rcases hρ with rfl | rfl | ⟨u, hu, rfl⟩
          · simp [hl0]
          · simp [hl1]
          · simp [hfrz u hu]
        | some v =>
          intro ρ hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
          cases hdec : (v == Encodable.encode true) <;>
            simp only [hdec, Bool.cond_false, Bool.cond_true] at hρ
          · rcases hρ with rfl | rfl | ⟨u, rfl | hu, rfl⟩
            · simp [hl0]
            · simp [hl0]
            · simp [hl1]
            · simp [hfrz u hu]
          · rcases hρ with rfl | rfl | ⟨u, rfl | hu, rfl⟩
            · simp [hl1]
            · simp [hl1]
            · simp [hl0]
            · simp [hfrz u hu]
  refine ⟨hlen s, fun ρ hρ ↦ ?_, fun ρ b hρ ↦ ?_⟩
  · have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
    rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
    rw [hst] at hstep hρ; rw [hstep]; cases ph
    · have h0 := pacStage_phase_false e s (by rw [hst])
      rw [hst] at h0; have hbase := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h0).2).2).1
      simp only [pacActive_false, List.mem_singleton] at hρ; subst hρ; rw [hbase, pacStep_false]
      cases (List.range (s + 1)).find? (pacCheckPrefix e s) <;>
        simp [pacActive_false, pacActive_true]
    · simp only [pacActive_true, List.mem_cons] at hρ; rw [pacStep_true]
      cases (Denumerable.ofNat Nat.Partrec.Code e).evaln s
          (Nat.pair wit (e + 1 + base.length)) with
      | none =>
        rcases hρ with rfl | rfl | hfrz
        · exact Or.inl (by simp [pacActive_true])
        · exact Or.inl (by simp [pacActive_true])
        · exact Or.inl (by simp [pacActive_true, hfrz])
      | some v =>
        dsimp only; cases (v == Encodable.encode true)
        · simp only [pacActive_true, Bool.cond_false]
          rcases hρ with rfl | rfl | hfrz
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inl (by simp [hfrz])
        · simp only [pacActive_true, Bool.cond_true]
          rcases hρ with rfl | rfl | hfrz
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inl (by simp [hfrz])
  · have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
    rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
    rw [hst] at hstep; rw [hstep] at hρ; cases ph
    · have h0 := pacStage_phase_false e s (by rw [hst])
      rw [hst] at h0; have hbase := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h0).2).2).1
      rw [pacStep_false] at hρ; simp only [pacActive_false, List.mem_singleton]
      cases hfind : (List.range (s + 1)).find? (pacCheckPrefix e s) <;> rw [hfind] at hρ
      · simp only [pacActive_false, List.mem_singleton] at hρ
        rw [List.append_inj_left' hρ rfl, hbase]
      · simp only [pacActive_true, List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with h | h <;> rw [List.append_inj_left' h rfl, hbase]
    · rw [pacStep_true] at hρ; simp only [pacActive_true, List.mem_cons]
      cases heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
          (Nat.pair wit (e + 1 + base.length)) with
      | none =>
        rw [heval] at hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
        rcases hρ with h | h | ⟨u, hu, h⟩
        · exact Or.inl (List.append_inj_left' h rfl)
        · exact Or.inr (Or.inl (List.append_inj_left' h rfl))
        · exact Or.inr (Or.inr (List.append_inj_left' h rfl ▸ hu))
      | some v =>
        rw [heval] at hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
        cases hdec : (v == Encodable.encode true) <;>
          simp only [hdec, Bool.cond_false, Bool.cond_true] at hρ <;>
          rcases hρ with h | h | ⟨u, rfl | hu, h⟩ <;>
          first
          | exact Or.inl (List.append_inj_left' h rfl)
          | exact Or.inr (Or.inl (List.append_inj_left' h rfl))
          | exact Or.inl (List.append_inj_left' h.symm rfl)
          | exact Or.inr (Or.inl (List.append_inj_left' h.symm rfl))
          | exact Or.inr (Or.inr (List.append_inj_left' h rfl ▸ hu))

private lemma pacSubtree_isBinaryTree (e : ℕ) : IsBinaryTree (pacSubtree e) := by
  rw [isBinaryTree_iff]; intro u v ⟨r, hr⟩ hv; subst hr
  induction r using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton r b ih =>
    apply ih; rw [← List.append_assoc] at hv
    dsimp only [pacSubtree, Set.mem_ofPred_eq] at hv ⊢
    rw [List.length_append, List.length_singleton] at hv
    exact (pacActive_props e (u ++ r).length).2.2 _ b hv

private lemma pacTree_bin_nd : IsBinaryTree pacTree ∧ HasNoDeadEnds pacTree := by
  refine ⟨isBinaryTree_iff.mpr fun u v huv hv ↦ ?_, fun σ hσ ↦ ?_⟩
  · dsimp only [pacTree, Set.mem_ofPred_eq] at hv ⊢
    cases hdu : pacDecompose u with
    | none => trivial
    | some p =>
      rcases p with ⟨e, ρ₁⟩; rw [pacDecompose_some_iff] at hdu; rcases huv with ⟨r, rfl⟩
      have hdv : pacDecompose (u ++ r) = some (e, ρ₁ ++ r) := by
        rw [hdu, List.append_assoc (List.replicate e true ++ [false]), pacDecompose_stem]
      rw [hdv] at hv
      exact isBinaryTree_iff.mp (pacSubtree_isBinaryTree e) (List.prefix_append ρ₁ r) hv
  · dsimp only [pacTree, Set.mem_ofPred_eq] at hσ ⊢
    cases hd : pacDecompose σ with
    | none =>
      rw [pacDecompose_none_iff] at hd; refine Or.inr ?_
      rw [pacDecompose_none_iff.mpr (by rw [hd, ← List.replicate_succ']; simp)]; trivial
    | some p =>
      rcases p with ⟨e, ρ⟩; rw [hd] at hσ; rw [pacDecompose_some_iff] at hd
      rw [show pacDecompose (σ ++ [false]) = some (e, ρ ++ [false]) by
          rw [hd, List.append_assoc (List.replicate e true ++ [false]), pacDecompose_stem],
        show pacDecompose (σ ++ [true]) = some (e, ρ ++ [true]) by
          rw [hd, List.append_assoc (List.replicate e true ++ [false]), pacDecompose_stem]]
      dsimp only [pacSubtree, Set.mem_ofPred_eq] at hσ ⊢
      rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton]
      exact (pacActive_props e ρ.length).2.1 ρ hσ

private lemma prefix_of_append_singleton {α : Type*} {a u : List α} {b : α}
    (h : a <+: u ++ [b]) (hlen : a.length ≤ u.length) : a <+: u := by
  rw [List.prefix_iff_eq_take] at h ⊢; rwa [List.take_append_of_le_length hlen] at h

private lemma pacStage_phase1_inv (e s : ℕ) (hph : (pacStage e s).1 = true) :
    (pacStage e s).2.2.1 ++ [false] <+: (pacStage e s).2.2.2.1 ∧
      (pacStage e s).2.2.1 ++ [true] <+: (pacStage e s).2.2.2.2.1 ∧
      (∀ u ∈ (pacStage e s).2.2.2.2.2, ¬ (pacStage e s).2.2.1 <+: u) ∧
      (pacStage e s).2.2.1.length < s := by
  induction s with
  | zero => simp [pacStage] at hph
  | succ s ih =>
    have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
    rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
    rw [hst] at ih hstep; rw [hstep] at hph ⊢; cases ph
    · rw [pacStep_false] at hph ⊢
      cases hfind : (List.range (s + 1)).find? (pacCheckPrefix e s)
      · rw [hfind] at hph; simp at hph
      · simp
    · obtain ⟨h0, h1, hfrz, hlen⟩ := ih rfl; dsimp only at h0 h1 hfrz hlen
      have hl0 := (pacActive_props e s).1 l0 (by simp [hst, pacActive_true])
      have hl1 := (pacActive_props e s).1 l1 (by simp [hst, pacActive_true])
      rw [pacStep_true]
      cases (Denumerable.ofNat Nat.Partrec.Code e).evaln s (Nat.pair wit (e + 1 + base.length)) with
      | none =>
        dsimp only
        refine ⟨h0.trans (List.prefix_append _ _), h1.trans (List.prefix_append _ _), ?_, by omega⟩
        intro u hu hbu; obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
        have hu'_len := (pacActive_props e s).1 u' (by simp [hst, pacActive_true, hu'])
        exact hfrz u' hu' (prefix_of_append_singleton hbu (by omega))
      | some v =>
        dsimp only
        have hdisj : ¬ (base ++ [false] <+: base ++ [true]) := by simp
        have hdisj' : ¬ (base ++ [true] <+: base ++ [false]) := by simp
        cases (v == Encodable.encode true) <;> simp only [Bool.cond_false, Bool.cond_true] <;>
          refine ⟨List.prefix_rfl, List.prefix_rfl, ?_, by omega⟩ <;>
          (intro u hu hbu; obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu)
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · exact (List.prefix_or_prefix_of_prefix
              (prefix_of_append_singleton (h0.trans hbu) (by simp [hl1]; omega)) h1).elim
              hdisj hdisj'
          · have hu'_len := (pacActive_props e s).1 u' (by simp [hst, pacActive_true, hu''])
            exact hfrz u' hu'' (prefix_of_append_singleton
              ((List.prefix_append base [false]).trans (h0.trans hbu)) (by omega))
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · exact (List.prefix_or_prefix_of_prefix h0
              (prefix_of_append_singleton (h1.trans hbu) (by simp [hl0]; omega))).elim
              hdisj hdisj'
          · have hu'_len := (pacActive_props e s).1 u' (by simp [hst, pacActive_true, hu''])
            exact hfrz u' hu'' (prefix_of_append_singleton
              ((List.prefix_append base [true]).trans (h1.trans hbu)) (by omega))

private lemma pacStage_step_base_len {e s v : ℕ} (hph : (pacStage e s).1 = true)
    (heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
        (Nat.pair (pacStage e s).2.1 (e + 1 + (pacStage e s).2.2.1.length)) = some v) :
    (pacStage e (s + 1)).2.2.1.length = s := by
  have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
  rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
  rw [hst] at hph heval hstep; subst hph
  have hl0 := (pacActive_props e s).1 l0 (by simp [hst, pacActive_true])
  have hl1 := (pacActive_props e s).1 l1 (by simp [hst, pacActive_true])
  rw [hstep, pacStep_true]; dsimp only at heval; rw [heval]; dsimp only
  cases (v == Encodable.encode true) <;> assumption

private lemma pacStage_base_len_mono (e : ℕ) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (hph : (pacStage e s₁).1 = true) :
    (pacStage e s₁).2.2.1.length ≤ (pacStage e s₂).2.2.1.length := by
  induction s₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    have hph_s := (pacStage_phase_witness e hs hph).1; refine ih.trans ?_
    cases heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
        (Nat.pair (pacStage e s).2.1 (e + 1 + (pacStage e s).2.2.1.length)) with
    | none =>
      have hstep : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
      rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
      rw [hst] at hph_s heval hstep; subst hph_s; rw [hstep, pacStep_true]
      dsimp only at heval; rw [heval]
    | some v =>
      rw [pacStage_step_base_len hph_s heval]; exact (pacStage_phase1_inv e s hph_s).2.2.2.le

private lemma pacStage_frozen_extends (e s : ℕ) (hph : (pacStage e s).1 = true)
    {u : List Bool} (hu : u ∈ (pacStage e s).2.2.2.2.2) (k : ℕ) :
    u ++ List.replicate k false ∈ (pacStage e (s + k)).2.2.2.2.2 ∧
      ∀ ρ ∈ pacActive (pacStage e (s + k)), u <+: ρ → ρ = u ++ List.replicate k false := by
  have hlu : u.length = s := (pacActive_props e s).1 u (by
    rcases hst : pacStage e s with ⟨ph, _, _, _, _, _⟩
    rw [hst] at hph hu; subst hph; simp [pacActive_true, hu])
  induction k with
  | zero =>
    refine ⟨by simpa using hu, fun ρ hρ ⟨r, hr⟩ ↦ ?_⟩
    have hlρ := (pacActive_props e s).1 ρ hρ
    have hr' : r = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hr, List.length_append] at hlρ; omega)
    simp [← hr, hr']
  | succ k ih =>
    obtain ⟨hfrz_k, huniq_k⟩ := ih
    have hph_k := (pacStage_phase_witness e (Nat.le_add_right s k) hph).1
    have hstep_frz : u ++ List.replicate (k + 1) false ∈ (pacStage e (s + k + 1)).2.2.2.2.2 := by
      rw [List.replicate_succ', ← List.append_assoc]
      change _ ∈ (pacStep e (s + k) (pacStage e (s + k))).2.2.2.2.2
      rcases hst : pacStage e (s + k) with ⟨ph, wit, base, l0, l1, frz⟩
      rw [hst] at hph_k hfrz_k; subst hph_k; rw [pacStep_true]
      cases (Denumerable.ofNat Nat.Partrec.Code e).evaln (s + k)
          (Nat.pair wit (e + 1 + base.length))
      · exact List.mem_map.mpr ⟨_, hfrz_k, rfl⟩
      · exact List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ hfrz_k, rfl⟩
    refine ⟨hstep_frz, fun ρ hρ huρ ↦ ?_⟩
    have hlenρ := (pacActive_props e (s + k + 1)).1 ρ hρ
    have hne : ρ ≠ [] := fun h ↦ by simp [h] at hlenρ
    have hsplit : ρ = ρ.dropLast ++ [ρ.getLast hne] := (List.dropLast_append_getLast hne).symm
    set ρ' := ρ.dropLast; set b := ρ.getLast hne
    rw [hsplit] at hρ huρ hlenρ ⊢
    have hρ'_len : ρ'.length = s + k := by simp at hlenρ; omega
    have hρ'_eq := huniq_k ρ' ((pacActive_props e (s + k)).2.2 _ b hρ)
      (prefix_of_append_singleton huρ (by omega))
    have hb : b = false := by
      have hinv := pacStage_phase1_inv e (s + k) hph_k
      have hstep : pacStage e (s + k + 1) = pacStep e (s + k) (pacStage e (s + k)) := rfl
      rcases hst : pacStage e (s + k) with ⟨ph, wit, base, l0, l1, frz⟩
      rw [hst] at hph_k hinv hfrz_k hstep; subst hph_k
      obtain ⟨hinv0, hinv1, hinv_frz, _⟩ := hinv
      have hne0 : ρ' ≠ l0 := fun h ↦ hinv_frz ρ' (hρ'_eq ▸ hfrz_k)
        (h.symm ▸ (List.prefix_append base [false]).trans hinv0)
      have hne1 : ρ' ≠ l1 := fun h ↦ hinv_frz ρ' (hρ'_eq ▸ hfrz_k)
        (h.symm ▸ (List.prefix_append base [true]).trans hinv1)
      rw [show s + (k + 1) = s + k + 1 by omega, hstep, pacStep_true] at hρ
      cases heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln (s + k)
          (Nat.pair wit (e + 1 + base.length)) with
      | none =>
        rw [heval] at hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
        rcases hρ with h | h | ⟨_, _, h⟩ <;>
          first | exact (hne0 (List.append_inj_left' h rfl)).elim
                | exact (hne1 (List.append_inj_left' h rfl)).elim
                | exact (List.singleton_inj.mp (List.append_inj_right' h rfl)).symm
      | some v =>
        rw [heval] at hρ; simp only [pacActive_true, List.mem_cons, List.mem_map] at hρ
        cases hdec : (v == Encodable.encode true) <;>
          simp only [hdec, Bool.cond_false, Bool.cond_true] at hρ <;>
          rcases hρ with h | h | ⟨_, _, h⟩ <;>
          first | exact (hne0 (List.append_inj_left' h rfl)).elim
                | exact (hne1 (List.append_inj_left' h rfl)).elim
                | exact (List.singleton_inj.mp (List.append_inj_right' h rfl)).symm
    rw [hρ'_eq, hb, List.replicate_succ', List.append_assoc]

private lemma computable_of_eventually_false {p : ℕ → Bool} {s : ℕ}
    (htail : ∀ n ≥ s, p n = false) : Computable p :=
  ((Primrec.list_getD false).to_comp.comp (Computable.const (prefixWord p s))
    Computable.id).of_eq fun n ↦ by
      by_cases hn : n < s
      · exact getD_prefixWord p hn false
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using not_lt.mp hn),
          Option.getD_none, htail n (not_lt.mp hn)]

private lemma computable_of_mem_pacSubtree (e : ℕ) {p : ℕ → Bool}
    (hp : p ∈ infinitePaths (pacSubtree e)) : Computable p := by
  have hp_pw : ∀ n, prefixWord p n ∈ pacActive (pacStage e n) := fun n ↦ by
    simpa [pacSubtree, length_prefixWord] using mem_infinitePaths_iff_prefixWord.mp hp n
  by_cases hfin : ∃ s, (pacStage e s).1 = true ∧ prefixWord p s ∈ (pacStage e s).2.2.2.2.2
  · obtain ⟨s, hph, hfrz⟩ := hfin
    refine computable_of_eventually_false (s := s) fun n hn ↦ ?_
    have heq := (pacStage_frozen_extends e s hph hfrz (n - s + 1)).2 _
      (hp_pw (s + (n - s + 1))) (prefixWord_isPrefix_iff.mpr (by omega))
    have hget := congr_arg (fun l : List Bool ↦ l.getD n true) heq
    rw [getD_prefixWord p (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by simp; omega)] at hget
    simpa using hget
  · push Not at hfin
    by_cases hph_ever : ∃ s, (pacStage e s).1 = true
    · by_cases hsplit_inf : ∀ k, ∃ s, (pacStage e s).1 = true ∧ k < (pacStage e s).2.2.1.length
      · have hst : Primrec fun q : ℕ × ℕ ↦ pacStage e q.2 :=
          primrec_pacStage.comp (Primrec.const e) Primrec.snd
        have hP_comp : ComputablePred fun q : ℕ × ℕ ↦
            (pacStage e q.2).1 = true ∧ q.1 < (pacStage e q.2).2.2.1.length :=
          ComputablePred.computable_iff.mpr
            ⟨fun q ↦ (pacStage e q.2).1 && decide (q.1 < (pacStage e q.2).2.2.1.length),
              (Primrec.and.comp (Primrec.fst.comp hst) (Primrec.nat_lt.decide.comp Primrec.fst
                (Primrec.list_length.comp (Primrec.fst.comp
                  (Primrec.snd.comp (Primrec.snd.comp hst)))))).to_comp,
              funext fun q ↦ propext (by simp)⟩
        have hbase_s : Computable fun n ↦ (pacStage e (Nat.find (hsplit_inf n))).2.2.1 :=
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
            (primrec_pacStage.comp (Primrec.const e) Primrec.id)))).to_comp.comp
              (Computable.find hP_comp hsplit_inf)
        refine ((Primrec.list_getD false).to_comp.comp hbase_s Computable.id).of_eq fun n ↦ ?_
        set s := Nat.find (hsplit_inf n); obtain ⟨hph_s, hlt_s⟩ := Nat.find_spec (hsplit_inf n)
        have hinv := pacStage_phase1_inv e s hph_s; have hmem := hp_pw s; have hnf := hfin s hph_s
        have hbase_pref : (pacStage e s).2.2.1 <+: prefixWord p s := by
          rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
          rw [hst] at hph_s hinv hmem hnf; subst hph_s
          simp only [pacActive_true, List.mem_cons] at hmem
          rcases hmem with rfl | rfl | h3
          · exact (List.prefix_append base [false]).trans hinv.1
          · exact (List.prefix_append base [true]).trans hinv.2.1
          · exact (hnf h3).elim
        change ((pacStage e s).2.2.1).getD n false = p n
        rw [List.getD_eq_getElem _ _ hlt_s]
        have hget := hbase_pref.getElem hlt_s; rwa [getElem_prefixWord] at hget
      · push Not at hsplit_inf; obtain ⟨K, hK⟩ := hsplit_inf; obtain ⟨s₀, hph₀⟩ := hph_ever
        have hmax_ex : ∃ s₁ ≥ s₀, ∀ s ≥ s₁,
            (pacStage e s).2.2.1.length = (pacStage e s₁).2.2.1.length := by
          by_contra hno; push Not at hno
          have hinc : ∀ t, ∃ s ≥ s₀, t ≤ (pacStage e s).2.2.1.length := fun t ↦ by
            induction t with
            | zero => exact ⟨s₀, le_rfl, Nat.zero_le _⟩
            | succ t ih =>
              obtain ⟨s₁, hs₁, hl₁⟩ := ih; obtain ⟨s₂, hs₂, hne⟩ := hno s₁ hs₁
              have := pacStage_base_len_mono e hs₂ (pacStage_phase_witness e hs₁ hph₀).1
              exact ⟨s₂, hs₁.trans hs₂, by omega⟩
          obtain ⟨s, hs, hlen⟩ := hinc (K + 1)
          have := hK s (pacStage_phase_witness e hs hph₀).1; omega
        obtain ⟨s₁, hs₁_ge, hs₁_stab⟩ := hmax_ex
        refine computable_of_eventually_false (s := s₁) fun s hs ↦ ?_
        have hph_s := (pacStage_phase_witness e (hs₁_ge.trans hs) hph₀).1
        have heval_none : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
            (Nat.pair (pacStage e s).2.1 (e + 1 + (pacStage e s).2.2.1.length)) = none := by
          by_contra hne; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
          have h1 := pacStage_step_base_len hph_s hv
          have h2 := (pacStage_phase1_inv e s hph_s).2.2.2
          have h3 : (pacStage e (s + 1)).2.2.1.length = (pacStage e s).2.2.1.length := by
            rw [hs₁_stab (s + 1) (by omega), hs₁_stab s hs]
          omega
        have hmem_succ := hp_pw (s + 1)
        have hnot_frz := hfin (s + 1) (pacStage_phase_witness e (Nat.le_succ s) hph_s).1
        have hst_succ : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
        rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
        rw [hst] at hph_s heval_none hst_succ; subst hph_s
        rw [hst_succ, pacStep_true] at hmem_succ hnot_frz
        dsimp only at heval_none; rw [heval_none] at hmem_succ hnot_frz
        simp only [pacActive_true, List.mem_cons] at hmem_succ
        rw [prefixWord_succ] at hmem_succ hnot_frz
        rcases hmem_succ with h | h | h
        · exact List.singleton_inj.mp (List.append_inj_right' h rfl)
        · exact List.singleton_inj.mp (List.append_inj_right' h rfl)
        · exact (hnot_frz h).elim
    · push Not at hph_ever
      refine computable_of_eventually_false (s := 0) fun n _ ↦ ?_
      have hmem := hp_pw (n + 1)
      rw [pacStage_phase_false e (n + 1) (Bool.eq_false_iff.mpr (hph_ever (n + 1))),
        pacActive_false, List.mem_singleton] at hmem
      have hget := congr_arg (fun l : List Bool ↦ l.getD n true) hmem
      rw [getD_prefixWord p (Nat.lt_succ_self n), List.getD_eq_getElem _ _ (by simp)] at hget
      simpa using hget

private lemma prefixWord_eq_stem_append (p : ℕ → Bool) (e k : ℕ)
    (he_true : ∀ i < e, p i = true) (he_false : p e = false) :
    prefixWord p (e + 1 + k) =
      List.replicate e true ++ [false] ++ prefixWord (fun j ↦ p (e + 1 + j)) k := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  have hi : i < e + 1 + k := by simpa using hi₁
  rw [getElem_prefixWord]
  rcases lt_trichotomy i e with hlt | rfl | hgt
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hlt]),
      List.getElem_replicate]; exact he_true i hlt
  · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp [he_false]
  · rw [List.getElem_append_right (by simp; omega), getElem_prefixWord]; congr 1; simp; omega

private lemma pacTree_isPACTree : IsPACTree pacTree := by
  refine ⟨pacTree_bin_nd.1, computablePred_pacTree, pacTree_bin_nd.2, fun p hp ↦ ?_⟩
  by_cases hall : ∀ n, p n = true
  · rw [show p = fun _ ↦ true from funext hall]; exact Computable.const true
  · push Not at hall; classical
    let e := Nat.find hall
    have he_false : p e = false := Bool.eq_false_iff.mpr (Nat.find_spec hall)
    have he_true : ∀ i < e, p i = true := fun i hi ↦ not_not.mp (Nat.find_min hall hi)
    have htail_comp := computable_of_mem_pacSubtree e
      (mem_infinitePaths_iff_prefixWord.mpr fun k ↦ by
        have hmem := mem_infinitePaths_iff_prefixWord.mp hp (e + 1 + k)
        dsimp only [pacTree, Set.mem_ofPred_eq] at hmem
        rwa [prefixWord_eq_stem_append p e k he_true he_false, pacDecompose_stem] at hmem)
    exact (Computable.cond
      (Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const e))
      (Computable.const true)
      (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const e))
        (Computable.const false)
        (htail_comp.comp (Primrec.nat_sub.to_comp.comp Computable.id
          (Computable.const (e + 1)))))).of_eq fun n ↦ by
      rcases lt_trichotomy n e with hlt | rfl | hgt
      · simp [hlt, he_true n hlt]
      · simp [he_false]
      · change cond (decide (n < e)) true (cond (decide (n = e)) false (p (e + 1 + (n - (e + 1)))))
          = p n
        simp only [not_lt.mpr hgt.le, hgt.ne', decide_false, Bool.cond_false]; congr 1; omega

private lemma pacStage_phase1_base_prefix_and_grows {g : ℕ → ℕ → Bool} {c : Nat.Partrec.Code}
    {e s₁ s₀ : ℕ} (hce : Denumerable.ofNat Nat.Partrec.Code e = c)
    (hce_eval : ∀ n j, c.eval (Nat.pair n j) = Part.some (Encodable.encode (g n j)))
    (hs₀ : s₁ = s₀ + 1) (hph_s₁ : (pacStage e s₁).1 = true) (hph_s₀ : (pacStage e s₀).1 = false)
    (hbase_s₁ : (pacStage e s₁).2.2.1 = List.replicate s₀ false)
    (hq_mem : (fun k ↦ g (pacStage e s₁).2.1 (e + 1 + k)) ∈ infinitePaths (pacSubtree e)) :
    (∀ s ≥ s₁, (pacStage e s).2.2.1 <+: prefixWord (fun k ↦ g (pacStage e s₁).2.1 (e + 1 + k)) s) ∧
      ∀ N, ∃ s ≥ s₁, N ≤ (pacStage e s).2.2.1.length := by
  let n_e := (pacStage e s₁).2.1; let q : ℕ → Bool := fun k ↦ g n_e (e + 1 + k)
  refine ⟨fun s hs ↦ ?_, fun N ↦ ?_⟩
  · induction s, hs using Nat.le_induction with
    | base =>
      have hq_s₀ : prefixWord q s₀ ∈ pacActive (pacStage e s₀) := by
        simpa [pacSubtree, length_prefixWord] using mem_infinitePaths_iff_prefixWord.mp hq_mem s₀
      rw [pacStage_phase_false e s₀ hph_s₀, pacActive_false, List.mem_singleton] at hq_s₀
      rw [hbase_s₁, ← hq_s₀]; exact prefixWord_isPrefix_iff.mpr (by omega)
    | succ s hs ih =>
      obtain ⟨hph_s, hwit_s⟩ := pacStage_phase_witness e hs hph_s₁
      have hinv := pacStage_phase1_inv e s hph_s
      have hst_succ : pacStage e (s + 1) = pacStep e s (pacStage e s) := rfl
      rcases hst : pacStage e s with ⟨ph, wit, base, l0, l1, frz⟩
      rw [hst] at hph_s hwit_s hinv ih hst_succ; subst hph_s; subst hwit_s
      obtain ⟨hinv0, hinv1, hinv_frz, hinv_lt⟩ := hinv; rw [hst_succ, pacStep_true]
      cases heval : (Denumerable.ofNat Nat.Partrec.Code e).evaln s
          (Nat.pair n_e (e + 1 + base.length)) with
      | none => exact ih.trans (prefixWord_isPrefix_iff.mpr (Nat.le_succ s))
      | some v =>
        rw [hce] at heval
        have hsound := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr heval)
        rw [hce_eval, Part.mem_some_iff] at hsound
        have hb_eq : (v == Encodable.encode true) = q base.length := by
          dsimp only [q]; rw [hsound]; cases g n_e (e + 1 + base.length) <;> simp
        have hq_s : prefixWord q s ∈ pacActive (pacStage e s) := by
          simpa [pacSubtree, length_prefixWord] using mem_infinitePaths_iff_prefixWord.mp hq_mem s
        rw [hst, pacActive_true] at hq_s
        have hlt_pw : base.length < (prefixWord q s).length := by simpa using hinv_lt
        have hq_eq : prefixWord q s = cond (q base.length) l1 l0 := by
          rcases List.mem_cons.mp hq_s with h0 | h12
          · have h' : (base ++ [false])[base.length] = (prefixWord q s)[base.length]'hlt_pw := by
              simpa [h0] using hinv0.getElem (i := base.length) (by simp)
            rw [getElem_prefixWord] at h'
            simp [show q base.length = false by simpa using h'.symm, h0]
          · rcases List.mem_cons.mp h12 with h1 | hfrz_mem
            · have h' : (base ++ [true])[base.length] = (prefixWord q s)[base.length]'hlt_pw := by
                simpa [h1] using hinv1.getElem (i := base.length) (by simp)
              rw [getElem_prefixWord] at h'
              simp [show q base.length = true by simpa using h'.symm, h1]
            · exact (hinv_frz _ hfrz_mem ih).elim
        change cond (v == Encodable.encode true) l1 l0 <+: prefixWord q (s + 1)
        rw [hb_eq, ← hq_eq]; exact prefixWord_isPrefix_iff.mpr (Nat.le_succ s)
  · induction N with
    | zero => exact ⟨s₁, le_rfl, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨s, hs_ge, hs_len⟩ := ih
      by_cases h1 : N + 1 ≤ (pacStage e s).2.2.1.length
      · exact ⟨s, hs_ge, h1⟩
      · obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp
          (by rw [hce_eval n_e (e + 1 + N)]; exact Part.mem_some _)
        set t := max s t₀
        by_cases h2 : N + 1 ≤ (pacStage e t).2.2.1.length
        · exact ⟨t, hs_ge.trans (le_max_left s t₀), h2⟩
        · have hmono : (pacStage e s).2.2.1.length ≤ (pacStage e t).2.2.1.length :=
            pacStage_base_len_mono e (le_max_left s t₀) (pacStage_phase_witness e hs_ge hph_s₁).1
          have ht_eq : (pacStage e t).2.2.1.length = N := by omega
          obtain ⟨hph_t, hwit_t⟩ := pacStage_phase_witness e (hs_ge.trans (le_max_left s t₀)) hph_s₁
          have heval_t : (Denumerable.ofNat Nat.Partrec.Code e).evaln t
              (Nat.pair (pacStage e t).2.1 (e + 1 + (pacStage e t).2.2.1.length)) =
              some (Encodable.encode (g n_e (e + 1 + N))) := by
            rw [hce, hwit_t, ht_eq]
            exact Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (le_max_right s t₀) ht₀)
          have hstep_len := pacStage_step_base_len hph_t heval_t
          have hlt_t : N < t := ht_eq ▸ (pacStage_phase1_inv e t hph_t).2.2.2
          exact ⟨t + 1, hs_ge.trans ((le_max_left s t₀).trans (Nat.le_succ t)),
            by rw [hstep_len]; omega⟩

/-- **Goncharov–Nurtazin–Millar–Hirschfeldt Theorem**: there exists a nonempty computable PAC tree
`T` whose isolated paths admit no computable listing. -/
theorem exists_isPACTree_not_hasComputableListing :
    ∃ T : Set (List Bool), [] ∈ T ∧ IsPACTree T ∧ ¬ HasComputableListing (isolatedPaths T) := by
  refine ⟨pacTree, trivial, pacTree_isPACTree, fun ⟨g, hg_comp, hg_range⟩ ↦ ?_⟩
  have hcode_fn : Computable fun m : ℕ ↦ Encodable.encode (g m.unpair.1 m.unpair.2) :=
    Computable.encode.comp
      (hg_comp.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hcode_fn.partrec)
  let e := Encodable.encode c
  have hce : Denumerable.ofNat Nat.Partrec.Code e = c := Denumerable.ofNat_encode c
  have hce_eval : ∀ n j, c.eval (Nat.pair n j) = Part.some (Encodable.encode (g n j)) :=
    fun n j ↦ by simpa using congr_fun hc (Nat.pair n j)
  let τe := List.replicate e true ++ [false]
  have hτe_mem : τe ∈ pacTree := by
    dsimp only [pacTree, Set.mem_ofPred_eq]
    rw [show pacDecompose τe = some (e, []) by simpa [τe] using pacDecompose_stem e []]
    simp [pacSubtree, pacStage, pacActive_false]
  obtain ⟨p₀, hp₀_iso, hp₀_cyl⟩ := pacTree_isPACTree.exists_isolatedPath_mem_wordCylinder hτe_mem
  obtain ⟨n₀, hn₀⟩ : p₀ ∈ Set.range g := hg_range.symm ▸ hp₀_iso
  have hph1_ex : ∃ s, (pacStage e s).1 = true := by
    have hconv : ∀ j : Fin (e + 1), ∃ s, c.evaln s (Nat.pair n₀ j.1) =
        some (if j.1 < e then Encodable.encode true else Encodable.encode false) := fun j ↦ by
      have hgj : g n₀ j.1 = (if j.1 < e then true else false) := by
        rw [hn₀, PiNat.mem_wordCylinder_iff.mp hp₀_cyl j.1 (by simp [τe]; omega)]
        by_cases hje : j.1 < e <;> [simp [τe, List.getElem_append_left, hje];
          simp [τe, show j.1 = e by omega]]
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp
        (by rw [hce_eval n₀ j.1]; exact Part.mem_some _)
      exact ⟨s, by rw [Option.mem_def] at hs; rw [hs, hgj]; split_ifs <;> rfl⟩
    choose sf hsf using hconv; let S := max n₀ (Finset.univ.sup sf)
    by_cases hphS : (pacStage e S).1 = true
    · exact ⟨S, hphS⟩
    · refine ⟨S + 1, ?_⟩; change (pacStep e S (pacStage e S)).1 = true
      rw [pacStage_phase_false e S (Bool.eq_false_iff.mpr hphS), pacStep_false]
      have hchk : pacCheckPrefix e S n₀ = true := by
        simp only [pacCheckPrefix, hce, List.all_eq_true, List.mem_range, beq_iff_eq]
        exact fun j hj ↦ Option.mem_def.mp <| Nat.Partrec.Code.evaln_mono
          ((Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin (e + 1)))).trans (le_max_right _ _))
          (Option.mem_def.mpr (hsf ⟨j, hj⟩))
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
        (List.find?_isSome.mpr ⟨n₀, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)), hchk⟩)
      rw [hw]
  classical
  let s₁ := Nat.find hph1_ex; have hph_s₁ : (pacStage e s₁).1 = true := Nat.find_spec hph1_ex
  let n_e := (pacStage e s₁).2.1
  have hs₁_pos : 0 < s₁ := by
    by_contra h0; rw [show s₁ = 0 by omega] at hph_s₁; simp [pacStage] at hph_s₁
  obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs₁_pos)
  have hph_s₀ : (pacStage e s₀).1 = false := Bool.eq_false_iff.mpr (Nat.find_min hph1_ex (by omega))
  have hstep_s₁ : pacStage e s₁ = pacStep e s₀ (false, 0, List.replicate s₀ false, [], [], []) := by
    rw [hs₀, show pacStage e (s₀ + 1) = pacStep e s₀ (pacStage e s₀) from rfl,
      pacStage_phase_false e s₀ hph_s₀]
  have hfind_s₀ : (List.range (s₀ + 1)).find? (pacCheckPrefix e s₀) = some n_e := by
    rw [pacStep_false] at hstep_s₁
    cases hfind : (List.range (s₀ + 1)).find? (pacCheckPrefix e s₀) with
    | none => rw [hfind] at hstep_s₁; rw [hstep_s₁] at hph_s₁; simp at hph_s₁
    | some w =>
      rw [hfind] at hstep_s₁; exact congrArg some (show w = n_e by dsimp only [n_e]; rw [hstep_s₁])
  have hbase_s₁ : (pacStage e s₁).2.2.1 = List.replicate s₀ false := by
    rw [pacStep_false, hfind_s₀] at hstep_s₁; rw [hstep_s₁]
  have hn_e_pref : ∀ j < e + 1, g n_e j = (if j < e then true else false) := fun j hj ↦ by
    have hchk := List.find?_some hfind_s₀
    simp only [pacCheckPrefix, hce, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    have hsound := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr (hchk j hj))
    rw [hce_eval, Part.mem_some_iff] at hsound
    exact Encodable.encode_injective (by split_ifs at hsound ⊢ <;> exact hsound.symm)
  have hgn_e_iso : g n_e ∈ isolatedPaths pacTree := hg_range ▸ Set.mem_range_self n_e
  have hgn_e_true : ∀ i < e, g n_e i = true := fun i hi ↦ by simpa [hi] using hn_e_pref i (by omega)
  have hgn_e_false : g n_e e = false := by simpa using hn_e_pref e (Nat.lt_succ_self e)
  let q : ℕ → Bool := fun k ↦ g n_e (e + 1 + k)
  have hq_mem : q ∈ infinitePaths (pacSubtree e) :=
    mem_infinitePaths_iff_prefixWord.mpr fun k ↦ by
      have hmem := mem_infinitePaths_iff_prefixWord.mp hgn_e_iso.1 (e + 1 + k)
      dsimp only [pacTree, Set.mem_ofPred_eq] at hmem
      rwa [prefixWord_eq_stem_append (g n_e) e k hgn_e_true hgn_e_false, pacDecompose_stem] at hmem
  obtain ⟨hbase_pref_q, hbase_grows⟩ := pacStage_phase1_base_prefix_and_grows hce hce_eval hs₀
    hph_s₁ hph_s₀ hbase_s₁ hq_mem
  obtain ⟨_, M, hM⟩ := (IsBinaryTree.hasNoDeadEnds_isIsolatedPath_iff_no_splitting_above
    pacTree_bin_nd.1 pacTree_bin_nd.2).mp hgn_e_iso
  obtain ⟨s, hs_ge, hs_len⟩ := hbase_grows M
  have hph_s := (pacStage_phase_witness e hs_ge hph_s₁).1
  have hinv_s := pacStage_phase1_inv e s hph_s
  set base := (pacStage e s).2.2.1
  have hbase_eq_q : base = prefixWord q base.length := by
    have hpref := List.prefix_iff_eq_take.mp (hbase_pref_q s hs_ge)
    rwa [take_prefixWord q hinv_s.2.2.2.le] at hpref
  have hpw_ge : prefixWord (g n_e) (e + 1 + base.length) = τe ++ base := by
    rw [prefixWord_eq_stem_append (g n_e) e base.length hgn_e_true hgn_e_false, ← hbase_eq_q]
  have hact_mem : ∀ u, u ∈ pacActive (pacStage e s) → u ∈ pacSubtree e := fun u hu ↦ by
    dsimp only [pacSubtree, Set.mem_ofPred_eq]; rwa [(pacActive_props e s).1 u hu]
  have hsub : ∀ b : Bool, base ++ [b] ∈ pacSubtree e := fun b ↦ by
    rcases hst : pacStage e s with ⟨ph, _, _, l0, l1, _⟩
    rw [hst] at hph_s hinv_s; subst hph_s; cases b
    · exact isBinaryTree_iff.mp (pacSubtree_isBinaryTree e) hinv_s.1
        (hact_mem l0 (by simp [hst, pacActive_true]))
    · exact isBinaryTree_iff.mp (pacSubtree_isBinaryTree e) hinv_s.2.1
        (hact_mem l1 (by simp [hst, pacActive_true]))
  apply hM (e + 1 + base.length) (by omega); rw [hpw_ge]
  refine ⟨?_, ?_⟩ <;>
    (dsimp only [pacTree, Set.mem_ofPred_eq, τe]
     rw [List.append_assoc (List.replicate e true ++ [false]), pacDecompose_stem]; exact hsub _)

/-- Non-vacuity witness: there exists a nonempty PAC tree whose isolated paths admit a computable
listing (the single all-`false` ray). -/
theorem exists_isPACTree_hasComputableListing :
    ∃ T : Set (List Bool), [] ∈ T ∧ IsPACTree T ∧ HasComputableListing (isolatedPaths T) := by
  let T : Set (List Bool) := {σ : List Bool | σ = List.replicate σ.length false}
  have hbin : IsBinaryTree T := isBinaryTree_iff.mpr fun u v huv hv ↦ by
    dsimp only [T, Set.mem_ofPred_eq] at hv ⊢
    have hlen := huv.length_le; rw [List.prefix_iff_eq_take] at huv
    rw [huv, hv, List.take_replicate, Nat.min_eq_left hlen]; simp
  have hcomp : ComputablePred (· ∈ T) := ComputablePred.computable_iff.mpr
    ⟨fun σ ↦ decide (σ = List.replicate σ.length false),
      (Primrec.eq.decide.comp Primrec.id
        ((primrec_rep false).comp Primrec.list_length)).to_comp,
      funext fun σ ↦ propext (by simp [T])⟩
  have hnd : HasNoDeadEnds T := fun σ hσ ↦ Or.inl <| by
    dsimp only [T, Set.mem_ofPred_eq] at hσ ⊢
    rw [List.length_append, List.length_singleton, List.replicate_succ', ← hσ]
  have hpaths : infinitePaths T = {fun _ : ℕ ↦ false} := by
    ext p; simp only [mem_infinitePaths_iff_prefixWord, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ funext fun n ↦ ?_, fun hp n ↦ ?_⟩
    · have h := hp (n + 1); dsimp only [T, Set.mem_ofPred_eq] at h
      have hget := congr_arg (fun l : List Bool ↦ l.getD n true) h
      rw [getD_prefixWord p (Nat.lt_succ_self n), List.getD_eq_getElem _ _ (by simp)] at hget
      simpa using hget
    · subst hp; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hiso : isolatedPaths T = {fun _ : ℕ ↦ false} := by
    ext p; simp only [mem_isolatedPaths_iff, isIsolatedPath_iff, hpaths, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, 0, fun q hq _ ↦ hq.trans hp.symm⟩⟩
  refine ⟨T, by simp [T], ⟨hbin, hcomp, hnd, fun p hp ↦ ?_⟩, fun _ _ ↦ false,
    (Computable.const false).to₂, by rw [hiso]; ext p; simp⟩
  rw [hpaths, Set.mem_singleton_iff] at hp; rw [hp]; exact Computable.const false

/-- Non-tautology witness: the full binary tree `Set.univ` is a computable binary tree with no dead
ends that fails to be a PAC tree (since it contains non-computable infinite paths). -/
theorem exists_not_isPACTree :
    ∃ T : Set (List Bool), [] ∈ T ∧ IsBinaryTree T ∧ ComputablePred (· ∈ T) ∧
      HasNoDeadEnds T ∧ ¬ IsPACTree T := by
  refine ⟨Set.univ, trivial, by simp,
    ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true,
      funext fun _ ↦ propext (by simp)⟩,
    fun _ _ ↦ Or.inl trivial, fun hT ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_not_computable_bool
  exact hX (hT.2.2.2 X (by simp))

end NoComputableListing

end PaperLib.Computability
