/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SelfConjugate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Conjugate $6$-Cores, the Hanusa–Nath Positivity Conjecture, and Ternary Quadratic Forms

This module formalizes the Hanusa–Nath positivity conjecture for self-conjugate $6$-core Young
diagrams and integer partitions (`YoungDiagram.HanusaNathPositivityConjecture` and
`Nat.Partition.HanusaNathPositivityConjecture`), its ternary quadratic form reformulation
(`YoungDiagram.LiZhangZhuTernaryCoreConjecture`), and their unconditional equivalence via the
Ford–Mai–Sze main-diagonal hook characterization
(`YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`):

1. **Ternary arithmetic progression decomposition of self-conjugate $6$-cores**: every
   self-conjugate $6$-core Young diagram decomposes its main-diagonal hook set uniquely across
   the three $12$-congruence pairs $\{3, 9\}$, $\{5, 7\}$, and $\{1, 11\}$ into three arithmetic
   progressions of step $12$, yielding an unconditional bijection between sizes of
   self-conjugate $6$-cores and values of $6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$
   over $(k_1, k_2, k_3) \in \mathbb{Z}^3$
   (`YoungDiagram.exists_isSelfConjugate_isCore_six_card_iff_ternary`).
2. **Canonical open conjectures (`HanusaNathPositivityConjecture` and
   `LiZhangZhuTernaryCoreConjecture`)**: canonical `Prop` predicates stating that every natural
   number outside $\{2, 12, 13, 73\}$ is the size of a self-conjugate $6$-core partition and
   equivalently is represented by $6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$, together with
   unfolding APIs and the unconditional equivalence
   `YoungDiagram.hanusaNathPositivityConjecture_iff_liZhangZhuTernaryCoreConjecture`.
3. **Unconditional witnesses and exceptional exclusions**: positive witnesses for small sizes
   ($0, 1, 3, 4$) and unconditional proofs that $2, 12, 13, 73$ cannot be represented by
   $6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$ or realized as sizes of self-conjugate $6$-cores.

## Main definitions

* `YoungDiagram.HanusaNathPositivityConjecture`, `Nat.Partition.HanusaNathPositivityConjecture`:
  open Hanusa–Nath positivity conjecture for self-conjugate $6$-core Young diagrams and integer
  partitions.
* `YoungDiagram.LiZhangZhuTernaryCoreConjecture`: open ternary quadratic form conjecture asserting
  that $6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$ represents precisely
  $\mathbb{N} \setminus \{2, 12, 13, 73\}$.

## Main results

* `YoungDiagram.hanusaNathPositivityConjecture_def`,
  `YoungDiagram.hanusaNathPositivityConjecture_iff`,
  `YoungDiagram.liZhangZhuTernaryCoreConjecture_def`,
  `YoungDiagram.liZhangZhuTernaryCoreConjecture_iff`,
  `Nat.Partition.hanusaNathPositivityConjecture_def`,
  `Nat.Partition.hanusaNathPositivityConjecture_iff`: definitional and `iff` characterizations of
  the conjecture predicates.
* `YoungDiagram.exists_isSelfConjugate_isCore_six_card_iff_ternary`,
  `YoungDiagram.exists_isSelfConjugate_isCore_six_card_iff_partition`: unconditional ternary
  quadratic form and partition equivalences for self-conjugate $6$-core sizes.
* `YoungDiagram.hanusaNathPositivityConjecture_iff_partition`,
  `YoungDiagram.hanusaNathPositivityConjecture_iff_liZhangZhuTernaryCoreConjecture`: unconditional
  equivalences among the diagram, partition, and ternary quadratic form formulations.
* `YoungDiagram.exists_isSelfConjugate_isCore_six_small`,
  `YoungDiagram.not_exists_ternary_exceptional`,
  `YoungDiagram.not_exists_isSelfConjugate_isCore_six_exceptional`: unconditional witnesses for
  `0, 1, 3, 4` and exclusions for `2, 12, 13, 73`.

## Implementation notes

Theorem proofs remain unexposed inside a plain `public section`, with `@[expose]` placed only on
the three open-conjecture definitions so callers can unfold them definitionally while preserving
existing API compatibility.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, Cambridge, 1984,
  `doi:10.1017/cbo9780511608650`.
* B. Ford, H. Mai, and L. Sze, *Self-conjugate simultaneous $p$- and $q$-core partitions and
  blocks of $A_n$*, J. Number Theory **129** (2009), no. 4, 858–865,
  `doi:10.1016/j.jnt.2008.09.012`.
* F. Garvan, D. Kim, and D. Stanton, *Cranks and $t$-cores*, Invent. Math. **101** (1990), no. 1,
  1–17, `doi:10.1007/bf01231493`.
* C. R. H. Hanusa and R. Nath, *The number of self-conjugate core partitions*, J. Number Theory
  **133** (2013), no. 2, 751–768.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Cambridge University
  Press, Cambridge, 1984, `doi:10.1017/cbo9781107340732`.

## Tags

Young diagram, integer partition, self-conjugate, 6-core, ternary quadratic form, Hanusa-Nath
-/

public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### Open Conjectures on Self-Conjugate $6$-Cores -/

/-- **Hanusa–Nath positivity conjecture** (Hanusa–Nath, *J. Number Theory* 133 (2013), 751–768;
open problem): the sizes of self-conjugate $6$-core Young diagrams are precisely
$\mathbb{N} \setminus \{2, 12, 13, 73\}$. -/
@[expose] def HanusaNathPositivityConjecture : Prop :=
  ∀ n : ℕ, (∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n) ↔
    n ∉ ({2, 12, 13, 73} : Finset ℕ)

/-- Definitional expansion of `YoungDiagram.HanusaNathPositivityConjecture`. -/
theorem hanusaNathPositivityConjecture_def :
    HanusaNathPositivityConjecture =
      (∀ n : ℕ, (∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n) ↔
        n ∉ ({2, 12, 13, 73} : Finset ℕ)) := rfl

/-- Characterization of `YoungDiagram.HanusaNathPositivityConjecture`. -/
theorem hanusaNathPositivityConjecture_iff :
    HanusaNathPositivityConjecture ↔
      ∀ n : ℕ, (∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n) ↔
        n ∉ ({2, 12, 13, 73} : Finset ℕ) := Iff.rfl

/-- **Ternary quadratic form conjecture for self-conjugate $6$-cores** (open problem): the
natural numbers represented by the ternary quadratic polynomial
$6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$ for $(k_1, k_2, k_3) \in \mathbb{Z}^3$ are
precisely $\mathbb{N} \setminus \{2, 12, 13, 73\}$. -/
@[expose] def LiZhangZhuTernaryCoreConjecture : Prop :=
  ∀ n : ℕ,
    (∃ k₁ k₂ k₃ : ℤ, (n : ℤ) = 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃) ↔
      n ∉ ({2, 12, 13, 73} : Finset ℕ)

/-- Definitional expansion of `YoungDiagram.LiZhangZhuTernaryCoreConjecture`. -/
theorem liZhangZhuTernaryCoreConjecture_def :
    LiZhangZhuTernaryCoreConjecture =
      (∀ n : ℕ,
        (∃ k₁ k₂ k₃ : ℤ, (n : ℤ) = 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃) ↔
          n ∉ ({2, 12, 13, 73} : Finset ℕ)) := rfl

/-- Characterization of `YoungDiagram.LiZhangZhuTernaryCoreConjecture`. -/
theorem liZhangZhuTernaryCoreConjecture_iff :
    LiZhangZhuTernaryCoreConjecture ↔
      ∀ n : ℕ,
        (∃ k₁ k₂ k₃ : ℤ, (n : ℤ) = 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃) ↔
          n ∉ ({2, 12, 13, 73} : Finset ℕ) := Iff.rfl

end YoungDiagram

namespace Nat.Partition

/-- **Hanusa–Nath positivity conjecture** for integer partitions (Hanusa–Nath, 2013; open problem):
for every `n : ℕ`, there exists a self-conjugate $6$-core partition of `n` if and only if
`n ∉ {2, 12, 13, 73}`. -/
@[expose] def HanusaNathPositivityConjecture : Prop :=
  ∀ n : ℕ, (∃ p : n.Partition, p.IsSelfConjugate ∧ p.IsCore 6) ↔
    n ∉ ({2, 12, 13, 73} : Finset ℕ)

/-- Definitional expansion of `Nat.Partition.HanusaNathPositivityConjecture`. -/
theorem hanusaNathPositivityConjecture_def :
    HanusaNathPositivityConjecture =
      (∀ n : ℕ, (∃ p : n.Partition, p.IsSelfConjugate ∧ p.IsCore 6) ↔
        n ∉ ({2, 12, 13, 73} : Finset ℕ)) := rfl

/-- Characterization of `Nat.Partition.HanusaNathPositivityConjecture`. -/
theorem hanusaNathPositivityConjecture_iff :
    HanusaNathPositivityConjecture ↔
      ∀ n : ℕ, (∃ p : n.Partition, p.IsSelfConjugate ∧ p.IsCore 6) ↔
        n ∉ ({2, 12, 13, 73} : Finset ℕ) := Iff.rfl

end Nat.Partition

namespace YoungDiagram

/-! ### Arithmetic Progression Decomposition of Self-Conjugate $6$-Cores -/

private def apBranch (rNeg rPos : ℕ) (k : ℤ) : Finset ℕ :=
  if 0 ≤ k then
    (Finset.range k.toNat).image fun s ↦ 12 * s + rPos
  else
    (Finset.range (-k).toNat).image fun s ↦ 12 * s + rNeg

private theorem mem_image_twelve_mul_add_iff {r m h : ℕ} (hr : r < 12) :
    h ∈ (Finset.range m).image (fun s ↦ 12 * s + r) ↔ h % 12 = r ∧ h / 12 < m := by
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨_, _, hEq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, hd⟩ ↦ ⟨h / 12, hd, by omega⟩⟩

private theorem mem_apBranch_iff {rNeg rPos : ℕ} (hNeg : rNeg < 12) (hPos : rPos < 12)
    (k : ℤ) (h : ℕ) :
    h ∈ apBranch rNeg rPos k ↔
      (0 ≤ k ∧ h % 12 = rPos ∧ h / 12 < k.toNat) ∨
        (k < 0 ∧ h % 12 = rNeg ∧ h / 12 < (-k).toNat) := by
  dsimp only [apBranch]
  split_ifs with hk
  · simp only [mem_image_twelve_mul_add_iff hPos, hk, true_and, not_lt.mpr hk, false_and, or_false]
  · simp only [mem_image_twelve_mul_add_iff hNeg, hk, false_and, not_le.mp hk, true_and, false_or]

private theorem mem_apBranch_of_nonneg {rNeg rPos : ℕ} (hPos : rPos < 12)
    {k : ℤ} (hk : 0 ≤ k) (h : ℕ) :
    h ∈ apBranch rNeg rPos k ↔ h % 12 = rPos ∧ h / 12 < k.toNat := by
  dsimp only [apBranch]
  split_ifs
  exact mem_image_twelve_mul_add_iff hPos

private theorem mem_apBranch_of_neg {rNeg rPos : ℕ} (hNeg : rNeg < 12)
    {k : ℤ} (hk : k < 0) (h : ℕ) :
    h ∈ apBranch rNeg rPos k ↔ h % 12 = rNeg ∧ h / 12 < (-k).toNat := by
  dsimp only [apBranch]
  split_ifs
  · exact False.elim ((not_le.mpr hk) ‹_›)
  · exact mem_image_twelve_mul_add_iff hNeg

private theorem mem_apBranch_mod {rNeg rPos : ℕ} (hNeg : rNeg < 12) (hPos : rPos < 12)
    {k : ℤ} {a : ℕ} (ha : a ∈ apBranch rNeg rPos k) : a % 12 = rPos ∨ a % 12 = rNeg := by
  rw [mem_apBranch_iff hNeg hPos] at ha
  rcases ha with ⟨_, hm, _⟩ | ⟨_, hm, _⟩ <;> [exact Or.inl hm; exact Or.inr hm]

private theorem apBranch_odd {rNeg rPos : ℕ} (hNeg : Odd rNeg) (hPos : Odd rPos) (k : ℤ)
    {h : ℕ} (hh : h ∈ apBranch rNeg rPos k) : Odd h := by
  dsimp only [apBranch] at hh
  split_ifs at hh <;> obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hh
  · obtain ⟨m, rfl⟩ := hPos; exact ⟨6 * s + m, by omega⟩
  · obtain ⟨m, rfl⟩ := hNeg; exact ⟨6 * s + m, by omega⟩

private theorem apBranch_downClosed {rNeg rPos : ℕ} (hNeg : rNeg < 12) (hPos : rPos < 12)
    (k : ℤ) {h : ℕ} (hh : h ∈ apBranch rNeg rPos k) (hgt : 12 < h) :
    h - 12 ∈ apBranch rNeg rPos k := by
  rw [mem_apBranch_iff hNeg hPos] at hh ⊢
  rcases hh with ⟨hk, hmod, hdiv⟩ | ⟨hk, hmod, hdiv⟩
  · exact Or.inl ⟨hk, by omega, by omega⟩
  · exact Or.inr ⟨hk, by omega, by omega⟩

private theorem apBranch_not_dvd_add {rNeg rPos : ℕ} (hNeg : rNeg < 12) (hPos : rPos < 12)
    (hN0 : 0 < rNeg) (hP0 : 0 < rPos) (hN6 : rNeg ≠ 6) (hP6 : rPos ≠ 6)
    (k : ℤ) {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ apBranch rNeg rPos k) (hh₂ : h₂ ∈ apBranch rNeg rPos k) :
    ¬ (12 ∣ h₁ + h₂) := by
  intro hdvd
  have : (h₁ + h₂) % 12 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [mem_apBranch_iff hNeg hPos] at hh₁ hh₂
  rcases hh₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hh₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private theorem apBranch_not_dvd_add_diff {rN₁ rP₁ rN₂ rP₂ : ℕ}
    (hN₁ : rN₁ < 12) (hP₁ : rP₁ < 12) (hN₂ : rN₂ < 12) (hP₂ : rP₂ < 12)
    (hdiff : (rN₁ + rN₂) % 12 ≠ 0 ∧ (rN₁ + rP₂) % 12 ≠ 0 ∧
      (rP₁ + rN₂) % 12 ≠ 0 ∧ (rP₁ + rP₂) % 12 ≠ 0)
    {k₁ k₂ : ℤ} {h₁ h₂ : ℕ}
    (hh₁ : h₁ ∈ apBranch rN₁ rP₁ k₁) (hh₂ : h₂ ∈ apBranch rN₂ rP₂ k₂) :
    ¬ (12 ∣ h₁ + h₂) := by
  intro hdvd
  have : (h₁ + h₂) % 12 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases mem_apBranch_mod hN₁ hP₁ hh₁ with hm₁ | hm₁ <;>
    rcases mem_apBranch_mod hN₂ hP₂ hh₂ with hm₂ | hm₂ <;> omega

private theorem sum_apBranch {rNeg rPos : ℕ}
    (hsum : rNeg + rPos = 12) (k : ℤ) :
    ((∑ h ∈ apBranch rNeg rPos k, h : ℕ) : ℤ) =
      6 * k ^ 2 + ((rPos : ℤ) - 6) * k := by
  have hsum_ap : ∀ (r m : ℕ),
      ((∑ s ∈ Finset.range m, (12 * s + r) : ℕ) : ℤ) =
        6 * (m : ℤ) ^ 2 + ((r : ℤ) - 6) * (m : ℤ) := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih]
      push_cast
      ring
  dsimp only [apBranch]
  split_ifs with hk
  · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), hsum_ap rPos k.toNat,
      Int.toNat_of_nonneg hk]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), hsum_ap rNeg (-k).toNat,
      Int.toNat_of_nonneg (by omega), show (rNeg : ℤ) - 6 = -((rPos : ℤ) - 6) by omega]
    ring

private def ternaryHookFinset (k₁ k₂ k₃ : ℤ) : Finset ℕ :=
  apBranch 3 9 k₁ ∪ apBranch 5 7 k₂ ∪ apBranch 1 11 k₃

private theorem ternaryHookFinset_odd (k₁ k₂ k₃ : ℤ) :
    ∀ h ∈ ternaryHookFinset k₁ k₂ k₃, Odd h := by
  intro h hh
  simp only [ternaryHookFinset, Finset.mem_union] at hh
  rcases hh with (hh | hh) | hh
  · exact apBranch_odd ⟨1, rfl⟩ ⟨4, rfl⟩ k₁ hh
  · exact apBranch_odd ⟨2, rfl⟩ ⟨3, rfl⟩ k₂ hh
  · exact apBranch_odd ⟨0, rfl⟩ ⟨5, rfl⟩ k₃ hh

private theorem ternaryHookFinset_downClosed (k₁ k₂ k₃ : ℤ) :
    ∀ h ∈ ternaryHookFinset k₁ k₂ k₃, 12 < h → h - 12 ∈ ternaryHookFinset k₁ k₂ k₃ := by
  intro h hh hgt
  simp only [ternaryHookFinset, Finset.mem_union] at hh ⊢
  rcases hh with (hh | hh) | hh
  · exact Or.inl (Or.inl (apBranch_downClosed (by omega) (by omega) k₁ hh hgt))
  · exact Or.inl (Or.inr (apBranch_downClosed (by omega) (by omega) k₂ hh hgt))
  · exact Or.inr (apBranch_downClosed (by omega) (by omega) k₃ hh hgt)

private theorem ternaryHookFinset_not_dvd_add (k₁ k₂ k₃ : ℤ) :
    ∀ h₁ ∈ ternaryHookFinset k₁ k₂ k₃, ∀ h₂ ∈ ternaryHookFinset k₁ k₂ k₃, ¬ (12 ∣ h₁ + h₂) := by
  intro h₁ hh₁ h₂ hh₂
  simp only [ternaryHookFinset, Finset.mem_union] at hh₁ hh₂
  rcases hh₁ with (h1 | h1) | h1 <;> rcases hh₂ with (h2 | h2) | h2
  · exact apBranch_not_dvd_add (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      k₁ h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      k₂ h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add_diff (by omega) (by omega) (by omega) (by omega) (by decide) h1 h2
  · exact apBranch_not_dvd_add (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      k₃ h1 h2

private theorem sum_ternaryHookFinset (k₁ k₂ k₃ : ℤ) :
    ((∑ h ∈ ternaryHookFinset k₁ k₂ k₃, h : ℕ) : ℤ) =
      6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃ := by
  have hd12 : Disjoint (apBranch 3 9 k₁) (apBranch 5 7 k₂) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hm1 := mem_apBranch_mod (by omega : 3 < 12) (by omega : 9 < 12) ha1
    have hm2 := mem_apBranch_mod (by omega : 5 < 12) (by omega : 7 < 12) ha2
    omega
  have hd123 : Disjoint (apBranch 3 9 k₁ ∪ apBranch 5 7 k₂) (apBranch 1 11 k₃) := by
    rw [Finset.disjoint_left]
    intro a ha12 ha3
    rw [Finset.mem_union] at ha12
    have hm3 := mem_apBranch_mod (by omega : 1 < 12) (by omega : 11 < 12) ha3
    rcases ha12 with ha1 | ha2
    · have hm1 := mem_apBranch_mod (by omega : 3 < 12) (by omega : 9 < 12) ha1
      omega
    · have hm2 := mem_apBranch_mod (by omega : 5 < 12) (by omega : 7 < 12) ha2
      omega
  rw [ternaryHookFinset, Finset.sum_union hd123, Finset.sum_union hd12,
    Nat.cast_add, Nat.cast_add,
    sum_apBranch (by omega) k₁,
    sum_apBranch (by omega) k₂,
    sum_apBranch (by omega) k₃]
  ring

private theorem ap_filter_eq_image {S : Finset ℕ} {r rNeg rPos : ℕ}
    (hdown : ∀ a b : ℕ, a ≤ b → 12 * b + r ∈ S → 12 * a + r ∈ S)
    (hr : r < 12) (hmem : r = rNeg ∨ r = rPos)
    (honly : ∀ h ∈ S, (h % 12 = rNeg ∨ h % 12 = rPos) → h % 12 = r) :
    S.filter (fun h ↦ h % 12 = rNeg ∨ h % 12 = rPos) =
      (Finset.range (S.filter (fun h ↦ h % 12 = rNeg ∨ h % 12 = rPos)).card).image
        (fun s ↦ 12 * s + r) := by
  let F := S.filter (fun h ↦ h % 12 = rNeg ∨ h % 12 = rPos)
  have hF_eq : F = S.filter (fun h ↦ h % 12 = r) := by
    ext h
    simp only [F, Finset.mem_filter]
    exact ⟨fun ⟨hh, hm⟩ ↦ ⟨hh, honly h hh hm⟩, fun ⟨hh, hm⟩ ↦ ⟨hh,
      by rcases hmem with rfl | rfl <;> [exact Or.inl hm; exact Or.inr hm]⟩⟩
  have hF_sub : F ⊆ (Finset.range F.card).image (fun s ↦ 12 * s + r) := by
    intro x hx
    rw [hF_eq, Finset.mem_filter] at hx
    have himg : (Finset.range (x / 12 + 1)).image (fun s ↦ 12 * s + r) ⊆ F := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hs
      rw [hF_eq, Finset.mem_filter]
      refine ⟨hdown s (x / 12) (by omega) ?_, by omega⟩
      convert hx.1 using 1
      omega
    have hcard_le := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
      Finset.card_range] at hcard_le
    exact Finset.mem_image.mpr ⟨x / 12, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard_eq : F.card = ((Finset.range F.card).image (fun s ↦ 12 * s + r)).card := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
      Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hF_sub hcard_eq.ge

private theorem exists_apBranch_of_pair {S : Finset ℕ}
    (hsub : ∀ h ∈ S, 12 < h → h - 12 ∈ S)
    (hndvd : ∀ h₁ ∈ S, ∀ h₂ ∈ S, ¬ (12 ∣ h₁ + h₂))
    {rNeg rPos : ℕ} (hNeg : rNeg < 12) (hPos : rPos < 12) (hsum : rNeg + rPos = 12) :
    ∃ k : ℤ, S.filter (fun h ↦ h % 12 = rNeg ∨ h % 12 = rPos) = apBranch rNeg rPos k := by
  have hbase : ∀ (r : ℕ), 0 < r → r < 12 → ∀ s : ℕ, 12 * s + r ∈ S → r ∈ S := by
    intro r h0 hr s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      have hprev : 12 * (s + 1) + r - 12 ∈ S := hsub _ hs (by omega)
      rw [show 12 * (s + 1) + r - 12 = 12 * s + r by omega] at hprev
      exact ih hprev
  have hdown : ∀ (r : ℕ), 0 < r → r < 12 →
      ∀ a b : ℕ, a ≤ b → 12 * b + r ∈ S → 12 * a + r ∈ S := by
    intro r h0 hr a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      intro hb
      have hprev := hsub _ hb (by omega)
      rw [show 12 * (a + (d + 1)) + r - 12 = 12 * (a + d) + r by omega] at hprev
      exact ih (by omega) hprev
  have hnot_both : ¬ ((∃ h₁ ∈ S, h₁ % 12 = rNeg) ∧ (∃ h₂ ∈ S, h₂ % 12 = rPos)) := by
    rintro ⟨⟨h₁, hh₁, hm₁⟩, ⟨h₂, hh₂, hm₂⟩⟩
    exact hndvd rNeg (hbase rNeg (by omega) hNeg (h₁ / 12)
        (by rwa [show 12 * (h₁ / 12) + rNeg = h₁ by omega]))
      rPos (hbase rPos (by omega) hPos (h₂ / 12)
        (by rwa [show 12 * (h₂ / 12) + rPos = h₂ by omega])) ⟨1, by omega⟩
  let F := S.filter (fun h ↦ h % 12 = rNeg ∨ h % 12 = rPos)
  by_cases hNegEx : ∃ h ∈ S, h % 12 = rNeg
  · have hF_img := ap_filter_eq_image (hdown rNeg (by omega) hNeg) hNeg (Or.inl rfl)
      (fun h hh hm ↦ hm.elim id (fun hp ↦ False.elim (hnot_both ⟨hNegEx, ⟨h, hh, hp⟩⟩)))
    refine ⟨-(F.card : ℤ), ?_⟩
    have hneg_lt : (-(F.card : ℤ)) < 0 := by
      have hpos : 0 < F.card := Finset.card_pos.mpr (by
        obtain ⟨h, hh, hm⟩ := hNegEx; exact ⟨h, Finset.mem_filter.mpr ⟨hh, Or.inl hm⟩⟩)
      omega
    ext h
    rw [mem_apBranch_of_neg hNeg hneg_lt, hF_img, mem_image_twelve_mul_add_iff hNeg,
      show (-(-(F.card : ℤ))).toNat = F.card by omega]
  · have hF_img := ap_filter_eq_image (hdown rPos (by omega) hPos) hPos (Or.inr rfl)
      (fun h hh hm ↦ hm.elim (fun hn ↦ False.elim (hNegEx ⟨h, hh, hn⟩)) id)
    refine ⟨(F.card : ℤ), ?_⟩
    have hpos_le : (0 : ℤ) ≤ (F.card : ℤ) := Nat.cast_nonneg _
    ext h
    rw [mem_apBranch_of_nonneg hPos hpos_le, hF_img, mem_image_twelve_mul_add_iff hPos,
      Int.toNat_natCast]

/-- **Unconditional ternary quadratic form characterization of self-conjugate $6$-core sizes**:
for every `n : ℕ`, there exists a self-conjugate $6$-core Young diagram of size `n` if and only if
`n = 6(k₁² + k₂² + k₃²) + 3k₁ + k₂ + 5k₃` for some integers `k₁, k₂, k₃ : ℤ`. -/
theorem exists_isSelfConjugate_isCore_six_card_iff_ternary (n : ℕ) :
    (∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n) ↔
      ∃ k₁ k₂ k₃ : ℤ, (n : ℤ) = 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃ := by
  constructor
  · -- Step 1: Decompose `μ.mainDiagHooks` across the three `mod 12` complementary pairs.
    rintro ⟨μ, hsc, hcore, rfl⟩
    rw [hsc.isCore_iff_mainDiagHooks] at hcore
    obtain ⟨hsub, hndvd⟩ := hcore
    obtain ⟨k₁, hk₁⟩ := exists_apBranch_of_pair hsub hndvd
      (by omega : 3 < 12) (by omega : 9 < 12) (by omega : 3 + 9 = 12)
    obtain ⟨k₂, hk₂⟩ := exists_apBranch_of_pair hsub hndvd
      (by omega : 5 < 12) (by omega : 7 < 12) (by omega : 5 + 7 = 12)
    obtain ⟨k₃, hk₃⟩ := exists_apBranch_of_pair hsub hndvd
      (by omega : 1 < 12) (by omega : 11 < 12) (by omega : 1 + 11 = 12)
    have hS : μ.mainDiagHooks = ternaryHookFinset k₁ k₂ k₃ := by
      rw [ternaryHookFinset, ← hk₁, ← hk₂, ← hk₃]
      ext h
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh
        obtain ⟨m, hm⟩ := hsc.odd_of_mem_mainDiagHooks hh
        have hmod : h % 12 = 1 ∨ h % 12 = 3 ∨ h % 12 = 5 ∨
            h % 12 = 7 ∨ h % 12 = 9 ∨ h % 12 = 11 := by omega
        rcases hmod with h1 | h3 | h5 | h7 | h9 | h11
        · exact Or.inr ⟨hh, Or.inl h1⟩
        · exact Or.inl (Or.inl ⟨hh, Or.inl h3⟩)
        · exact Or.inl (Or.inr ⟨hh, Or.inl h5⟩)
        · exact Or.inl (Or.inr ⟨hh, Or.inr h7⟩)
        · exact Or.inl (Or.inl ⟨hh, Or.inr h9⟩)
        · exact Or.inr ⟨hh, Or.inr h11⟩
      · rintro ((⟨hh, _⟩ | ⟨hh, _⟩) | ⟨hh, _⟩) <;> exact hh
    refine ⟨k₁, k₂, k₃, ?_⟩
    rw [card_eq_sum_mainDiagHooks, hS, sum_ternaryHookFinset]
  · -- Step 2: Reconstruct a self-conjugate $6$-core diagram from `ternaryHookFinset k₁ k₂ k₃`.
    rintro ⟨k₁, k₂, k₃, hn⟩
    let S := ternaryHookFinset k₁ k₂ k₃
    have hodd : ∀ h ∈ S, Odd h := ternaryHookFinset_odd k₁ k₂ k₃
    let μ := ofMainDiagHooks S
    have hsc : μ.IsSelfConjugate := isSelfConjugate_ofMainDiagHooks S
    have hmd : μ.mainDiagHooks = S := mainDiagHooks_ofMainDiagHooks hodd
    have hcore : μ.IsCore 6 := by
      rw [hsc.isCore_iff_mainDiagHooks, hmd]
      exact ⟨ternaryHookFinset_downClosed k₁ k₂ k₃, ternaryHookFinset_not_dvd_add k₁ k₂ k₃⟩
    have hcard : μ.card = n := by
      have hz : (μ.card : ℤ) = (n : ℤ) := by
        rw [card_ofMainDiagHooks hodd, sum_ternaryHookFinset, ← hn]
      exact Int.ofNat.inj hz
    exact ⟨μ, hsc, hcore, hcard⟩

/-- Bridge between Young diagram and integer partition formulations of self-conjugate $6$-cores. -/
theorem exists_isSelfConjugate_isCore_six_card_iff_partition (n : ℕ) :
    (∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n) ↔
      ∃ p : n.Partition, p.IsSelfConjugate ∧ p.IsCore 6 := by
  constructor
  · rintro ⟨μ, hsc, hcore, rfl⟩
    rcases hpair : Nat.Partition.selfConjugateEquivYoungDiagram.symm ⟨μ, hsc⟩ with ⟨m, p⟩
    have hm : m = μ.card := by
      simpa [hpair] using Nat.Partition.selfConjugateEquivYoungDiagram_symm_fst ⟨μ, hsc⟩
    subst hm
    have hinv := Nat.Partition.selfConjugateEquivYoungDiagram.apply_symm_apply ⟨μ, hsc⟩
    rw [hpair] at hinv
    have hx_eq : YoungDiagram.ofPartition p.1 = μ := congrArg Subtype.val hinv
    refine ⟨p.1, p.2, ?_⟩
    rw [Nat.Partition.isCore_iff, hx_eq]
    exact hcore
  · rintro ⟨p, hsc, hcore⟩
    exact ⟨YoungDiagram.ofPartition p, Nat.Partition.isSelfConjugate_iff_ofPartition.mp hsc,
      Nat.Partition.isCore_iff.mp hcore, YoungDiagram.card_ofPartition p⟩

/-- Equivalence between Young diagram and integer partition formulations of the Hanusa–Nath
positivity conjecture. -/
theorem hanusaNathPositivityConjecture_iff_partition :
    HanusaNathPositivityConjecture ↔ Nat.Partition.HanusaNathPositivityConjecture := by
  rw [hanusaNathPositivityConjecture_def, Nat.Partition.hanusaNathPositivityConjecture_def]
  refine forall_congr' fun _ ↦ ?_
  rw [exists_isSelfConjugate_isCore_six_card_iff_partition]

/-- **Equivalence of the Hanusa–Nath positivity conjecture and the ternary quadratic form
conjecture** (`YoungDiagram.LiZhangZhuTernaryCoreConjecture`). -/
theorem hanusaNathPositivityConjecture_iff_liZhangZhuTernaryCoreConjecture :
    HanusaNathPositivityConjecture ↔ LiZhangZhuTernaryCoreConjecture := by
  rw [hanusaNathPositivityConjecture_def, liZhangZhuTernaryCoreConjecture_def]
  refine forall_congr' fun _ ↦ ?_
  rw [exists_isSelfConjugate_isCore_six_card_iff_ternary]

/-! ### Unconditional Small Witnesses and Exceptional Exclusions -/

/-- **Positive witnesses**: `0`, `1`, `3`, and `4` are realized as sizes of self-conjugate
$6$-core Young diagrams. -/
theorem exists_isSelfConjugate_isCore_six_small :
    ∀ n ∈ ({0, 1, 3, 4} : Finset ℕ),
      ∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n := by
  intro n hn
  rw [exists_isSelfConjugate_isCore_six_card_iff_ternary]
  fin_cases hn
  · exact ⟨0, 0, 0, by norm_num⟩
  · exact ⟨0, 0, -1, by norm_num⟩
  · exact ⟨-1, 0, 0, by norm_num⟩
  · exact ⟨-1, 0, -1, by norm_num⟩

private theorem ternary_ne_of_le_73 (x : ℕ) (hx : x ≤ 73) (k₁ k₂ k₃ : ℤ)
    (heq : 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃ = (x : ℤ)) :
    k₁ ∈ Finset.Icc (-3) 3 ∧ k₂ ∈ Finset.Icc (-3) 3 ∧ k₃ ∈ Finset.Icc (-3) 3 := by
  have hsq : (12 * k₁ + 3) ^ 2 + (12 * k₂ + 1) ^ 2 + (12 * k₃ + 5) ^ 2 =
      24 * (x : ℤ) + 35 := by
    calc (12 * k₁ + 3) ^ 2 + (12 * k₂ + 1) ^ 2 + (12 * k₃ + 5) ^ 2
        = 24 * (6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃) + 35 := by ring
      _ = 24 * (x : ℤ) + 35 := by rw [heq]
  have hb1 : 9 ≤ (12 * k₁ + 3) ^ 2 := by
    rcases le_or_gt k₁ (-1) with _ | _ <;> nlinarith
  have hb2 : 1 ≤ (12 * k₂ + 1) ^ 2 := by
    rcases le_or_gt k₂ (-1) with _ | _ <;> nlinarith
  have hb3 : 25 ≤ (12 * k₃ + 5) ^ 2 := by
    rcases le_or_gt k₃ (-1) with _ | _ <;> nlinarith
  have hx' : (x : ℤ) ≤ 73 := Int.ofNat_le.mpr hx
  have hk1_sq : (12 * k₁ + 3) ^ 2 ≤ 1761 := by linarith only [hsq, hb2, hb3, hx']
  have hk2_sq : (12 * k₂ + 1) ^ 2 ≤ 1753 := by linarith only [hsq, hb1, hb3, hx']
  have hk3_sq : (12 * k₃ + 5) ^ 2 ≤ 1777 := by linarith only [hsq, hb1, hb2, hx']
  exact ⟨Finset.mem_Icc.mpr ⟨by nlinarith only [hk1_sq], by nlinarith only [hk1_sq]⟩,
    Finset.mem_Icc.mpr ⟨by nlinarith only [hk2_sq], by nlinarith only [hk2_sq]⟩,
    Finset.mem_Icc.mpr ⟨by nlinarith only [hk3_sq], by nlinarith only [hk3_sq]⟩⟩

/-- **Exceptional exclusions (ternary form)**: none of `2`, `12`, `13`, `73` can be written as
$6(k_1^2 + k_2^2 + k_3^2) + 3k_1 + k_2 + 5k_3$ for integers $k_1, k_2, k_3 \in \mathbb{Z}$. -/
theorem not_exists_ternary_exceptional :
    ∀ n ∈ ({2, 12, 13, 73} : Finset ℕ),
      ¬ ∃ k₁ k₂ k₃ : ℤ, (n : ℤ) = 6 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) + 3 * k₁ + k₂ + 5 * k₃ := by
  intro n hn ⟨k₁, k₂, k₃, heq⟩
  -- Step 1: Bound `k₁, k₂, k₃ ∈ [-3, 3]` for `n ≤ 73` via completing the square.
  have hnle : n ≤ 73 := by fin_cases hn <;> omega
  obtain ⟨h1, h2, h3⟩ := ternary_ne_of_le_73 n hnle k₁ k₂ k₃ heq.symm
  -- Step 2: Check `n ∈ {2, 12, 13}` in `[-1, 1]^3` and `n = 73` across split `[-3, 3]^3` boxes.
  have hsmall : ∀ x ∈ ({2, 12, 13} : Finset ℕ), ∀ a b c : ℤ,
      6 * (a ^ 2 + b ^ 2 + c ^ 2) + 3 * a + b + 5 * c ≠ (x : ℤ) := by
    intro x hx a b c hval
    have hsq : (12 * a + 3) ^ 2 + (12 * b + 1) ^ 2 + (12 * c + 5) ^ 2 = 24 * (x : ℤ) + 35 := by
      calc (12 * a + 3) ^ 2 + (12 * b + 1) ^ 2 + (12 * c + 5) ^ 2
          = 24 * (6 * (a ^ 2 + b ^ 2 + c ^ 2) + 3 * a + b + 5 * c) + 35 := by ring
        _ = 24 * (x : ℤ) + 35 := by rw [hval]
    have hxle : (x : ℤ) ≤ 13 := by fin_cases hx <;> omega
    have ha1 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb1 : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hc1 : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hcheck81 : ∀ y ∈ ({2, 12, 13} : Finset ℕ),
        ∀ u ∈ Finset.Icc (-1 : ℤ) 1, ∀ v ∈ Finset.Icc (-1 : ℤ) 1,
          ∀ w ∈ Finset.Icc (-1 : ℤ) 1,
            6 * (u ^ 2 + v ^ 2 + w ^ 2) + 3 * u + v + 5 * w ≠ (y : ℤ) := by decide
    exact hcheck81 x hx a (Finset.mem_Icc.mpr ha1) b (Finset.mem_Icc.mpr hb1)
      c (Finset.mem_Icc.mpr hc1) hval
  have h73_neg : ∀ a ∈ Finset.Icc (-3 : ℤ) 0, ∀ b ∈ Finset.Icc (-3 : ℤ) 3,
      ∀ c ∈ Finset.Icc (-3 : ℤ) 3,
        6 * (a ^ 2 + b ^ 2 + c ^ 2) + 3 * a + b + 5 * c ≠ 73 := by decide
  have h73_pos : ∀ a ∈ Finset.Icc (1 : ℤ) 3, ∀ b ∈ Finset.Icc (-3 : ℤ) 3,
      ∀ c ∈ Finset.Icc (-3 : ℤ) 3,
        6 * (a ^ 2 + b ^ 2 + c ^ 2) + 3 * a + b + 5 * c ≠ 73 := by decide
  fin_cases hn
  · exact hsmall 2 (by simp) k₁ k₂ k₃ heq.symm
  · exact hsmall 12 (by simp) k₁ k₂ k₃ heq.symm
  · exact hsmall 13 (by simp) k₁ k₂ k₃ heq.symm
  · rcases le_or_gt k₁ 0 with hk1 | hk1
    · exact h73_neg k₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, hk1⟩) k₂ h2 k₃ h3 heq.symm
    · exact h73_pos k₁ (Finset.mem_Icc.mpr ⟨hk1, (Finset.mem_Icc.mp h1).2⟩) k₂ h2 k₃ h3 heq.symm

/-- **Exceptional exclusions (self-conjugate $6$-cores)**: none of `2`, `12`, `13`, `73` is the
size of any self-conjugate $6$-core Young diagram. -/
theorem not_exists_isSelfConjugate_isCore_six_exceptional :
    ∀ n ∈ ({2, 12, 13, 73} : Finset ℕ),
      ¬ ∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.IsCore 6 ∧ μ.card = n := by
  intro n hn
  rw [exists_isSelfConjugate_isCore_six_card_iff_ternary]
  exact not_exists_ternary_exceptional n hn

end YoungDiagram
