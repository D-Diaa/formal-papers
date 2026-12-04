module

public import PaperLib.GroupTheory.VerbalConciseness.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Ol'shanskii's Non-Concise Word and Finite-Law Commutativity

This module defines Ol'shanskii's alternating sign sequence `FreeGroup.olshanskiiEps`, the
commutator-power law word `FreeGroup.olshanskiiVWord`, and Ol'shanskii's two-variable word
`FreeGroup.olshanskiiWord`, proves their metabelian and finite-group identities in Lean with
standard axioms, establishes bounded conciseness in metabelian groups and at the boundary
parameters `d = 0` and `h = 0`, and records the canonical non-conciseness megatheorem together with
its `@[megatheorem_corollary]` consequences.

## Main declarations

* **Ol'shanskii sign sequence and words**: `FreeGroup.olshanskiiEps`,
  `FreeGroup.olshanskiiEps_def`, `FreeGroup.olshanskiiEps_zero`,
  `FreeGroup.olshanskiiEps_ten_mul_add_one` through `FreeGroup.olshanskiiEps_ten_mul_add_ten`,
  `FreeGroup.sum_olshanskiiEps_block`, `FreeGroup.sum_olshanskiiEps_range`,
  `FreeGroup.olshanskiiVWord`, `FreeGroup.olshanskiiVWord_def`, `FreeGroup.olshanskiiVWord_zero`,
  `FreeGroup.evalWord_olshanskiiVWord`, `FreeGroup.olshanskiiWord`, `FreeGroup.olshanskiiWord_def`,
  `FreeGroup.evalWord_olshanskiiWord`, `FreeGroup.olshanskiiWord_zero_h`,
  `FreeGroup.olshanskiiWord_zero_d`, `FreeGroup.olshanskiiWord_zero_d_of_mod_ten_eq_one`.
* **Metabelian and finite-group theorems (under standard Lean axioms)**:
  `Group.satisfiesIdentity_olshanskiiVWord_of_isMetabelian`,
  `Group.evalWord_olshanskiiWord_eq_commutator_of_satisfiesIdentity`,
  `Group.wordValues_olshanskiiWord_eq_commutatorSet_of_satisfiesIdentity_vWord`,
  `Group.verbalSubgroup_singleton_olshanskiiWord_of_satisfiesIdentity_vWord`,
  `Group.wordValues_olshanskiiWord_eq_commutatorSet_of_isMetabelian`,
  `Group.verbalSubgroup_singleton_olshanskiiWord_of_isMetabelian`,
  `Group.isMulCommutative_of_finite_of_satisfiesIdentity_olshanskiiWord`.
* **Base cases and parameter-sharpness witnesses (under standard Lean axioms)**:
  `Group.isBoundedlyConciseIn_olshanskiiWord_satisfiesVWord`,
  `Group.isBoundedlyConciseIn_olshanskiiWord_isMetabelian`,
  `Group.isBoundedlyConcise_olshanskiiWord_zero_d`,
  `Group.isBoundedlyConcise_olshanskiiWord_zero_h`,
  `Group.dihedral_three_not_satisfiesIdentity_olshanskiiWord`.
* **Canonical Ol'shanskii non-conciseness pillar and corollaries**:
  `Group.olshanskii_exists_single_nontrivial_value_infinite_verbal`,
  `Group.olshanskii_exists_not_isConcise`,
  `Group.olshanskii_exists_infinite_nonabelian_satisfiesIdentity`.
-/

@[expose] public section

open scoped commutatorElement BigOperators

/-- Product of integer powers of a fixed group element over a list equals its power by the sum
of exponents. -/
private theorem list_prod_map_zpow {G α : Type*} [Group G] (x : G) (L : List α) (f : α → ℤ) :
    (L.map fun a ↦ x ^ f a).prod = x ^ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add]

namespace FreeGroup

/-! ### 1. Ol'shanskii's Sign Sequence, Commutator-Power Word, and Ol'shanskii Word -/

section OlshanskiiDefinitions

/-- Ol'shanskii's alternating sign sequence `\varepsilon_i \in \{1, -1\}`: `\varepsilon_0 = 1`,
and for `i > 0`, `\varepsilon_i = 1` when `i % 10 ∈ {1, 2, 3, 5, 6}` and `-1` otherwise. -/
def olshanskiiEps (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i % 10 ∈ ({1, 2, 3, 5, 6} : Finset ℕ) then 1 else -1

/-- Definitional unfolding of `FreeGroup.olshanskiiEps`. -/
theorem olshanskiiEps_def (i : ℕ) :
    olshanskiiEps i =
      if i = 0 then 1 else if i % 10 ∈ ({1, 2, 3, 5, 6} : Finset ℕ) then 1 else -1 :=
  rfl

/-- Initial value `FreeGroup.olshanskiiEps 0 = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_zero : olshanskiiEps 0 = 1 :=
  rfl

/-- Auxiliary residue reduction for `olshanskiiEps (10 * k + r)` with `1 ≤ r ≤ 10`. -/
private theorem olshanskiiEps_ten_mul_add (k r : ℕ) (hr : 1 ≤ r) :
    olshanskiiEps (10 * k + r) =
      if r % 10 ∈ ({1, 2, 3, 5, 6} : Finset ℕ) then 1 else -1 := by
  have hne : r ≠ 0 := by omega
  have hmod : (10 * k + r) % 10 = r % 10 := by
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  simp [olshanskiiEps_def, hne, hmod]

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 1) = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_one (k : ℕ) : olshanskiiEps (10 * k + 1) = 1 := by
  rw [olshanskiiEps_ten_mul_add k 1 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 2) = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_two (k : ℕ) : olshanskiiEps (10 * k + 2) = 1 := by
  rw [olshanskiiEps_ten_mul_add k 2 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 3) = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_three (k : ℕ) : olshanskiiEps (10 * k + 3) = 1 := by
  rw [olshanskiiEps_ten_mul_add k 3 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 4) = -1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_four (k : ℕ) : olshanskiiEps (10 * k + 4) = -1 := by
  rw [olshanskiiEps_ten_mul_add k 4 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 5) = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_five (k : ℕ) : olshanskiiEps (10 * k + 5) = 1 := by
  rw [olshanskiiEps_ten_mul_add k 5 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 6) = 1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_six (k : ℕ) : olshanskiiEps (10 * k + 6) = 1 := by
  rw [olshanskiiEps_ten_mul_add k 6 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 7) = -1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_seven (k : ℕ) : olshanskiiEps (10 * k + 7) = -1 := by
  rw [olshanskiiEps_ten_mul_add k 7 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 8) = -1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_eight (k : ℕ) : olshanskiiEps (10 * k + 8) = -1 := by
  rw [olshanskiiEps_ten_mul_add k 8 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 9) = -1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_nine (k : ℕ) : olshanskiiEps (10 * k + 9) = -1 := by
  rw [olshanskiiEps_ten_mul_add k 9 (by omega)]; decide

/-- Residue formula `FreeGroup.olshanskiiEps (10 * k + 10) = -1`. -/
@[simp, grind =]
theorem olshanskiiEps_ten_mul_add_ten (k : ℕ) : olshanskiiEps (10 * k + 10) = -1 := by
  rw [olshanskiiEps_ten_mul_add k 10 (by omega)]; decide

/-- Each block `10 * k + 1` through `10 * k + 10` of `FreeGroup.olshanskiiEps` sums to `0`. -/
theorem sum_olshanskiiEps_block (k : ℕ) :
    (∑ r ∈ Finset.Icc 1 10, olshanskiiEps (10 * k + r)) = 0 := by
  have hIcc : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hIcc]
  simp

/-- Auxiliary block sum over `List.range (10 * q + 1)`. -/
private theorem sum_olshanskiiEps_range_ten_mul_add_one (q : ℕ) :
    ((List.range (10 * q + 1)).map olshanskiiEps).sum = 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : 10 * (q + 1) + 1 = (10 * q + 1) + 10 := by omega
    rw [hsplit, List.range_add, List.map_append, List.sum_append, ih, List.map_map]
    have htail :
        (List.range 10).map (olshanskiiEps ∘ fun r ↦ 10 * q + 1 + r) =
          [olshanskiiEps (10 * q + 1), olshanskiiEps (10 * q + 2),
           olshanskiiEps (10 * q + 3), olshanskiiEps (10 * q + 4),
           olshanskiiEps (10 * q + 5), olshanskiiEps (10 * q + 6),
           olshanskiiEps (10 * q + 7), olshanskiiEps (10 * q + 8),
           olshanskiiEps (10 * q + 9), olshanskiiEps (10 * q + 10)] := rfl
    rw [htail]
    simp

/-- Whenever `h % 10 = 1`, the sum of `FreeGroup.olshanskiiEps` over `List.range h` equals `1`. -/
theorem sum_olshanskiiEps_range {h : ℕ} (hh : h % 10 = 1) :
    ((List.range h).map olshanskiiEps).sum = 1 := by
  have hdecomp : h = 10 * (h / 10) + 1 := by omega
  rw [hdecomp]
  exact sum_olshanskiiEps_range_ten_mul_add_one (h / 10)

/-- The two-variable commutator-power word
`v(x, y) = ⁅⁅x ^ d, y ^ d⁆ ^ d, ⁅y ^ d, (x ^ d)⁻¹⁆ ^ d⁆` used in Ol'shanskii's word. -/
def olshanskiiVWord (d : ℕ) : FreeGroup (Fin 2) :=
  ⁅⁅FreeGroup.of (0 : Fin 2) ^ d, FreeGroup.of (1 : Fin 2) ^ d⁆ ^ d,
    ⁅FreeGroup.of (1 : Fin 2) ^ d, (FreeGroup.of (0 : Fin 2) ^ d)⁻¹⁆ ^ d⁆

/-- Definitional unfolding of `FreeGroup.olshanskiiVWord`. -/
theorem olshanskiiVWord_def (d : ℕ) :
    olshanskiiVWord d =
      ⁅⁅FreeGroup.of (0 : Fin 2) ^ d, FreeGroup.of (1 : Fin 2) ^ d⁆ ^ d,
        ⁅FreeGroup.of (1 : Fin 2) ^ d, (FreeGroup.of (0 : Fin 2) ^ d)⁻¹⁆ ^ d⁆ :=
  rfl

/-- At `d = 0`, `FreeGroup.olshanskiiVWord 0` equals `1`. -/
@[simp, grind =]
theorem olshanskiiVWord_zero : olshanskiiVWord 0 = 1 := by
  simp [olshanskiiVWord_def]

/-- Evaluates `FreeGroup.olshanskiiVWord d` on `g : Fin 2 → G`. -/
@[simp, grind =]
theorem evalWord_olshanskiiVWord {G : Type*} [Group G] (d : ℕ) (g : Fin 2 → G) :
    evalWord (olshanskiiVWord d) g =
      ⁅⁅g 0 ^ d, g 1 ^ d⁆ ^ d, ⁅g 1 ^ d, (g 0 ^ d)⁻¹⁆ ^ d⁆ := by
  simp [olshanskiiVWord_def]

/-- Ol'shanskii's two-variable word
`w_o(x, y) = ∏ i ∈ [0, ..., h - 1], [x, y] ^ \varepsilon_i * v(x, y) ^ (n + i)`. -/
def olshanskiiWord (d n h : ℕ) : FreeGroup (Fin 2) :=
  ((List.range h).map fun i ↦
    FreeGroup.commutatorWord ^ olshanskiiEps i * olshanskiiVWord d ^ (n + i)).prod

/-- Definitional unfolding of `FreeGroup.olshanskiiWord`. -/
theorem olshanskiiWord_def (d n h : ℕ) :
    olshanskiiWord d n h =
      ((List.range h).map fun i ↦
        FreeGroup.commutatorWord ^ olshanskiiEps i * olshanskiiVWord d ^ (n + i)).prod :=
  rfl

/-- Evaluates `FreeGroup.olshanskiiWord d n h` on `g : Fin 2 → G`. -/
@[simp, grind =]
theorem evalWord_olshanskiiWord {G : Type*} [Group G] (d n h : ℕ) (g : Fin 2 → G) :
    evalWord (olshanskiiWord d n h) g =
      ((List.range h).map fun i ↦
        ⁅g 0, g 1⁆ ^ olshanskiiEps i * evalWord (olshanskiiVWord d) g ^ (n + i)).prod := by
  rw [olshanskiiWord_def, evalWord_def, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  change evalWord (FreeGroup.commutatorWord ^ olshanskiiEps i * olshanskiiVWord d ^ (n + i)) g = _
  rw [evalWord_mul, evalWord_zpow, evalWord_pow, evalWord_commutatorWord_eq_commutatorElement]

/-- At `h = 0`, `FreeGroup.olshanskiiWord d n 0` equals `1`. -/
@[simp, grind =]
theorem olshanskiiWord_zero_h (d n : ℕ) : olshanskiiWord d n 0 = 1 := by
  simp [olshanskiiWord_def]

/-- At `d = 0`, `FreeGroup.olshanskiiWord 0 n h` reduces to a power of
`FreeGroup.commutatorWord`. -/
@[simp, grind =]
theorem olshanskiiWord_zero_d (n h : ℕ) :
    olshanskiiWord 0 n h = commutatorWord ^ ((List.range h).map olshanskiiEps).sum := by
  rw [olshanskiiWord_def]
  have hmap :
      ((List.range h).map fun i ↦
          commutatorWord ^ olshanskiiEps i * olshanskiiVWord 0 ^ (n + i)) =
        (List.range h).map fun i ↦ commutatorWord ^ olshanskiiEps i := by
    refine List.map_congr_left fun i _ ↦ ?_
    rw [olshanskiiVWord_zero, one_pow, mul_one]
  rw [hmap, list_prod_map_zpow]

/-- At `d = 0` and `h % 10 = 1`, `FreeGroup.olshanskiiWord 0 n h` equals
`FreeGroup.commutatorWord`. -/
theorem olshanskiiWord_zero_d_of_mod_ten_eq_one (n : ℕ) {h : ℕ} (hh : h % 10 = 1) :
    olshanskiiWord 0 n h = commutatorWord := by
  rw [olshanskiiWord_zero_d, sum_olshanskiiEps_range hh, zpow_one]

end OlshanskiiDefinitions

end FreeGroup

namespace Group

/-! ### 2. Metabelian and Finite-Group Theorems (under standard Lean axioms) -/

section StandardAxiomTheorems

/-- Every metabelian group `G` satisfies the commutator-power identity
`FreeGroup.olshanskiiVWord d` for every `d : ℕ`. -/
theorem satisfiesIdentity_olshanskiiVWord_of_isMetabelian {G : Type*} [Group G] [IsMetabelian G]
    (d : ℕ) : SatisfiesIdentity G (FreeGroup.olshanskiiVWord d) := by
  rw [satisfiesIdentity_iff]
  intro g
  rw [FreeGroup.evalWord_olshanskiiVWord]
  have h₁ : ⁅g 0 ^ d, g 1 ^ d⁆ ^ d ∈ _root_.commutator G :=
    (_root_.commutator G).pow_mem
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) d
  have h₂ : ⁅g 1 ^ d, (g 0 ^ d)⁻¹⁆ ^ d ∈ _root_.commutator G :=
    (_root_.commutator G).pow_mem
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) d
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val (mul_comm' ⟨_, h₁⟩ ⟨_, h₂⟩))

/-- Whenever `h % 10 = 1` and `G` satisfies `FreeGroup.olshanskiiVWord d`, evaluating
`FreeGroup.olshanskiiWord d n h` on any `g : Fin 2 → G` gives the simple commutator
`⁅g 0, g 1⁆`. -/
theorem evalWord_olshanskiiWord_eq_commutator_of_satisfiesIdentity {G : Type*} [Group G]
    {d : ℕ} (n : ℕ) {h : ℕ} (hh : h % 10 = 1)
    (hd : SatisfiesIdentity G (FreeGroup.olshanskiiVWord d)) (g : Fin 2 → G) :
    FreeGroup.evalWord (FreeGroup.olshanskiiWord d n h) g = ⁅g 0, g 1⁆ := by
  rw [FreeGroup.evalWord_olshanskiiWord]
  have hprod :
      ((List.range h).map fun i ↦
          ⁅g 0, g 1⁆ ^ FreeGroup.olshanskiiEps i *
            FreeGroup.evalWord (FreeGroup.olshanskiiVWord d) g ^ (n + i)).prod =
        ((List.range h).map fun i ↦ ⁅g 0, g 1⁆ ^ FreeGroup.olshanskiiEps i).prod := by
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    rw [hd g, one_pow, mul_one]
  rw [hprod, list_prod_map_zpow, FreeGroup.sum_olshanskiiEps_range hh, zpow_one]

/-- Whenever `h % 10 = 1` and `G` satisfies `FreeGroup.olshanskiiVWord d`, the word values of
`FreeGroup.olshanskiiWord d n h` in `G` coincide with `commutatorSet G`. -/
theorem wordValues_olshanskiiWord_eq_commutatorSet_of_satisfiesIdentity_vWord {G : Type*}
    [Group G] {d : ℕ} (n : ℕ) {h : ℕ} (hh : h % 10 = 1)
    (hd : SatisfiesIdentity G (FreeGroup.olshanskiiVWord d)) :
    wordValues G (FreeGroup.olshanskiiWord d n h) = commutatorSet G := by
  have hval : wordValues G (FreeGroup.olshanskiiWord d n h) =
      wordValues G FreeGroup.commutatorWord := by
    ext x
    simp only [mem_wordValues_iff, FreeGroup.evalWord_commutatorWord_eq_commutatorElement,
      evalWord_olshanskiiWord_eq_commutator_of_satisfiesIdentity n hh hd]
  exact hval.trans (wordValues_commutatorWord G)

/-- Whenever `h % 10 = 1` and `G` satisfies `FreeGroup.olshanskiiVWord d`, the verbal subgroup
`Group.verbalSubgroup G {FreeGroup.olshanskiiWord d n h}` equals `_root_.commutator G`. -/
theorem verbalSubgroup_singleton_olshanskiiWord_of_satisfiesIdentity_vWord {G : Type*}
    [Group G] {d : ℕ} (n : ℕ) {h : ℕ} (hh : h % 10 = 1)
    (hd : SatisfiesIdentity G (FreeGroup.olshanskiiVWord d)) :
    verbalSubgroup G {FreeGroup.olshanskiiWord d n h} = _root_.commutator G := by
  rw [verbalSubgroup_singleton_eq_closure_wordValues,
    wordValues_olshanskiiWord_eq_commutatorSet_of_satisfiesIdentity_vWord n hh hd,
    commutator_eq_closure]

/-- In every metabelian group `G`, when `h % 10 = 1`, the word values of
`FreeGroup.olshanskiiWord d n h` coincide with `commutatorSet G`. -/
theorem wordValues_olshanskiiWord_eq_commutatorSet_of_isMetabelian {G : Type*} [Group G]
    [IsMetabelian G] (d n : ℕ) {h : ℕ} (hh : h % 10 = 1) :
    wordValues G (FreeGroup.olshanskiiWord d n h) = commutatorSet G :=
  wordValues_olshanskiiWord_eq_commutatorSet_of_satisfiesIdentity_vWord n hh
    (satisfiesIdentity_olshanskiiVWord_of_isMetabelian d)

/-- In every metabelian group `G`, when `h % 10 = 1`, the verbal subgroup
`Group.verbalSubgroup G {FreeGroup.olshanskiiWord d n h}` equals `_root_.commutator G`. -/
theorem verbalSubgroup_singleton_olshanskiiWord_of_isMetabelian {G : Type*} [Group G]
    [IsMetabelian G] (d n : ℕ) {h : ℕ} (hh : h % 10 = 1) :
    verbalSubgroup G {FreeGroup.olshanskiiWord d n h} = _root_.commutator G :=
  verbalSubgroup_singleton_olshanskiiWord_of_satisfiesIdentity_vWord n hh
    (satisfiesIdentity_olshanskiiVWord_of_isMetabelian d)

/-- Every finite group `G` satisfying `FreeGroup.olshanskiiWord d n h` (with `h % 10 = 1`) is
commutative. -/
theorem isMulCommutative_of_finite_of_satisfiesIdentity_olshanskiiWord {G : Type*} [Group G]
    [Finite G] {d n h : ℕ} (hh : h % 10 = 1)
    (hsat : SatisfiesIdentity G (FreeGroup.olshanskiiWord d n h)) :
    IsMulCommutative G := by
  by_contra hnc
  obtain ⟨H, hHM, hHnc⟩ := exists_isMetabelian_not_isMulCommutative_subgroup_of_finite hnc
  have hHsat : SatisfiesIdentity H (FreeGroup.olshanskiiWord d n h) :=
    hsat.of_injective H.subtype H.subtype_injective
  have hHv : SatisfiesIdentity H (FreeGroup.olshanskiiVWord d) :=
    satisfiesIdentity_olshanskiiVWord_of_isMetabelian d
  apply hHnc
  refine ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp ?_⟩⟩
  let g : Fin 2 → H := fun i ↦ if i = 0 then a else b
  have hcomm : ⁅a, b⁆ = ⁅g 0, g 1⁆ := by simp [g]
  rw [hcomm, ← evalWord_olshanskiiWord_eq_commutator_of_satisfiesIdentity n hh hHv g]
  exact hHsat g

end StandardAxiomTheorems

/-! ### 3. Base Cases and Parameter-Sharpness Witnesses (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Base case: for all `d n h : ℕ` with `h % 10 = 1`, `FreeGroup.olshanskiiWord d n h` is
boundedly concise in the class of groups satisfying `FreeGroup.olshanskiiVWord d`. -/
theorem isBoundedlyConciseIn_olshanskiiWord_satisfiesVWord.{u} (d n : ℕ) {h : ℕ}
    (hh : h % 10 = 1) :
    IsBoundedlyConciseIn.{u, 0} (fun G _ ↦ SatisfiesIdentity G (FreeGroup.olshanskiiVWord d))
      (FreeGroup.olshanskiiWord d n h) := by
  intro m
  obtain ⟨B, hB⟩ := isBoundedlyConcise_commutatorWord.{u} m
  refine ⟨B, fun G _ hGv hfin hm ↦ ?_⟩
  rw [wordValues_olshanskiiWord_eq_commutatorSet_of_satisfiesIdentity_vWord n hh hGv,
    ← wordValues_commutatorWord G] at hfin hm
  rw [verbalSubgroup_singleton_olshanskiiWord_of_satisfiesIdentity_vWord n hh hGv,
    ← verbalSubgroup_singleton_commutatorWord G]
  exact hB G trivial hfin hm

/-- Base case: for all `d n h : ℕ` with `h % 10 = 1`, `FreeGroup.olshanskiiWord d n h` is
boundedly concise in the class of metabelian groups. -/
theorem isBoundedlyConciseIn_olshanskiiWord_isMetabelian.{u} (d n : ℕ) {h : ℕ}
    (hh : h % 10 = 1) :
    IsBoundedlyConciseIn.{u, 0} (fun G _ ↦ IsMetabelian G) (FreeGroup.olshanskiiWord d n h) :=
  (isBoundedlyConciseIn_olshanskiiWord_satisfiesVWord.{u} d n hh).mono
    fun _ _ hM ↦ @satisfiesIdentity_olshanskiiVWord_of_isMetabelian _ _ hM d

/-- Parameter-sharpness counterexample (dropping `1 ≤ d`): at `d = 0` with `h % 10 = 1`,
`FreeGroup.olshanskiiWord 0 n h` equals `FreeGroup.commutatorWord` and is therefore boundedly
concise in the class of all groups. -/
theorem isBoundedlyConcise_olshanskiiWord_zero_d.{u} (n : ℕ) {h : ℕ} (hh : h % 10 = 1) :
    IsBoundedlyConcise.{u, 0} (FreeGroup.olshanskiiWord 0 n h) := by
  rw [FreeGroup.olshanskiiWord_zero_d_of_mod_ten_eq_one n hh]
  exact isBoundedlyConcise_commutatorWord.{u}

/-- Parameter-sharpness counterexample (dropping `50000 < h`): at `h = 0`,
`FreeGroup.olshanskiiWord d n 0 = 1` is boundedly concise in the class of all groups. -/
theorem isBoundedlyConcise_olshanskiiWord_zero_h.{u} (d n : ℕ) :
    IsBoundedlyConcise.{u, 0} (FreeGroup.olshanskiiWord d n 0) := by
  rw [isBoundedlyConcise_iff]
  intro m
  refine ⟨1, fun G _ _ _ ↦ ?_⟩
  have hbot : verbalSubgroup G {FreeGroup.olshanskiiWord d n 0} = ⊥ := by
    rw [FreeGroup.olshanskiiWord_zero_h, verbalSubgroup_eq_bot_iff_satisfiesIdentitySet,
      satisfiesIdentitySet_iff, Set.forall_mem_singleton, satisfiesIdentity_iff]
    intro g
    exact FreeGroup.evalWord_one g
  rw [hbot]
  exact ⟨inferInstance, by simp⟩

/-- Concrete `[Nontrivial]` finite metabelian witness: for every `d n h : ℕ` with `h % 10 = 1`,
`DihedralGroup 3` has `wordValues` of `FreeGroup.olshanskiiWord d n h` equal to
`commutatorSet (DihedralGroup 3)` and does not satisfy `FreeGroup.olshanskiiWord d n h`. -/
theorem dihedral_three_not_satisfiesIdentity_olshanskiiWord (d n : ℕ) {h : ℕ} (hh : h % 10 = 1) :
    Nontrivial (DihedralGroup 3) ∧
      wordValues (DihedralGroup 3) (FreeGroup.olshanskiiWord d n h) =
        commutatorSet (DihedralGroup 3) ∧
      ¬ SatisfiesIdentity (DihedralGroup 3) (FreeGroup.olshanskiiWord d n h) := by
  let _ : IsMetabelian (DihedralGroup 3) := DihedralGroup.isMetabelian_three
  refine ⟨inferInstance,
    wordValues_olshanskiiWord_eq_commutatorSet_of_isMetabelian d n hh, fun hsat ↦ ?_⟩
  exact DihedralGroup.not_isMulCommutative_three
    (isMulCommutative_of_finite_of_satisfiesIdentity_olshanskiiWord hh hsat)

end BaseCasesAndSharpness

/-! ### 4. Canonical Ol'shanskii Non-Conciseness Megatheorem and Corollaries -/

section OlshanskiiMegatheoremAndCorollaries

/-- **Ol'shanskii's Non-Concise Word Theorem** (Ol'shanskii 1985, *Mat. Sb.* 126(168)(1), 59–82;
1991, *Geometry of Defining Relations in Groups*, Theorem 39.7): there exist positive parameters
`d ≥ 1`, `n ≥ 1`, and `h > 50000` with `h ≡ 1 (mod 10)`, together with a group `G` and a
non-identity element `c ∈ G`, such that `FreeGroup.olshanskiiWord d n h` takes only the two values
`{1, c}` in `G` while `Group.verbalSubgroup G {FreeGroup.olshanskiiWord d n h}` is infinite. -/
megatheorem olshanskii_exists_single_nontrivial_value_infinite_verbal :
    ∃ d n h : ℕ, 1 ≤ d ∧ 1 ≤ n ∧ 50000 < h ∧ h % 10 = 1 ∧
      ∃ (G : Type) (_ : Group G) (c : G),
        c ≠ 1 ∧ wordValues G (FreeGroup.olshanskiiWord d n h) = {1, c} ∧
          Infinite (verbalSubgroup G {FreeGroup.olshanskiiWord d n h})

/-- **Non-Conciseness of Ol'shanskii's Word**: there exist parameters `d ≥ 1`, `n ≥ 1`, and
`h > 50000` with `h % 10 = 1` such that `FreeGroup.olshanskiiWord d n h` is not concise in the
class of all groups in `Type`. -/
@[megatheorem_corollary]
theorem olshanskii_exists_not_isConcise :
    ∃ d n h : ℕ, 1 ≤ d ∧ 1 ≤ n ∧ 50000 < h ∧ h % 10 = 1 ∧
      ¬ IsConcise.{0, 0} (FreeGroup.olshanskiiWord d n h) := by
  obtain ⟨d, n, h, hd, hn, hh_gt, hh_mod, G, _, c, _, hvals, hinf⟩ :=
    olshanskii_exists_single_nontrivial_value_infinite_verbal
  refine ⟨d, n, h, hd, hn, hh_gt, hh_mod, fun hconc ↦ ?_⟩
  rw [isConcise_iff] at hconc
  have hfin : (wordValues G (FreeGroup.olshanskiiWord d n h)).Finite := by
    rw [hvals]
    exact (Set.finite_singleton c).insert 1
  exact not_finite_iff_infinite.mpr hinf (hconc G hfin)

/-- **Ol'shanskii's Infinite Non-Abelian Variety Witness**: there exist parameters `d ≥ 1`,
`n ≥ 1`, and `h > 50000` with `h % 10 = 1` witnessing both a group `G` in which
`FreeGroup.olshanskiiWord d n h` takes a single nontrivial value `c ≠ 1` with infinite verbal
subgroup and an infinite non-abelian group `H` satisfying the identity
`FreeGroup.olshanskiiWord d n h`. -/
@[megatheorem_corollary]
theorem olshanskii_exists_infinite_nonabelian_satisfiesIdentity :
    ∃ d n h : ℕ, 1 ≤ d ∧ 1 ≤ n ∧ 50000 < h ∧ h % 10 = 1 ∧
      (∃ (G : Type) (_ : Group G) (c : G),
        c ≠ 1 ∧ wordValues G (FreeGroup.olshanskiiWord d n h) = {1, c} ∧
          Infinite (verbalSubgroup G {FreeGroup.olshanskiiWord d n h})) ∧
      (∃ (H : Type) (_ : Group H),
        Infinite H ∧ ¬ IsMulCommutative H ∧
          SatisfiesIdentity H (FreeGroup.olshanskiiWord d n h)) := by
  obtain ⟨d, n, h, hd, hn, hh_gt, hh_mod, G, instG, c, hc, hvals, hinf⟩ :=
    olshanskii_exists_single_nontrivial_value_infinite_verbal
  let V := verbalSubgroup G {FreeGroup.olshanskiiWord d n h}
  let H := G ⧸ V
  have hH_sat : SatisfiesIdentity H (FreeGroup.olshanskiiWord d n h) :=
    satisfiesIdentitySet_quotient_verbalSubgroup G {FreeGroup.olshanskiiWord d n h}
      (FreeGroup.olshanskiiWord d n h) (Set.mem_singleton _)
  let _ : IsMulCommutative V := by
    have hV_eq : V = Subgroup.closure ({1, c} : Set G) := by
      rw [show V = verbalSubgroup G {FreeGroup.olshanskiiWord d n h} from rfl,
        verbalSubgroup_singleton_eq_closure_wordValues, hvals]
    have hpair : ({1, c} : Set G).Pairwise Commute := by
      rintro x hx y hy _
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Commute.refl _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact Commute.refl _
    exact hV_eq ▸ Subgroup.isMulCommutative_closure hpair
  have hH_nc : ¬ IsMulCommutative H := by
    intro hH_comm
    have hcomm_le : _root_.commutator G ≤ V :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hH_comm
    have hcomm_abel : IsMulCommutative (_root_.commutator G) := by
      refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
      have hcommV := mul_comm' (⟨a.1, hcomm_le a.2⟩ : V) (⟨b.1, hcomm_le b.2⟩ : V)
      exact congrArg (Subtype.val : V → G) hcommV
    let _ : IsMetabelian G := isMetabelian_iff_isMulCommutative_commutator.mpr hcomm_abel
    have hcommSet_fin : (commutatorSet G).Finite := by
      rw [← wordValues_olshanskiiWord_eq_commutatorSet_of_isMetabelian d n hh_mod, hvals]
      exact (Set.finite_singleton c).insert 1
    have hV_eq_comm : V = _root_.commutator G :=
      verbalSubgroup_singleton_olshanskiiWord_of_isMetabelian d n hh_mod
    have hV_fin : Finite V := by
      rw [hV_eq_comm]
      exact finite_commutator_of_finite_commutatorSet hcommSet_fin
    exact not_finite_iff_infinite.mpr hinf hV_fin
  have hH_inf : Infinite H := by
    by_contra hH_not_inf
    have hH_fin : Finite H := not_infinite_iff_finite.mp hH_not_inf
    exact hH_nc (isMulCommutative_of_finite_of_satisfiesIdentity_olshanskiiWord hh_mod hH_sat)
  exact ⟨d, n, h, hd, hn, hh_gt, hh_mod,
    ⟨G, instG, c, hc, hvals, hinf⟩, ⟨H, inferInstance, hH_inf, hH_nc, hH_sat⟩⟩

end OlshanskiiMegatheoremAndCorollaries

end Group

end
