module

public import PaperLib.Geometry.CohnElkies.GolayWeightDistribution
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.TypeII
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.Matrix

/-!
# Uniqueness of the Extended Binary Golay Code Up to Coordinate Permutation

This module completes Pless's uniqueness theorem for `[24, 12, 8]` Type II binary linear codes in
standard Lean axioms: building on `PaperLib.Geometry.CohnElkies.GolayWeightDistribution`,
we normalize any
such code `C` by coordinate permutations onto an explicit `12 × 24` dodecad generator matrix,
deducing `TauCeti.IsPermutationEquivalent C code`.

## Main declarations

* `TauCeti.BinaryGolay.isPermutationEquivalent_code_of_isTypeII`.
* `TauCeti.BinaryGolay.instNontrivialTypeIIMinEightCode`.
-/

public section

open Function Matrix Module Submodule
open scoped BigOperators

namespace TauCeti.BinaryGolay

private lemma zmod2_dichotomy : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private lemma pi_add_self_eq_zero {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (u i)

private lemma pi_eq_of_add_eq_zero {ι : Type*} {u v : ι → ZMod 2} (h : u + v = 0) : u = v := by
  ext i; exact CharTwo.add_eq_zero.mp (congrFun h i)

private def blockPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

private lemma blockPerm_castAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (a : Fin m) : blockPerm σ τ (Fin.castAdd n a) = Fin.castAdd n (σ a) := by
  simp [blockPerm]

private lemma blockPerm_natAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (b : Fin n) : blockPerm σ τ (Fin.natAdd m b) = Fin.natAdd m (τ b) := by
  simp [blockPerm]

private lemma append_comp_blockPerm {m n : ℕ} (x : Fin m → ZMod 2) (y : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Fin.append x y ∘ blockPerm σ τ = Fin.append (x ∘ σ) (y ∘ τ) := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩ <;>
    simp [blockPerm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right]

private def pairVec12 (j : Fin 11) : Fin 12 → ZMod 2 :=
  Pi.single 0 1 + Pi.single j.succ 1

private lemma hammingNorm_pairVec12 (j : Fin 11) : hammingNorm (pairVec12 j) = 2 := by
  fin_cases j <;> decide

private def wt3Matrix5 : Matrix (Fin 10) (Fin 5) (ZMod 2) :=
  !![0, 0, 1, 1, 1;
     0, 1, 0, 1, 1;
     0, 1, 1, 0, 1;
     0, 1, 1, 1, 0;
     1, 0, 0, 1, 1;
     1, 0, 1, 0, 1;
     1, 0, 1, 1, 0;
     1, 1, 0, 0, 1;
     1, 1, 0, 1, 0;
     1, 1, 1, 0, 0]

private def canonAMatrix : Matrix (Fin 10) (Fin 6) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0;
     1, 0, 0, 1, 1, 0;
     0, 0, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 1;
     0, 1, 0, 1, 1, 0;
     1, 0, 0, 0, 1, 1;
     1, 1, 0, 0, 0, 1;
     0, 1, 1, 0, 1, 0;
     1, 0, 1, 1, 0, 0]

private def snoc5Zero (v : Fin 5 → ZMod 2) : Fin 6 → ZMod 2 :=
  Fin.append v (0 : Fin 1 → ZMod 2)

private lemma snoc5Zero_wt (v : Fin 5 → ZMod 2) : hammingNorm (snoc5Zero v) = hammingNorm v := by
  rw [snoc5Zero, hammingNorm_append]; simp

private lemma snoc5Zero_add (u v : Fin 5 → ZMod 2) :
    snoc5Zero u + snoc5Zero v = snoc5Zero (u + v) := by
  simpa [snoc5Zero] using append_add u v (0 : Fin 1 → ZMod 2) 0

private def canonRightVec (j : Fin 11) : Fin 12 → ZMod 2 :=
  Fin.cases (Fin.append (1 : Fin 6 → ZMod 2) (0 : Fin 6 → ZMod 2))
    (fun t ↦ Fin.append (canonAMatrix t) (snoc5Zero (wt3Matrix5 t))) j

private def canonicalGolayGenerator : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Fin.cases rightDodecad (fun j ↦ Fin.append (pairVec12 j) (canonRightVec j))

private noncomputable def canonicalGolayCode : LinearCode (ZMod 2) (Fin 24) :=
  canonicalGolayGenerator.generatedBy

/-! ### Bit-packing bijections onto `Fin 32` and `Fin 64` for depth-1 decidable search -/

private def vec5OfFin (m : Fin 32) : Fin 5 → ZMod 2 :=
  fun k ↦ if m.val.testBit k.val then 1 else 0

private def finOfVec5 (v : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val, by
    have h0 := (v 0).val_lt
    have h1 := (v 1).val_lt
    have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt
    have h4 := (v 4).val_lt
    change (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val < 32
    omega⟩

private lemma vec5OfFin_finOfVec5 (v : Fin 5 → ZMod 2) : vec5OfFin (finOfVec5 v) = v := by
  ext ⟨k, hk⟩
  have hv : ∀ i : Fin 5, v i = 0 ∨ v i = 1 := fun i ↦ zmod2_dichotomy (v i)
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;>
    rcases hv 3 with h3 | h3 <;> rcases hv 4 with h4 | h4
  all_goals
    match k with
    | 0 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val).testBit 0 then (1 : ZMod 2) else 0) = v 0
      rw [h0, h1, h2, h3, h4]; decide
    | 1 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val).testBit 1 then (1 : ZMod 2) else 0) = v 1
      rw [h0, h1, h2, h3, h4]; decide
    | 2 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val).testBit 2 then (1 : ZMod 2) else 0) = v 2
      rw [h0, h1, h2, h3, h4]; decide
    | 3 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val).testBit 3 then (1 : ZMod 2) else 0) = v 3
      rw [h0, h1, h2, h3, h4]; decide
    | 4 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val).testBit 4 then (1 : ZMod 2) else 0) = v 4
      rw [h0, h1, h2, h3, h4]; decide
    | n + 5 => omega

private def vec6OfFin (m : Fin 64) : Fin 6 → ZMod 2 :=
  fun k ↦ if m.val.testBit k.val then 1 else 0

private def finOfVec6 (v : Fin 6 → ZMod 2) : Fin 64 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val + 32 * (v 5).val, by
    have h0 := (v 0).val_lt
    have h1 := (v 1).val_lt
    have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt
    have h4 := (v 4).val_lt
    have h5 := (v 5).val_lt
    change (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
      16 * (v 4).val + 32 * (v 5).val < 64
    omega⟩

private lemma vec6OfFin_finOfVec6 (v : Fin 6 → ZMod 2) : vec6OfFin (finOfVec6 v) = v := by
  ext ⟨k, hk⟩
  have hv : ∀ i : Fin 6, v i = 0 ∨ v i = 1 := fun i ↦ zmod2_dichotomy (v i)
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;>
    rcases hv 3 with h3 | h3 <;> rcases hv 4 with h4 | h4 <;> rcases hv 5 with h5 | h5
  all_goals
    match k with
    | 0 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 0 then (1 : ZMod 2) else 0) = v 0
      rw [h0, h1, h2, h3, h4, h5]; decide
    | 1 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 1 then (1 : ZMod 2) else 0) = v 1
      rw [h0, h1, h2, h3, h4, h5]; decide
    | 2 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 2 then (1 : ZMod 2) else 0) = v 2
      rw [h0, h1, h2, h3, h4, h5]; decide
    | 3 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 3 then (1 : ZMod 2) else 0) = v 3
      rw [h0, h1, h2, h3, h4, h5]; decide
    | 4 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 4 then (1 : ZMod 2) else 0) = v 4
      rw [h0, h1, h2, h3, h4, h5]; decide
    | 5 =>
      change (if ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val +
        16 * (v 4).val + 32 * (v 5).val).testBit 5 then (1 : ZMod 2) else 0) = v 5
      rw [h0, h1, h2, h3, h4, h5]; decide
    | n + 6 => omega

private def swapPair9 : Fin 9 → Equiv.Perm (Fin 6)
  | 0 => 1
  | 1 => Equiv.swap 3 5
  | 2 => Equiv.swap 4 5
  | 3 => Equiv.swap 0 1
  | 4 => Equiv.swap 0 1 * Equiv.swap 3 5
  | 5 => Equiv.swap 0 1 * Equiv.swap 4 5
  | 6 => Equiv.swap 0 2
  | 7 => Equiv.swap 0 2 * Equiv.swap 3 5
  | 8 => Equiv.swap 0 2 * Equiv.swap 4 5

private def swapPair4 : Fin 4 → Equiv.Perm (Fin 6)
  | 0 => 1
  | 1 => Equiv.swap 3 4
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 1 2 * Equiv.swap 3 4

private def wt3IdxOfFin32 (m : Fin 32) : Fin 10 :=
  match m.val with
  | 28 => 0 | 26 => 1 | 22 => 2 | 14 => 3 | 25 => 4
  | 21 => 5 | 13 => 6 | 19 => 7 | 11 => 8 | _ => 9

private lemma decide_wt3_fin5 :
    ∀ m : Fin 32,
      hammingNorm (vec5OfFin m) = 3 →
      ∀ k : Fin 5, vec5OfFin m k = wt3Matrix5 (wt3IdxOfFin32 m) k := by
  decide

private lemma decide_a1_perm :
    ∀ m : Fin 64,
      (hammingNorm (vec6OfFin m) = 3 ∧ hammingNorm (vec6OfFin m + canonAMatrix 0) = 4) →
      ∃ p : Fin 9,
        (∀ k : Fin 6, canonAMatrix 0 (swapPair9 p k) = canonAMatrix 0 k) ∧
        (∀ k : Fin 6, vec6OfFin m (swapPair9 p k) = canonAMatrix 1 k) := by
  decide

private lemma decide_a2_swaps :
    ∀ m : Fin 64,
      (hammingNorm (vec6OfFin m) = 3 ∧
        hammingNorm (vec6OfFin m + canonAMatrix 0) = 4 ∧
        hammingNorm (vec6OfFin m + canonAMatrix 1) = 4) →
      ∃ p : Fin 4,
        (∀ k : Fin 6, canonAMatrix 0 (swapPair4 p k) = canonAMatrix 0 k) ∧
        (∀ k : Fin 6, canonAMatrix 1 (swapPair4 p k) = canonAMatrix 1 k) ∧
        (∀ k : Fin 6, vec6OfFin m (swapPair4 p k) = canonAMatrix 2 k) := by
  decide

private lemma decide_a3_forced :
    ∀ m : Fin 64,
      (hammingNorm (vec6OfFin m) = 3 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 0 = 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 1 = 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 2 = 1) →
      (∀ k : Fin 6, vec6OfFin m k = canonAMatrix 0 k) ∨
      (∀ k : Fin 6, vec6OfFin m k = canonAMatrix 1 k) ∨
      (∀ k : Fin 6, vec6OfFin m k = canonAMatrix 2 k) ∨
      (∀ k : Fin 6, vec6OfFin m k = canonAMatrix 3 k) := by
  decide

private def altVec4 : Fin 6 → ZMod 2 := ![0, 1, 0, 0, 1, 1]

private lemma decide_a4_dichotomy :
    ∀ m : Fin 64,
      (hammingNorm (vec6OfFin m) = 3 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 0 = 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 1 = 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 2 = 0) →
      (∀ k : Fin 6, vec6OfFin m k = canonAMatrix 4 k) ∨
      (∀ k : Fin 6, vec6OfFin m k = altVec4 k) := by
  decide

private lemma decide_a5_forced :
    ∀ m : Fin 64,
      (hammingNorm (vec6OfFin m) = 3 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 0 = 1 + wt3Matrix5 5 ⬝ᵥ wt3Matrix5 0 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 1 = 1 + wt3Matrix5 5 ⬝ᵥ wt3Matrix5 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 2 = 1 + wt3Matrix5 5 ⬝ᵥ wt3Matrix5 2 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 4 = 1 + wt3Matrix5 5 ⬝ᵥ wt3Matrix5 4) →
      ∀ k : Fin 6, vec6OfFin m k = canonAMatrix 5 k := by
  decide

private lemma decide_a6_to_a9_forced (t : Fin 10) :
    ∀ m : Fin 64,
      (6 ≤ t.val ∧
        hammingNorm (vec6OfFin m) = 3 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 0 = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 0 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 1 = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 1 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 2 = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 2 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 4 = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 4 ∧
        vec6OfFin m ⬝ᵥ canonAMatrix 5 = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 5) →
      ∀ k : Fin 6, vec6OfFin m k = canonAMatrix t k := by
  fin_cases t <;> decide

/-! ### Constructive four-step coordinate normalization -/

private lemma reindex_reindex (C : LinearCode (ZMod 2) (Fin 24))
    (e₁ e₂ : Equiv.Perm (Fin 24)) :
    reindex (reindex C e₁) e₂ = reindex C (e₂.trans e₁) := by
  ext y
  simp only [mem_reindex]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨x, hxC, hxz⟩, hzy⟩
    exact ⟨x, hxC, fun j ↦ (hxz (e₂ j)).trans (hzy j)⟩
  · rintro ⟨x, hxC, hxy⟩
    exact ⟨x ∘ e₁, ⟨x, hxC, fun _ ↦ rfl⟩, fun j ↦ hxy j⟩

private lemma mem_reindex_comp {C : LinearCode (ZMod 2) (Fin 24)} {x : Fin 24 → ZMod 2}
    (hx : x ∈ C) (e : Equiv.Perm (Fin 24)) :
    x ∘ e ∈ reindex C e :=
  mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩

private lemma step1_align_dodecad_and_y0 {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    ∃ e : Equiv.Perm (Fin 24),
      leftDodecad ∈ reindex C e ∧
      Fin.append (pairVec12 0) (canonRightVec 0) ∈ reindex C e := by
  obtain ⟨d, hdC, hd12⟩ := exists_dodecad_of_isTypeII hC hmin
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_hammingNorm_eq hd12
  let C₁ := reindex C σ₀
  have hC₁ : BinaryCode.IsTypeII C₁ := isTypeII_reindex hC σ₀
  have hmin₁ : ∀ c ∈ C₁, c ≠ 0 → 8 ≤ hammingNorm c := eight_le_hammingNorm_reindex hmin σ₀
  have hdL₁ : leftDodecad ∈ C₁ := by
    have hd_eq : d ∘ σ₀ = leftDodecad := by
      ext i
      rw [Function.comp_apply, hσ₀ i]
      rcases (finSumFinEquiv (m := 12) (n := 12)).surjective i with ⟨a | b, rfl⟩
      · change (if (Fin.castAdd 12 a).val < 12 then (1 : ZMod 2) else 0) =
          leftDodecad (Fin.castAdd 12 a)
        rw [leftDodecad_def, Fin.append_left]
        simp
      · change (if (Fin.natAdd 12 b).val < 12 then (1 : ZMod 2) else 0) =
          leftDodecad (Fin.natAdd 12 b)
        rw [leftDodecad_def, Fin.append_right]
        simp
    exact hd_eq ▸ mem_reindex_comp hdC σ₀
  obtain ⟨hdR₁, huniq₁⟩ := exists_unique_right_of_even_left hC₁ hmin₁ hdL₁
  have hsum0 : ∑ i : Fin 12, pairVec12 0 i = 0 := by decide
  obtain ⟨y₀, ⟨hy₀_11, hy₀_mem⟩, -⟩ := huniq₁ (pairVec12 0) hsum0
  have hy₀_wt : hammingNorm y₀ = 6 :=
    hammingNorm_right_eq_six_of_left_two hmin₁ hdR₁ (hammingNorm_pairVec12 0) hy₀_mem
  let u : Fin 11 → ZMod 2 := fun i ↦ y₀ (Fin.castAdd 1 i)
  have hu_eq : y₀ = Fin.append u (0 : Fin 1 → ZMod 2) := by
    ext i
    rcases (finSumFinEquiv (m := 11) (n := 1)).surjective i with ⟨a | b, rfl⟩
    · change y₀ (Fin.castAdd 1 a) = Fin.append u (0 : Fin 1 → ZMod 2) (Fin.castAdd 1 a)
      rw [Fin.append_left]
    · have hb0 : b = 0 := Subsingleton.elim b 0
      subst hb0
      change y₀ 11 = Fin.append u (0 : Fin 1 → ZMod 2) (Fin.natAdd 11 0)
      rw [Fin.append_right, hy₀_11]; rfl
  have hu_wt : hammingNorm u = 6 := by
    rw [hu_eq, hammingNorm_append] at hy₀_wt
    simpa using hy₀_wt
  obtain ⟨τ₁₁, hτ₁₁⟩ := exists_perm_of_hammingNorm_eq hu_wt
  let τR : Equiv.Perm (Fin 12) := blockPerm τ₁₁ (1 : Equiv.Perm (Fin 1))
  let e₂ : Equiv.Perm (Fin 24) := blockPerm (1 : Equiv.Perm (Fin 12)) τR
  refine ⟨e₂.trans σ₀, ?_, ?_⟩
  · rw [← reindex_reindex]
    have hL : leftDodecad ∘ e₂ = leftDodecad := by
      simpa [leftDodecad_def, e₂] using append_comp_blockPerm (1 : Fin 12 → ZMod 2) 0 1 τR
    exact hL ▸ mem_reindex_comp hdL₁ e₂
  · rw [← reindex_reindex]
    have hY0 : Fin.append (pairVec12 0) y₀ ∘ e₂ = Fin.append (pairVec12 0) (canonRightVec 0) := by
      rw [append_comp_blockPerm]
      congr 1
      rw [hu_eq, append_comp_blockPerm]
      ext k
      rcases (finSumFinEquiv (m := 11) (n := 1)).surjective k with ⟨a | b, rfl⟩
      · have ha : u (τ₁₁ a) = if a.val < 6 then 1 else 0 := hτ₁₁ a
        change (Fin.append (u ∘ τ₁₁) (0 : Fin 1 → ZMod 2)) (Fin.castAdd 1 a) =
          canonRightVec 0 (Fin.castAdd 1 a)
        rw [Fin.append_left, Function.comp_apply, ha]
        fin_cases a <;> decide
      · have hb0 : b = 0 := Subsingleton.elim b 0
        subst hb0
        change (Fin.append (u ∘ τ₁₁) (0 : Fin 1 → ZMod 2)) (Fin.natAdd 11 (0 : Fin 1)) =
          canonRightVec 0 (Fin.natAdd 11 (0 : Fin 1))
        rw [Fin.append_right]; decide
    exact hY0 ▸ mem_reindex_comp hy₀_mem e₂

private lemma step2_extract_b_slices {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) (hY0 : Fin.append (pairVec12 0) (canonRightVec 0) ∈ C) :
    ∃ (a₀ : Fin 10 → Fin 6 → ZMod 2) (b₀ : Fin 10 → Fin 5 → ZMod 2),
      (∀ t : Fin 10, hammingNorm (a₀ t) = 3) ∧
      (∀ t : Fin 10, hammingNorm (b₀ t) = 3) ∧
      (∀ t : Fin 10,
        Fin.append (pairVec12 t.succ) (Fin.append (a₀ t) (snoc5Zero (b₀ t))) ∈ C) ∧
      (∀ s t : Fin 10, s ≠ t → b₀ s ≠ b₀ t) := by
  obtain ⟨hdR, huniq⟩ := exists_unique_right_of_even_left hC hmin hdL
  have hsum : ∀ t : Fin 10, ∑ i : Fin 12, pairVec12 t.succ i = 0 := fun t ↦ by
    fin_cases t <;> decide
  choose y hy11 hyC using fun t : Fin 10 ↦ (huniq (pairVec12 t.succ) (hsum t)).exists
  let a₀ : Fin 10 → Fin 6 → ZMod 2 := fun t k ↦ y t (Fin.castAdd 6 k)
  let b₀ : Fin 10 → Fin 5 → ZMod 2 := fun t k ↦ y t (Fin.natAdd 6 (Fin.castSucc k))
  have hy_split : ∀ t : Fin 10, y t = Fin.append (a₀ t) (snoc5Zero (b₀ t)) := by
    intro t; ext m
    rcases (finSumFinEquiv (m := 6) (n := 6)).surjective m with ⟨k | k, rfl⟩
    · change y t (Fin.castAdd 6 k) = Fin.append (a₀ t) (snoc5Zero (b₀ t)) (Fin.castAdd 6 k)
      rw [Fin.append_left]
    · change y t (Fin.natAdd 6 k) = Fin.append (a₀ t) (snoc5Zero (b₀ t)) (Fin.natAdd 6 k)
      rw [Fin.append_right]
      rcases (finSumFinEquiv (m := 5) (n := 1)).surjective k with ⟨r | z, rfl⟩
      · change y t (Fin.natAdd 6 (Fin.castAdd 1 r)) = snoc5Zero (b₀ t) (Fin.castAdd 1 r)
        rw [snoc5Zero, Fin.append_left]; rfl
      · have hz : z = 0 := Subsingleton.elim z 0
        subst hz
        change y t 11 = snoc5Zero (b₀ t) (Fin.natAdd 5 (0 : Fin 1))
        rw [snoc5Zero, Fin.append_right, hy11 t]; rfl
  have hab_wt : ∀ t : Fin 10, hammingNorm (a₀ t) = 3 ∧ hammingNorm (b₀ t) = 3 := by
    intro t
    have h6 : hammingNorm (y t) = 6 :=
      hammingNorm_right_eq_six_of_left_two hmin hdR (hammingNorm_pairVec12 t.succ) (hyC t)
    rw [hy_split t, hammingNorm_append, snoc5Zero_wt] at h6
    have hadd_eq : Fin.append (pairVec12 0) (canonRightVec 0) +
        Fin.append (pairVec12 t.succ) (y t) = Fin.append (pairVec12 0 + pairVec12 t.succ)
          (Fin.append ((1 : Fin 6 → ZMod 2) + a₀ t) (snoc5Zero (b₀ t))) := by
      rw [append_add, hy_split t]; congr 1
      simpa [canonRightVec] using append_add (1 : Fin 6 → ZMod 2) (a₀ t) 0 (snoc5Zero (b₀ t))
    have hleft2 : hammingNorm (pairVec12 0 + pairVec12 t.succ) = 2 := by fin_cases t <;> decide
    have h6' := hammingNorm_right_eq_six_of_left_two hmin hdR hleft2
      (hadd_eq ▸ C.add_mem hY0 (hyC t))
    rw [hammingNorm_append, snoc5Zero_wt] at h6'
    have hcomp := hammingNorm_one_add (a₀ t)
    omega
  refine ⟨a₀, b₀, fun t ↦ (hab_wt t).1, fun t ↦ (hab_wt t).2,
    fun t ↦ hy_split t ▸ hyC t, ?_⟩
  intro s t hne hbs
  have hsum_st : Fin.append (pairVec12 s.succ) (y s) + Fin.append (pairVec12 t.succ) (y t) =
      Fin.append (pairVec12 s.succ + pairVec12 t.succ)
        (Fin.append (a₀ s + a₀ t) (0 : Fin 6 → ZMod 2)) := by
    rw [append_add, hy_split s, hy_split t, append_add, snoc5Zero_add, hbs, pi_add_self_eq_zero]
    have h06 : snoc5Zero 0 = (0 : Fin 6 → ZMod 2) := by ext k; fin_cases k <;> decide
    rw [h06]
  have hleft_st : hammingNorm (pairVec12 s.succ + pairVec12 t.succ) = 2 := by
    revert hne; fin_cases s <;> fin_cases t <;> decide
  have hmem_st := hsum_st ▸ C.add_mem (hyC s) (hyC t)
  have h6_st := hammingNorm_right_eq_six_of_left_two hmin hdR hleft_st hmem_st
  rw [hammingNorm_append] at h6_st
  have ha_sum_one : a₀ s + a₀ t = 1 := by
    ext k
    have h0 : hammingNorm ((1 : Fin 6 → ZMod 2) + (a₀ s + a₀ t)) = 0 := by
      have := hammingNorm_one_add (a₀ s + a₀ t)
      have h06 : hammingNorm (0 : Fin 6 → ZMod 2) = 0 := by simp
      omega
    have hk := congrFun (hammingNorm_eq_zero.mp h0) k
    change (1 : ZMod 2) + (a₀ s + a₀ t) k = 0 at hk
    rcases zmod2_dichotomy ((a₀ s + a₀ t) k) with h | h
    · rw [h] at hk; exact absurd hk (by decide)
    · exact h
  have hr_eq : Fin.append (a₀ s + a₀ t) (0 : Fin 6 → ZMod 2) = canonRightVec 0 := by
    rw [ha_sum_one]; rfl
  have hbad_eq : Fin.append (pairVec12 s.succ + pairVec12 t.succ) (canonRightVec 0) +
      Fin.append (pairVec12 0) (canonRightVec 0) =
      Fin.append (pairVec12 s.succ + pairVec12 t.succ + pairVec12 0) (0 : Fin 12 → ZMod 2) := by
    rw [append_add]; congr 1; exact pi_add_self_eq_zero (canonRightVec 0)
  have hbad_mem := hbad_eq ▸ C.add_mem (hr_eq ▸ hmem_st) hY0
  have hbad_ne : Fin.append (pairVec12 s.succ + pairVec12 t.succ + pairVec12 0)
      (0 : Fin 12 → ZMod 2) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (Fin.castAdd 12 (0 : Fin 12))
    rw [Fin.append_left] at h00
    have hval : (pairVec12 s.succ + pairVec12 t.succ + pairVec12 0) 0 = 1 := by
      fin_cases s <;> fin_cases t <;> decide
    rw [hval] at h00; exact absurd h00 (by decide)
  have hge8 := hmin _ hbad_mem hbad_ne
  rw [hammingNorm_append] at hge8
  have hle4 : hammingNorm (pairVec12 s.succ + pairVec12 t.succ + pairVec12 0) ≤ 4 := by
    have h1 := hammingNorm_add_le (pairVec12 s.succ + pairVec12 t.succ) (pairVec12 0)
    have h2 := hammingNorm_pairVec12 0
    omega
  have h012 : hammingNorm (0 : Fin 12 → ZMod 2) = 0 := by simp
  omega

private lemma step2_align_b_slices {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) (hY0 : Fin.append (pairVec12 0) (canonRightVec 0) ∈ C) :
    ∃ (e : Equiv.Perm (Fin 24)) (a : Fin 10 → Fin 6 → ZMod 2),
      leftDodecad ∈ reindex C e ∧
      Fin.append (pairVec12 0) (canonRightVec 0) ∈ reindex C e ∧
      (∀ t : Fin 10, hammingNorm (a t) = 3) ∧
      (∀ t : Fin 10,
        Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∈
          reindex C e) := by
  obtain ⟨a₀, b₀, ha_wt, hb_wt, hab_mem, hb_ne⟩ := step2_extract_b_slices hC hmin hdL hY0
  let idx : Fin 10 → Fin 10 := fun t ↦ wt3IdxOfFin32 (finOfVec5 (b₀ t))
  have hb_eq : ∀ t : Fin 10, b₀ t = wt3Matrix5 (idx t) := by
    intro t
    have h := decide_wt3_fin5 (finOfVec5 (b₀ t))
      (by rw [vec5OfFin_finOfVec5]; exact hb_wt t)
    ext k; rw [← vec5OfFin_finOfVec5 (b₀ t)]; exact h k
  have hidx_inj : Function.Injective idx := by
    intro s t hst
    by_contra hne
    exact hb_ne s t hne (by rw [hb_eq s, hb_eq t, hst])
  let π₁₀ : Equiv.Perm (Fin 10) :=
    Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)
  let σL : Equiv.Perm (Fin 12) := blockPerm (1 : Equiv.Perm (Fin 2)) π₁₀.symm
  let e : Equiv.Perm (Fin 24) := blockPerm σL (1 : Equiv.Perm (Fin 12))
  refine ⟨e, fun t ↦ a₀ (π₁₀.symm t), ?_, ?_, fun t ↦ ha_wt (π₁₀.symm t), fun t ↦ ?_⟩
  · have hL : leftDodecad ∘ e = leftDodecad := by
      simpa [leftDodecad_def, e] using append_comp_blockPerm (1 : Fin 12 → ZMod 2) 0 σL 1
    exact hL ▸ mem_reindex_comp hdL e
  · have hp0 : pairVec12 0 ∘ σL = pairVec12 0 := by
      ext m; rcases (finSumFinEquiv (m := 2) (n := 10)).surjective m with ⟨u | v, rfl⟩
      · rw [finSumFinEquiv_apply_left, Function.comp_apply, blockPerm_castAdd]
        rfl
      · rw [finSumFinEquiv_apply_right, Function.comp_apply, blockPerm_natAdd]
        have h1 : ∀ w : Fin 10, pairVec12 0 (Fin.natAdd 2 w) = 0 := fun w ↦ by
          fin_cases w <;> decide
        rw [h1, h1]
    have h0 : Fin.append (pairVec12 0) (canonRightVec 0) ∘ e =
        Fin.append (pairVec12 0) (canonRightVec 0) := by
      simpa [e, hp0] using append_comp_blockPerm (pairVec12 0) (canonRightVec 0) σL 1
    exact h0 ▸ mem_reindex_comp hY0 e
  · let s := π₁₀.symm t
    have hps : pairVec12 s.succ ∘ σL = pairVec12 t.succ := by
      ext m; rcases (finSumFinEquiv (m := 2) (n := 10)).surjective m with ⟨u | v, rfl⟩
      · rw [finSumFinEquiv_apply_left, Function.comp_apply, blockPerm_castAdd]
        change pairVec12 s.succ (Fin.castAdd 10 u) = pairVec12 t.succ (Fin.castAdd 10 u)
        match u with
        | ⟨0, _⟩ =>
          have h0 : ∀ w : Fin 10, pairVec12 w.succ (Fin.castAdd 10 0) = 1 := fun w ↦ by
            fin_cases w <;> decide
          exact (h0 s).trans (h0 t).symm
        | ⟨1, _⟩ =>
          have h1 : ∀ w : Fin 10, pairVec12 w.succ (Fin.castAdd 10 1) = 0 := fun w ↦ by
            fin_cases w <;> decide
          exact (h1 s).trans (h1 t).symm
        | ⟨n + 2, hu⟩ => omega
      · rw [finSumFinEquiv_apply_right, Function.comp_apply, blockPerm_natAdd]
        have h2 : ∀ (w z : Fin 10),
            pairVec12 w.succ (Fin.natAdd 2 z) = if z = w then 1 else 0 := by
          intro w z; fin_cases w <;> fin_cases z <;> decide
        rw [h2, h2]
        have heq : (π₁₀.symm v = s) ↔ (v = t) := ⟨fun h ↦ by
          have := congrArg π₁₀ h; simpa [s] using this, fun h ↦ by subst h; rfl⟩
        simp [heq]
    have hbs : b₀ s = wt3Matrix5 t := by
      have h1 : idx s = t := π₁₀.apply_symm_apply t
      rw [hb_eq s, h1]
    let rvec := Fin.append (a₀ s) (snoc5Zero (wt3Matrix5 t))
    have hmem_s : Fin.append (pairVec12 s.succ) rvec ∈ C := by
      dsimp only [rvec]; rw [← hbs]; exact hab_mem s
    have hcomp : Fin.append (pairVec12 s.succ) rvec ∘ e = Fin.append (pairVec12 t.succ) rvec := by
      simpa [e, hps] using append_comp_blockPerm (pairVec12 s.succ) rvec σL 1
    exact hcomp ▸ mem_reindex_comp hmem_s e

private lemma pair_a_relations {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) {a : Fin 10 → Fin 6 → ZMod 2}
    (ha_mem : ∀ t : Fin 10,
      Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∈ C)
    {r t : Fin 10} (hrt : r ≠ t) :
    hammingNorm (a r + a t) + hammingNorm (wt3Matrix5 r + wt3Matrix5 t) = 6 ∧
    a t ⬝ᵥ a r = 1 + wt3Matrix5 t ⬝ᵥ wt3Matrix5 r := by
  obtain ⟨hdR, -⟩ := exists_unique_right_of_even_left hC hmin hdL
  refine ⟨?_, ?_⟩
  · have hsum_eq :
        Fin.append (pairVec12 r.succ) (Fin.append (a r) (snoc5Zero (wt3Matrix5 r))) +
          Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) =
        Fin.append (pairVec12 r.succ + pairVec12 t.succ)
          (Fin.append (a r + a t) (snoc5Zero (wt3Matrix5 r + wt3Matrix5 t))) := by
      rw [append_add, append_add, snoc5Zero_add]
    have hleft2 : hammingNorm (pairVec12 r.succ + pairVec12 t.succ) = 2 := by
      revert hrt; fin_cases r <;> fin_cases t <;> decide
    have h6 := hammingNorm_right_eq_six_of_left_two hmin hdR hleft2
      (hsum_eq ▸ C.add_mem (ha_mem r) (ha_mem t))
    rw [hammingNorm_append, snoc5Zero_wt] at h6
    exact h6
  · have horth :
        Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ⬝ᵥ
          Fin.append (pairVec12 r.succ) (Fin.append (a r) (snoc5Zero (wt3Matrix5 r))) = 0 :=
      Submodule.isSelfOrthogonal_iff.mp hC.isSelfDual.isSelfOrthogonal _ (ha_mem t) _ (ha_mem r)
    rw [dotProduct_append, dotProduct_append] at horth
    have hp1 : pairVec12 t.succ ⬝ᵥ pairVec12 r.succ = 1 := by
      revert hrt; fin_cases r <;> fin_cases t <;> decide
    have hsnoc_dot : snoc5Zero (wt3Matrix5 t) ⬝ᵥ snoc5Zero (wt3Matrix5 r) =
        wt3Matrix5 t ⬝ᵥ wt3Matrix5 r := by
      rw [snoc5Zero, snoc5Zero, dotProduct_append]; simp
    rw [hp1, hsnoc_dot] at horth
    rcases zmod2_dichotomy (a t ⬝ᵥ a r) with u | u <;>
      rcases zmod2_dichotomy (wt3Matrix5 t ⬝ᵥ wt3Matrix5 r) with v | v <;>
      rw [u, v] at horth ⊢
    · exact absurd horth (by decide)
    · decide
    · decide
    · exact absurd horth (by decide)

private lemma right6_lift_preserve {C : LinearCode (ZMod 2) (Fin 24)}
    (hdL : leftDodecad ∈ C) (hY0 : Fin.append (pairVec12 0) (canonRightVec 0) ∈ C)
    {a : Fin 10 → Fin 6 → ZMod 2}
    (ha_wt : ∀ t : Fin 10, hammingNorm (a t) = 3)
    (ha_mem : ∀ t : Fin 10,
      Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∈ C)
    (τ₆ : Equiv.Perm (Fin 6)) :
    let e := blockPerm (1 : Equiv.Perm (Fin 12)) (blockPerm τ₆ (1 : Equiv.Perm (Fin 6)))
    leftDodecad ∈ reindex C e ∧
    Fin.append (pairVec12 0) (canonRightVec 0) ∈ reindex C e ∧
    (∀ t : Fin 10, hammingNorm (a t ∘ τ₆) = 3) ∧
    (∀ t : Fin 10,
      Fin.append (pairVec12 t.succ) (Fin.append (a t ∘ τ₆) (snoc5Zero (wt3Matrix5 t))) ∈
        reindex C e) := by
  intro e
  refine ⟨?_, ?_, fun t ↦ by rw [hammingNorm_comp_equiv, ha_wt t], ?_⟩
  · have hL : leftDodecad ∘ e = leftDodecad := by
      simpa [leftDodecad_def, e] using
        append_comp_blockPerm (1 : Fin 12 → ZMod 2) (0 : Fin 12 → ZMod 2)
          (1 : Equiv.Perm (Fin 12)) (blockPerm τ₆ (1 : Equiv.Perm (Fin 6)))
    exact hL ▸ mem_reindex_comp hdL e
  · have h0 : Fin.append (pairVec12 0) (canonRightVec 0) ∘ e =
        Fin.append (pairVec12 0) (canonRightVec 0) := by
      dsimp only [e]
      rw [append_comp_blockPerm]
      congr 1
      simpa [canonRightVec] using
        append_comp_blockPerm (1 : Fin 6 → ZMod 2) (0 : Fin 6 → ZMod 2)
          τ₆ (1 : Equiv.Perm (Fin 6))
    exact h0 ▸ mem_reindex_comp hY0 e
  · intro t
    have hcomp : Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∘ e =
        Fin.append (pairVec12 t.succ) (Fin.append (a t ∘ τ₆) (snoc5Zero (wt3Matrix5 t))) := by
      dsimp only [e]
      rw [append_comp_blockPerm, append_comp_blockPerm]
      rfl
    exact hcomp ▸ mem_reindex_comp (ha_mem t) e

private lemma step3_align_a0_to_a3 {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) (hY0 : Fin.append (pairVec12 0) (canonRightVec 0) ∈ C)
    {a : Fin 10 → Fin 6 → ZMod 2}
    (ha_wt : ∀ t : Fin 10, hammingNorm (a t) = 3)
    (ha_mem : ∀ t : Fin 10,
      Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∈ C) :
    ∃ (e : Equiv.Perm (Fin 24)) (a' : Fin 10 → Fin 6 → ZMod 2),
      leftDodecad ∈ reindex C e ∧
      Fin.append (pairVec12 0) (canonRightVec 0) ∈ reindex C e ∧
      (∀ t : Fin 10, hammingNorm (a' t) = 3) ∧
      (∀ t : Fin 10,
        Fin.append (pairVec12 t.succ) (Fin.append (a' t) (snoc5Zero (wt3Matrix5 t))) ∈
          reindex C e) ∧
      a' 0 = canonAMatrix 0 ∧ a' 1 = canonAMatrix 1 ∧
      a' 2 = canonAMatrix 2 ∧ a' 3 = canonAMatrix 3 := by
  obtain ⟨τ₀, hτ₀⟩ := exists_perm_of_hammingNorm_eq (ha_wt 0)
  let e₀ := blockPerm (1 : Equiv.Perm (Fin 12)) (blockPerm τ₀ (1 : Equiv.Perm (Fin 6)))
  obtain ⟨hdL₁, hY0₁, hwt₁, hmem₁⟩ := right6_lift_preserve hdL hY0 ha_wt ha_mem τ₀
  have hC₁ := isTypeII_reindex hC e₀
  have hmin₁ := eight_le_hammingNorm_reindex hmin e₀
  let a₁ : Fin 10 → Fin 6 → ZMod 2 := fun t ↦ a t ∘ τ₀
  have ha₁_0 : a₁ 0 = canonAMatrix 0 := by
    ext k; change a 0 (τ₀ k) = canonAMatrix 0 k; rw [hτ₀ k]; fin_cases k <;> decide
  have h01 : hammingNorm (a₁ 1 + a₁ 0) + hammingNorm (wt3Matrix5 1 + wt3Matrix5 0) = 6 :=
    (pair_a_relations hC₁ hmin₁ hdL₁ hmem₁ (r := 1) (t := 0) (by decide)).1
  have hw01 : hammingNorm (wt3Matrix5 1 + wt3Matrix5 0) = 2 := by decide
  have ha₁_01_wt : hammingNorm (a₁ 1 + canonAMatrix 0) = 4 := by rw [← ha₁_0]; omega
  obtain ⟨p₁, hfix0, hset1⟩ := decide_a1_perm (finOfVec6 (a₁ 1))
    (by rw [vec6OfFin_finOfVec6]; exact ⟨hwt₁ 1, ha₁_01_wt⟩)
  let τ₁ := swapPair9 p₁
  let e₁ := blockPerm (1 : Equiv.Perm (Fin 12)) (blockPerm τ₁ (1 : Equiv.Perm (Fin 6)))
  obtain ⟨hdL₂, hY0₂, hwt₂, hmem₂⟩ := right6_lift_preserve hdL₁ hY0₁ hwt₁ hmem₁ τ₁
  have hC₂ := isTypeII_reindex hC₁ e₁
  have hmin₂ := eight_le_hammingNorm_reindex hmin₁ e₁
  let a₂ : Fin 10 → Fin 6 → ZMod 2 := fun t ↦ a₁ t ∘ τ₁
  have ha₂_0 : a₂ 0 = canonAMatrix 0 := by
    ext k; change a₁ 0 (τ₁ k) = canonAMatrix 0 k; rw [ha₁_0]; exact hfix0 k
  have ha₂_1 : a₂ 1 = canonAMatrix 1 := by
    ext k
    have hk := hset1 k
    rw [vec6OfFin_finOfVec6] at hk
    exact hk
  have h02 : hammingNorm (a₂ 2 + a₂ 0) + hammingNorm (wt3Matrix5 2 + wt3Matrix5 0) = 6 :=
    (pair_a_relations hC₂ hmin₂ hdL₂ hmem₂ (r := 2) (t := 0) (by decide)).1
  have h12 : hammingNorm (a₂ 2 + a₂ 1) + hammingNorm (wt3Matrix5 2 + wt3Matrix5 1) = 6 :=
    (pair_a_relations hC₂ hmin₂ hdL₂ hmem₂ (r := 2) (t := 1) (by decide)).1
  have hw02 : hammingNorm (wt3Matrix5 2 + wt3Matrix5 0) = 2 := by decide
  have hw12 : hammingNorm (wt3Matrix5 2 + wt3Matrix5 1) = 2 := by decide
  have ha₂_02_wt : hammingNorm (a₂ 2 + canonAMatrix 0) = 4 := by rw [← ha₂_0]; omega
  have ha₂_12_wt : hammingNorm (a₂ 2 + canonAMatrix 1) = 4 := by rw [← ha₂_1]; omega
  obtain ⟨p₂, h2fix0, h2fix1, h2set2⟩ := decide_a2_swaps (finOfVec6 (a₂ 2))
    (by rw [vec6OfFin_finOfVec6]; exact ⟨hwt₂ 2, ha₂_02_wt, ha₂_12_wt⟩)
  let τ₂ := swapPair4 p₂
  let e₂ := blockPerm (1 : Equiv.Perm (Fin 12)) (blockPerm τ₂ (1 : Equiv.Perm (Fin 6)))
  obtain ⟨hdL₃, hY0₃, hwt₃, hmem₃⟩ := right6_lift_preserve hdL₂ hY0₂ hwt₂ hmem₂ τ₂
  have hC₃ := isTypeII_reindex hC₂ e₂
  have hmin₃ := eight_le_hammingNorm_reindex hmin₂ e₂
  let a₃ : Fin 10 → Fin 6 → ZMod 2 := fun t ↦ a₂ t ∘ τ₂
  have ha₃_0 : a₃ 0 = canonAMatrix 0 := by
    ext k; change a₂ 0 (τ₂ k) = canonAMatrix 0 k; rw [ha₂_0]; exact h2fix0 k
  have ha₃_1 : a₃ 1 = canonAMatrix 1 := by
    ext k; change a₂ 1 (τ₂ k) = canonAMatrix 1 k; rw [ha₂_1]; exact h2fix1 k
  have ha₃_2 : a₃ 2 = canonAMatrix 2 := by
    ext k
    have hk := h2set2 k
    rw [vec6OfFin_finOfVec6] at hk
    exact hk
  have hd30 : a₃ 3 ⬝ᵥ a₃ 0 = 1 + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 0 :=
    (pair_a_relations hC₃ hmin₃ hdL₃ hmem₃ (r := 0) (t := 3) (by decide)).2
  have hd31 : a₃ 3 ⬝ᵥ a₃ 1 = 1 + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 1 :=
    (pair_a_relations hC₃ hmin₃ hdL₃ hmem₃ (r := 1) (t := 3) (by decide)).2
  have hd32 : a₃ 3 ⬝ᵥ a₃ 2 = 1 + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 2 :=
    (pair_a_relations hC₃ hmin₃ hdL₃ hmem₃ (r := 2) (t := 3) (by decide)).2
  rw [ha₃_0] at hd30; rw [ha₃_1] at hd31; rw [ha₃_2] at hd32
  have hw30 : (1 : ZMod 2) + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 0 = 1 := by decide
  have hw31 : (1 : ZMod 2) + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 1 = 1 := by decide
  have hw32 : (1 : ZMod 2) + wt3Matrix5 3 ⬝ᵥ wt3Matrix5 2 = 1 := by decide
  rw [hw30] at hd30; rw [hw31] at hd31; rw [hw32] at hd32
  have hne3 : ∀ r : Fin 10, r ≠ 3 → a₃ 3 ≠ a₃ r := by
    intro r hr h_eq
    have hw : hammingNorm (a₃ r + a₃ 3) + hammingNorm (wt3Matrix5 r + wt3Matrix5 3) = 6 :=
      (pair_a_relations hC₃ hmin₃ hdL₃ hmem₃ hr).1
    rw [h_eq, pi_add_self_eq_zero] at hw
    have h06 : hammingNorm (0 : Fin 6 → ZMod 2) = 0 := by simp
    have hle5 : hammingNorm (wt3Matrix5 r + wt3Matrix5 3) ≤ 5 := by
      simpa using hammingNorm_le_card_fintype (x := wt3Matrix5 r + wt3Matrix5 3)
    omega
  have ha₃_3 : a₃ 3 = canonAMatrix 3 := by
    have hcases := decide_a3_forced (finOfVec6 (a₃ 3))
      (by rw [vec6OfFin_finOfVec6]; exact ⟨hwt₃ 3, hd30, hd31, hd32⟩)
    rw [vec6OfFin_finOfVec6] at hcases
    rcases hcases with h0 | h1 | h2 | h3
    · exfalso; exact hne3 0 (by decide) (by rw [ha₃_0]; ext k; exact h0 k)
    · exfalso; exact hne3 1 (by decide) (by rw [ha₃_1]; ext k; exact h1 k)
    · exfalso; exact hne3 2 (by decide) (by rw [ha₃_2]; ext k; exact h2 k)
    · ext k; exact h3 k
  refine ⟨e₂.trans (e₁.trans e₀), a₃, ?_, ?_, hwt₃, ?_, ha₃_0, ha₃_1, ha₃_2, ha₃_3⟩
  · simpa [reindex_reindex] using hdL₃
  · simpa [reindex_reindex] using hY0₃
  · intro t; simpa [reindex_reindex] using hmem₃ t

private def tiebreakLeft : Equiv.Perm (Fin 12) :=
  Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 9 10

private def tiebreakRight6 : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 3 4

private def tiebreakRight5 : Equiv.Perm (Fin 5) :=
  Equiv.swap 3 4

private def tiebreakPerm10 : Equiv.Perm (Fin 10) :=
  Equiv.swap 2 3 * Equiv.swap 5 6 * Equiv.swap 7 8

private lemma tiebreak_involut_10 (t : Fin 10) : tiebreakPerm10 (tiebreakPerm10 t) = t := by
  fin_cases t <;> decide

private lemma tiebreak_wt3 (t : Fin 10) :
    wt3Matrix5 t ∘ tiebreakRight5 = wt3Matrix5 (tiebreakPerm10 t) := by
  fin_cases t <;> ext k <;> fin_cases k <;> decide

private lemma tiebreak_pairVec (t : Fin 10) :
    pairVec12 t.succ ∘ tiebreakLeft = pairVec12 (tiebreakPerm10 t).succ := by
  fin_cases t <;> ext k <;> fin_cases k <;> decide

private lemma force_all_from_a0_to_a4 {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) {a : Fin 10 → Fin 6 → ZMod 2}
    (ha_wt : ∀ t : Fin 10, hammingNorm (a t) = 3)
    (ha_mem : ∀ t : Fin 10,
      Fin.append (pairVec12 t.succ) (Fin.append (a t) (snoc5Zero (wt3Matrix5 t))) ∈ C)
    (ha0 : a 0 = canonAMatrix 0) (ha1 : a 1 = canonAMatrix 1)
    (ha2 : a 2 = canonAMatrix 2) (ha3 : a 3 = canonAMatrix 3)
    (ha4 : a 4 = canonAMatrix 4) :
    ∀ t : Fin 10, a t = canonAMatrix t := by
  have hd5 : a 5 = canonAMatrix 5 := by
    have h0 := ha0 ▸ (pair_a_relations hC hmin hdL ha_mem (r := 0) (t := 5) (by decide)).2
    have h1 := ha1 ▸ (pair_a_relations hC hmin hdL ha_mem (r := 1) (t := 5) (by decide)).2
    have h2 := ha2 ▸ (pair_a_relations hC hmin hdL ha_mem (r := 2) (t := 5) (by decide)).2
    have h4 := ha4 ▸ (pair_a_relations hC hmin hdL ha_mem (r := 4) (t := 5) (by decide)).2
    have hf := decide_a5_forced (finOfVec6 (a 5))
      (by rw [vec6OfFin_finOfVec6]; exact ⟨ha_wt 5, h0, h1, h2, h4⟩)
    rw [vec6OfFin_finOfVec6] at hf
    ext k; exact hf k
  intro t
  by_cases ht6 : 6 ≤ t.val
  · have hne0 : (0 : Fin 10) ≠ t := fun h ↦ by subst h; omega
    have hne1 : (1 : Fin 10) ≠ t := fun h ↦ by subst h; omega
    have hne2 : (2 : Fin 10) ≠ t := fun h ↦ by subst h; omega
    have hne4 : (4 : Fin 10) ≠ t := fun h ↦ by subst h; omega
    have hne5 : (5 : Fin 10) ≠ t := fun h ↦ by subst h; omega
    have h0 := ha0 ▸ (pair_a_relations hC hmin hdL ha_mem hne0).2
    have h1 := ha1 ▸ (pair_a_relations hC hmin hdL ha_mem hne1).2
    have h2 := ha2 ▸ (pair_a_relations hC hmin hdL ha_mem hne2).2
    have h4 := ha4 ▸ (pair_a_relations hC hmin hdL ha_mem hne4).2
    have h5 := hd5 ▸ (pair_a_relations hC hmin hdL ha_mem hne5).2
    have hf := decide_a6_to_a9_forced t (finOfVec6 (a t))
      (by rw [vec6OfFin_finOfVec6]; exact ⟨ht6, ha_wt t, h0, h1, h2, h4, h5⟩)
    rw [vec6OfFin_finOfVec6] at hf
    ext k; exact hf k
  · revert ht6
    fin_cases t
    · intro _; exact ha0
    · intro _; exact ha1
    · intro _; exact ha2
    · intro _; exact ha3
    · intro _; exact ha4
    · intro _; exact hd5
    all_goals intro h; exact absurd (by decide) h

private lemma exists_reindex_canonRightVec {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    ∃ e : Equiv.Perm (Fin 24),
      leftDodecad ∈ reindex C e ∧
      ∀ j : Fin 11, Fin.append (pairVec12 j) (canonRightVec j) ∈ reindex C e := by
  obtain ⟨e₁, hdL₁, hY0₁⟩ := step1_align_dodecad_and_y0 hC hmin
  obtain ⟨e₂, a₂, hdL₂, hY0₂, hwt₂, hmem₂⟩ :=
    step2_align_b_slices (isTypeII_reindex hC e₁) (eight_le_hammingNorm_reindex hmin e₁) hdL₁ hY0₁
  obtain ⟨e₃, a, hdL, hY0, hwt, hmem, ha0, ha1, ha2, ha3⟩ :=
    step3_align_a0_to_a3 (isTypeII_reindex (isTypeII_reindex hC e₁) e₂)
      (eight_le_hammingNorm_reindex (eight_le_hammingNorm_reindex hmin e₁) e₂)
      hdL₂ hY0₂ hwt₂ hmem₂
  let C₃ := reindex (reindex (reindex C e₁) e₂) e₃
  have hC₃ : BinaryCode.IsTypeII C₃ :=
    isTypeII_reindex (isTypeII_reindex (isTypeII_reindex hC e₁) e₂) e₃
  have hmin₃ : ∀ c ∈ C₃, c ≠ 0 → 8 ≤ hammingNorm c :=
    eight_le_hammingNorm_reindex
      (eight_le_hammingNorm_reindex (eight_le_hammingNorm_reindex hmin e₁) e₂) e₃
  have hd40 := ha0 ▸ (pair_a_relations hC₃ hmin₃ hdL hmem (r := 0) (t := 4) (by decide)).2
  have hd41 := ha1 ▸ (pair_a_relations hC₃ hmin₃ hdL hmem (r := 1) (t := 4) (by decide)).2
  have hd42 := ha2 ▸ (pair_a_relations hC₃ hmin₃ hdL hmem (r := 2) (t := 4) (by decide)).2
  have hw40 : (1 : ZMod 2) + wt3Matrix5 4 ⬝ᵥ wt3Matrix5 0 = 1 := by decide
  have hw41 : (1 : ZMod 2) + wt3Matrix5 4 ⬝ᵥ wt3Matrix5 1 = 1 := by decide
  have hw42 : (1 : ZMod 2) + wt3Matrix5 4 ⬝ᵥ wt3Matrix5 2 = 0 := by decide
  rw [hw40] at hd40; rw [hw41] at hd41; rw [hw42] at hd42
  have h4_cases := decide_a4_dichotomy (finOfVec6 (a 4))
    (by rw [vec6OfFin_finOfVec6]; exact ⟨hwt 4, hd40, hd41, hd42⟩)
  rw [vec6OfFin_finOfVec6] at h4_cases
  rcases h4_cases with h4_ok | h4_alt
  · have ha4 : a 4 = canonAMatrix 4 := by ext k; exact h4_ok k
    have hall := force_all_from_a0_to_a4 hC₃ hmin₃ hdL hwt hmem ha0 ha1 ha2 ha3 ha4
    refine ⟨e₃.trans (e₂.trans e₁), ?_, fun j ↦ ?_⟩
    · simpa [C₃, reindex_reindex] using hdL
    · refine Fin.cases ?_ (fun t ↦ ?_) j
      · simpa [C₃, reindex_reindex] using hY0
      · have ht := hall t ▸ hmem t
        simpa [C₃, reindex_reindex, canonRightVec] using ht
  · let τR : Equiv.Perm (Fin 12) :=
      blockPerm tiebreakRight6 (blockPerm tiebreakRight5 (1 : Equiv.Perm (Fin 1)))
    let e₄ : Equiv.Perm (Fin 24) := blockPerm tiebreakLeft τR
    let C₄ := reindex C₃ e₄
    have hC₄ := isTypeII_reindex hC₃ e₄
    have hmin₄ := eight_le_hammingNorm_reindex hmin₃ e₄
    have hdL₄ : leftDodecad ∈ C₄ := by
      have hL : leftDodecad ∘ e₄ = leftDodecad := by
        simpa [leftDodecad_def, e₄] using
          append_comp_blockPerm (1 : Fin 12 → ZMod 2) (0 : Fin 12 → ZMod 2) tiebreakLeft τR
      exact hL ▸ mem_reindex_comp hdL e₄
    have hY0₄ : Fin.append (pairVec12 0) (canonRightVec 0) ∈ C₄ := by
      have hp0 : pairVec12 0 ∘ tiebreakLeft = pairVec12 0 := by ext k; fin_cases k <;> decide
      have hr0 : canonRightVec 0 ∘ τR = canonRightVec 0 := by
        simpa [canonRightVec, τR] using
          append_comp_blockPerm (1 : Fin 6 → ZMod 2) (0 : Fin 6 → ZMod 2)
            tiebreakRight6 (blockPerm tiebreakRight5 (1 : Equiv.Perm (Fin 1)))
      have h0 : Fin.append (pairVec12 0) (canonRightVec 0) ∘ e₄ =
          Fin.append (pairVec12 0) (canonRightVec 0) := by
        rw [append_comp_blockPerm, hp0, hr0]
      exact h0 ▸ mem_reindex_comp hY0 e₄
    let a' : Fin 10 → Fin 6 → ZMod 2 := fun t ↦ a (tiebreakPerm10 t) ∘ tiebreakRight6
    have hwt' : ∀ t : Fin 10, hammingNorm (a' t) = 3 :=
      fun t ↦ (hammingNorm_comp_equiv _ _).trans (hwt _)
    have hmem' : ∀ t : Fin 10,
        Fin.append (pairVec12 t.succ) (Fin.append (a' t) (snoc5Zero (wt3Matrix5 t))) ∈ C₄ := by
      intro t
      let s := tiebreakPerm10 t
      have hst : tiebreakPerm10 s = t := tiebreak_involut_10 t
      have hsnoc_comp : snoc5Zero (wt3Matrix5 s) ∘
          blockPerm tiebreakRight5 (1 : Equiv.Perm (Fin 1)) = snoc5Zero (wt3Matrix5 t) := by
        dsimp only [snoc5Zero]
        rw [append_comp_blockPerm, tiebreak_wt3 s, hst]
        rfl
      have hcomp :
          Fin.append (pairVec12 s.succ) (Fin.append (a s) (snoc5Zero (wt3Matrix5 s))) ∘ e₄ =
          Fin.append (pairVec12 t.succ) (Fin.append (a' t) (snoc5Zero (wt3Matrix5 t))) := by
        dsimp only [e₄, τR]
        rw [append_comp_blockPerm, tiebreak_pairVec s, hst, append_comp_blockPerm, hsnoc_comp]
      exact hcomp ▸ mem_reindex_comp (hmem s) e₄
    have ha'0 : a' 0 = canonAMatrix 0 := by
      have hp : tiebreakPerm10 0 = 0 := by decide
      ext k; dsimp [a']; rw [hp, ha0]; fin_cases k <;> decide
    have ha'1 : a' 1 = canonAMatrix 1 := by
      have hp : tiebreakPerm10 1 = 1 := by decide
      ext k; dsimp [a']; rw [hp, ha1]; fin_cases k <;> decide
    have ha'2 : a' 2 = canonAMatrix 2 := by
      have hp : tiebreakPerm10 2 = 3 := by decide
      ext k; dsimp [a']; rw [hp, ha3]; fin_cases k <;> decide
    have ha'3 : a' 3 = canonAMatrix 3 := by
      have hp : tiebreakPerm10 3 = 2 := by decide
      ext k; dsimp [a']; rw [hp, ha2]; fin_cases k <;> decide
    have ha'4 : a' 4 = canonAMatrix 4 := by
      have hp : tiebreakPerm10 4 = 4 := by decide
      ext k; dsimp [a']
      rw [hp]
      exact (h4_alt (tiebreakRight6 k)).trans (by fin_cases k <;> decide)
    have hall := force_all_from_a0_to_a4 hC₄ hmin₄ hdL₄ hwt' hmem' ha'0 ha'1 ha'2 ha'3 ha'4
    refine ⟨e₄.trans (e₃.trans (e₂.trans e₁)), ?_, fun j ↦ ?_⟩
    · simpa [C₄, C₃, reindex_reindex] using hdL₄
    · refine Fin.cases ?_ (fun t ↦ ?_) j
      · simpa [C₄, C₃, reindex_reindex] using hY0₄
      · have ht := hall t ▸ hmem' t
        simpa [C₄, C₃, reindex_reindex, canonRightVec] using ht

private lemma eq_canonicalGolayCode_of_canonRightVec {D : LinearCode (ZMod 2) (Fin 24)}
    (hD : BinaryCode.IsTypeII D) (hmin : ∀ c ∈ D, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ D)
    (hY : ∀ j : Fin 11, Fin.append (pairVec12 j) (canonRightVec j) ∈ D) :
    D = canonicalGolayCode := by
  obtain ⟨hdR, -⟩ := exists_unique_right_of_even_left hD hmin hdL
  have happ00 : Fin.append (0 : Fin 12 → ZMod 2) (0 : Fin 12 → ZMod 2) = 0 := by
    ext m; rcases (finSumFinEquiv (m := 12) (n := 12)).surjective m with ⟨a | b, rfl⟩
    · change Fin.append (0 : Fin 12 → ZMod 2) 0 (Fin.castAdd 12 a) = 0
      rw [Fin.append_left]; rfl
    · change Fin.append (0 : Fin 12 → ZMod 2) 0 (Fin.natAdd 12 b) = 0
      rw [Fin.append_right]; rfl
  apply le_antisymm
  · intro c hc
    let x : Fin 12 → ZMod 2 := fun i ↦ c (Fin.castAdd 12 i)
    have hx_sum : ∑ i : Fin 12, x i = 0 := by
      have ho := Submodule.isSelfOrthogonal_iff.mp hD.isSelfDual.isSelfOrthogonal c hc
        leftDodecad hdL
      rw [append12_split c, leftDodecad_def, dotProduct_append] at ho
      simpa [dotProduct, x] using ho
    let comb : Fin 24 → ZMod 2 :=
      ∑ j : Fin 11, x j.succ • Fin.append (pairVec12 j) (canonRightVec j)
    have hcomb_D : comb ∈ D := sum_mem fun j _ ↦ smul_mem _ _ (hY j)
    have hcomb_C : comb ∈ canonicalGolayCode :=
      sum_mem fun j _ ↦ smul_mem _ _ (canonicalGolayGenerator.row_mem_generatedBy j.succ)
    have hcomb_left : (fun i : Fin 12 ↦ comb (Fin.castAdd 12 i)) = x := by
      ext i
      simp only [comb, Finset.sum_apply, Pi.smul_apply, Fin.append_left, smul_eq_mul]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · have h0 : ∀ j : Fin 11, pairVec12 j 0 = 1 := fun j ↦ by fin_cases j <;> decide
        simp_rw [h0, mul_one]
        have htot : x 0 + ∑ j : Fin 11, x j.succ = 0 := by simpa [Fin.sum_univ_succ] using hx_sum
        rw [add_comm] at htot
        exact CharTwo.add_eq_zero.mp htot
      · have hk : ∀ j : Fin 11, pairVec12 j k.succ = if j = k then 1 else 0 := by
          intro j; simp [pairVec12, Pi.single_apply, Fin.succ_inj, eq_comm]
        simp [hk]
    let rem : Fin 24 → ZMod 2 := c + comb
    have hrem_D : rem ∈ D := D.add_mem hc hcomb_D
    have hrem_left : (fun i : Fin 12 ↦ rem (Fin.castAdd 12 i)) = 0 := by
      ext i
      have hci : comb (Fin.castAdd 12 i) = x i := congrFun hcomb_left i
      simp [rem, hci, x, CharTwo.add_self_eq_zero]
    have hrem_split : rem =
        Fin.append (0 : Fin 12 → ZMod 2) (fun j : Fin 12 ↦ rem (Fin.natAdd 12 j)) := by
      simpa [hrem_left] using append12_split rem
    have hrem_C : rem ∈ canonicalGolayCode := by
      rcases zmod2_dichotomy (rem (Fin.natAdd 12 (11 : Fin 12))) with h0 | h1
      · have hy0 := right_zero_of_left_zero_last_zero hD hmin hdR h0 (hrem_split ▸ hrem_D)
        have hrem0 : rem = 0 := by rw [hrem_split, hy0, happ00]
        exact hrem0 ▸ canonicalGolayCode.zero_mem
      · have hadd_split : rem + rightDodecad =
            Fin.append (0 : Fin 12 → ZMod 2)
              ((fun j : Fin 12 ↦ rem (Fin.natAdd 12 j)) + 1) := by
          conv_lhs => rw [hrem_split, rightDodecad_def]
          simpa using append_add (0 : Fin 12 → ZMod 2) 0
            (fun j : Fin 12 ↦ rem (Fin.natAdd 12 j)) 1
        have hy0 := right_zero_of_left_zero_last_zero hD hmin hdR
          (by change rem (Fin.natAdd 12 (11 : Fin 12)) + 1 = 0; rw [h1]; decide)
          (hadd_split ▸ D.add_mem hrem_D hdR)
        have hrem_eq : rem = rightDodecad := by
          apply pi_eq_of_add_eq_zero
          rw [hadd_split, hy0, happ00]
        exact hrem_eq ▸ canonicalGolayGenerator.row_mem_generatedBy 0
    have hc_eq : c = rem + comb := by
      ext m; dsimp [rem]
      rcases zmod2_dichotomy (c m) with u | u <;>
        rcases zmod2_dichotomy (comb m) with v | v <;>
        rw [u, v] <;> decide
    exact hc_eq ▸ canonicalGolayCode.add_mem hrem_C hcomb_C
  · intro c hc
    obtain ⟨w, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    rw [Matrix.vecMul_eq_sum]
    refine sum_mem fun r _ ↦ smul_mem _ _ ?_
    refine Fin.cases hdR hY r

private lemma exists_reindex_eq_canonicalGolayCode {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    ∃ e : Equiv.Perm (Fin 24), reindex C e = canonicalGolayCode := by
  obtain ⟨e, hdL, hY⟩ := exists_reindex_canonRightVec hC hmin
  exact ⟨e, eq_canonicalGolayCode_of_canonRightVec (isTypeII_reindex hC e)
    (eight_le_hammingNorm_reindex hmin e) hdL hY⟩

/-- Pless's uniqueness theorem: every `[24, 12, 8]` Type II binary linear code is permutation
equivalent to `TauCeti.BinaryGolay.code`. -/
theorem isPermutationEquivalent_code_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    IsPermutationEquivalent C code := by
  obtain ⟨e₁, he₁⟩ := exists_reindex_eq_canonicalGolayCode hC hmin
  obtain ⟨e₂, he₂⟩ := exists_reindex_eq_canonicalGolayCode isTypeII_code
    (fun _ hc hc0 ↦ eight_le_hammingNorm hc hc0)
  have heq : reindex C e₁ = reindex code e₂ := he₁.trans he₂.symm
  have h1 : IsPermutationEquivalent C (reindex C e₁) := (isPermutationEquivalent_reindex C e₁).symm
  have h2 : IsPermutationEquivalent (reindex code e₂) code :=
    isPermutationEquivalent_reindex code e₂
  exact h1.trans (heq ▸ h2)

/-- Non-vacuity witness: the space of `[24, 12, 8]` Type II binary linear codes contains at least
two distinct subspaces (`canonicalGolayCode` and its coordinate swap across `0` and `12`). -/
instance instNontrivialTypeIIMinEightCode :
    Nontrivial {C : LinearCode (ZMod 2) (Fin 24) //
      BinaryCode.IsTypeII C ∧ ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c} := by
  obtain ⟨e₂, he₂⟩ := exists_reindex_eq_canonicalGolayCode isTypeII_code
    (fun _ hc hc0 ↦ eight_le_hammingNorm hc hc0)
  have hC₁_type : BinaryCode.IsTypeII canonicalGolayCode := he₂ ▸ isTypeII_reindex isTypeII_code e₂
  have hC₁_min : ∀ c ∈ canonicalGolayCode, c ≠ 0 → 8 ≤ hammingNorm c :=
    he₂ ▸ eight_le_hammingNorm_reindex (fun _ hc hc0 ↦ eight_le_hammingNorm hc hc0) e₂
  let σ : Equiv.Perm (Fin 24) := Equiv.swap 0 12
  refine ⟨⟨canonicalGolayCode, hC₁_type, hC₁_min⟩,
    ⟨reindex canonicalGolayCode σ, isTypeII_reindex hC₁_type σ,
      eight_le_hammingNorm_reindex hC₁_min σ⟩, ?_⟩
  intro heq
  have hset : canonicalGolayCode = reindex canonicalGolayCode σ := congrArg Subtype.val heq
  have hd₁ : rightDodecad ∈ canonicalGolayCode := canonicalGolayGenerator.row_mem_generatedBy 0
  have hd₂ : rightDodecad ∘ σ ∈ canonicalGolayCode := by
    rw [hset]
    exact mem_reindex.mpr ⟨rightDodecad, hd₁, fun _ ↦ rfl⟩
  let w : Fin 24 → ZMod 2 := rightDodecad + rightDodecad ∘ σ
  have hw_mem : w ∈ canonicalGolayCode := canonicalGolayCode.add_mem hd₁ hd₂
  have hw_wt : hammingNorm w = 2 := by
    dsimp [w, σ]
    rw [rightDodecad_def]
    decide
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0] at hw_wt
    exact absurd hw_wt (by decide)
  have h8 := hC₁_min w hw_mem hw_ne
  omega

end TauCeti.BinaryGolay
