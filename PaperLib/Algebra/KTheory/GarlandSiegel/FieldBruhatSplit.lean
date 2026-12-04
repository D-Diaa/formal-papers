/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusUnipotent

/-!
# Bruhat–Coxeter Central-Cover Splitting over Arbitrary Fields

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusUnipotent`, Matsumoto's
rank-`N ≥ 5` central-extension splitting criterion `field_cover_split` over any field `K`:

1. **Coxeter Burnside Normal Form and Trivial-Permutation Word Reduction (`word_ker_torus`)**:
   reduces simple Weyl words modulo `torusSub hN` to at most one occurrence of the maximal simple
   reflection via nil-squares, far commutation, and the Tits braid relation, proving that every
   simple Weyl word whose underlying permutation in `Equiv.Perm (Fin N)` is `1` lies in
   `torusSub hN`.
2. **Bruhat Double-Coset Closure and `elemCover_bij` / `field_cover_split`**:
   proves that `Ũ₁ · (T̃ · W̃) · Ũ₁` has trivial base kernel and is closed under left
   multiplication by `upperSub hN 1`, `torusSub hN`, and simple Weyl reflections, combines with
   `Matrix.diagonal_transvection_induction` to show that `elemCover hN` projects bijectively onto
   `SL_N(K)`, and deduces `IsCoboundary (SL_N(K)) α` whenever `coverSym = 0`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol
open PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusUnipotent
open scoped BigOperators commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit

universe u

/-! ### 1. Simple Weyl Words, Burnside Normal Form, and `word_ker_torus` -/

private theorem fin_ne {N : ℕ} {i j : Fin N} (h : i.1 ≠ j.1) : i ≠ j :=
  fun heq ↦ h (congrArg Fin.val heq)

private theorem weyl_def {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftWeyl hN (α := α) hij u =
      liftGen hN hij (u : K) * liftGen hN hij.symm (-((u⁻¹ : Kˣ) : K)) *
        liftGen hN hij (u : K) :=
  rfl

private theorem diag_def {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftDiag hN (α := α) hij u = liftWeyl hN hij u * (liftWeyl hN hij 1)⁻¹ :=
  rfl

private def simpleWeyl {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (k : ℕ) :
    CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α :=
  if hk : k + 1 < N then
    liftWeyl hN (α := α)
      (fin_ne (by dsimp; omega) : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩) 1
  else 1

private def wordWeyl {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    List ℕ → CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α
  | [] => 1
  | k :: L => simpleWeyl hN k * wordWeyl hN L

private theorem wordWeyl_append {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (L₁ L₂ : List ℕ) :
    wordWeyl hN (α := α) (L₁ ++ L₂) = wordWeyl hN L₁ * wordWeyl hN L₂ := by
  induction L₁ with
  | nil => exact (one_mul _).symm
  | cons k L₁ ih => exact (congrArg _ ih).trans (mul_assoc _ _ _).symm

private def simplePerm (N k : ℕ) : Equiv.Perm (Fin N) :=
  if hk : k + 1 < N then Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩ else 1

private def wordPerm (N : ℕ) : List ℕ → Equiv.Perm (Fin N)
  | [] => 1
  | k :: L => simplePerm N k * wordPerm N L

private theorem wordPerm_append (N : ℕ) (L₁ L₂ : List ℕ) :
    wordPerm N (L₁ ++ L₂) = wordPerm N L₁ * wordPerm N L₂ := by
  induction L₁ with
  | nil => exact (one_mul _).symm
  | cons k L₁ ih => exact (congrArg _ ih).trans (mul_assoc _ _ _).symm

private theorem wordWeyl_nil {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    wordWeyl hN (α := α) [] = 1 := rfl

private theorem wordWeyl_cons {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (k : ℕ) (L : List ℕ) :
    wordWeyl hN (α := α) (k :: L) = simpleWeyl hN k * wordWeyl hN L := rfl

private theorem wordPerm_nil (N : ℕ) : wordPerm N [] = 1 := rfl

private theorem wordPerm_cons (N k : ℕ) (L : List ℕ) :
    wordPerm N (k :: L) = simplePerm N k * wordPerm N L := rfl

private theorem simple_norm_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0) (k : ℕ)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) :
    simpleWeyl hN (α := α) k * t * (simpleWeyl hN k)⁻¹ ∈ torusSub hN (α := α) := by
  dsimp [simpleWeyl]
  split_ifs with hk
  · exact weyl_norm_torus hN hSym _ 1 ht
  · simpa using ht

private theorem word_norm_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0) (L : List ℕ)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) :
    wordWeyl hN (α := α) L * t * (wordWeyl hN L)⁻¹ ∈ torusSub hN (α := α) := by
  induction L with
  | nil =>
      dsimp [wordWeyl]
      simpa using ht
  | cons k L ih =>
      dsimp [wordWeyl]
      have hassoc : (simpleWeyl hN (α := α) k * wordWeyl hN L) * t *
          (simpleWeyl hN k * wordWeyl hN L)⁻¹ =
          simpleWeyl hN k * (wordWeyl hN L * t * (wordWeyl hN L)⁻¹) *
            (simpleWeyl hN k)⁻¹ := by group
      rw [hassoc]
      exact simple_norm_torus hN hSym k ih

private theorem simple_sq_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (k : ℕ) :
    simpleWeyl hN (α := α) k * simpleWeyl hN k ∈ torusSub hN (α := α) ∧
      simplePerm N k * simplePerm N k = 1 := by
  refine ⟨?_, ?_⟩
  · dsimp [simpleWeyl]
    split_ifs with hk
    · let h_k : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fin_ne (by dsimp; omega)
      have hsq : liftWeyl hN (α := α) h_k 1 * liftWeyl hN h_k 1 =
          (liftDiag hN (α := α) h_k (-1))⁻¹ := by
        rw [diag_def hN h_k (-1), ← weyl_inv hN h_k 1, mul_inv_rev, inv_inv]
      rw [hsq]
      exact (torusSub hN).inv_mem (diag_mem_torus hN h_k (-1))
    · rw [mul_one]
      exact (torusSub hN).one_mem
  · dsimp [simplePerm]
    split_ifs with hk
    · exact Equiv.swap_mul_self _ _
    · exact mul_one 1

private theorem simple_comm_far {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b : ℕ} (hfar : a + 2 ≤ b) :
    simpleWeyl hN (α := α) a * simpleWeyl hN b = simpleWeyl hN b * simpleWeyl hN a ∧
      simplePerm N a * simplePerm N b = simplePerm N b * simplePerm N a := by
  refine ⟨?_, ?_⟩
  · dsimp [simpleWeyl]
    by_cases ha : a + 1 < N
    · by_cases hb : b + 1 < N
      · simp only [ha, hb, ↓reduceDIte]
        let ia : Fin N := ⟨a, by omega⟩
        let ja : Fin N := ⟨a + 1, ha⟩
        let ib : Fin N := ⟨b, by omega⟩
        let jb : Fin N := ⟨b + 1, hb⟩
        have h_a : ia ≠ ja := fin_ne (by dsimp [ia, ja]; omega)
        have h_b : ib ≠ jb := fin_ne (by dsimp [ib, jb]; omega)
        have h1 : ia ≠ ib := fin_ne (by dsimp [ia, ib]; omega)
        have h2 : ia ≠ jb := fin_ne (by dsimp [ia, jb]; omega)
        have h3 : ja ≠ ib := fin_ne (by dsimp [ja, ib]; omega)
        have h4 : ja ≠ jb := fin_ne (by dsimp [ja, jb]; omega)
        let wa := liftWeyl hN (α := α) h_a 1
        let wb := liftWeyl hN (α := α) h_b 1
        have hw1 : wb = liftGen hN h_b 1 * liftGen hN h_b.symm (-1) * liftGen hN h_b 1 := by
          dsimp [wb]
          rw [weyl_def hN h_b 1]
          simp
        have hconj : wa * wb * wa⁻¹ = wb := by
          calc wa * wb * wa⁻¹
              = (wa * liftGen hN h_b 1 * wa⁻¹) *
                  (wa * liftGen hN h_b.symm (-1) * wa⁻¹) *
                  (wa * liftGen hN h_b 1 * wa⁻¹) := by
                  rw [hw1]
                  group
            _ = wb := by
                  dsimp [wa]
                  rw [weyl_disj hN h_a h_b h1 h2 h3 h4 1 1,
                    weyl_disj hN h_a h_b.symm h2 h1 h4 h3 1 (-1),
                    ← hw1]
        exact eq_mul_of_mul_inv_eq hconj
      · simp [ha, hb]
    · simp [ha]
  · dsimp [simplePerm]
    by_cases ha : a + 1 < N
    · by_cases hb : b + 1 < N
      · simp only [ha, hb, ↓reduceDIte]
        let ia : Fin N := ⟨a, by omega⟩
        let ja : Fin N := ⟨a + 1, ha⟩
        let ib : Fin N := ⟨b, by omega⟩
        let jb : Fin N := ⟨b + 1, hb⟩
        apply Equiv.Perm.ext
        intro x
        change Equiv.swap ia ja (Equiv.swap ib jb x) = Equiv.swap ib jb (Equiv.swap ia ja x)
        by_cases hxa : x = ia
        · subst hxa
          have h1 : ia ≠ ib := fin_ne (by dsimp [ia, ib]; omega)
          have h2 : ia ≠ jb := fin_ne (by dsimp [ia, jb]; omega)
          have h3 : ja ≠ ib := fin_ne (by dsimp [ja, ib]; omega)
          have h4 : ja ≠ jb := fin_ne (by dsimp [ja, jb]; omega)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h3 h4]
        · by_cases hxj : x = ja
          · subst hxj
            have h1 : ja ≠ ib := fin_ne (by dsimp [ja, ib]; omega)
            have h2 : ja ≠ jb := fin_ne (by dsimp [ja, jb]; omega)
            have h3 : ia ≠ ib := fin_ne (by dsimp [ia, ib]; omega)
            have h4 : ia ≠ jb := fin_ne (by dsimp [ia, jb]; omega)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h3 h4]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxj]
            by_cases hxb : x = ib
            · subst hxb
              have h1 : jb ≠ ia := fin_ne (by dsimp [jb, ia]; omega)
              have h2 : jb ≠ ja := fin_ne (by dsimp [jb, ja]; omega)
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]
            · by_cases hxjb : x = jb
              · subst hxjb
                have h1 : ib ≠ ia := fin_ne (by dsimp [ib, ia]; omega)
                have h2 : ib ≠ ja := fin_ne (by dsimp [ib, ja]; omega)
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
              · rw [Equiv.swap_apply_of_ne_of_ne hxb hxjb, Equiv.swap_apply_of_ne_of_ne hxa hxj]
      · simp [ha, hb]
    · simp [ha]

private theorem word_comm_far {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {r : ℕ} {M : List ℕ} (hM : ∀ k ∈ M, k + 2 ≤ r) :
    simpleWeyl hN (α := α) r * wordWeyl hN M = wordWeyl hN M * simpleWeyl hN r ∧
      simplePerm N r * wordPerm N M = wordPerm N M * simplePerm N r := by
  induction M with
  | nil =>
      dsimp [wordWeyl, wordPerm]
      simp
  | cons k M ih =>
      obtain ⟨ihw, ihp⟩ := ih fun x hx ↦ hM x (List.mem_cons_of_mem k hx)
      obtain ⟨hcw, hcp⟩ := simple_comm_far (α := α) hN (hM k List.mem_cons_self)
      dsimp [wordWeyl, wordPerm]
      refine ⟨?_, ?_⟩
      · rw [← mul_assoc, hcw.symm, mul_assoc, ihw, mul_assoc]
      · rw [← mul_assoc, hcp.symm, mul_assoc, ihp, mul_assoc]

private theorem simple_braid {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {p : ℕ} (hp : p + 2 < N) :
    simpleWeyl hN (α := α) (p + 1) * simpleWeyl hN p * simpleWeyl hN (p + 1) =
      simpleWeyl hN p * simpleWeyl hN (p + 1) * simpleWeyl hN p ∧
    simplePerm N (p + 1) * simplePerm N p * simplePerm N (p + 1) =
      simplePerm N p * simplePerm N (p + 1) * simplePerm N p := by
  have hp1 : p + 1 < N := by omega
  have hp2 : (p + 1) + 1 < N := by omega
  let i0 : Fin N := ⟨p, by omega⟩
  let i1 : Fin N := ⟨p + 1, hp1⟩
  let i2 : Fin N := ⟨p + 2, hp⟩
  have h01 : i0 ≠ i1 := fin_ne (by dsimp [i0, i1]; omega)
  have h12 : i1 ≠ i2 := fin_ne (by dsimp [i1, i2]; omega)
  have h02 : i0 ≠ i2 := fin_ne (by dsimp [i0, i2]; omega)
  refine ⟨?_, ?_⟩
  · dsimp [simpleWeyl]
    simp only [hp1, hp2, ↓reduceDIte]
    exact (weyl_braid (α := α) hN h01 h12 h02).symm
  · dsimp [simplePerm]
    simp only [hp1, hp2, ↓reduceDIte]
    apply Equiv.Perm.ext
    intro x
    change Equiv.swap i1 i2 (Equiv.swap i0 i1 (Equiv.swap i1 i2 x)) =
      Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i0 i1 x))
    by_cases hx0 : x = i0
    · subst hx0
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · by_cases hx1 : x = i1
      · subst hx1
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
          Equiv.swap_apply_of_ne_of_ne h01 h02,
          Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hx2 : x = i2
        · subst hx2
          rw [Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
            Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]

private def CanonAt (r : ℕ) (L : List ℕ) : Prop :=
  (∀ k ∈ L, k < r) ∨
    ∃ L₁ L₂ : List ℕ, (∀ k ∈ L₁, k < r) ∧ (∀ k ∈ L₂, k < r) ∧ L = L₁ ++ [r] ++ L₂

private theorem word_canon {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0) :
    ∀ (r : ℕ), r + 1 < N → ∀ L : List ℕ, (∀ k ∈ L, k ≤ r) →
      ∃ (t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) (L' : List ℕ),
        t ∈ torusSub hN (α := α) ∧ CanonAt r L' ∧
        wordPerm N L = wordPerm N L' ∧ wordWeyl hN (α := α) L = t * wordWeyl hN L' := by
  intro r
  induction r with
  | zero =>
      intro hr L hL
      induction L with
      | nil => exact ⟨1, [], (torusSub hN).one_mem, Or.inl (by simp), rfl, by simp [wordWeyl]⟩
      | cons a L ih =>
          have ha0 : a = 0 := by
            have h := hL a List.mem_cons_self
            omega
          subst ha0
          obtain ⟨t1, L', ht1, hcan, hperm, hweyl⟩ :=
            ih fun k hk ↦ hL k (List.mem_cons_of_mem 0 hk)
          have ht2 : simpleWeyl hN (α := α) 0 * t1 * (simpleWeyl hN 0)⁻¹ ∈
              torusSub hN (α := α) :=
            simple_norm_torus hN hSym 0 ht1
          rcases hcan with hlt | ⟨L₁, L₂, hL₁, hL₂, rfl⟩
          · refine ⟨simpleWeyl hN 0 * t1 * (simpleWeyl hN 0)⁻¹, 0 :: L', ht2,
              Or.inr ⟨[], L', by simp, hlt, rfl⟩, ?_, ?_⟩
            · dsimp [wordPerm]
              rw [hperm]
            · dsimp [wordWeyl]
              rw [hweyl]
              group
          · have hL₁_nil : L₁ = [] := by
              cases L₁ with
              | nil => rfl
              | cons b bs => exact False.elim (Nat.not_lt_zero b (hL₁ b List.mem_cons_self))
            subst hL₁_nil
            obtain ⟨hsq_w, hsq_p⟩ := simple_sq_torus (α := α) hN 0
            refine ⟨(simpleWeyl hN 0 * t1 * (simpleWeyl hN 0)⁻¹) *
                (simpleWeyl hN 0 * simpleWeyl hN 0), L₂,
              (torusSub hN).mul_mem ht2 hsq_w, Or.inl hL₂, ?_, ?_⟩
            · dsimp [wordPerm] at hperm ⊢
              rw [hperm, ← mul_assoc, hsq_p, one_mul]
            · dsimp [wordWeyl] at hweyl ⊢
              rw [hweyl]
              group
  | succ p ih_p =>
      intro hr L hL
      induction L with
      | nil => exact ⟨1, [], (torusSub hN).one_mem, Or.inl (by simp), rfl, by simp [wordWeyl]⟩
      | cons a L ih_L =>
          obtain ⟨t1, L', ht1, hcan, hperm, hweyl⟩ :=
            ih_L fun k hk ↦ hL k (List.mem_cons_of_mem a hk)
          have ha_le : a ≤ p + 1 := hL a List.mem_cons_self
          let t2 := simpleWeyl hN (α := α) a * t1 * (simpleWeyl hN a)⁻¹
          have ht2 : t2 ∈ torusSub hN (α := α) := simple_norm_torus hN hSym a ht1
          have hstep_w : wordWeyl hN (α := α) (a :: L) =
              t2 * (simpleWeyl hN a * wordWeyl hN L') := by
            dsimp [wordWeyl, t2]
            rw [hweyl]
            group
          by_cases ha_lt : a < p + 1
          · refine ⟨t2, a :: L', ht2, ?_, ?_, hstep_w⟩
            · rcases hcan with hlt | ⟨L₁, L₂, hL₁, hL₂, rfl⟩
              · refine Or.inl ?_
                intro k hk
                rcases List.mem_cons.mp hk with rfl | hk'
                · exact ha_lt
                · exact hlt k hk'
              · refine Or.inr ⟨a :: L₁, L₂, ?_, hL₂, rfl⟩
                intro k hk
                rcases List.mem_cons.mp hk with rfl | hk'
                · exact ha_lt
                · exact hL₁ k hk'
            · dsimp [wordPerm]
              rw [hperm]
          · have ha_eq : a = p + 1 := by omega
            subst ha_eq
            rcases hcan with hlt | ⟨L₁, L₂, hL₁, hL₂, rfl⟩
            · refine ⟨t2, (p + 1) :: L', ht2, Or.inr ⟨[], L', by simp, hlt, rfl⟩, ?_, hstep_w⟩
              dsimp [wordPerm]
              rw [hperm]
            · obtain ⟨tm, M, htm, hcanM, hpermM, hweylM⟩ :=
                ih_p (by omega) L₁ fun k hk ↦ by
                  have h := hL₁ k hk
                  omega
              let sr := simpleWeyl hN (α := α) (p + 1)
              let tm' := sr * tm * sr⁻¹
              have htm' : tm' ∈ torusSub hN (α := α) := simple_norm_torus hN hSym (p + 1) htm
              rcases hcanM with hM_lt | ⟨M₁, M₂, hM₁, hM₂, rfl⟩
              · obtain ⟨hcomm_w, hcomm_p⟩ :=
                  word_comm_far (α := α) hN (r := p + 1) (M := M) fun k hk ↦ by
                    have h := hM_lt k hk
                    omega
                obtain ⟨hsq_w, hsq_p⟩ := simple_sq_torus (α := α) hN (p + 1)
                let tsq := wordWeyl hN (α := α) M * (sr * sr) * (wordWeyl hN M)⁻¹
                have htsq : tsq ∈ torusSub hN (α := α) := word_norm_torus hN hSym M hsq_w
                refine ⟨t2 * tm' * tsq, M ++ L₂,
                  (torusSub hN).mul_mem ((torusSub hN).mul_mem ht2 htm') htsq,
                  Or.inl ?_, ?_, ?_⟩
                · intro k hk
                  rcases List.mem_append.mp hk with hkM | hkL
                  · have h := hM_lt k hkM
                    omega
                  · exact hL₂ k hkL
                · rw [wordPerm_cons, hperm]
                  simp only [wordPerm_cons, wordPerm_append, wordPerm_nil, hpermM]
                  refine Eq.trans (b := (simplePerm N (p + 1) * wordPerm N M) *
                      simplePerm N (p + 1) * wordPerm N L₂) (by group) ?_
                  rw [hcomm_p]
                  refine Eq.trans (b := wordPerm N M *
                      (simplePerm N (p + 1) * simplePerm N (p + 1)) * wordPerm N L₂)
                    (by group) ?_
                  rw [hsq_p]
                  group
                · rw [hstep_w]
                  simp only [wordWeyl_cons, wordWeyl_append, wordWeyl_nil, hweylM]
                  refine Eq.trans (b := t2 * tm' *
                      (simpleWeyl hN (p + 1) * wordWeyl hN M) *
                      simpleWeyl hN (p + 1) * wordWeyl hN L₂) ?_ ?_
                  · dsimp [tm', sr]
                    group
                  · rw [hcomm_w]
                    dsimp [tsq, sr]
                    group
              · obtain ⟨hcomm1_w, hcomm1_p⟩ :=
                  word_comm_far (α := α) hN (r := p + 1) (M := M₁) fun k hk ↦ by
                    have h := hM₁ k hk
                    omega
                obtain ⟨hcomm2_w, hcomm2_p⟩ :=
                  word_comm_far (α := α) hN (r := p + 1) (M := M₂) fun k hk ↦ by
                    have h := hM₂ k hk
                    omega
                obtain ⟨hbr_w, hbr_p⟩ := simple_braid (α := α) hN hr
                refine ⟨t2 * tm', (M₁ ++ [p]) ++ [p + 1] ++ (p :: (M₂ ++ L₂)),
                  (torusSub hN).mul_mem ht2 htm',
                  Or.inr ⟨M₁ ++ [p], p :: (M₂ ++ L₂), ?_, ?_, rfl⟩, ?_, ?_⟩
                · intro k hk
                  rcases List.mem_append.mp hk with hk1 | hkp
                  · have h := hM₁ k hk1
                    omega
                  · simp at hkp
                    omega
                · intro k hk
                  rcases List.mem_cons.mp hk with rfl | hk'
                  · omega
                  · rcases List.mem_append.mp hk' with hk2 | hkL
                    · have h := hM₂ k hk2
                      omega
                    · exact hL₂ k hkL
                · rw [wordPerm_cons, hperm]
                  simp only [wordPerm_cons, wordPerm_append, wordPerm_nil, hpermM]
                  refine Eq.trans (b := (simplePerm N (p + 1) * wordPerm N M₁) *
                      simplePerm N p * (wordPerm N M₂ * simplePerm N (p + 1)) *
                      wordPerm N L₂) (by group) ?_
                  rw [hcomm1_p, ← hcomm2_p]
                  refine Eq.trans (b := wordPerm N M₁ *
                      (simplePerm N (p + 1) * simplePerm N p * simplePerm N (p + 1)) *
                      wordPerm N M₂ * wordPerm N L₂) (by group) ?_
                  rw [hbr_p]
                  group
                · rw [hstep_w]
                  simp only [wordWeyl_cons, wordWeyl_append, wordWeyl_nil, hweylM]
                  refine Eq.trans (b := t2 * tm' *
                      ((simpleWeyl hN (p + 1) * wordWeyl hN M₁) * simpleWeyl hN p *
                        (wordWeyl hN M₂ * simpleWeyl hN (p + 1)) * wordWeyl hN L₂)) ?_ ?_
                  · dsimp [tm', sr]
                    group
                  · rw [hcomm1_w, ← hcomm2_w]
                    refine Eq.trans (b := t2 * tm' *
                        (wordWeyl hN M₁ *
                          (simpleWeyl hN (p + 1) * simpleWeyl hN p * simpleWeyl hN (p + 1)) *
                          wordWeyl hN M₂ * wordWeyl hN L₂)) (by group) ?_
                    rw [hbr_w]
                    group

private theorem perm_fix_gt {N m : ℕ} {L : List ℕ} (hL : ∀ k ∈ L, k < m)
    {x : Fin N} (hx : m < x.1) :
    wordPerm N L x = x := by
  induction L with
  | nil => rfl
  | cons k L ih =>
      have hk : k < m := hL k List.mem_cons_self
      have hrec : wordPerm N L x = x := ih fun q hq ↦ hL q (List.mem_cons_of_mem k hq)
      change simplePerm N k (wordPerm N L x) = x
      rw [hrec]
      dsimp [simplePerm]
      split_ifs with hkn
      · have h1 : x ≠ ⟨k, by omega⟩ := fin_ne (by dsimp; omega)
        have h2 : x ≠ ⟨k + 1, hkn⟩ := fin_ne (by dsimp; omega)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · rfl

private theorem perm_le_preserve {N r : ℕ} {L : List ℕ} (hL : ∀ k ∈ L, k < r)
    {x : Fin N} (hx : x.1 ≤ r) :
    (wordPerm N L x).1 ≤ r := by
  induction L with
  | nil => exact hx
  | cons k L ih =>
      have hk : k < r := hL k List.mem_cons_self
      have hrec : (wordPerm N L x).1 ≤ r := ih fun q hq ↦ hL q (List.mem_cons_of_mem k hq)
      let y := wordPerm N L x
      change (simplePerm N k y).1 ≤ r
      dsimp [simplePerm]
      split_ifs with hkn
      · by_cases hy1 : y = ⟨k, by omega⟩
        · rw [hy1, Equiv.swap_apply_left]
          dsimp
          omega
        · by_cases hy2 : y = ⟨k + 1, hkn⟩
          · rw [hy2, Equiv.swap_apply_right]
            dsimp
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
            exact hrec
      · exact hrec

/-- When `coverSym = 0`, every simple Weyl word `L` with `∀ k ∈ L, k + 1 < N` and
`wordPerm N L = 1` evaluates inside `torusSub hN` (`\label{prop:gs-fbs-coxeter}`). -/
private theorem word_ker_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {L : List ℕ} (hL : ∀ k ∈ L, k + 1 < N) (hperm : wordPerm N L = 1) :
    wordWeyl hN (α := α) L ∈ torusSub hN (α := α) := by
  have hstep : ∀ (m : ℕ), m ≤ N - 1 → ∀ M : List ℕ, (∀ k ∈ M, k < m) →
      wordPerm N M = 1 → wordWeyl hN (α := α) M ∈ torusSub hN (α := α) := by
    intro m
    induction m with
    | zero =>
        intro _ M hM _
        cases M with
        | nil => exact (torusSub hN).one_mem
        | cons k ks => exact False.elim (Nat.not_lt_zero k (hM k List.mem_cons_self))
    | succ r ih =>
        intro hr M hM hM_perm
        have hr_lt : r + 1 < N := by omega
        obtain ⟨t, M', ht, hcan, hperm', hweyl'⟩ :=
          word_canon hN hSym r hr_lt M fun k hk ↦ by
            have h := hM k hk
            omega
        rw [hM_perm] at hperm'
        rcases hcan with hlt | ⟨L₁, L₂, hL₁, hL₂, rfl⟩
        · rw [hweyl']
          exact (torusSub hN).mul_mem ht (ih (by omega) M' hlt hperm'.symm)
        · let x : Fin N := ⟨r + 1, hr_lt⟩
          have heval : wordPerm N (L₁ ++ [r] ++ L₂) x = x := by
            rw [← hperm']
            rfl
          rw [wordPerm_append, wordPerm_append] at heval
          dsimp [wordPerm] at heval
          change wordPerm N L₁ (simplePerm N r (wordPerm N L₂ x)) = x at heval
          have hx2 : wordPerm N L₂ x = x := perm_fix_gt hL₂ (by dsimp [x]; omega)
          rw [hx2] at heval
          have hsr : simplePerm N r x = ⟨r, by omega⟩ := by
            dsimp [simplePerm, x]
            simp only [hr_lt, ↓reduceDIte]
            exact Equiv.swap_apply_right _ _
          rw [hsr] at heval
          have hle : (wordPerm N L₁ ⟨r, by omega⟩).1 ≤ r :=
            perm_le_preserve hL₁ (by dsimp; omega)
          rw [heval] at hle
          dsimp [x] at hle
          omega
  exact hstep (N - 1) le_rfl L (fun k hk ↦ by have h := hL k hk; omega) hperm

/-! ### 2. Bruhat Double-Coset Closure and `field_cover_split` -/

private theorem monoFor_word {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (L : List ℕ) :
    MonoFor (wordPerm N L) (wordWeyl hN (α := α) L).base.1 ∧
      MonoFor (wordPerm N L)⁻¹ ((wordWeyl hN (α := α) L).base⁻¹).1 := by
  induction L with
  | nil =>
      have hp1 : wordPerm N [] = 1 := rfl
      have hw1 : (wordWeyl hN (α := α) []).base = 1 := rfl
      rw [hp1, hw1, inv_one, inv_one]
      have hone : MonoFor (1 : Equiv.Perm (Fin N)) (1 : Matrix (Fin N) (Fin N) K) :=
        fun i j hij ↦ Matrix.one_apply_ne hij
      exact ⟨hone, hone⟩
  | cons k L ih =>
      have hs : MonoFor (simplePerm N k) (simpleWeyl hN (α := α) k).base.1 ∧
          MonoFor (simplePerm N k)⁻¹ ((simpleWeyl hN (α := α) k).base⁻¹).1 := by
        by_cases hk : k + 1 < N
        · let h_k : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fin_ne (by dsimp; omega)
          have hsp : simplePerm N k = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
            dsimp [simplePerm]
            simp [hk]
          have hsw : simpleWeyl hN (α := α) k = liftWeyl hN h_k 1 := by
            dsimp [simpleWeyl]
            simp [hk]
          have hswap_inv : (Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩)⁻¹ =
              Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Equiv.symm_swap _ _
          have hw_inv : (liftWeyl hN (α := α) h_k 1).base⁻¹ =
              (liftWeyl hN (α := α) h_k (-1)).base := by
            change ((liftWeyl hN (α := α) h_k 1)⁻¹).base = _
            rw [weyl_inv hN h_k 1]
          rw [hsp, hsw, hswap_inv, hw_inv]
          exact ⟨monoFor_weyl hN h_k 1, monoFor_weyl hN h_k (-1)⟩
        · have hsp : simplePerm N k = 1 := by
            dsimp [simplePerm]
            simp [hk]
          have hsw : (simpleWeyl hN (α := α) k).base = 1 := by
            dsimp [simpleWeyl]
            simp [hk]
            rfl
          rw [hsp, hsw, inv_one, inv_one]
          have hone : MonoFor (1 : Equiv.Perm (Fin N)) (1 : Matrix (Fin N) (Fin N) K) :=
            fun i j hij ↦ Matrix.one_apply_ne hij
          exact ⟨hone, hone⟩
      refine ⟨?_, ?_⟩
      · dsimp [wordPerm, wordWeyl]
        change MonoFor _ ((simpleWeyl hN (α := α) k).base.1 * (wordWeyl hN L).base.1)
        exact monoFor_mul hs.1 ih.1
      · have hpw : wordPerm N (k :: L) = simplePerm N k * wordPerm N L := rfl
        have hbw : (wordWeyl hN (α := α) (k :: L)).base =
            (simpleWeyl hN k).base * (wordWeyl hN L).base := rfl
        rw [hpw, hbw, mul_inv_rev, mul_inv_rev]
        change MonoFor _ (((wordWeyl hN (α := α) L).base⁻¹).1 *
          ((simpleWeyl hN k).base⁻¹).1)
        exact monoFor_mul ih.2 hs.2

private def bruhatSet {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    Set (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
  {z | ∃ (u₁ t u₂ : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) (L : List ℕ),
    u₁ ∈ upperSub hN (α := α) 1 ∧ t ∈ torusSub hN (α := α) ∧ u₂ ∈ upperSub hN (α := α) 1 ∧
    (∀ k ∈ L, k + 1 < N) ∧ z = u₁ * (t * wordWeyl hN L) * u₂}

private theorem bruhat_ker_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hz : z ∈ bruhatSet hN (α := α)) (hbase : z.base = 1) :
    z = 1 := by
  rcases hz with ⟨u₁, t, u₂, L, hu₁, ht, hu₂, hL, rfl⟩
  let m := t * wordWeyl hN (α := α) L
  have hm_base : m.base = (u₁⁻¹ * u₂⁻¹).base := by
    have hprod : u₁.base * m.base * u₂.base = 1 := hbase
    change m.base = u₁.base⁻¹ * u₂.base⁻¹
    calc m.base
        = u₁.base⁻¹ * (u₁.base * m.base * u₂.base) * u₂.base⁻¹ := by group
      _ = u₁.base⁻¹ * u₂.base⁻¹ := by rw [hprod, mul_one]
  have htri : LevelTri 1 m.base.1 := by
    rw [hm_base]
    exact levelTri_upper hN le_rfl
      ((upperSub hN 1).mul_mem ((upperSub hN 1).inv_mem hu₁) ((upperSub hN 1).inv_mem hu₂))
  have hmono : MonoFor (wordPerm N L) m.base.1 := by
    have h := monoFor_mul (monoFor_torus hN hSym ht) (monoFor_word (α := α) hN L).1
    rw [one_mul] at h
    exact h
  have hperm_one : wordPerm N L = 1 := by
    apply Equiv.Perm.ext
    intro j
    by_contra hne
    have hzero : m.base.1 j j = 0 := hmono j j (Ne.symm hne)
    rw [htri.1 j] at hzero
    exact one_ne_zero hzero
  rw [hperm_one] at hmono
  have hm_base_one : m.base = 1 := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [htri.1 i]
      exact (Matrix.one_apply_eq i).symm
    · rw [hmono i j hij]
      exact (Matrix.one_apply_ne hij).symm
  have hm_torus : m ∈ torusSub hN (α := α) :=
    (torusSub hN).mul_mem ht (word_ker_torus hN hSym hL hperm_one)
  have hm_one : m = 1 := torus_ker_one hN hSym hm_torus hm_base_one
  change u₁ * m * u₂ = 1
  rw [hm_one, mul_one]
  have hu_base : (u₁ * u₂).base = 1 := by
    change u₁.base * u₂.base = 1
    have hprod : u₁.base * m.base * u₂.base = 1 := hbase
    rw [hm_base_one, mul_one] at hprod
    exact hprod
  exact upper_ker_one hN ((upperSub hN 1).mul_mem hu₁ hu₂) hu_base

private theorem torus_norm_upper {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {d u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hd : d ∈ torusSub hN (α := α)) (hu : u ∈ upperSub hN (α := α) 1) :
    d * u * d⁻¹ ∈ upperSub hN (α := α) 1 := by
  have hd_m : MonoFor 1 d.base.1 := monoFor_torus hN hSym hd
  have hdi_m : MonoFor (1 : Equiv.Perm (Fin N))⁻¹ (d.base⁻¹).1 := by
    rw [inv_one]
    exact monoFor_torus hN hSym ((torusSub hN).inv_mem hd)
  refine closure_symm_ind (upperGen_symm hN 1)
    (fun z ↦ d * z * d⁻¹ ∈ upperSub hN (α := α) 1)
    (by rw [mul_one, mul_inv_cancel]; exact (upperSub hN 1).one_mem) ?_
    (fun x y hx hy ↦ by
      have hm : d * (x * y) * d⁻¹ = (d * x * d⁻¹) * (d * y * d⁻¹) := by group
      rw [hm]
      exact (upperSub hN 1).mul_mem hx hy) u hu
  rintro _ ⟨i, j, hij, r, hdist, rfl⟩
  obtain ⟨r', hr'⟩ := mono_conj_gen hN hd_m hdi_m hij r
  rw [hr']
  exact Subgroup.subset_closure ⟨i, j, hij, r', hdist, rfl⟩

private def compUpper {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (k : ℕ) :
    Subgroup (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
  Subgroup.closure
    {z | ∃ (i j : Fin N) (hij : i ≠ j) (r : K),
      i.1 + 1 ≤ j.1 ∧ ¬(i.1 = k ∧ j.1 = k + 1) ∧ z = liftGen hN (α := α) hij r}

private theorem compGen_symm {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (k : ℕ) :
    ∀ s ∈ {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α |
        ∃ (i j : Fin N) (hij : i ≠ j) (r : K),
          i.1 + 1 ≤ j.1 ∧ ¬(i.1 = k ∧ j.1 = k + 1) ∧ z = liftGen hN (α := α) hij r},
      s⁻¹ ∈ {z | ∃ (i j : Fin N) (hij : i ≠ j) (r : K),
        i.1 + 1 ≤ j.1 ∧ ¬(i.1 = k ∧ j.1 = k + 1) ∧ z = liftGen hN (α := α) hij r} := by
  rintro _ ⟨i, j, hij, r, hd, hnot, rfl⟩
  exact ⟨i, j, hij, -r, hd, hnot, liftGen_inv hN hij r⟩

private theorem simple_norm_comp {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {k : ℕ} (hk : k + 1 < N)
    {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ compUpper hN (α := α) k) :
    simpleWeyl hN (α := α) k * u * (simpleWeyl hN k)⁻¹ ∈ upperSub hN (α := α) 1 := by
  let ik : Fin N := ⟨k, by omega⟩
  let jk : Fin N := ⟨k + 1, hk⟩
  have h_k : ik ≠ jk := fin_ne (by dsimp [ik, jk]; omega)
  let σ := Equiv.swap ik jk
  have hsk_eq : simpleWeyl hN (α := α) k = liftWeyl hN (α := α) h_k 1 := by
    dsimp [simpleWeyl]
    simp [hk]
  rw [hsk_eq]
  let sk := liftWeyl hN (α := α) h_k 1
  have hsk_m : MonoFor σ sk.base.1 := monoFor_weyl hN h_k 1
  have hski_m : MonoFor σ⁻¹ (sk.base⁻¹).1 := by
    have hsw : σ⁻¹ = σ := Equiv.symm_swap _ _
    have hwi : sk.base⁻¹ = (liftWeyl hN (α := α) h_k (-1)).base := by
      change (sk⁻¹).base = _
      rw [weyl_inv hN h_k 1]
    rw [hsw, hwi]
    exact monoFor_weyl hN h_k (-1)
  refine closure_symm_ind (compGen_symm hN k)
    (fun z ↦ sk * z * sk⁻¹ ∈ upperSub hN (α := α) 1)
    (by rw [mul_one, mul_inv_cancel]; exact (upperSub hN 1).one_mem) ?_
    (fun x y hx hy ↦ by
      have hm : sk * (x * y) * sk⁻¹ = (sk * x * sk⁻¹) * (sk * y * sk⁻¹) := by group
      rw [hm]
      exact (upperSub hN 1).mul_mem hx hy) u hu
  rintro _ ⟨i, j, hij, r, hdist, hnot, rfl⟩
  obtain ⟨r', hr'⟩ := mono_conj_gen hN hsk_m hski_m hij r
  rw [hr']
  refine Subgroup.subset_closure ⟨σ i, σ j, σ.injective.ne hij, r', ?_, rfl⟩
  dsimp [σ]
  by_cases hi1 : i = ik
  · subst hi1
    have hj_ne2 : j ≠ jk := fun h ↦ by
      subst h
      exact hnot ⟨rfl, rfl⟩
    have hj_ne1 : j ≠ ik := hij.symm
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj_ne1 hj_ne2]
    have hne_val : j.1 ≠ k + 1 := fun hv ↦ hj_ne2 (Fin.ext hv)
    dsimp [ik, jk] at hdist ⊢
    omega
  · by_cases hi2 : i = jk
    · subst hi2
      have hj_ne1 : j ≠ ik := fin_ne (by dsimp [ik, jk] at hdist ⊢; omega)
      have hj_ne2 : j ≠ jk := hij.symm
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj_ne1 hj_ne2]
      dsimp [ik, jk] at hdist ⊢
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      have hi_ne1 : i.1 ≠ k := fun hv ↦ hi1 (Fin.ext hv)
      have hi_ne2 : i.1 ≠ k + 1 := fun hv ↦ hi2 (Fin.ext hv)
      by_cases hj1 : j = ik
      · subst hj1
        rw [Equiv.swap_apply_left]
        dsimp [ik, jk] at hdist ⊢
        omega
      · by_cases hj2 : j = jk
        · subst hj2
          rw [Equiv.swap_apply_right]
          dsimp [ik, jk] at hdist ⊢
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          exact hdist

private theorem upper_split_adj {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {k : ℕ} (hk : k + 1 < N)
    {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) 1) :
    let h_k : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fin_ne (by dsimp; omega)
    ∃ (u' : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) (c : K),
      u' ∈ compUpper hN (α := α) k ∧ u = u' * liftGen hN (α := α) h_k c := by
  intro h_k
  let ik : Fin N := ⟨k, by omega⟩
  let jk : Fin N := ⟨k + 1, hk⟩
  have hnorm : ∀ (r : K) {v : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α},
      v ∈ compUpper hN (α := α) k →
      liftGen hN (α := α) h_k r * v * (liftGen hN h_k r)⁻¹ ∈ compUpper hN (α := α) k := by
    intro r v hv
    let x := liftGen hN (α := α) h_k r
    refine closure_symm_ind (compGen_symm hN k)
      (fun z ↦ x * z * x⁻¹ ∈ compUpper hN (α := α) k)
      (by rw [mul_one, mul_inv_cancel]; exact (compUpper hN k).one_mem) ?_
      (fun w1 w2 hw1 hw2 ↦ by
        have hm : x * (w1 * w2) * x⁻¹ = (x * w1 * x⁻¹) * (x * w2 * x⁻¹) := by group
        rw [hm]
        exact (compUpper hN k).mul_mem hw1 hw2) v hv
    rintro _ ⟨p, q, hpq, s, hpq_le, hnot, rfl⟩
    let y := liftGen hN (α := α) hpq s
    have hxy : x * y * x⁻¹ = ⁅x, y⁆ * y := by
      rw [commutatorElement_def]
      group
    rw [hxy]
    refine (compUpper hN k).mul_mem ?_
      (Subgroup.subset_closure ⟨p, q, hpq, s, hpq_le, hnot, rfl⟩)
    by_cases hjk_p : jk = p
    · have hik_q : ik ≠ q := fin_ne (by
        have hp_val : p.1 = k + 1 := congrArg Fin.val hjk_p.symm
        dsimp [ik]
        omega)
      have hch : ⁅x, y⁆ = liftGen hN (α := α) hik_q (r * s) := by
        dsimp [x, y]
        subst hjk_p
        exact liftGen_chain (α := α) hN h_k hpq hik_q r s
      rw [hch]
      have hp_val : p.1 = k + 1 := congrArg Fin.val hjk_p.symm
      exact Subgroup.subset_closure ⟨ik, q, hik_q, r * s,
        by dsimp [ik]; omega, fun ⟨_, hq⟩ ↦ by omega, rfl⟩
    · by_cases hik_q : ik = q
      · have hp_jk : p ≠ jk := fin_ne (by
          have hq_val : q.1 = k := congrArg Fin.val hik_q.symm
          dsimp [jk]
          omega)
        have hch : ⁅x, y⁆ = liftGen hN (α := α) hp_jk (-(s * r)) := by
          rw [← commutatorElement_inv y x]
          dsimp [x, y]
          subst hik_q
          rw [liftGen_chain (α := α) hN hpq h_k hp_jk s r, liftGen_inv]
        rw [hch]
        have hq_val : q.1 = k := congrArg Fin.val hik_q.symm
        exact Subgroup.subset_closure ⟨p, jk, hp_jk, -(s * r),
          by dsimp [jk]; omega, fun ⟨hp, _⟩ ↦ by omega, rfl⟩
      · dsimp [x, y]
        rw [commutatorElement_eq_one_iff_commute.mpr (liftGen_comm hN h_k hpq hjk_p hik_q r s)]
        exact (compUpper hN k).one_mem
  let C : Set (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
    {w | ∃ (u' : _) (c : K), u' ∈ compUpper hN (α := α) k ∧ w = u' * liftGen hN (α := α) h_k c}
  have hOne : (1 : CentralCover _ α) ∈ C :=
    ⟨1, 0, (compUpper hN k).one_mem, by rw [liftGen_zero, mul_one]⟩
  refine closure_left_act (upperGen_symm hN 1) hOne ?_ u hu
  rintro _ ⟨i, j, hij, r, hdist, rfl⟩ w ⟨u', c, hu', rfl⟩
  by_cases hadj : i.1 = k ∧ j.1 = k + 1
  · have hi_eq : i = ik := Fin.ext hadj.1
    have hj_eq : j = jk := Fin.ext hadj.2
    have hg_eq : liftGen hN (α := α) hij r = liftGen hN (α := α) h_k r := by
      subst hi_eq
      subst hj_eq
      rfl
    rw [hg_eq]
    refine ⟨liftGen hN h_k r * u' * (liftGen hN h_k r)⁻¹, r + c, hnorm r hu', ?_⟩
    rw [← liftGen_add hN h_k r c]
    group
  · refine ⟨liftGen hN hij r * u', c,
      (compUpper hN k).mul_mem (Subgroup.subset_closure ⟨i, j, hij, r, hdist, hadj, rfl⟩) hu', ?_⟩
    group

private theorem bruhat_mul_weyl {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {k : ℕ} (hk : k + 1 < N)
    {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hz : z ∈ bruhatSet hN (α := α)) :
    simpleWeyl hN (α := α) k * z ∈ bruhatSet hN (α := α) := by
  rcases hz with ⟨u₁, t, u₂, L, hu₁, ht, hu₂, hL, rfl⟩
  let h_k : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fin_ne (by dsimp; omega)
  obtain ⟨u', c, hu', rfl⟩ := upper_split_adj hN hk hu₁
  let sk := simpleWeyl hN (α := α) k
  have hu'_conj : sk * u' * sk⁻¹ ∈ upperSub hN (α := α) 1 := simple_norm_comp hN hk hu'
  suffices hcore : ∀ (c0 : K) (u_r : CentralCover _ α), u_r ∈ upperSub hN (α := α) 1 →
      sk * liftGen hN (α := α) h_k c0 * (t * wordWeyl hN L) * u_r ∈ bruhatSet hN (α := α) by
    obtain ⟨v₁, t₁, v₂, L₁, hv₁, ht₁, hv₂, hL₁, heq⟩ := hcore c u₂ hu₂
    refine ⟨(sk * u' * sk⁻¹) * v₁, t₁, v₂, L₁, (upperSub hN 1).mul_mem hu'_conj hv₁,
      ht₁, hv₂, hL₁, ?_⟩
    calc sk * (u' * liftGen hN h_k c * (t * wordWeyl hN L) * u₂)
        = (sk * u' * sk⁻¹) * (sk * liftGen hN h_k c * (t * wordWeyl hN L) * u₂) := by group
      _ = (sk * u' * sk⁻¹) * v₁ * (t₁ * wordWeyl hN L₁) * v₂ := by
            rw [heq]
            group
  intro c0 u_r hu_r
  let m := t * wordWeyl hN (α := α) L
  let σ := wordPerm N L
  have hm_inv_mono : MonoFor σ⁻¹ (m⁻¹).base.1 := by
    have hmb : (m⁻¹).base = (wordWeyl hN (α := α) L).base⁻¹ * t.base⁻¹ := by
      change (t.base * (wordWeyl hN L).base)⁻¹ = _
      exact mul_inv_rev _ _
    rw [hmb]
    change MonoFor σ⁻¹ (((wordWeyl hN (α := α) L).base⁻¹).1 * (t.base⁻¹).1)
    have h := monoFor_mul (monoFor_word (α := α) hN L).2
      (monoFor_torus hN hSym ((torusSub hN).inv_mem ht))
    rw [mul_one] at h
    exact h
  have hmi_inv_mono : MonoFor (σ⁻¹)⁻¹ ((m⁻¹).base⁻¹).1 := by
    have hmb : (m⁻¹).base⁻¹ = m.base := by
      change m.base⁻¹⁻¹ = m.base
      exact inv_inv _
    rw [inv_inv, hmb]
    have h := monoFor_mul (monoFor_torus hN hSym ht) (monoFor_word (α := α) hN L).1
    rw [one_mul] at h
    exact h
  have hc0_zero : ∀ u_r' : CentralCover _ α, u_r' ∈ upperSub hN (α := α) 1 →
      sk * (t * wordWeyl hN L) * u_r' ∈ bruhatSet hN (α := α) := by
    intro u_r' hu_r'
    refine ⟨1, sk * t * sk⁻¹, u_r', k :: L, (upperSub hN 1).one_mem,
      simple_norm_torus hN hSym k ht, hu_r', ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hk
      · exact hL q hq'
    · dsimp [wordWeyl, sk]
      group
  by_cases hc : c0 = 0
  · subst hc
    rw [liftGen_zero, mul_one]
    exact hc0_zero u_r hu_r
  · let ik : Fin N := ⟨k, by omega⟩
    let jk : Fin N := ⟨k + 1, hk⟩
    have hij_inv : σ⁻¹ ik ≠ σ⁻¹ jk := σ⁻¹.injective.ne h_k
    by_cases hord : (σ⁻¹ ik).1 < (σ⁻¹ jk).1
    · obtain ⟨c', hc'⟩ := mono_conj_gen hN hm_inv_mono hmi_inv_mono h_k c0
      have hmem_c' : liftGen hN (α := α) hij_inv c' ∈ upperSub hN (α := α) 1 :=
        Subgroup.subset_closure ⟨σ⁻¹ ik, σ⁻¹ jk, hij_inv, c', by omega, rfl⟩
      have hpush : sk * liftGen hN h_k c0 * m * u_r =
          sk * m * (liftGen hN hij_inv c' * u_r) := by
        calc sk * liftGen hN h_k c0 * m * u_r
            = sk * m * (m⁻¹ * liftGen hN h_k c0 * (m⁻¹)⁻¹) * u_r := by group
          _ = sk * m * (liftGen hN hij_inv c' * u_r) := by
                rw [hc']
                group
      rw [hpush]
      exact hc0_zero _ ((upperSub hN 1).mul_mem hmem_c' hu_r)
    · have hord_rev : (σ⁻¹ jk).1 + 1 ≤ (σ⁻¹ ik).1 := by
        have hne_val : (σ⁻¹ ik).1 ≠ (σ⁻¹ jk).1 := fun hv ↦ hij_inv (Fin.ext hv)
        omega
      let uc : Kˣ := Units.mk0 c0 hc
      have hsk_eq : sk = liftWeyl hN (α := α) h_k 1 := by
        dsimp [sk, simpleWeyl]
        simp [hk]
      have hrk1 : sk * liftGen hN (α := α) h_k c0 =
          liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) *
            (liftDiag hN h_k uc⁻¹ * (sk * sk)) *
            liftGen hN h_k.symm ((uc⁻¹ : Kˣ) : K) := by
        have huc_val : (uc : K) = c0 := rfl
        rw [← huc_val, hsk_eq]
        let wk := liftWeyl hN (α := α) h_k 1
        have h1 : wk * liftGen hN (α := α) h_k (uc : K) =
            liftGen hN h_k.symm (-(uc : K)) * wk := by
          refine eq_mul_of_mul_inv_eq ?_
          dsimp [wk]
          rw [weyl_same hN h_k 1 (uc : K)]
          simp
        have h2 : liftGen hN (α := α) h_k.symm (-(uc : K)) =
            liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * liftWeyl hN h_k uc⁻¹ *
              liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) := by
          rw [weyl_def hN h_k uc⁻¹, inv_inv]
          have hx1 : liftGen hN (α := α) h_k (-((uc⁻¹ : Kˣ) : K)) *
              liftGen hN h_k ((uc⁻¹ : Kˣ) : K) = 1 := by
            rw [liftGen_add, neg_add_cancel, liftGen_zero]
          have hx2 : liftGen hN (α := α) h_k ((uc⁻¹ : Kˣ) : K) *
              liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) = 1 := by
            rw [liftGen_add, add_neg_cancel, liftGen_zero]
          calc liftGen hN (α := α) h_k.symm (-(uc : K))
              = 1 * liftGen hN h_k.symm (-(uc : K)) * 1 := by group
            _ = (liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * liftGen hN h_k ((uc⁻¹ : Kˣ) : K)) *
                  liftGen hN h_k.symm (-(uc : K)) *
                  (liftGen hN h_k ((uc⁻¹ : Kˣ) : K) *
                    liftGen hN h_k (-((uc⁻¹ : Kˣ) : K))) := by rw [hx1, hx2]
            _ = _ := by group
        have h3 : liftGen hN (α := α) h_k (-((uc⁻¹ : Kˣ) : K)) * wk =
            wk * liftGen hN h_k.symm ((uc⁻¹ : Kˣ) : K) := by
          have hs := weyl_same (α := α) hN h_k (-1) (-((uc⁻¹ : Kˣ) : K))
          have hwi : wk⁻¹ = liftWeyl hN (α := α) h_k (-1) := weyl_inv hN h_k 1
          rw [← hwi, inv_inv] at hs
          have hval : -(((-1 : Kˣ)⁻¹ : Kˣ) : K) ^ 2 * (-((uc⁻¹ : Kˣ) : K)) =
              ((uc⁻¹ : Kˣ) : K) := by simp
          rw [hval] at hs
          calc liftGen hN (α := α) h_k (-((uc⁻¹ : Kˣ) : K)) * wk
              = wk * (wk⁻¹ * liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * wk) := by group
            _ = wk * liftGen hN h_k.symm ((uc⁻¹ : Kˣ) : K) := by rw [hs]
        have h4 : liftWeyl hN (α := α) h_k uc⁻¹ * wk =
            liftDiag hN h_k uc⁻¹ * (wk * wk) := by
          dsimp [wk]
          rw [diag_def hN h_k uc⁻¹]
          group
        calc wk * liftGen hN h_k (uc : K)
            = liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * liftWeyl hN h_k uc⁻¹ *
                (liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * wk) := by
                rw [h1, h2]
                group
          _ = liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * (liftWeyl hN h_k uc⁻¹ * wk) *
                liftGen hN h_k.symm ((uc⁻¹ : Kˣ) : K) := by
                rw [h3]
                group
          _ = _ := by rw [h4]
      obtain ⟨c'', hc''⟩ :=
        mono_conj_gen hN hm_inv_mono hmi_inv_mono h_k.symm ((uc⁻¹ : Kˣ) : K)
      have hmem_c'' : liftGen hN (α := α) hij_inv.symm c'' ∈ upperSub hN (α := α) 1 :=
        Subgroup.subset_closure ⟨σ⁻¹ jk, σ⁻¹ ik, hij_inv.symm, c'', hord_rev, rfl⟩
      have hd0_mem : liftDiag hN (α := α) h_k uc⁻¹ * (sk * sk) ∈ torusSub hN (α := α) :=
        (torusSub hN).mul_mem (diag_mem_torus hN h_k uc⁻¹) (simple_sq_torus hN k).1
      have hxu_mem : liftGen hN (α := α) h_k (-((uc⁻¹ : Kˣ) : K)) ∈ upperSub hN (α := α) 1 :=
        Subgroup.subset_closure ⟨ik, jk, h_k, _, by dsimp [ik, jk]; omega, rfl⟩
      refine ⟨liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)),
        (liftDiag hN h_k uc⁻¹ * (sk * sk)) * t,
        liftGen hN hij_inv.symm c'' * u_r, L,
        hxu_mem, (torusSub hN).mul_mem hd0_mem ht,
        (upperSub hN 1).mul_mem hmem_c'' hu_r, hL, ?_⟩
      calc sk * liftGen hN h_k c0 * m * u_r
          = liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) * (liftDiag hN h_k uc⁻¹ * (sk * sk)) *
              m * (m⁻¹ * liftGen hN h_k.symm ((uc⁻¹ : Kˣ) : K) * (m⁻¹)⁻¹) * u_r := by
              rw [hrk1]
              group
        _ = liftGen hN h_k (-((uc⁻¹ : Kˣ) : K)) *
              (((liftDiag hN h_k uc⁻¹ * (sk * sk)) * t) * wordWeyl hN L) *
              (liftGen hN hij_inv.symm c'' * u_r) := by
              rw [hc'']
              dsimp [m]
              group

/-- Elementary central-cover subgroup generated by all commutator lifts `liftGen hN hij r`
(`\label{def:gs-fbs-elem}`). -/
@[expose]
def elemCover {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    Subgroup (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
  Subgroup.closure
    {z | ∃ (i j : Fin N) (hij : i ≠ j) (r : K), z = liftGen hN (α := α) hij r}

/-- Generator membership `liftGen hN hij r ∈ elemCover hN` (`\label{thm:gs-fbs-split}`). -/
@[simp]
theorem gen_mem_elem {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (r : K) :
    liftGen hN (α := α) hij r ∈ elemCover hN (α := α) :=
  Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩

private theorem elemCover_sub_bruhat {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hz : z ∈ elemCover hN (α := α)) :
    z ∈ bruhatSet hN (α := α) := by
  let H : Subgroup (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
    { carrier := {g | ∀ y ∈ bruhatSet hN (α := α),
        g * y ∈ bruhatSet hN (α := α) ∧ g⁻¹ * y ∈ bruhatSet hN (α := α)}
      one_mem' := fun y hy ↦ by
        rw [one_mul, inv_one, one_mul]
        exact ⟨hy, hy⟩
      mul_mem' := fun {a b} ha hb y hy ↦ ⟨by
        rw [mul_assoc]
        exact (ha (b * y) (hb y hy).1).1, by
        rw [mul_inv_rev, mul_assoc]
        exact (hb (a⁻¹ * y) (ha y hy).2).2⟩
      inv_mem' := fun {a} ha y hy ↦ ⟨(ha y hy).2, by rw [inv_inv]; exact (ha y hy).1⟩ }
  have hupper_H : upperSub hN (α := α) 1 ≤ H := by
    rintro u hu _ ⟨u₁, t, u₂, L, hu₁, ht, hu₂, hL, rfl⟩
    refine ⟨⟨u * u₁, t, u₂, L, (upperSub hN 1).mul_mem hu hu₁, ht, hu₂, hL, by group⟩,
      ⟨u⁻¹ * u₁, t, u₂, L, (upperSub hN 1).mul_mem ((upperSub hN 1).inv_mem hu) hu₁,
        ht, hu₂, hL, by group⟩⟩
  have htorus_H : torusSub hN (α := α) ≤ H := by
    have hact : ∀ d ∈ torusSub hN (α := α), ∀ y ∈ bruhatSet hN (α := α),
        d * y ∈ bruhatSet hN (α := α) := by
      rintro d hd _ ⟨u₁, t, u₂, L, hu₁, ht, hu₂, hL, rfl⟩
      refine ⟨d * u₁ * d⁻¹, d * t, u₂, L, torus_norm_upper hN hSym hd hu₁,
        (torusSub hN).mul_mem hd ht, hu₂, hL, by group⟩
    exact fun d hd y hy ↦ ⟨hact d hd y hy, hact d⁻¹ ((torusSub hN).inv_mem hd) y hy⟩
  have hweyl_H : ∀ k : ℕ, k + 1 < N → simpleWeyl hN (α := α) k ∈ H := by
    intro k hk y hy
    have hfwd := bruhat_mul_weyl hN hSym hk hy
    have hsq : (simpleWeyl hN (α := α) k * simpleWeyl hN k)⁻¹ ∈ H :=
      htorus_H ((torusSub hN).inv_mem (simple_sq_torus hN k).1)
    have hinv_eq : (simpleWeyl hN (α := α) k)⁻¹ =
        (simpleWeyl hN k * simpleWeyl hN k)⁻¹ * simpleWeyl hN k := by group
    refine ⟨hfwd, ?_⟩
    rw [hinv_eq, mul_assoc]
    exact (hsq _ hfwd).1
  have hlower : ∀ (d : ℕ) (i j : Fin N) (hij : i ≠ j) (r : K),
      j.1 < i.1 → i.1 - j.1 ≤ d → liftGen hN (α := α) hij r ∈ H := by
    intro d
    induction d with
    | zero =>
        intro i j _ _ hlt hle
        omega
    | succ d ih =>
        intro i j hij r hlt hle
        by_cases hadj : i.1 = j.1 + 1
        · have hj_lt : j.1 + 1 < N := by omega
          let h_j : (⟨j.1, j.2⟩ : Fin N) ≠ ⟨j.1 + 1, hj_lt⟩ := fin_ne (by dsimp; omega)
          have hup : liftGen hN (α := α) h_j (-r) ∈ H :=
            hupper_H (Subgroup.subset_closure ⟨_, _, h_j, -r, by dsimp; omega, rfl⟩)
          have hw : simpleWeyl hN (α := α) j.1 ∈ H := hweyl_H j.1 hj_lt
          have hconj_eq : simpleWeyl hN (α := α) j.1 * liftGen hN h_j (-r) *
              (simpleWeyl hN j.1)⁻¹ = liftGen hN (α := α) hij r := by
            have hsk : simpleWeyl hN (α := α) j.1 = liftWeyl hN h_j 1 := by
              dsimp [simpleWeyl]
              simp [hj_lt]
            rw [hsk, weyl_same hN h_j 1 (-r)]
            have hi_eq : (⟨j.1 + 1, hj_lt⟩ : Fin N) = i := Fin.ext hadj.symm
            have hj_eq : (⟨j.1, j.2⟩ : Fin N) = j := Fin.ext rfl
            have hval : -(((1 : Kˣ)⁻¹ : Kˣ) : K) ^ 2 * (-r) = r := by simp
            rw [hval]
            subst hi_eq
            rfl
          rw [← hconj_eq]
          exact H.mul_mem (H.mul_mem hw hup) (H.inv_mem hw)
        · have hmid_lt : j.1 + 1 < N := by omega
          let m : Fin N := ⟨j.1 + 1, hmid_lt⟩
          have him : i ≠ m := fin_ne (by dsimp [m]; omega)
          have hmj : m ≠ j := fin_ne (by dsimp [m]; omega)
          have hch : liftGen hN (α := α) hij r =
              ⁅liftGen hN (α := α) him (1 : K), liftGen hN (α := α) hmj r⁆ := by
            rw [liftGen_chain (α := α) hN him hmj hij, one_mul]
          rw [hch, commutatorElement_def]
          have h1 : liftGen hN (α := α) him (1 : K) ∈ H :=
            ih i m him 1 (by dsimp [m]; omega) (by dsimp [m]; omega)
          have h2 : liftGen hN (α := α) hmj r ∈ H :=
            ih m j hmj r (by dsimp [m]; omega) (by dsimp [m]; omega)
          exact H.mul_mem (H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)) (H.inv_mem h2)
  have hle : elemCover hN (α := α) ≤ H := by
    refine (Subgroup.closure_le H).mpr ?_
    rintro _ ⟨i, j, hij, r, rfl⟩
    by_cases hlt : i.1 < j.1
    · exact hupper_H (Subgroup.subset_closure ⟨i, j, hij, r, by omega, rfl⟩)
    · have hj_lt : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := fun hv ↦ hij (Fin.ext hv)
        omega
      exact hlower (i.1 - j.1) i j hij r hj_lt le_rfl
  have hone_B : (1 : CentralCover _ α) ∈ bruhatSet hN (α := α) :=
    ⟨1, 1, 1, [], (upperSub hN 1).one_mem, (torusSub hN).one_mem, (upperSub hN 1).one_mem,
      by simp, by simp [wordWeyl]⟩
  have hzB := (hle hz 1 hone_B).1
  simpa using hzB

private def diagLiftProd {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    ℕ → (Fin N → Kˣ) → CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α
  | 0, _ => 1
  | m + 1, f =>
      diagLiftProd hN m f *
        (if h : 1 ≤ m ∧ m < N then
          liftDiag hN (α := α)
            (fin_ne (by dsimp; omega) : (⟨0, by omega⟩ : Fin N) ≠ ⟨m, h.2⟩) (f ⟨m, h.2⟩)⁻¹
        else 1)

private theorem elemCover_surj {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (g : Matrix.SpecialLinearGroup (Fin N) K) :
    ∃ z ∈ elemCover hN (α := α), z.base = g := by
  have hdiag_mem : ∀ {i j : Fin N} (hij : i ≠ j) (u : Kˣ),
      liftDiag hN (α := α) hij u ∈ elemCover hN (α := α) := by
    intro i j hij u
    have hw_mem : ∀ v : Kˣ, liftWeyl hN (α := α) hij v ∈ elemCover hN (α := α) := fun v ↦ by
      rw [weyl_def hN hij v]
      exact (elemCover hN).mul_mem
        ((elemCover hN).mul_mem (Subgroup.subset_closure ⟨i, j, hij, _, rfl⟩)
          (Subgroup.subset_closure ⟨j, i, hij.symm, _, rfl⟩))
        (Subgroup.subset_closure ⟨i, j, hij, _, rfl⟩)
    rw [diag_def hN hij u]
    exact (elemCover hN).mul_mem (hw_mem u) ((elemCover hN).inv_mem (hw_mem 1))
  suffices hM : ∃ z ∈ elemCover hN (α := α), z.base.1 = g.1 by
    obtain ⟨z, hz, heq⟩ := hM
    exact ⟨z, hz, Subtype.ext heq⟩
  refine Matrix.diagonal_transvection_induction
    (fun M ↦ ∃ z ∈ elemCover hN (α := α), z.base.1 = M) g.1 ?_ ?_ ?_
  · intro D hdet
    have hdet1 : (Matrix.diagonal D).det = 1 := hdet.trans g.2
    rw [Matrix.det_diagonal] at hdet1
    have hne0 : ∀ i : Fin N, D i ≠ 0 := by
      intro i hi0
      have h0 : ∏ j : Fin N, D j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi0
      rw [h0] at hdet1
      exact zero_ne_one hdet1
    let f : Fin N → Kˣ := fun i ↦ Units.mk0 (D i) (hne0 i)
    have hprod_mem : ∀ m : ℕ, diagLiftProd hN (α := α) m f ∈ elemCover hN (α := α) := by
      intro m
      induction m with
      | zero => exact (elemCover hN).one_mem
      | succ m ih =>
          dsimp [diagLiftProd]
          refine (elemCover hN).mul_mem ih ?_
          split_ifs with h
          · exact hdiag_mem _ _
          · exact (elemCover hN).one_mem
    have hprod_diag : ∀ m : ℕ, ∃ E : Fin N → K,
        (diagLiftProd hN (α := α) m f).base.1 = Matrix.diagonal E ∧
        ∀ k : Fin N, 1 ≤ k.1 → E k = if k.1 < m then D k else 1 := by
      intro m
      induction m with
      | zero =>
          refine ⟨fun _ ↦ 1, Matrix.diagonal_one.symm, fun k _ ↦ by simp⟩
      | succ m ih =>
          obtain ⟨E, hE_eq, hE_val⟩ := ih
          dsimp [diagLiftProd]
          split_ifs with h
          · let i0 : Fin N := ⟨0, by omega⟩
            let jm : Fin N := ⟨m, h.2⟩
            have h0m : i0 ≠ jm := fin_ne (by dsimp [i0, jm]; omega)
            let Em : Fin N → K := fun q ↦
              if q = i0 then (((f jm)⁻¹ : Kˣ) : K) else if q = jm then (f jm : K) else 1
            have hEm : (liftDiag hN (α := α) h0m (f jm)⁻¹).base.1 = Matrix.diagonal Em := by
              ext p q
              rw [diag_base hN h0m (f jm)⁻¹, inv_inv]
              by_cases hpq : p = q
              · subst hpq
                by_cases hp0 : p = i0
                · subst hp0
                  simp [Em, h0m.symm]
                · by_cases hpm : p = jm
                  · subst hpm
                    simp [Em, hp0, h0m]
                  · simp [Em, hp0, hpm, Ne.symm hp0, Ne.symm hpm]
              · have h1 : ¬(i0 = p ∧ i0 = q) := fun ⟨a, b⟩ ↦ hpq (a.symm.trans b)
                have h2 : ¬(jm = p ∧ jm = q) := fun ⟨a, b⟩ ↦ hpq (a.symm.trans b)
                simp [Em, hpq, h1, h2]
            refine ⟨E * Em, ?_, fun k hk1 ↦ ?_⟩
            · change (diagLiftProd hN m f).base.1 *
                (liftDiag hN h0m (f jm)⁻¹).base.1 = Matrix.diagonal (E * Em)
              rw [hE_eq, hEm, Matrix.diagonal_mul_diagonal]
              rfl
            · change E k * Em k = _
              have hk0 : k ≠ i0 := fin_ne (by dsimp [i0]; omega)
              rw [hE_val k hk1]
              dsimp [Em]
              by_cases hkm : k = jm
              · subst hkm
                have hnlt : ¬ jm.1 < m := by dsimp [jm]; omega
                have hlt_s : jm.1 < m + 1 := by dsimp [jm]; omega
                simp [hk0, hnlt, hlt_s, f]
              · have hne_val : k.1 ≠ m := fun hv ↦ hkm (Fin.ext hv)
                by_cases hlt : k.1 < m
                · have hlt_s : k.1 < m + 1 := by omega
                  simp [hk0, hkm, hlt, hlt_s]
                · have hnlt_s : ¬ k.1 < m + 1 := by omega
                  simp [hk0, hkm, hlt, hnlt_s]
          · refine ⟨E, by rw [mul_one, hE_eq], fun k hk1 ↦ ?_⟩
            rw [hE_val k hk1]
            by_cases hlt : k.1 < m
            · have hlt_s : k.1 < m + 1 := by omega
              simp [hlt, hlt_s]
            · have hnlt_s : ¬ k.1 < m + 1 := by omega
              simp [hlt, hnlt_s]
    obtain ⟨E, hE_eq, hE_val⟩ := hprod_diag N
    refine ⟨diagLiftProd hN N f, hprod_mem N, ?_⟩
    rw [hE_eq]
    congr 1
    funext k
    by_cases hk1 : 1 ≤ k.1
    · rw [hE_val k hk1]
      simp [k.2]
    · let i0 : Fin N := ⟨0, by omega⟩
      have hk0 : k = i0 := Fin.ext (by dsimp [i0]; omega)
      rw [hk0]
      have hdetE : (Matrix.diagonal E).det = 1 := by
        rw [← hE_eq]
        exact (diagLiftProd hN N f).base.2
      rw [Matrix.det_diagonal] at hdetE
      have hsplitE : E i0 * ∏ j ∈ Finset.univ.erase i0, E j = 1 :=
        (Finset.mul_prod_erase Finset.univ E (Finset.mem_univ i0)).trans hdetE
      have hsplitD : D i0 * ∏ j ∈ Finset.univ.erase i0, D j = 1 :=
        (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i0)).trans hdet1
      have herase_eq : ∏ j ∈ Finset.univ.erase i0, E j =
          ∏ j ∈ Finset.univ.erase i0, D j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        have hj1 : 1 ≤ j.1 := by
          have hne_v : j.1 ≠ 0 := fun hv ↦ hj_ne (Fin.ext hv)
          omega
        rw [hE_val j hj1]
        simp [j.2]
      have hprod_ne : ∏ j ∈ Finset.univ.erase i0, D j ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne0 j
      rw [herase_eq] at hsplitE
      exact mul_right_cancel₀ hprod_ne (hsplitE.trans hsplitD.symm)
  · intro t
    refine ⟨liftGen hN t.hij t.c, Subgroup.subset_closure ⟨t.i, t.j, t.hij, t.c, rfl⟩, ?_⟩
    rw [liftGen_base, slTransvec_coe]
    rfl
  · rintro A B ⟨zA, hzA, hA⟩ ⟨zB, hzB, hB⟩
    refine ⟨zA * zB, (elemCover hN).mul_mem hzA hzB, ?_⟩
    change zA.base.1 * zB.base.1 = A * B
    rw [hA, hB]

/-- When `coverSym = 0`, `elemCover hN` projects bijectively onto `SL_N(K)` (`5 ≤ N`)
(`\label{thm:gs-fbs-split}`). -/
theorem elemCover_bij {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0) :
    Function.Bijective (fun z : ↥(elemCover hN (α := α)) ↦ z.1.base) := by
  refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ ?_, fun g ↦ ?_⟩
  · apply Subtype.ext
    have hker_mem : z₁ * z₂⁻¹ ∈ bruhatSet hN (α := α) :=
      elemCover_sub_bruhat hN hSym ((elemCover hN).mul_mem hz₁ ((elemCover hN).inv_mem hz₂))
    have hker_base : (z₁ * z₂⁻¹).base = 1 := by
      dsimp at heq
      change z₁.base * z₂.base⁻¹ = 1
      rw [heq, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (bruhat_ker_one hN hSym hker_mem hker_base)
  · obtain ⟨z, hz, hbase⟩ := elemCover_surj (α := α) hN g
    exact ⟨⟨z, hz⟩, hbase⟩

/-- Matsumoto splitting criterion over any field `K` (`5 ≤ N`): if `coverSym` vanishes identically
for `normCocycle α`, then every `2`-cocycle `α` on `SL_N(K)` is a `2`-coboundary
(`\label{thm:gs-fbs-split}`). -/
theorem field_cover_split {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    (hα : IsCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)
    (hSym : ∀ u w : Kˣ,
      @coverSym N hN K _ (normCocycle α) ⟨(normCocycle_cohom hα).1⟩ u w = 0) :
    IsCoboundary (Matrix.SpecialLinearGroup (Fin N) K) α := by
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) (normCocycle α)) :=
    ⟨(normCocycle_cohom hα).1⟩
  let φ : ↥(elemCover hN (α := normCocycle α)) →* Matrix.SpecialLinearGroup (Fin N) K :=
    (coverBase (α := normCocycle α)).comp (elemCover hN (α := normCocycle α)).subtype
  let e := MulEquiv.ofBijective φ (elemCover_bij (α := normCocycle α) hN hSym)
  let σ : Matrix.SpecialLinearGroup (Fin N) K →*
      CentralCover (Matrix.SpecialLinearGroup (Fin N) K) (normCocycle α) :=
    (elemCover hN (α := normCocycle α)).subtype.comp e.symm.toMonoidHom
  exact coboundary_of_cohom (normCocycle_cohom hα).2
    (coboundary_of_section σ fun g ↦ e.apply_symm_apply g)

/-! ### 3. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `field_cover_split` over `ℚ` at rank `5`
(`\label{prop:gs-fbs-ground}`). -/
theorem ground_bruhat_split :
    IsCoboundary (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0 := by
  refine field_cover_split (N := 5) le_rfl (isCocycle_zero _) fun u w ↦ ?_
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) (normCocycle 0)) :=
    ⟨(normCocycle_cohom (isCocycle_zero _)).1⟩
  have hnorm : ∀ p, normCocycle (0 : Matrix.SpecialLinearGroup (Fin 5) ℚ ×
      Matrix.SpecialLinearGroup (Fin 5) ℚ → ℝ) p = 0 := fun _ ↦ sub_self 0
  let ψ : CentralCover (Matrix.SpecialLinearGroup (Fin 5) ℚ) (normCocycle 0) →*
      Multiplicative ℝ :=
    { toFun := fun z ↦ Multiplicative.ofAdd z.fiber
      map_one' := rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd
        (show x.fiber + y.fiber + normCocycle 0 (x.base, y.base) = x.fiber + y.fiber by
          rw [hnorm]
          exact add_zero _) }
  have hfib : ∀ a b : CentralCover (Matrix.SpecialLinearGroup (Fin 5) ℚ) (normCocycle 0),
      (⁅a, b⁆).fiber = 0 := fun a b ↦ by
    change Multiplicative.toAdd (ψ ⁅a, b⁆) = 0
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  exact hfib _ _

end PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit

end
