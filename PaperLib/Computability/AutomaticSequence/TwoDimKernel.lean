/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AutomaticSequence.TwoDimMorphism
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import TauCeti.Computability.AutomaticSequence.Kernel

/-!
# Two-Dimensional `[k, l]`-Kernels, Salon–Eilenberg Characterization, and Slice Theorems

This module develops the two-dimensional `[k, l]`-kernel `AutomaticSequence.kernel2D` of an array
`S : ℕ → ℕ → β` and establishes the two-dimensional Salon–Eilenberg kernel characterization and
Salon's one-dimensional slice theorems in `namespace AutomaticSequence`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-dimensional `[k, l]`-kernel (`kernel2D`)**: the set of all block-decimated subarrays
   `(m, n) ↦ S (k ^ a * m + r) (l ^ a * n + s)` for `a : ℕ`, `r < k ^ a`, and `s < l ^ a`,
   together with membership, one-step decimation, transitivity, inductive closure, and
   constant/base-`[1, 1]` specializations.
2. **Salon–Eilenberg kernel characterization**: for `[NeZero k] [NeZero l]`, every
   `[k, l]`-automatic array has a finite `[k, l]`-kernel; conversely, for `2 ≤ k` and `2 ≤ l`,
   any array with finite `[k, l]`-kernel is `[k, l]`-automatic and realized by a `[1, 1]`-coding
   of a prolongable `[k, l]`-uniform morphism over a finite alphabet.
3. **Salon's row- and column-slice theorems**: every row slice `n ↦ S m n` of a `[k, l]`-automatic
   array is `l`-automatic, and every column slice `m ↦ S m n` is `k`-automatic.
4. **Concrete witnesses**: finiteness of the `[2, 2]`-kernel and `2`-automaticity of every row
   and column of the `[1, 2]`-coded 2D Thue–Morse array, and infiniteness of the `[k, l]`-kernel
   of `(m, n) ↦ m + n` for `2 ≤ k, l`.

## Main definitions

* `AutomaticSequence.kernel2D`: the `[k, l]`-kernel of a two-dimensional sequence `S : ℕ → ℕ → β`.

## Main results

* `AutomaticSequence.kernel2D_def`, `AutomaticSequence.mem_kernel2D`,
  `AutomaticSequence.self_mem_kernel2D`, `AutomaticSequence.apply_mul_add_mem_kernel2D`,
  `AutomaticSequence.kernel2D_subset`, `AutomaticSequence.kernel2D_subset_of_mem_of_forall`,
  `AutomaticSequence.kernel2D_const`, `AutomaticSequence.kernel2D_one_one`: membership,
  transitivity, inductive closure, and specialization identities for `kernel2D`.
* `AutomaticSequence.finite_kernel2D_of_isAutomatic2D`,
  `AutomaticSequence.exists_coding2D_one_of_finite_kernel2D`,
  `AutomaticSequence.isAutomatic2D_of_finite_kernel2D`,
  `AutomaticSequence.exists_coding2D_one_of_isAutomatic2D`,
  `AutomaticSequence.isAutomatic2D_iff_exists_coding2D_one`,
  `AutomaticSequence.isAutomatic2D_iff_finite_kernel2D`: Salon–Eilenberg kernel characterization
  and `[1, 1]`-coding reduction for `[k, l]`-automatic arrays.
* `AutomaticSequence.isAutomatic_row_of_isAutomatic2D`,
  `AutomaticSequence.isAutomatic_col_of_isAutomatic2D`: Salon's row- and column-slice theorems.
* `AutomaticSequence.finite_kernel2D_thueMorse2D`, `AutomaticSequence.isAutomatic_row_thueMorse2D`,
  `AutomaticSequence.isAutomatic_col_thueMorse2D`, `AutomaticSequence.infinite_kernel2D_add`:
  positive 2D Thue–Morse kernel and slice witnesses and negative unbounded sum witness.

## References

* S. Eilenberg, *Automata, Languages, and Machines, Vol. A* (1974), Academic Press, New York,
  Chapter V, ISBN 0-12-234001-9.
* O. Salon, *Suites automatiques à multi-indices*, Séminaire de Théorie des Nombres de
  Bordeaux, Exposé 4 (1986–1987), 4-01–4-27 (with an appendix by J. Shallit, 4-29A–4-36A).
* O. Salon, *Suites automatiques à multi-indices et algébricité*, C. R. Acad. Sci. Paris Sér. I
  **305** (1987), 501–504.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*
  (2003), Cambridge University Press, Cambridge, Chapter 14 (§§14.1–14.2),
  ISBN 978-0-521-82332-6.

## Tags

automatic sequence, two-dimensional automatic array, kernel, Salon-Eilenberg theorem, slice
-/

public section

universe u v

namespace AutomaticSequence

open TauCeti

section TwoDimKernel

private lemma div_lt_pow_of_lt_pow_succ {k a r : ℕ} (hk : 0 < k) (hr : r < k ^ (a + 1)) :
    r / k < k ^ a := by
  rw [Nat.div_lt_iff_lt_mul hk, ← pow_succ]
  exact hr

private lemma pow_succ_mul_add_eq (k a u r : ℕ) :
    k ^ (a + 1) * u + r = k * (k ^ a * u + r / k) + r % k := by
  calc
    k ^ (a + 1) * u + r = k ^ a * k * u + (k * (r / k) + r % k) := by
      rw [pow_succ, Nat.div_add_mod]
    _ = k * (k ^ a * u + r / k) + r % k := by ring

/-- The **`[k, l]`-kernel** of a two-dimensional sequence `S : ℕ → ℕ → β`, consisting of all
block-decimated subarrays `(m, n) ↦ S (k ^ a * m + r) (l ^ a * n + s)` for `a : ℕ`, `r < k ^ a`,
and `s < l ^ a`. -/
@[expose] def kernel2D (k l : ℕ) {β : Type v} (S : ℕ → ℕ → β) : Set (ℕ → ℕ → β) :=
  {B | ∃ (a r s : ℕ), r < k ^ a ∧ s < l ^ a ∧ B = fun m n ↦ S (k ^ a * m + r) (l ^ a * n + s)}

/-- Definitional unfolding of `kernel2D`. -/
theorem kernel2D_def (k l : ℕ) {β : Type v} (S : ℕ → ℕ → β) :
    kernel2D k l S =
      {B | ∃ (a r s : ℕ),
        r < k ^ a ∧ s < l ^ a ∧ B = fun m n ↦ S (k ^ a * m + r) (l ^ a * n + s)} :=
  rfl

/-- Membership characterization for `kernel2D`. -/
theorem mem_kernel2D {k l : ℕ} {β : Type v} {S B : ℕ → ℕ → β} :
    B ∈ kernel2D k l S ↔
      ∃ (a r s : ℕ), r < k ^ a ∧ s < l ^ a ∧ B = fun m n ↦ S (k ^ a * m + r) (l ^ a * n + s) :=
  Iff.rfl

/-- Every two-dimensional sequence belongs to its own `[k, l]`-kernel (`a = 0`, `r = s = 0`). -/
@[simp]
theorem self_mem_kernel2D (k l : ℕ) {β : Type v} (S : ℕ → ℕ → β) : S ∈ kernel2D k l S :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

/-- Every one-step `[k, l]`-decimation `(m, n) ↦ S (k * m + r) (l * n + s)` with `r < k` and
`s < l` belongs to `kernel2D k l S`. -/
theorem apply_mul_add_mem_kernel2D {k l : ℕ} {β : Type v} {S : ℕ → ℕ → β}
    {r s : ℕ} (hr : r < k) (hs : s < l) :
    (fun m n ↦ S (k * m + r) (l * n + s)) ∈ kernel2D k l S :=
  ⟨1, r, s, by simpa using hr, by simpa using hs, by simp⟩

/-- Transitivity of `[k, l]`-kernels: if `B ∈ kernel2D k l S`, then
`kernel2D k l B ⊆ kernel2D k l S`. -/
theorem kernel2D_subset {k l : ℕ} {β : Type v} {S B : ℕ → ℕ → β}
    (hB : B ∈ kernel2D k l S) : kernel2D k l B ⊆ kernel2D k l S := by
  rintro C ⟨b, u, v, hu, hv, rfl⟩
  obtain ⟨a, r, s, hr, hs, rfl⟩ := hB
  refine ⟨a + b, k ^ a * u + r, l ^ a * v + s, ?_, ?_,
    funext fun m ↦ funext fun n ↦ congrArg₂ S (by ring) (by ring)⟩
  · calc
      k ^ a * u + r < k ^ a * (u + 1) := by rw [mul_add_one]; omega
      _ ≤ k ^ a * k ^ b := Nat.mul_le_mul_left _ hu
      _ = k ^ (a + b) := (pow_add k a b).symm
  · calc
      l ^ a * v + s < l ^ a * (v + 1) := by rw [mul_add_one]; omega
      _ ≤ l ^ a * l ^ b := Nat.mul_le_mul_left _ hv
      _ = l ^ (a + b) := (pow_add l a b).symm

/-- The `[k, l]`-kernel of `S` is contained in every set `U` of two-dimensional sequences
containing `S` and closed under one-step transitions `B ↦ (m, n ↦ B (k * m + r) (l * n + s))`
for `r < k` and `s < l`. -/
theorem kernel2D_subset_of_mem_of_forall {k l : ℕ} {β : Type v} {S : ℕ → ℕ → β}
    {U : Set (ℕ → ℕ → β)} (hS : S ∈ U)
    (hU : ∀ B ∈ U, ∀ r < k, ∀ s < l, (fun m n ↦ B (k * m + r) (l * n + s)) ∈ U) :
    kernel2D k l S ⊆ U := by
  rintro _ ⟨a, r, s, hr, hs, rfl⟩
  induction a generalizing S r s with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    obtain rfl : s = 0 := by simpa using hs
    simpa using hS
  | succ a ih =>
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hr
    have hl : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by simp [hl0] at hs
    let S' : ℕ → ℕ → β := fun m n ↦ S (k * m + r % k) (l * n + s % l)
    have hS' : S' ∈ U := hU S hS (r % k) (Nat.mod_lt r hk) (s % l) (Nat.mod_lt s hl)
    have hrec := ih hS' (r / k) (s / l) (div_lt_pow_of_lt_pow_succ hk hr)
      (div_lt_pow_of_lt_pow_succ hl hs)
    have heq :
        (fun m n ↦ S' (k ^ a * m + r / k) (l ^ a * n + s / l)) =
          fun m n ↦ S (k ^ (a + 1) * m + r) (l ^ (a + 1) * n + s) := by
      funext m n
      dsimp only [S']
      exact congrArg₂ S (pow_succ_mul_add_eq k a m r).symm (pow_succ_mul_add_eq l a n s).symm
    rwa [heq] at hrec

/-- The `[k, l]`-kernel of a constant two-dimensional sequence is its singleton. -/
@[simp]
theorem kernel2D_const (k l : ℕ) {β : Type v} (x : β) :
    kernel2D k l (fun _ _ : ℕ ↦ x) = {fun _ _ ↦ x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (self_mem_kernel2D k l _))
  rintro _ ⟨a, r, s, -, -, rfl⟩
  exact Set.mem_singleton _

/-- In base `[1, 1]`, the `[1, 1]`-kernel of any two-dimensional sequence `S` is the singleton
`{S}`. -/
@[simp]
theorem kernel2D_one_one {β : Type v} (S : ℕ → ℕ → β) : kernel2D 1 1 S = {S} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (self_mem_kernel2D 1 1 S))
  rintro _ ⟨a, r, s, hr, hs, rfl⟩
  obtain rfl : r = 0 := by simpa using hr
  obtain rfl : s = 0 := by simpa using hs
  simp

end TwoDimKernel

section TwoDimEilenberg

private lemma pow_mul_add_eq_mul_add (k k' a m r : ℕ) :
    k ^ a * m + r = k' * (k ^ a * (m / k')) + (k ^ a * (m % k') + r) := by
  calc
    k ^ a * m + r = k ^ a * (k' * (m / k') + m % k') + r := by rw [Nat.div_add_mod m k']
    _ = k' * (k ^ a * (m / k')) + (k ^ a * (m % k') + r) := by ring

private lemma pow_mul_add_div_eq (k k' a m r : ℕ) (hk' : 0 < k') :
    (k ^ a * m + r) / k' = k ^ a * (m / k') + (k ^ a * (m % k') + r) / k' := by
  rw [pow_mul_add_eq_mul_add k k' a m r, Nat.mul_add_div hk']

private lemma pow_mul_add_mod_eq (k k' a m r : ℕ) :
    (k ^ a * m + r) % k' = (k ^ a * (m % k') + r) % k' := by
  rw [pow_mul_add_eq_mul_add k k' a m r, Nat.mul_add_mod]

private lemma pow_mul_mod_add_div_lt {k k' a m r : ℕ} (hk' : 0 < k') (hr : r < k ^ a) :
    (k ^ a * (m % k') + r) / k' < k ^ a := by
  rw [Nat.div_lt_iff_lt_mul hk']
  have hmk' : m % k' + 1 ≤ k' := Nat.mod_lt m hk'
  calc
    k ^ a * (m % k') + r < k ^ a * (m % k') + k ^ a := Nat.add_lt_add_left hr _
    _ = k ^ a * (m % k' + 1) := by ring
    _ ≤ k ^ a * k' := Nat.mul_le_mul_left _ hmk'

private lemma div_add_div_lt_of_ne_zero {k l m n : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h0 : ¬ (m = 0 ∧ n = 0)) : m / k + n / l < m + n := by
  rcases not_and_or.mp h0 with hm | hn
  · have : m / k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hk
    have : n / l ≤ n := Nat.div_le_self n l
    omega
  · have : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hl
    have : m / k ≤ m := Nat.div_le_self m k
    omega

private lemma exists_blockMap_fixedPoint {k l : ℕ} [NeZero k] [NeZero l] {α : Type u}
    (hk : 2 ≤ k) (hl : 2 ≤ l) {φ : UniformMorphism2D k l α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (a : ℕ) :
    ∃ g : α → ℕ → ℕ → α,
      ∀ u v r₁ r₂ : ℕ, r₁ < k ^ a → r₂ < l ^ a →
        φ.fixedPoint a₀ (k ^ a * u + r₁) (l ^ a * v + r₂) =
          g (φ.fixedPoint a₀ u v) r₁ r₂ := by
  induction a with
  | zero =>
    refine ⟨fun c _ _ ↦ c, fun u v r₁ r₂ hr₁ hr₂ ↦ ?_⟩
    obtain rfl : r₁ = 0 := by simpa using hr₁
    obtain rfl : r₂ = 0 := by simpa using hr₂
    simp
  | succ a ih =>
    obtain ⟨g, hg⟩ := ih
    have hk0 : 0 < k := NeZero.pos k
    have hl0 : 0 < l := NeZero.pos l
    refine ⟨fun c r₁ r₂ ↦
      φ.block (g c (r₁ / k) (r₂ / l))
        ⟨r₁ % k, Nat.mod_lt r₁ hk0⟩ ⟨r₂ % l, Nat.mod_lt r₂ hl0⟩,
      fun u v r₁ r₂ hr₁ hr₂ ↦ ?_⟩
    rw [pow_succ_mul_add_eq, pow_succ_mul_add_eq]
    change φ.fixedPoint a₀
        (k * (k ^ a * u + r₁ / k) + (⟨r₁ % k, Nat.mod_lt r₁ hk0⟩ : Fin k))
        (l * (l ^ a * v + r₂ / l) + (⟨r₂ % l, Nat.mod_lt r₂ hl0⟩ : Fin l)) = _
    rw [hφ.fixedPoint_mul_add hk hl,
      hg u v (r₁ / k) (r₂ / l) (div_lt_pow_of_lt_pow_succ hk0 hr₁)
        (div_lt_pow_of_lt_pow_succ hl0 hr₂)]

/-- **Forward Salon–Eilenberg theorem**: every `[k, l]`-automatic two-dimensional sequence has a
finite `[k, l]`-kernel. -/
theorem finite_kernel2D_of_isAutomatic2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hS : IsAutomatic2D k l S) :
    (kernel2D k l S).Finite := by
  classical
  rcases (isAutomatic2D_iff k l S).mp hS with
    ⟨hk, hl, α, _, k', l', _, _, φ, a₀, τ, hφ, rfl⟩
  have hk' : 0 < k' := NeZero.pos k'
  have hl' : 0 < l' := NeZero.pos l'
  let F (H : α → Fin k' → Fin l' → α × Fin k' × Fin l') (m n : ℕ) : β :=
    let p := H (φ.fixedPoint a₀ (m / k') (n / l'))
      ⟨m % k', Nat.mod_lt m hk'⟩ ⟨n % l', Nat.mod_lt n hl'⟩
    τ.block p.1 p.2.1 p.2.2
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨a, r, s, hr, hs, rfl⟩
  obtain ⟨g, hg⟩ := exists_blockMap_fixedPoint hk hl hφ a
  refine ⟨fun c i j ↦
      (g c ((k ^ a * (i : ℕ) + r) / k') ((l ^ a * (j : ℕ) + s) / l'),
        ⟨(k ^ a * (i : ℕ) + r) % k', Nat.mod_lt _ hk'⟩,
        ⟨(l ^ a * (j : ℕ) + s) % l', Nat.mod_lt _ hl'⟩),
    funext fun m ↦ funext fun n ↦ ?_⟩
  dsimp only [F]
  rw [Coding2D.applySeq_def, pow_mul_add_div_eq k k' a m r hk',
    pow_mul_add_div_eq l l' a n s hl',
    hg (m / k') (n / l') _ _ (pow_mul_mod_add_div_lt hk' hr) (pow_mul_mod_add_div_lt hl' hs)]
  congr 1 <;> ext <;> [exact (pow_mul_add_mod_eq k k' a m r).symm;
    exact (pow_mul_add_mod_eq l l' a n s).symm]

/-- Every two-dimensional sequence with a finite `[k, l]`-kernel (`2 ≤ k`, `2 ≤ l`) is generated
by a `[1, 1]`-coding of the fixed point of a prolongable `[k, l]`-uniform morphism over a finite
alphabet. -/
theorem exists_coding2D_one_of_finite_kernel2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hk : 2 ≤ k) (hl : 2 ≤ l) (h : (kernel2D k l S).Finite) :
    ∃ (α : Type) (_ : Fintype α) (φ : UniformMorphism2D k l α) (a₀ : α)
      (τ : Coding2D 1 1 α β), φ.IsProlongable a₀ ∧ S = τ.applySeq (φ.fixedPoint a₀) := by
  -- Step 1: Enumerate `kernel2D k l S` and build a prolongable `[k, l]`-morphism on
  -- `Option (Fin N → Fin N)` with `[1, 1]`-coding evaluating at `(0, 0)`.
  have : Finite (kernel2D k l S) := h.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (kernel2D k l S)
  let stepB (B : kernel2D k l S) (r : Fin k) (s : Fin l) : kernel2D k l S :=
    ⟨fun m n ↦ B.1 (k * m + r) (l * n + s),
      kernel2D_subset B.2 (apply_mul_add_mem_kernel2D r.isLt s.isLt)⟩
  let stepIdx (i : Fin N) (r : Fin k) (s : Fin l) : Fin N := e (stepB (e.symm i) r s)
  let φ : UniformMorphism2D k l (Option (Fin N → Fin N)) :=
    { block := fun x r s ↦ match x with
        | none => if (r : ℕ) = 0 ∧ (s : ℕ) = 0 then none else some (fun i ↦ stepIdx i r s)
        | some f => some (fun i ↦ f (stepIdx i r s)) }
  have hφ : φ.IsProlongable none := by
    rw [UniformMorphism2D.isProlongable_iff]
    simp [φ]
  let eval₀ (x : Option (Fin N → Fin N)) (B : kernel2D k l S) : β :=
    match x with
    | none => B.1 0 0
    | some f => (e.symm (f (e B))).1 0 0
  let τ : Coding2D 1 1 (Option (Fin N → Fin N)) β :=
    ⟨fun x _ _ ↦ eval₀ x ⟨S, self_mem_kernel2D k l S⟩⟩
  -- Step 2: Prove by strong induction on `t = m + n` that `eval₀ (φ.fixedPoint none m n) B = B m n`
  -- for every `B ∈ kernel2D k l S`.
  have hmain : ∀ t m n : ℕ, m + n = t →
      (m = 0 ∧ n = 0 → φ.fixedPoint none m n = none) ∧
      (m ≠ 0 ∨ n ≠ 0 → ∃ f : Fin N → Fin N, φ.fixedPoint none m n = some f) ∧
      (∀ B : kernel2D k l S, eval₀ (φ.fixedPoint none m n) B = B.1 m n) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro m n hmn
      by_cases h0 : m = 0 ∧ n = 0
      · rcases h0 with ⟨rfl, rfl⟩
        refine ⟨fun _ ↦ φ.fixedPoint_zero_zero none, fun hne ↦ by simp at hne, fun B ↦ ?_⟩
        rw [φ.fixedPoint_zero_zero]
      · have hk0 : 0 < k := NeZero.pos k
        have hl0 : 0 < l := NeZero.pos l
        have hlt : m / k + n / l < t := hmn ▸ div_add_div_lt_of_ne_zero hk hl h0
        obtain ⟨ih0, ih_some, ih_eval⟩ := ih (m / k + n / l) hlt (m / k) (n / l) rfl
        let r : Fin k := ⟨m % k, Nat.mod_lt m hk0⟩
        let s : Fin l := ⟨n % l, Nat.mod_lt n hl0⟩
        have hfp : φ.fixedPoint none m n = φ.block (φ.fixedPoint none (m / k) (n / l)) r s :=
          hφ.fixedPoint_div_mod hk hl m n
        have hrec_eq (B : kernel2D k l S) :
            (stepB B r s).1 (m / k) (n / l) = B.1 m n := by
          change B.1 (k * (m / k) + m % k) (l * (n / l) + n % l) = B.1 m n
          rw [Nat.div_add_mod m k, Nat.div_add_mod n l]
        by_cases hdiv0 : m / k = 0 ∧ n / l = 0
        · have hrs : ¬ ((r : ℕ) = 0 ∧ (s : ℕ) = 0) := by
            intro ⟨hr0, hs0⟩
            apply h0
            constructor
            · rw [← Nat.div_add_mod m k, hdiv0.1, mul_zero, zero_add]
              exact hr0
            · rw [← Nat.div_add_mod n l, hdiv0.2, mul_zero, zero_add]
              exact hs0
          have hfp_eq : φ.fixedPoint none m n = some (fun i ↦ stepIdx i r s) := by
            rw [hfp, ih0 hdiv0]
            change (if (r : ℕ) = 0 ∧ (s : ℕ) = 0 then none else some (fun i ↦ stepIdx i r s)) = _
            rw [ite_eq_right hrs]
          refine ⟨fun h0' ↦ absurd h0' h0, fun _ ↦ ⟨_, hfp_eq⟩, fun B ↦ ?_⟩
          rw [hfp_eq]
          dsimp only [eval₀, stepIdx]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          have hB := hrec_eq B
          rw [hdiv0.1, hdiv0.2] at hB
          exact hB
        · obtain ⟨f', hf'⟩ := ih_some (not_and_or.mp hdiv0)
          have hfp_eq : φ.fixedPoint none m n = some (fun i ↦ f' (stepIdx i r s)) := by
            rw [hfp, hf']
          refine ⟨fun h0' ↦ absurd h0' h0, fun _ ↦ ⟨_, hfp_eq⟩, fun B ↦ ?_⟩
          rw [hfp_eq]
          dsimp only [eval₀, stepIdx]
          rw [Equiv.symm_apply_apply]
          have hB := ih_eval (stepB B r s)
          rw [hf'] at hB
          dsimp only [eval₀] at hB
          rw [hB, hrec_eq B]
  -- Step 3: Specialize the evaluation invariant to `B = S`.
  refine ⟨Option (Fin N → Fin N), inferInstance, φ, none, τ, hφ,
    funext fun m ↦ funext fun n ↦ ?_⟩
  rw [Coding2D.applySeq_one]
  exact ((hmain (m + n) m n rfl).2.2 ⟨S, self_mem_kernel2D k l S⟩).symm

/-- **Converse Salon–Eilenberg theorem**: for `2 ≤ k` and `2 ≤ l`, every two-dimensional sequence
with a finite `[k, l]`-kernel is `[k, l]`-automatic (realized via a `[1, 1]`-coding). -/
theorem isAutomatic2D_of_finite_kernel2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hk : 2 ≤ k) (hl : 2 ≤ l) (h : (kernel2D k l S).Finite) :
    IsAutomatic2D k l S := by
  obtain ⟨α, _, φ, a₀, τ, hφ, hS⟩ := exists_coding2D_one_of_finite_kernel2D hk hl h
  exact ⟨hk, hl, α, inferInstance, 1, 1, inferInstance, inferInstance, φ, a₀, τ, hφ, hS⟩

/-- Every `[k, l]`-automatic two-dimensional sequence admits a presentation using a
`[1, 1]`-coding (letter-to-letter projection). -/
theorem exists_coding2D_one_of_isAutomatic2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hS : IsAutomatic2D k l S) :
    ∃ (α : Type) (_ : Fintype α) (φ : UniformMorphism2D k l α) (a₀ : α)
      (τ : Coding2D 1 1 α β), φ.IsProlongable a₀ ∧ S = τ.applySeq (φ.fixedPoint a₀) :=
  exists_coding2D_one_of_finite_kernel2D hS.1 hS.2.1 (finite_kernel2D_of_isAutomatic2D hS)

/-- For `2 ≤ k` and `2 ≤ l`, `[k, l]`-automaticity is equivalent to realizability by a
`[1, 1]`-coding of a prolongable `[k, l]`-uniform morphism fixed point. -/
theorem isAutomatic2D_iff_exists_coding2D_one {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    IsAutomatic2D k l S ↔
      ∃ (α : Type) (_ : Fintype α) (φ : UniformMorphism2D k l α) (a₀ : α)
        (τ : Coding2D 1 1 α β), φ.IsProlongable a₀ ∧ S = τ.applySeq (φ.fixedPoint a₀) :=
  ⟨exists_coding2D_one_of_isAutomatic2D,
    fun ⟨α, _, φ, a₀, τ, hφ, hS⟩ ↦
      ⟨hk, hl, α, inferInstance, 1, 1, inferInstance, inferInstance, φ, a₀, τ, hφ, hS⟩⟩

/-- **Salon–Eilenberg two-dimensional kernel characterization**: for `2 ≤ k` and `2 ≤ l`, a
two-dimensional sequence `S : ℕ → ℕ → β` is `[k, l]`-automatic if and only if its `[k, l]`-kernel
`kernel2D k l S` is finite. -/
theorem isAutomatic2D_iff_finite_kernel2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    IsAutomatic2D k l S ↔ (kernel2D k l S).Finite :=
  ⟨finite_kernel2D_of_isAutomatic2D, isAutomatic2D_of_finite_kernel2D hk hl⟩

end TwoDimEilenberg

section SliceTheorems

private lemma finite_kernel2D_swap {k l : ℕ} {β : Type v} {S : ℕ → ℕ → β}
    (h : (kernel2D k l S).Finite) :
    (kernel2D l k fun n m ↦ S m n).Finite := by
  refine (h.image fun B n m ↦ B m n).subset ?_
  rintro _ ⟨a, s, r, hs, hr, rfl⟩
  exact ⟨fun m n ↦ S (k ^ a * m + r) (l ^ a * n + s), ⟨a, r, s, hr, hs, rfl⟩, rfl⟩

private lemma isAutomatic_row_of_finite_kernel2D {k l : ℕ} [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hfin : (kernel2D k l S).Finite) (m : ℕ) :
    IsAutomatic l fun n ↦ S m n := by
  refine isAutomatic_of_finite_kernel hl ?_
  let P : Fin (m + 1) × Fin (l ^ m) → ℕ → β :=
    fun p n ↦ S m (l ^ (p.1 : ℕ) * n + (p.2 : ℕ))
  refine ((Set.finite_range P).union (hfin.image fun B n ↦ B 0 n)).subset ?_
  intro b hb
  obtain ⟨e, s, hs, rfl⟩ := mem_kernel.mp hb
  by_cases hm : m < k ^ e
  · right
    refine ⟨fun m' n' ↦ S (k ^ e * m' + m) (l ^ e * n' + s),
      ⟨e, m, s, hm, hs, rfl⟩, funext fun n ↦ ?_⟩
    simp only [mul_zero, zero_add]
  · left
    have he_lt : e < k ^ e := Nat.lt_pow_self (by omega)
    have hem : e ≤ m := by omega
    have hs_lt : s < l ^ m := hs.trans_le (Nat.pow_le_pow_right (by omega) hem)
    exact ⟨(⟨e, by omega⟩, ⟨s, hs_lt⟩), rfl⟩

/-- **Salon's row-slice theorem**: every fixed-row slice `n ↦ S m n` of a `[k, l]`-automatic
two-dimensional sequence is `l`-automatic. -/
theorem isAutomatic_row_of_isAutomatic2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hS : IsAutomatic2D k l S) (m : ℕ) :
    IsAutomatic l fun n ↦ S m n :=
  isAutomatic_row_of_finite_kernel2D hS.1 hS.2.1 (finite_kernel2D_of_isAutomatic2D hS) m

/-- **Salon's column-slice theorem**: every fixed-column slice `m ↦ S m n` of a `[k, l]`-automatic
two-dimensional sequence is `k`-automatic. -/
theorem isAutomatic_col_of_isAutomatic2D {k l : ℕ} [NeZero k] [NeZero l]
    {β : Type v} {S : ℕ → ℕ → β} (hS : IsAutomatic2D k l S) (n : ℕ) :
    IsAutomatic k fun m ↦ S m n :=
  isAutomatic_row_of_finite_kernel2D hS.2.1 hS.1
    (finite_kernel2D_swap (finite_kernel2D_of_isAutomatic2D hS)) n

end SliceTheorems

section Witnesses

/-- Positive witness: the `[1, 2]`-coded 2D Thue–Morse array has a finite `[2, 2]`-kernel. -/
theorem finite_kernel2D_thueMorse2D :
    (kernel2D 2 2 (thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0))).Finite :=
  finite_kernel2D_of_isAutomatic2D isAutomatic2D_thueMorse2D.1

/-- Positive witness: every row slice of the `[1, 2]`-coded 2D Thue–Morse array is
`2`-automatic. -/
theorem isAutomatic_row_thueMorse2D (m : ℕ) :
    IsAutomatic 2 fun n ↦ thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0) m n :=
  isAutomatic_row_of_isAutomatic2D isAutomatic2D_thueMorse2D.1 m

/-- Positive witness: every column slice of the `[1, 2]`-coded 2D Thue–Morse array is
`2`-automatic. -/
theorem isAutomatic_col_thueMorse2D (n : ℕ) :
    IsAutomatic 2 fun m ↦ thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0) m n :=
  isAutomatic_col_of_isAutomatic2D isAutomatic2D_thueMorse2D.1 n

/-- Negative witness: for `2 ≤ k` and `2 ≤ l`, the sum array `(m, n) ↦ m + n` has an infinite
`[k, l]`-kernel. -/
theorem infinite_kernel2D_add {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (kernel2D k l fun m n : ℕ ↦ m + n).Infinite := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  exact fun h ↦ not_isAutomatic2D_add k l (isAutomatic2D_of_finite_kernel2D hk hl h)

end Witnesses

end AutomaticSequence
