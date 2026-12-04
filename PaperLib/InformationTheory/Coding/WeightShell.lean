module

public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Tactic.LinearCombination
import TauCeti.InformationTheory.Hamming

/-!
# Hamming Weight Shells, Zero-Count Shells, and Nowhere-Zero Orthogonal Fibers

This module develops combinatorial weight-shell and orthogonal-fiber counting in finite coordinate
spaces `ι → F` on top of `PaperLib.InformationTheory.Coding.SpherePacking`:

1. **Hamming weight shells and tail shells**: `TauCeti.weightShell` (words of exact Hamming weight
   `k`, defined directly as `hammingSphere 0 k`), `TauCeti.weightAtLeastShell` (words of Hamming
   weight at least `k`), `TauCeti.zeroCountShell` (words with exactly `k` zero coordinates), and
   their exact binomial-power cardinalities.
2. **Orthogonal weight shells**: `TauCeti.weightOrthShell` (words of exact Hamming weight `k`
   orthogonal to a fixed vector `v`) and its coordinate-permutation invariance.
3. **Nowhere-zero dot-product fibers**: `TauCeti.nowhereZeroDotFiber` (nowhere-zero words `x` with
   `x ⬝ᵥ u = β`), scaling invariance for `β ≠ 0` over a field, the one-step inductive recurrence on
   `Fin (n + 1)`, and exact closed-form integer counts
   `q * |fiber(u, 0)| = (q - 1)^n + (-1)^n (q - 1)` and
   `q * |fiber(u, β)| = (q - 1)^n + (-1)^(n + 1)` (`β ≠ 0`) when `u` is nowhere zero.
4. **Concrete witnesses**: explicit cardinalities on `Fin 3 → ZMod 3`.

## Main declarations

* `TauCeti.weightShell`, `TauCeti.weightShell_def`, `TauCeti.mem_weightShell`,
  `TauCeti.card_weightShell`, `TauCeti.weightShell_zero`, `TauCeti.weightShell_eq_empty_of_lt`,
  `TauCeti.pairwiseDisjoint_weightShell`: exact Hamming weight shells.
* `TauCeti.weightAtLeastShell`, `TauCeti.weightAtLeastShell_def`,
  `TauCeti.mem_weightAtLeastShell`, `TauCeti.weightAtLeastShell_eq_biUnion`,
  `TauCeti.card_weightAtLeastShell`: Hamming weight tail shells.
* `TauCeti.zeroCountShell`, `TauCeti.zeroCountShell_def`, `TauCeti.mem_zeroCountShell`,
  `TauCeti.zeroCountShell_eq_weightShell`, `TauCeti.card_zeroCountShell`: exact zero-count shells.
* `TauCeti.weightOrthShell`, `TauCeti.weightOrthShell_def`, `TauCeti.mem_weightOrthShell`,
  `TauCeti.card_weightOrthShell_comp_equiv`: orthogonal weight shells and permutation invariance.
* `TauCeti.nowhereZeroDotFiber`, `TauCeti.nowhereZeroDotFiber_def`,
  `TauCeti.mem_nowhereZeroDotFiber`, `TauCeti.weightOrthShell_card_eq_nowhereZeroDotFiber`,
  `TauCeti.card_nowhereZeroDotFiber_comp_equiv`, `TauCeti.card_nowhereZeroDotFiber_eq_one`,
  `TauCeti.card_nowhereZeroDotFiber_zero_add_mul_card_ne_zero`,
  `TauCeti.card_nowhereZeroDotFiber_fin_succ`, `TauCeti.int_card_nowhereZeroDotFiber_zero`,
  `TauCeti.int_card_nowhereZeroDotFiber_ne_zero`: nowhere-zero dot-product fibers and closed-form
  enumeration over finite fields.
* `TauCeti.weightShell_witness_fin_three_zmod_three`,
  `TauCeti.nowhereZeroDotFiber_witness_fin_three_zmod_three`: concrete witnesses on
  `Fin 3 → ZMod 3`.
-/

public section

open Finset Function Matrix

namespace TauCeti

/-! ### Hamming weight shells, tail shells, and zero-count shells -/

section WeightShells

variable (ι F : Type*) [Fintype ι] [Fintype F] [Zero F] [DecidableEq F]

/-- The Hamming weight shell of words in `ι → F` having exact Hamming weight `k`, realized as the
Hamming sphere of radius `k` centered at `0`. -/
noncomputable def weightShell (k : ℕ) : Finset (ι → F) :=
  hammingSphere (0 : ι → F) k

/-- Definitional expansion of `TauCeti.weightShell`. -/
theorem weightShell_def (k : ℕ) :
    weightShell ι F k = hammingSphere (0 : ι → F) k := by
  rfl

/-- Membership characterization of `TauCeti.weightShell`. -/
@[simp, grind =]
theorem mem_weightShell {x : ι → F} {k : ℕ} :
    x ∈ weightShell ι F k ↔ hammingNorm x = k := by
  rw [weightShell_def, mem_hammingSphere, hammingDist_zero_left]

/-- Exact cardinality of the weight-`k` shell in `ι → F`. -/
@[simp]
theorem card_weightShell (k : ℕ) :
    (weightShell ι F k).card = (Fintype.card ι).choose k * (Fintype.card F - 1) ^ k := by
  rw [weightShell_def, card_hammingSphere, hammingSphereVolume_def]

/-- The weight-`0` shell consists solely of the zero word. -/
@[simp]
theorem weightShell_zero : weightShell ι F 0 = {0} := by
  rw [weightShell_def, hammingSphere_zero]

/-- Any weight shell of weight strictly exceeding `Fintype.card ι` is empty. -/
theorem weightShell_eq_empty_of_lt {k : ℕ} (hk : Fintype.card ι < k) :
    weightShell ι F k = ∅ :=
  hammingSphere_eq_empty_of_lt (0 : ι → F) hk

/-- Weight shells of distinct weights are pairwise disjoint. -/
theorem pairwiseDisjoint_weightShell (s : Set ℕ) :
    s.PairwiseDisjoint (weightShell ι F) :=
  pairwiseDisjoint_hammingSphere (0 : ι → F) s

/-- The Hamming weight tail shell of words in `ι → F` with Hamming weight at least `k`. -/
noncomputable def weightAtLeastShell (k : ℕ) : Finset (ι → F) := by
  classical exact Finset.univ.filter fun x : ι → F ↦ k ≤ hammingNorm x

/-- Definitional expansion of `TauCeti.weightAtLeastShell`. -/
theorem weightAtLeastShell_def [DecidableEq ι] (k : ℕ) :
    weightAtLeastShell ι F k = Finset.univ.filter fun x : ι → F ↦ k ≤ hammingNorm x := by
  ext x
  unfold weightAtLeastShell
  simp

/-- Membership characterization of `TauCeti.weightAtLeastShell`. -/
@[simp, grind =]
theorem mem_weightAtLeastShell {x : ι → F} {k : ℕ} :
    x ∈ weightAtLeastShell ι F k ↔ k ≤ hammingNorm x := by
  classical
  rw [weightAtLeastShell_def]
  simp

/-- Decomposition of `weightAtLeastShell ι F k` as the disjoint union of weight shells from `k` to
`Fintype.card ι`. -/
theorem weightAtLeastShell_eq_biUnion (k : ℕ) :
    weightAtLeastShell ι F k =
      (Finset.Icc k (Fintype.card ι)).biUnion (weightShell ι F) := by
  ext x
  simp only [mem_weightAtLeastShell, Finset.mem_biUnion, Finset.mem_Icc, mem_weightShell]
  constructor
  · intro hk
    exact ⟨hammingNorm x, ⟨hk, hammingNorm_le_card_fintype⟩, rfl⟩
  · rintro ⟨j, ⟨hkj, _⟩, rfl⟩
    exact hkj

/-- Exact cardinality of `weightAtLeastShell ι F k`. -/
theorem card_weightAtLeastShell (k : ℕ) :
    (weightAtLeastShell ι F k).card =
      ∑ j ∈ Finset.Icc k (Fintype.card ι),
        (Fintype.card ι).choose j * (Fintype.card F - 1) ^ j := by
  rw [weightAtLeastShell_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_weightShell ι F _)]
  exact Finset.sum_congr rfl fun j _ ↦ card_weightShell ι F j

/-- The zero-count shell of words in `ι → F` having exactly `k` zero coordinates. -/
noncomputable def zeroCountShell (k : ℕ) : Finset (ι → F) := by
  classical
  exact Finset.univ.filter fun x : ι → F ↦ (Finset.univ.filter fun i ↦ x i = 0).card = k

/-- Definitional expansion of `TauCeti.zeroCountShell`. -/
theorem zeroCountShell_def [DecidableEq ι] (k : ℕ) :
    zeroCountShell ι F k =
      Finset.univ.filter fun x : ι → F ↦ (Finset.univ.filter fun i ↦ x i = 0).card = k := by
  ext x
  unfold zeroCountShell
  simp

/-- Membership characterization of `TauCeti.zeroCountShell`. -/
@[simp, grind =]
theorem mem_zeroCountShell {x : ι → F} {k : ℕ} :
    x ∈ zeroCountShell ι F k ↔ (Finset.univ.filter fun i ↦ x i = 0).card = k := by
  classical
  rw [zeroCountShell_def]
  simp

/-- Having exactly `k` zero coordinates (with `k ≤ Fintype.card ι`) is equivalent to having exact
Hamming weight `Fintype.card ι - k`. -/
theorem zeroCountShell_eq_weightShell {k : ℕ} (hk : k ≤ Fintype.card ι) :
    zeroCountShell ι F k = weightShell ι F (Fintype.card ι - k) := by
  ext x
  rw [mem_zeroCountShell, mem_weightShell]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ x i = 0)
  rw [Finset.card_univ] at hpart
  have hnorm : hammingNorm x = (Finset.univ.filter fun i ↦ ¬ x i = 0).card := rfl
  omega

/-- Exact cardinality of the `k`-zero shell when `k ≤ Fintype.card ι`. -/
theorem card_zeroCountShell {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (zeroCountShell ι F k).card =
      (Fintype.card ι).choose k * (Fintype.card F - 1) ^ (Fintype.card ι - k) := by
  rw [zeroCountShell_eq_weightShell ι F hk, card_weightShell, Nat.choose_symm hk]

end WeightShells

/-! ### Orthogonal weight shells and nowhere-zero dot-product fibers -/

section OrthogonalFibers

variable {ι κ F : Type*} [Fintype ι] [Fintype F] [Semiring F] [DecidableEq F]

/-- The orthogonal weight shell of words `x : ι → F` of exact Hamming weight `k` satisfying
`x ⬝ᵥ v = 0`. -/
noncomputable def weightOrthShell (v : ι → F) (k : ℕ) : Finset (ι → F) :=
  (weightShell ι F k).filter fun x ↦ dotProduct x v = 0

/-- Definitional expansion of `TauCeti.weightOrthShell`. -/
theorem weightOrthShell_def (v : ι → F) (k : ℕ) :
    weightOrthShell v k = (weightShell ι F k).filter fun x ↦ dotProduct x v = 0 := by
  rfl

/-- Membership characterization of `TauCeti.weightOrthShell`. -/
@[simp, grind =]
theorem mem_weightOrthShell {v x : ι → F} {k : ℕ} :
    x ∈ weightOrthShell v k ↔ hammingNorm x = k ∧ dotProduct x v = 0 := by
  simp [weightOrthShell_def]

/-- Orthogonal weight shell cardinality is invariant under coordinate reindexing. -/
theorem card_weightOrthShell_comp_equiv [Fintype κ] (e : κ ≃ ι) (v : ι → F) (k : ℕ) :
    (weightOrthShell (v ∘ e) k).card = (weightOrthShell v k).card := by
  refine Finset.card_bij (fun x _ ↦ x ∘ e.symm) ?_ ?_ ?_
  · intro x hx
    rw [mem_weightOrthShell] at hx ⊢
    refine ⟨?_, ?_⟩
    · simpa [Equiv.hammingNorm_comp] using hx.1
    · have hdot : dotProduct (x ∘ e.symm) v = dotProduct x (v ∘ e) := by
        simpa [dotProduct, Function.comp] using
          (Equiv.sum_comp e (fun i ↦ x (e.symm i) * v i)).symm
      rw [hdot, hx.2]
  · intro x₁ _ x₂ _ h
    ext j
    have hj := congrFun h (e j)
    simpa using hj
  · intro y hy
    refine ⟨y ∘ e, ?_, by ext i; simp⟩
    rw [mem_weightOrthShell] at hy ⊢
    refine ⟨?_, ?_⟩
    · simpa [Equiv.hammingNorm_comp] using hy.1
    · have hdot : dotProduct (y ∘ e) (v ∘ e) = dotProduct y v := by
        simpa [dotProduct, Function.comp] using Equiv.sum_comp e (fun i ↦ y i * v i)
      rw [hdot, hy.2]

/-- The fiber of nowhere-zero words `x : ι → F` satisfying `x ⬝ᵥ u = β`. -/
noncomputable def nowhereZeroDotFiber (u : ι → F) (β : F) : Finset (ι → F) := by
  classical exact Finset.univ.filter fun x ↦ (∀ i, x i ≠ 0) ∧ dotProduct x u = β

/-- Definitional expansion of `TauCeti.nowhereZeroDotFiber`. -/
theorem nowhereZeroDotFiber_def [DecidableEq ι] (u : ι → F) (β : F) :
    nowhereZeroDotFiber u β =
      Finset.univ.filter fun x ↦ (∀ i, x i ≠ 0) ∧ dotProduct x u = β := by
  ext x
  unfold nowhereZeroDotFiber
  simp

/-- Membership characterization of `TauCeti.nowhereZeroDotFiber`. -/
@[simp, grind =]
theorem mem_nowhereZeroDotFiber {u x : ι → F} {β : F} :
    x ∈ nowhereZeroDotFiber u β ↔ (∀ i, x i ≠ 0) ∧ dotProduct x u = β := by
  classical
  rw [nowhereZeroDotFiber_def]
  simp

/-- At full weight `k = Fintype.card ι`, `weightOrthShell u (Fintype.card ι)` coincides with
`nowhereZeroDotFiber u 0`. -/
theorem weightOrthShell_card_eq_nowhereZeroDotFiber (u : ι → F) :
    weightOrthShell u (Fintype.card ι) = nowhereZeroDotFiber u 0 := by
  ext x
  rw [mem_weightOrthShell, mem_nowhereZeroDotFiber]
  have hiff : hammingNorm x = Fintype.card ι ↔ ∀ i, x i ≠ 0 := by
    have hcard : hammingNorm x = (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card := rfl
    rw [hcard, ← Finset.card_univ, Finset.card_filter_eq_iff]
    simp
  rw [hiff]

/-- Nowhere-zero dot-product fiber cardinality is invariant under coordinate reindexing. -/
theorem card_nowhereZeroDotFiber_comp_equiv [Fintype κ] (e : κ ≃ ι) (u : ι → F) (β : F) :
    (nowhereZeroDotFiber (u ∘ e) β).card = (nowhereZeroDotFiber u β).card := by
  refine Finset.card_bij (fun x _ ↦ x ∘ e.symm) ?_ ?_ ?_
  · intro x hx
    rw [mem_nowhereZeroDotFiber] at hx ⊢
    refine ⟨fun i ↦ hx.1 (e.symm i), ?_⟩
    have hdot : dotProduct (x ∘ e.symm) u = dotProduct x (u ∘ e) := by
      simpa [dotProduct, Function.comp] using
        (Equiv.sum_comp e (fun i ↦ x (e.symm i) * u i)).symm
    rw [hdot, hx.2]
  · intro x₁ _ x₂ _ h
    ext j
    have hj := congrFun h (e j)
    simpa using hj
  · intro y hy
    refine ⟨y ∘ e, ?_, by ext i; simp⟩
    rw [mem_nowhereZeroDotFiber] at hy ⊢
    refine ⟨fun j ↦ hy.1 (e j), ?_⟩
    have hdot : dotProduct (y ∘ e) (u ∘ e) = dotProduct y u := by
      simpa [dotProduct, Function.comp] using Equiv.sum_comp e (fun i ↦ y i * u i)
    rw [hdot, hy.2]

end OrthogonalFibers

section FieldFibers

variable {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field, all nonzero fibers `nowhereZeroDotFiber u β` (`β ≠ 0`) have the same
cardinality as `nowhereZeroDotFiber u 1`. -/
theorem card_nowhereZeroDotFiber_eq_one (u : ι → F) {β : F} (hβ : β ≠ 0) :
    (nowhereZeroDotFiber u β).card = (nowhereZeroDotFiber u 1).card := by
  refine Finset.card_bij (fun x _ ↦ β⁻¹ • x) ?_ ?_ ?_
  · intro x hx
    rw [mem_nowhereZeroDotFiber] at hx ⊢
    refine ⟨fun i ↦ mul_ne_zero (inv_ne_zero hβ) (hx.1 i), ?_⟩
    rw [smul_dotProduct, hx.2, smul_eq_mul, inv_mul_cancel₀ hβ]
  · intro x₁ _ x₂ _ h
    simpa [smul_smul, mul_inv_cancel₀ hβ] using congrArg (β • ·) h
  · intro y hy
    refine ⟨β • y, ?_, by simp [smul_smul, inv_mul_cancel₀ hβ]⟩
    rw [mem_nowhereZeroDotFiber] at hy ⊢
    refine ⟨fun i ↦ mul_ne_zero hβ (hy.1 i), ?_⟩
    rw [smul_dotProduct, hy.2, smul_eq_mul, mul_one]

/-- Total partition identity for nowhere-zero vectors in `ι → F` across the zero fiber and the
`Fintype.card F - 1` equal nonzero fibers. -/
theorem card_nowhereZeroDotFiber_zero_add_mul_card_ne_zero (u : ι → F) {β : F} (hβ : β ≠ 0) :
    (nowhereZeroDotFiber u 0).card + (Fintype.card F - 1) * (nowhereZeroDotFiber u β).card =
      (Fintype.card F - 1) ^ Fintype.card ι := by
  classical
  let NZ : Finset (ι → F) := Fintype.piFinset fun _ : ι ↦ Finset.univ.erase (0 : F)
  have hNZ_card : NZ.card = (Fintype.card F - 1) ^ Fintype.card ι := by
    simp [NZ, Fintype.card_piFinset]
  have hpart : NZ = Finset.univ.biUnion fun γ : F ↦ nowhereZeroDotFiber u γ := by
    ext x
    simp only [NZ, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_biUnion, mem_nowhereZeroDotFiber, true_and]
    exact ⟨fun hx ↦ ⟨dotProduct x u, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj : (Set.univ : Set F).PairwiseDisjoint fun γ ↦ nowhereZeroDotFiber u γ := by
    intro γ₁ _ γ₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [mem_nowhereZeroDotFiber] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hsum : ∑ γ : F, (nowhereZeroDotFiber u γ).card = (Fintype.card F - 1) ^ Fintype.card ι := by
    rw [← hNZ_card, hpart, Finset.card_biUnion (fun a _ b _ hab ↦ hdisj trivial trivial hab)]
  rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  congr 1
  have hconst : ∀ γ ∈ Finset.univ.erase (0 : F),
      (nowhereZeroDotFiber u γ).card = (nowhereZeroDotFiber u β).card := by
    intro γ hγ
    have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
    rw [card_nowhereZeroDotFiber_eq_one u hγ0, card_nowhereZeroDotFiber_eq_one u hβ]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]

/-- **One-step recurrence for nowhere-zero orthogonal fibers**: if `u : Fin (n + 1) → F` satisfies
`u 0 ≠ 0`, then `|fiber(u, 0)| + |fiber(u ∘ Fin.succ, 0)| = (|F| - 1)^n`. -/
theorem card_nowhereZeroDotFiber_fin_succ {n : ℕ} (u : Fin (n + 1) → F) (hu0 : u 0 ≠ 0) :
    (nowhereZeroDotFiber u 0).card + (nowhereZeroDotFiber (u ∘ Fin.succ) 0).card =
      (Fintype.card F - 1) ^ n := by
  classical
  let NZ : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n ↦ Finset.univ.erase (0 : F)
  let NZ_ne : Finset (Fin n → F) := NZ.filter fun y ↦ dotProduct y (u ∘ Fin.succ) ≠ 0
  have hNZ_card : NZ.card = (Fintype.card F - 1) ^ n := by
    simp [NZ, Fintype.card_piFinset]
  have hNZ_zero : NZ.filter (fun y ↦ dotProduct y (u ∘ Fin.succ) = 0) =
      nowhereZeroDotFiber (u ∘ Fin.succ) 0 := by
    ext y
    simp [NZ, Fintype.mem_piFinset]
  have hbij : (nowhereZeroDotFiber u 0).card = NZ_ne.card := by
    refine Finset.card_bij (fun x _ ↦ x ∘ Fin.succ) ?_ ?_ ?_
    · intro x hx
      rw [mem_nowhereZeroDotFiber] at hx
      have hsplit : x 0 * u 0 + dotProduct (x ∘ Fin.succ) (u ∘ Fin.succ) = 0 := by
        simpa [dotProduct, Fin.sum_univ_succ, Function.comp] using hx.2
      have hne : dotProduct (x ∘ Fin.succ) (u ∘ Fin.succ) ≠ 0 := by
        intro hzero
        rw [hzero, add_zero] at hsplit
        exact mul_ne_zero (hx.1 0) hu0 hsplit
      simp only [NZ_ne, Finset.mem_filter, NZ, Fintype.mem_piFinset, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun i ↦ hx.1 i.succ, hne⟩
    · intro x₁ hx₁ x₂ hx₂ htail
      rw [mem_nowhereZeroDotFiber] at hx₁ hx₂
      have h1 : x₁ 0 * u 0 + dotProduct (x₁ ∘ Fin.succ) (u ∘ Fin.succ) = 0 := by
        simpa [dotProduct, Fin.sum_univ_succ, Function.comp] using hx₁.2
      have h2 : x₂ 0 * u 0 + dotProduct (x₂ ∘ Fin.succ) (u ∘ Fin.succ) = 0 := by
        simpa [dotProduct, Fin.sum_univ_succ, Function.comp] using hx₂.2
      rw [htail] at h1
      have h0 : x₁ 0 = x₂ 0 := mul_right_cancel₀ hu0 (add_right_cancel (h1.trans h2.symm))
      ext i
      refine Fin.cases h0 (fun j ↦ congrFun htail j) i
    · intro y hy
      simp only [NZ_ne, Finset.mem_filter, NZ, Fintype.mem_piFinset, Finset.mem_erase,
        Finset.mem_univ, and_true] at hy
      let a : F := -(dotProduct y (u ∘ Fin.succ)) * (u 0)⁻¹
      have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy.2) (inv_ne_zero hu0)
      refine ⟨Fin.cons a y, ?_, by ext j; simp⟩
      rw [mem_nowhereZeroDotFiber]
      refine ⟨fun i ↦ Fin.cases ha (fun j ↦ hy.1 j) i, ?_⟩
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hmul : a * u 0 = -dotProduct y (u ∘ Fin.succ) := by
        simp [a, mul_assoc, inv_mul_cancel₀ hu0]
      rw [hmul]
      simp [dotProduct, Function.comp]
  have hpart := Finset.card_filter_add_card_filter_not (s := NZ)
    (fun y ↦ dotProduct y (u ∘ Fin.succ) = 0)
  rw [hNZ_zero, hNZ_card] at hpart
  have hne_eq : NZ.filter (fun y ↦ ¬ dotProduct y (u ∘ Fin.succ) = 0) = NZ_ne := rfl
  rw [hne_eq] at hpart
  omega

private lemma int_card_nowhereZeroDotFiber_zero_fin {n : ℕ} (u : Fin n → F) (hu : ∀ i, u i ≠ 0) :
    (Fintype.card F : ℤ) * (nowhereZeroDotFiber u 0).card =
      ((Fintype.card F : ℤ) - 1) ^ n + (-1) ^ n * ((Fintype.card F : ℤ) - 1) := by
  induction n with
  | zero =>
    have hcard : (nowhereZeroDotFiber u 0).card = 1 := by
      have huniv : nowhereZeroDotFiber u 0 = {Fin.elim0} := by
        ext x
        simp only [mem_nowhereZeroDotFiber, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨fun i ↦ i.elim0, by simp [dotProduct]⟩⟩
      rw [huniv, Finset.card_singleton]
    rw [hcard]
    ring
  | succ n ih =>
    have hrec := card_nowhereZeroDotFiber_fin_succ u (hu 0)
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have hrec_int : ((nowhereZeroDotFiber u 0).card : ℤ) +
        ((nowhereZeroDotFiber (u ∘ Fin.succ) 0).card : ℤ) =
        ((Fintype.card F : ℤ) - 1) ^ n := by
      have hcast := congrArg (Nat.cast (R := ℤ)) hrec
      simpa [Nat.cast_sub hq] using hcast
    have hih := ih (u ∘ Fin.succ) (fun i ↦ hu i.succ)
    linear_combination (Fintype.card F : ℤ) * hrec_int - hih

/-- **Closed-form count of the zero nowhere-zero orthogonal fiber**: over a finite field `F`, for
any nowhere-zero vector `u : ι → F`,
`q * |nowhereZeroDotFiber u 0| = (q - 1)^n + (-1)^n * (q - 1)`. -/
theorem int_card_nowhereZeroDotFiber_zero (u : ι → F) (hu : ∀ i, u i ≠ 0) :
    (Fintype.card F : ℤ) * (nowhereZeroDotFiber u 0).card =
      ((Fintype.card F : ℤ) - 1) ^ Fintype.card ι +
        (-1) ^ Fintype.card ι * ((Fintype.card F : ℤ) - 1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← card_nowhereZeroDotFiber_comp_equiv e u 0]
  exact int_card_nowhereZeroDotFiber_zero_fin (u ∘ e) (fun i ↦ hu (e i))

/-- **Closed-form count of nonzero nowhere-zero dot-product fibers**: over a finite field `F`, for
any nowhere-zero vector `u : ι → F` and any `β ≠ 0`,
`q * |nowhereZeroDotFiber u β| = (q - 1)^n + (-1)^(n + 1)`. -/
theorem int_card_nowhereZeroDotFiber_ne_zero (u : ι → F) (hu : ∀ i, u i ≠ 0)
    {β : F} (hβ : β ≠ 0) :
    (Fintype.card F : ℤ) * (nowhereZeroDotFiber u β).card =
      ((Fintype.card F : ℤ) - 1) ^ Fintype.card ι + (-1) ^ (Fintype.card ι + 1) := by
  have hpart := card_nowhereZeroDotFiber_zero_add_mul_card_ne_zero u hβ
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpart_int : ((nowhereZeroDotFiber u 0).card : ℤ) +
      ((Fintype.card F : ℤ) - 1) * ((nowhereZeroDotFiber u β).card : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ Fintype.card ι := by
    have hcast := congrArg (Nat.cast (R := ℤ)) hpart
    simpa [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)] using hcast
  have hzero := int_card_nowhereZeroDotFiber_zero u hu
  have hmul : ((Fintype.card F : ℤ) - 1) *
      ((Fintype.card F : ℤ) * (nowhereZeroDotFiber u β).card) =
      ((Fintype.card F : ℤ) - 1) *
        (((Fintype.card F : ℤ) - 1) ^ Fintype.card ι + (-1) ^ (Fintype.card ι + 1)) := by
    linear_combination (Fintype.card F : ℤ) * hpart_int - hzero
  have hq_ne : (Fintype.card F : ℤ) - 1 ≠ 0 := by omega
  exact mul_left_cancel₀ hq_ne hmul

end FieldFibers

/-! ### Non-vacuity witnesses on `Fin 3 → ZMod 3` -/

/-- Concrete shell cardinality witnesses on `Fin 3 → ZMod 3`: the weight-`2` shell and `1`-zero
shell both have size `12`, while the weight-`≥ 2` shell has size `20`. -/
theorem weightShell_witness_fin_three_zmod_three :
    (weightShell (Fin 3) (ZMod 3) 2).card = 12 ∧
      (zeroCountShell (Fin 3) (ZMod 3) 1).card = 12 ∧
      (weightAtLeastShell (Fin 3) (ZMod 3) 2).card = 20 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [card_weightShell]
  · simp [card_zeroCountShell]
  · rw [card_weightAtLeastShell]
    decide

/-- Concrete nowhere-zero dot-product fiber witnesses on `Fin 3 → ZMod 3` for the all-ones vector
`u = (1, 1, 1)`: the zero fiber has size `2` (`(1,1,1)` and `(2,2,2)`), and the `1`-fiber has size
`3`. -/
theorem nowhereZeroDotFiber_witness_fin_three_zmod_three :
    (nowhereZeroDotFiber (fun _ : Fin 3 ↦ (1 : ZMod 3)) 0).card = 2 ∧
      (nowhereZeroDotFiber (fun _ : Fin 3 ↦ (1 : ZMod 3)) 1).card = 3 := by
  have h0 := int_card_nowhereZeroDotFiber_zero (fun _ : Fin 3 ↦ (1 : ZMod 3)) (fun _ ↦ by decide)
  have h1 := int_card_nowhereZeroDotFiber_ne_zero (fun _ : Fin 3 ↦ (1 : ZMod 3))
    (fun _ ↦ by decide) (β := (1 : ZMod 3)) (by decide)
  simp only [Fintype.card_fin, ZMod.card] at h0 h1
  norm_num at h0 h1
  omega

end TauCeti
