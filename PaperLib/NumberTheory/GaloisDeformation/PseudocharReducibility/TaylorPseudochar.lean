/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Taylor–Rouquier Pseudocharacters, Determinant Reconstruction, and Newton Identities

This module develops the algebraic theory of `d`-dimensional Taylor–Rouquier pseudocharacters over
arbitrary commutative rings, determinant reconstruction in dimension `2`, Newton characteristic
polynomial identities in dimension `3`, and stability under base change, pullback, character
twists, and character sums, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Taylor's alternating `n`-form (`taylorForm`)**: permutation cycle-product form
   `S_n(T; g) = ∑_{σ ∈ S_n} sgn(σ) · ∏_{c ∈ Cycles(σ)} T(∏_{i ∈ c} g_i)` via canonical cycle
   minima on `Fin n`, with general recursion `taylorForm_succ`, upward stability, and closed
   formulas for `n = 1, 2, 3, 4`.
2. **`d`-dimensional Taylor pseudocharacters (`TaylorPseudochar G A d`)**: central functions
   `T : G → A` with `T(1) = d` and `S_{d+1}(T) = 0`, and unconditional proof in every dimension `d`
   that the trace of any `d × d` matrix representation is a `d`-dimensional pseudocharacter.
3. **Functoriality and character sums**: base change `T.map f`, pullback `T.comp φ`, character
   twisting `T.twist χ`, and character sums `ofChar`, `ofTwoChars`, `ofThreeChars`, `addCharTwo`.
4. **Dimension `2` determinant reconstruction**: denominator-free multiplicativity
   `2 * (T(gh)^2 - T((gh)^2)) = (T(g)^2 - T(g^2)) * (T(h)^2 - T(h^2))` from `S_3(T) = 0`,
   multiplicative `detTwo : G →* A` when `[Invertible (2 : A)]`, `2D` Cayley–Hamilton, and exact
   match with `Matrix.det` and `Matrix.charpoly`.
5. **Dimension `3` Newton identities**: cleared and inverted (`Invertible (2 : A)`,
   `Invertible (3 : A)`, i.e., `6` invertible) coefficients `(e₁, e₂, e₃)` and `charpolyThree`,
   `3D` Cayley–Hamilton from `S_4 = 0`, exact match with `Matrix.charpoly` and `Matrix.det`.
6. **Closed concrete realizations and sharp counterexamples**: `GL_2(ℚ)`, `SL_2(ℤ)`, `3 × 3`
   upper-triangular `GL_3(ℚ)`, and `S_3` permutation reps, plus dimension, centrality, and `S_3`
   counterexamples.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281–332, DOI 10.1215/S0012-7094-91-06312-X.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*,
  J. Algebra **180** (1996), no. 2, 571–586, DOI 10.1006/jabr.1996.0083.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, in *Automorphic Forms and Galois Representations*,
  Vol. 1, LMS Lecture Note Ser. **414**, Cambridge Univ. Press (2014), 221–285,
  DOI 10.1017/CBO9781107446335.008.
-/

public section

open scoped BigOperators
open Polynomial

namespace PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility

/-! ### 1. Permutation Cycles and Taylor's Alternating `n`-Form -/

section TaylorFormCore

variable {G A : Type*} [Monoid G] [CommRing A]

/-- The orbit finset of `i : Fin n` under `σ : Equiv.Perm (Fin n)`. -/
@[expose] def orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ σ.SameCycle i j)
/-- The set of canonical cycle minima of `σ : Equiv.Perm (Fin n)`. -/
@[expose] def cycleMins {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ ∀ j : Fin n, σ.SameCycle i j → i ≤ j)
/-- The length of the cycle of `σ : Equiv.Perm (Fin n)` containing `i`. -/
@[expose] def cycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (orbitFinset σ i).card
/-- Ordered product of `g ((σ ^ k) i)` for `k = 0, ..., cycleLen σ i - 1`. -/
@[expose] def cycleWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (g : Fin n → G) : G :=
  ((List.range (cycleLen σ i)).map (fun k ↦ g ((σ ^ k) i))).prod
/-- Cycle product `∏_{i ∈ cycleMins σ} T (cycleWord σ i g)` associated to `σ`. -/
@[expose] def cycleProd (T : G → A) {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → G) : A :=
  ∏ i ∈ cycleMins σ, T (cycleWord σ i g)
/-- **Taylor's alternating `n`-form**:
`S_n(T; g) = ∑_{σ : Perm (Fin n)} (sign σ : ℤ) • cycleProd T σ g`. -/
@[expose] def taylorForm (n : ℕ) (T : G → A) (g : Fin n → G) : A :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • cycleProd T σ g

private theorem mem_orbitFinset_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ orbitFinset σ i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ i⟩

private theorem cycleLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : 0 < cycleLen σ i :=
  Finset.card_pos.mpr ⟨i, mem_orbitFinset_self σ i⟩

private theorem cycleLen_eq_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : σ.SameCycle i j) : cycleLen σ i = cycleLen σ j := by
  have heq : orbitFinset σ i = orbitFinset σ j := by
    ext x; simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ h.symm.trans hx, fun hx ↦ h.trans hx⟩
  simp [cycleLen, heq]

private theorem exists_cycleMin_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃! m ∈ cycleMins σ, σ.SameCycle m i := by
  have hne : (orbitFinset σ i).Nonempty := ⟨i, mem_orbitFinset_self σ i⟩
  have hsm : σ.SameCycle i ((orbitFinset σ i).min' hne) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  refine ⟨(orbitFinset σ i).min' hne,
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦
      Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm.trans hj⟩)⟩, hsm.symm⟩,
    fun m' ⟨hm'_min, hm'_orb⟩ ↦
      le_antisymm ((Finset.mem_filter.mp hm'_min).2 _ (hm'_orb.trans hsm))
        (Finset.min'_le _ m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'_orb.symm⟩))⟩

private theorem pow_cycleLen_eq_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (σ ^ cycleLen σ i) i = i ∧
      ∀ a b : ℕ, a < cycleLen σ i → b < cycleLen σ i → (σ ^ a) i = (σ ^ b) i → a = b := by
  have hex : ∃ k : ℕ, 0 < k ∧ (σ ^ k) i = i :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  classical
  let L := Nat.find hex
  have hL_pos : 0 < L := (Nat.find_spec hex).1
  have hL_eq : (σ ^ L) i = i := (Nat.find_spec hex).2
  have hinj : ∀ a b : ℕ, a < L → b < L → (σ ^ a) i = (σ ^ b) i → a = b := by
    intro a b ha hb heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hex (show b - a < L by omega) ⟨by omega, (σ ^ a).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ← heq]⟩
    · exact Nat.find_min hex (show a - b < L by omega) ⟨by omega, (σ ^ b).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), heq]⟩
  have hpm : ∀ q, (σ ^ (L * q)) i = i := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hL_eq, ih]
  have hcard : cycleLen σ i = L := by
    unfold cycleLen
    have himg : orbitFinset σ i = (Finset.range L).image (fun k ↦ (σ ^ k) i) := by
      ext j; simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_range]
      refine ⟨fun hj ↦ ?_, fun ⟨k, _, hk⟩ ↦ hk ▸ ⟨(k : ℤ), by simp⟩⟩
      obtain ⟨k, hk⟩ := hj.exists_nat_pow_eq
      refine ⟨k % L, Nat.mod_lt k hL_pos, ?_⟩
      rw [← hk]; conv_rhs => rw [show k = k % L + L * (k / L) by linarith [Nat.div_add_mod k L]]
      rw [pow_add, Equiv.Perm.mul_apply, hpm]
    rw [himg, Finset.card_image_of_injOn
      (fun a ha b hb ↦ hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)),
      Finset.card_range]
  exact hcard.symm ▸ ⟨hL_eq, hinj⟩

private theorem pow_mod_cycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    (σ ^ (k % cycleLen σ i)) i = (σ ^ k) i := by
  have hper := (pow_cycleLen_eq_self σ i).1
  have hpm : ∀ q, (σ ^ (cycleLen σ i * q)) i = i := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  conv_rhs => rw [show k = k % cycleLen σ i + cycleLen σ i * (k / cycleLen σ i) by
    linarith [Nat.div_add_mod k (cycleLen σ i)]]
  rw [pow_add, Equiv.Perm.mul_apply, hpm]

private theorem cycleWord_apply_eq_of_comm {α : Type*} {T : G → α}
    (hcomm : ∀ x y, T (x * y) = T (y * x)) {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (g : Fin n → G) : T (cycleWord σ (σ i) g) = T (cycleWord σ i g) := by
  have hlen : cycleLen σ (σ i) = cycleLen σ i :=
    cycleLen_eq_of_sameCycle σ (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (cycleLen_pos σ i))
  have h1 : (List.range (k + 1)).map (fun r ↦ g ((σ ^ r) i)) =
      g i :: (List.range k).map (fun r ↦ g ((σ ^ (r + 1)) i)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  have h2 : (List.range (k + 1)).map (fun r ↦ g ((σ ^ r) (σ i))) =
      (List.range k).map (fun r ↦ g ((σ ^ (r + 1)) i)) ++ [g i] := by
    rw [List.range_succ, List.map_append, List.map_singleton,
      List.map_congr_left (g := fun r ↦ g ((σ ^ (r + 1)) i)) fun r _ ↦ by
        rw [← Equiv.Perm.mul_apply, ← pow_succ],
      show (σ ^ k) (σ i) = i by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, show k + 1 = cycleLen σ i from hk.symm,
          (pow_cycleLen_eq_self σ i).1]]
  unfold cycleWord
  rw [hlen, hk, h1, h2, List.prod_cons, List.prod_append, List.prod_singleton, hcomm]

private theorem cycleWord_eq_of_sameCycle {α : Type*} {T : G → α}
    (hcomm : ∀ x y, T (x * y) = T (y * x)) {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : σ.SameCycle i j) (g : Fin n → G) : T (cycleWord σ i g) = T (cycleWord σ j g) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, cycleWord_apply_eq_of_comm hcomm]; exact ih

/-- For `n = 0`, `taylorForm 0 T g = 1`. -/
@[simp] theorem taylorForm_zero (T : G → A) (g : Fin 0 → G) : taylorForm 0 T g = 1 := by
  unfold taylorForm cycleProd cycleMins; simp

/-- For `n = 1`, `taylorForm 1 T g = T (g 0)`. -/
@[simp] theorem taylorForm_one (T : G → A) (g : Fin 1 → G) : taylorForm 1 T g = T (g 0) := by
  unfold taylorForm
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · have hmins : cycleMins (1 : Equiv.Perm (Fin 1)) = {0} := by decide
    have hlen : cycleLen (1 : Equiv.Perm (Fin 1)) 0 = 1 := by decide
    unfold cycleProd cycleWord; rw [hmins, Finset.prod_singleton, hlen]; simp
  · intro σ _ hne; exact absurd (Subsingleton.elim σ 1) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem decomposeFin_zero_pow {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℕ) :
    ((Equiv.Perm.decomposeFin.symm (0, e) ^ k) 0 = 0) ∧
      ∀ x : Fin n, (Equiv.Perm.decomposeFin.symm (0, e) ^ k) x.succ = ((e ^ k) x).succ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨by rw [pow_succ', Equiv.Perm.mul_apply, ih.1, Equiv.Perm.decomposeFin_symm_apply_zero],
      fun x ↦ by
        rw [pow_succ', Equiv.Perm.mul_apply, ih.2, Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_self, Equiv.refl_apply, pow_succ', Equiv.Perm.mul_apply]⟩

private theorem cycleLen_succ_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (e : Equiv.Perm (Fin n)) (x : Fin n)
    (hsame : ∀ j : Fin (n + 1), σ.SameCycle x.succ j ↔ ∃ y : Fin n, j = y.succ ∧ e.SameCycle x y) :
    cycleLen σ x.succ = cycleLen e x := by
  have : orbitFinset σ x.succ = (orbitFinset e x).map (Fin.succEmb n) := by
    ext j; simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change σ.SameCycle x.succ j ↔ ∃ a, e.SameCycle x a ∧ a.succ = j
    rw [hsame]; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, h, hy.symm⟩, fun ⟨y, h, hy⟩ ↦ ⟨y, hy.symm, h⟩⟩
  simp [cycleLen, this]

private theorem cycleProd_decomposeFin_zero (T : G → A) {n : ℕ} (e : Equiv.Perm (Fin n))
    (g : Fin (n + 1) → G) :
    cycleProd T (Equiv.Perm.decomposeFin.symm (0, e)) g =
      T (g 0) * cycleProd T e (g ∘ Fin.succ) := by
  let σ := Equiv.Perm.decomposeFin.symm (0, e)
  have hsame0 : ∀ j : Fin (n + 1), σ.SameCycle 0 j ↔ j = 0 := fun j ↦
    ⟨fun h ↦ by obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; rw [(decomposeFin_zero_pow e k).1] at hk
                exact hk.symm,
      fun h ↦ h ▸ Equiv.Perm.SameCycle.refl σ 0⟩
  have hsameS : ∀ (x : Fin n) (j : Fin (n + 1)),
      σ.SameCycle x.succ j ↔ ∃ y : Fin n, j = y.succ ∧ e.SameCycle x y := fun x j ↦
    ⟨fun h ↦ by obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; rw [(decomposeFin_zero_pow e k).2] at hk
                exact ⟨(e ^ k) x, hk.symm, ⟨(k : ℤ), by simp⟩⟩,
      fun ⟨y, hy, h⟩ ↦ by subst hy; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
                          exact ⟨(k : ℤ), by rw [zpow_natCast, (decomposeFin_zero_pow e k).2, hk]⟩⟩
  have hmins : cycleMins σ = insert 0 ((cycleMins e).map (Fin.succEmb n)) := by
    ext j
    refine Fin.cases ?_ (fun x ↦ ?_) j
    · simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        true_or, iff_true]; exact fun y _ ↦ Fin.zero_le y
    · simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.succ_ne_zero, false_or, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
        Fin.succ_inj, exists_eq_right]
      exact ⟨fun h y hy ↦ Fin.succ_le_succ_iff.mp (h y.succ ((hsameS x y.succ).mpr ⟨y, rfl, hy⟩)),
        fun h y hy ↦ by obtain ⟨z, rfl, hz⟩ := (hsameS x y).mp hy
                        exact Fin.succ_le_succ_iff.mpr (h z hz)⟩
  have hlen0 : cycleLen σ 0 = 1 := by
    have : orbitFinset σ 0 = {0} := by ext j; simp [orbitFinset, hsame0]
    simp [cycleLen, this]
  unfold cycleProd; rw [hmins, Finset.prod_insert (by simp [Fin.succEmb]), Finset.prod_map]
  congr 1
  · unfold cycleWord; rw [hlen0]; simp
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    change T (cycleWord σ x.succ g) = T (cycleWord e x (g ∘ Fin.succ))
    unfold cycleWord; rw [cycleLen_succ_of_sameCycle σ e x (hsameS x)]
    congr 1; apply congrArg List.prod
    exact List.map_congr_left fun k _ ↦ by
      dsimp only [σ, Function.comp_def]; rw [(decomposeFin_zero_pow e k).2]

private theorem decomposeFin_succ_pow_zero {n : ℕ} (i : Fin n) (e : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, k < cycleLen e i →
      (Equiv.Perm.decomposeFin.symm (i.succ, e) ^ (k + 1)) 0 = ((e ^ k) i).succ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (e ^ (k + 1)) i ≠ i := fun heq ↦ by
      have := (pow_cycleLen_eq_self e i).2 (k + 1) 0 hk (cycleLen_pos e i) (by simpa using heq)
      omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk),
      Equiv.Perm.decomposeFin_symm_apply_succ,
      show e ((e ^ k) i) = (e ^ (k + 1)) i by rw [pow_succ', Equiv.Perm.mul_apply],
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hne)]

private theorem decomposeFin_succ_pow_other {n : ℕ} (i : Fin n) (e : Equiv.Perm (Fin n))
    {x : Fin n} (hx : ¬ e.SameCycle x i) (k : ℕ) :
    (Equiv.Perm.decomposeFin.symm (i.succ, e) ^ k) x.succ = ((e ^ k) x).succ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (e ^ (k + 1)) x ≠ i := fun heq ↦
      hx ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.decomposeFin_symm_apply_succ,
      show e ((e ^ k) x) = (e ^ (k + 1)) x by rw [pow_succ', Equiv.Perm.mul_apply],
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hne)]

private theorem cycleProd_decomposeFin_succ {T : G → A}
    (hcomm : ∀ x y, T (x * y) = T (y * x)) {n : ℕ} (i : Fin n) (e : Equiv.Perm (Fin n))
    (g : Fin (n + 1) → G) :
    cycleProd T (Equiv.Perm.decomposeFin.symm (i.succ, e)) g =
      cycleProd T e (Function.update (g ∘ Fin.succ) i (g 0 * g i.succ)) := by
  let σ := Equiv.Perm.decomposeFin.symm (i.succ, e)
  let g' : Fin n → G := Function.update (g ∘ Fin.succ) i (g 0 * g i.succ)
  have hpos_e : 0 < cycleLen e i := cycleLen_pos e i
  have hsame0 : ∀ j : Fin (n + 1),
      σ.SameCycle 0 j ↔ j = 0 ∨ ∃ y : Fin n, j = y.succ ∧ e.SameCycle i y := fun j ↦ by
    refine Fin.cases (by simp [Equiv.Perm.SameCycle.refl]) (fun y ↦ ?_) j
    simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_left']
    refine ⟨fun h ↦ by
      by_contra hny; obtain ⟨k, hk⟩ := h.symm.exists_nat_pow_eq
      rw [decomposeFin_succ_pow_other i e (fun hyi ↦ hny hyi.symm) k] at hk
      exact Fin.succ_ne_zero _ hk,
      fun h ↦ by
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨((k % cycleLen e i + 1 : ℕ) : ℤ), by
        rw [zpow_natCast, decomposeFin_succ_pow_zero i e _ (Nat.mod_lt k hpos_e),
          pow_mod_cycleLen, hk]⟩⟩
  have hsame_other : ∀ {x : Fin n}, ¬ e.SameCycle x i → ∀ j : Fin (n + 1),
      σ.SameCycle x.succ j ↔ ∃ y : Fin n, j = y.succ ∧ e.SameCycle x y := fun {x} hx j ↦
    ⟨fun h ↦ by
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [decomposeFin_succ_pow_other i e hx k] at hk
      exact ⟨(e ^ k) x, hk.symm, ⟨(k : ℤ), by simp⟩⟩,
      fun ⟨y, hy, h⟩ ↦ by
      subst hy; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by rw [zpow_natCast, decomposeFin_succ_pow_other i e hx k, hk]⟩⟩
  obtain ⟨m, ⟨hm_min, hm_orb⟩, hm_uniq⟩ := exists_cycleMin_sameCycle e i
  have hmins : cycleMins σ = insert 0 (((cycleMins e).erase m).map (Fin.succEmb n)) := by
    ext j
    refine Fin.cases ?_ (fun x ↦ ?_) j
    · simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        true_or, iff_true]; exact fun y _ ↦ Fin.zero_le y
    · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, Fin.succEmb,
        Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right, Finset.mem_erase]
      by_cases hxi : e.SameCycle x i
      · have h0x : σ.SameCycle x.succ 0 := ((hsame0 x.succ).mpr (Or.inr ⟨x, rfl, hxi.symm⟩)).symm
        exact ⟨fun hx ↦ absurd ((Finset.mem_filter.mp hx).2 0 h0x) (not_le_of_gt (Fin.succ_pos x)),
          fun ⟨hxm, hx_min⟩ ↦ absurd (hm_uniq x ⟨hx_min, hxi⟩) hxm⟩
      · exact ⟨fun hx ↦ ⟨fun hxm ↦ hxi (hxm ▸ hm_orb), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun y hy ↦ Fin.succ_le_succ_iff.mp ((Finset.mem_filter.mp hx).2 y.succ
              ((hsame_other hxi y.succ).mpr ⟨y, rfl, hy⟩))⟩⟩,
          fun ⟨_, hx_min⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ by
            obtain ⟨z, rfl, hz⟩ := (hsame_other hxi y).mp hy
            exact Fin.succ_le_succ_iff.mpr ((Finset.mem_filter.mp hx_min).2 z hz)⟩⟩
  have hlen0 : cycleLen σ 0 = cycleLen e i + 1 := by
    have horb : orbitFinset σ 0 = insert 0 ((orbitFinset e i).map (Fin.succEmb n)) := by
      ext j
      refine Fin.cases (by simp [orbitFinset, Equiv.Perm.SameCycle.refl]) (fun y ↦ ?_) j
      simp [orbitFinset, hsame0, Fin.succEmb]
    simp [cycleLen, horb, Fin.succEmb]
  have hword0 : T (cycleWord σ 0 g) = T (cycleWord e m g') := by
    rw [cycleWord_eq_of_sameCycle hcomm e hm_orb g']; congr 1; unfold cycleWord; rw [hlen0]
    obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos_e)
    have hL_range : (List.range (cycleLen e i + 1)).map (fun k ↦ g ((σ ^ k) 0)) =
        g 0 :: g i.succ :: (List.range L).map (fun r ↦ g (((e ^ (r + 1)) i).succ)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hL, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      have h0 : g ((σ ^ 0) 0) = g 0 := by simp
      have h1 : g ((σ ^ (0 + 1)) 0) = g i.succ := by
        dsimp only [σ]; rw [decomposeFin_succ_pow_zero i e 0 hpos_e]; simp
      dsimp only [Function.comp_def]; rw [h0, h1]; congr 2
      exact List.map_congr_left fun r hr ↦ by
        dsimp only [σ]
        rw [decomposeFin_succ_pow_zero i e (r + 1) (by have := List.mem_range.mp hr; omega)]
    have hR_range : (List.range (cycleLen e i)).map (fun k ↦ g' ((e ^ k) i)) =
        (g 0 * g i.succ) :: (List.range L).map (fun r ↦ g (((e ^ (r + 1)) i).succ)) := by
      rw [hL, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, g', Function.update_self, Function.comp_def]
      congr 1
      refine List.map_congr_left fun r hr ↦ ?_
      have hne : (e ^ (r + 1)) i ≠ i := fun heq ↦ by
        have := (pow_cycleLen_eq_self e i).2 (r + 1) 0 (by have := List.mem_range.mp hr; omega)
          hpos_e (by simpa using heq)
        omega
      rw [Function.update_of_ne hne]
    rw [hL_range, hR_range, List.prod_cons, List.prod_cons, List.prod_cons, mul_assoc]
  unfold cycleProd
  rw [hmins, Finset.prod_insert (by simp [Fin.succEmb]), Finset.prod_map,
    ← Finset.mul_prod_erase _ _ hm_min, hword0]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hxi : ¬ e.SameCycle x i := fun h ↦
    (Finset.mem_erase.mp hx).1 (hm_uniq x ⟨(Finset.mem_erase.mp hx).2, h⟩)
  change T (cycleWord σ x.succ g) = T (cycleWord e x g')
  unfold cycleWord; rw [cycleLen_succ_of_sameCycle σ e x (hsame_other hxi)]
  congr 1; apply congrArg List.prod
  refine List.map_congr_left fun k _ ↦ ?_
  have hne : (e ^ k) x ≠ i := fun heq ↦ hxi ⟨(k : ℤ), by rw [zpow_natCast]; exact heq⟩
  rw [decomposeFin_succ_pow_other i e hxi k]
  simp only [g', Function.update_of_ne hne, Function.comp_def]

/-- **General Taylor–Rouquier recursion for `taylorForm`**: for every `n : ℕ` and any central
function `T : G → A`,
`S_{n+1}(T; g) = T(g 0) * S_n(T; g ∘ succ) - ∑ i, S_n(T; update (g ∘ succ) i (g 0 * g i.succ))`. -/
theorem taylorForm_succ {T : G → A} (hcomm : ∀ x y, T (x * y) = T (y * x)) (n : ℕ)
    (g : Fin (n + 1) → G) :
    taylorForm (n + 1) T g = T (g 0) * taylorForm n T (g ∘ Fin.succ) -
      ∑ i : Fin n, taylorForm n T (Function.update (g ∘ Fin.succ) i (g 0 * g i.succ)) := by
  unfold taylorForm
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Equiv.Perm.decomposeFin.symm_sign, cycleProd_decomposeFin_zero]
    simp only [↓reduceIte, one_mul, zsmul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Equiv.Perm.decomposeFin.symm_sign, cycleProd_decomposeFin_succ hcomm]
    simp only [Fin.succ_ne_zero, ↓reduceIte, Units.val_neg, neg_one_mul, neg_smul]

/-- **Upward stability**: if `taylorForm n T` vanishes identically for a central function `T`,
then `taylorForm m T` vanishes for every `m ≥ n`. -/
theorem taylorForm_eq_zero_of_le {T : G → A} (hcomm : ∀ x y, T (x * y) = T (y * x)) {n m : ℕ}
    (hnm : n ≤ m) (hzero : ∀ g : Fin n → G, taylorForm n T g = 0) (g : Fin m → G) :
    taylorForm m T g = 0 := by
  induction m, hnm using Nat.le_induction with
  | base => exact hzero g
  | succ k _ ih =>
    rw [taylorForm_succ hcomm, ih (g ∘ Fin.succ), mul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ ih _

private def permList : ∀ n : ℕ, List (Equiv.Perm (Fin n))
  | 0 => [1]
  | n + 1 => (List.finRange (n + 1)).flatMap fun i ↦
      (permList n).map fun e ↦ Equiv.Perm.decomposeFin.symm (i, e)
private theorem sum_permList {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (F : Equiv.Perm (Fin n) → M),
      ∑ σ : Equiv.Perm (Fin n), F σ = ((permList n).map F).sum
  | 0, F => by
    rw [Fintype.sum_unique]; simp [permList, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1]
  | n + 1, F => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    simp_rw [sum_permList n]
    have hu : (Finset.univ : Finset (Fin (n + 1))) = (List.finRange (n + 1)).toFinset := by
      ext i; simp
    rw [hu, List.sum_toFinset _ (List.nodup_finRange _)]
    simp only [permList, List.map_flatMap, List.map_map, Function.comp_def]
    induction List.finRange (n + 1) with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]
private def permSpec {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ × List (List (Fin n)) :=
  ((Equiv.Perm.sign σ : ℤ),
    ((List.finRange n).filter fun i ↦ decide (∀ j : Fin n, σ.SameCycle i j → i ≤ j)).map
      fun i ↦ (List.range (cycleLen σ i)).map fun k ↦ (σ ^ k) i)
private def evalSpec {n : ℕ} (T : G → A) (g : Fin n → G) (p : ℤ × List (List (Fin n))) : A :=
  p.1 • (p.2.map fun w ↦ T ((w.map g).prod)).prod
private theorem taylorForm_eq_permList (n : ℕ) (T : G → A) (g : Fin n → G) :
    taylorForm n T g = (((permList n).map permSpec).map (evalSpec T g)).sum := by
  unfold taylorForm; rw [sum_permList, List.map_map]
  congr 1; apply List.map_congr_left; intro σ _
  unfold evalSpec permSpec cycleProd cycleWord; dsimp only [Function.comp_def]; congr 1
  have hmins : cycleMins σ =
      ((List.finRange n).filter fun i ↦ decide (∀ j : Fin n, σ.SameCycle i j → i ≤ j)).toFinset :=
    by ext i; simp [cycleMins]
  rw [hmins, List.prod_toFinset _ ((List.nodup_finRange n).filter _), List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  dsimp only [Function.comp_def]; rw [List.map_map]; rfl

/-- **Explicit `n = 2` Taylor form** (`d = 1`, unconditional):
`S_2(T; x, y) = T(x) T(y) - T(x y)`. -/
theorem taylorForm_two (T : G → A) (x y : G) :
    taylorForm 2 T ![x, y] = T x * T y - T (x * y) := by
  have h : (permList 2).map permSpec = [(1, [[0], [1]]), (-1, [[0, 1]])] := by decide
  rw [taylorForm_eq_permList, h]; simp [evalSpec, sub_eq_add_neg]

/-- **Explicit `n = 3` Taylor form** (`d = 2`, unconditional, 6 permutation terms). -/
theorem taylorForm_three (T : G → A) (x y z : G) :
    taylorForm 3 T ![x, y, z] =
      T x * T y * T z - T (x * y) * T z - T (x * z) * T y - T (y * z) * T x +
        T (x * y * z) + T (x * z * y) := by
  have h : (permList 3).map permSpec =
      [(1, [[0], [1], [2]]), (-1, [[0], [1, 2]]), (-1, [[0, 1], [2]]),
       (1, [[0, 1, 2]]), (-1, [[0, 2], [1]]), (1, [[0, 2, 1]])] := by decide
  rw [taylorForm_eq_permList, h]
  simp only [evalSpec, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, mul_one, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_zsmul, neg_smul, ← mul_assoc]
  ring

/-- **Explicit `n = 4` Taylor form** (`d = 3`, unconditional, all 24 permutation terms). -/
theorem taylorForm_four (T : G → A) (x y z w : G) :
    taylorForm 4 T ![x, y, z, w] =
      T x * T y * T z * T w - T (x * y) * T z * T w - T (x * z) * T y * T w - T (x * w) * T y * T z
      - T (y * z) * T x * T w - T (y * w) * T x * T z - T (z * w) * T x * T y
      + T (x * y) * T (z * w) + T (x * z) * T (y * w) + T (x * w) * T (y * z)
      + T (x * y * z) * T w + T (x * z * y) * T w + T (x * y * w) * T z + T (x * w * y) * T z
      + T (x * z * w) * T y + T (x * w * z) * T y + T (y * z * w) * T x + T (y * w * z) * T x
      - T (x * y * z * w) - T (x * y * w * z) - T (x * z * y * w) - T (x * z * w * y)
      - T (x * w * y * z) - T (x * w * z * y) := by
  have h : (permList 4).map permSpec =
      [(1, [[0], [1], [2], [3]]), (-1, [[0], [1], [2, 3]]), (-1, [[0], [1, 2], [3]]),
       (1, [[0], [1, 2, 3]]), (-1, [[0], [1, 3], [2]]), (1, [[0], [1, 3, 2]]),
       (-1, [[0, 1], [2], [3]]), (1, [[0, 1], [2, 3]]), (1, [[0, 1, 2], [3]]),
       (-1, [[0, 1, 2, 3]]), (1, [[0, 1, 3], [2]]), (-1, [[0, 1, 3, 2]]),
       (-1, [[0, 2], [1], [3]]), (1, [[0, 2, 3], [1]]), (1, [[0, 2, 1], [3]]),
       (-1, [[0, 2, 3, 1]]), (1, [[0, 2], [1, 3]]), (-1, [[0, 2, 1, 3]]),
       (-1, [[0, 3], [1], [2]]), (1, [[0, 3, 2], [1]]), (1, [[0, 3], [1, 2]]),
       (-1, [[0, 3, 1, 2]]), (1, [[0, 3, 1], [2]]), (-1, [[0, 3, 2, 1]])] := by decide
  rw [taylorForm_eq_permList, h]
  simp only [evalSpec, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, mul_one, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_zsmul,
    neg_smul, ← mul_assoc]
  ring

/-- Base-change compatibility of `taylorForm` along any ring homomorphism `f : A →+* B`. -/
theorem taylorForm_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ) (T : G → A) (g : Fin n → G) :
    taylorForm n (fun x ↦ f (T x)) g = f (taylorForm n T g) := by
  unfold taylorForm cycleProd; rw [map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_zsmul, map_prod]

/-- Pulling back `taylorForm` along a monoid homomorphism `φ : H →* G`. -/
theorem taylorForm_comp {H : Type*} [Monoid H] (φ : H →* G) (n : ℕ) (T : G → A) (h : Fin n → H) :
    taylorForm n (fun x ↦ T (φ x)) h = taylorForm n T (φ ∘ h) := by
  unfold taylorForm cycleProd cycleWord
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only; rw [map_list_prod, List.map_map]; rfl

private theorem list_range_map_prod_eq_finset {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ k : ℕ, ((List.range k).map f).prod = ∏ r ∈ Finset.range k, f r
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, list_range_map_prod_eq_finset f k]

/-- **Character-twist factorization for `taylorForm`**: for any 1-dimensional character
`χ : G →* A`, `S_n(χ · T; g) = (∏ i, χ (g i)) * S_n(T; g)`. -/
theorem taylorForm_twist (χ : G →* A) (n : ℕ) (T : G → A) (g : Fin n → G) :
    taylorForm n (fun x ↦ χ x * T x) g = (∏ i : Fin n, χ (g i)) * taylorForm n T g := by
  have hcycle : ∀ σ : Equiv.Perm (Fin n),
      cycleProd (fun x ↦ χ x * T x) σ g = (∏ i : Fin n, χ (g i)) * cycleProd T σ g := fun σ ↦ by
    unfold cycleProd; rw [Finset.prod_mul_distrib]; congr 1
    have hfactor : ∀ m ∈ cycleMins σ,
        χ (cycleWord σ m g) = ∏ j ∈ orbitFinset σ m, χ (g j) := fun m _ ↦ by
      unfold cycleWord; rw [map_list_prod, List.map_map, list_range_map_prod_eq_finset]
      refine Finset.prod_bij (fun k _ ↦ (σ ^ k) m)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩)
        (fun a ha b hb heq ↦
          (pow_cycleLen_eq_self σ m).2 a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq)
        (fun j hj ↦ by
          obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2.exists_nat_pow_eq
          exact ⟨k % cycleLen σ m, Finset.mem_range.mpr (Nat.mod_lt k (cycleLen_pos σ m)),
            by rw [pow_mod_cycleLen, hk]⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.prod_congr rfl hfactor]
    have hdisj : Set.PairwiseDisjoint (cycleMins σ : Set (Fin n)) (orbitFinset σ) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne ((exists_cycleMin_sameCycle σ j).unique
          ⟨hm₁, (Finset.mem_filter.mp hj₁).2⟩ ⟨hm₂, (Finset.mem_filter.mp hj₂).2⟩)
    rw [← Finset.prod_biUnion hdisj]; congr 1; ext j
    simp only [Finset.mem_biUnion, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    obtain ⟨m, ⟨hm, hmj⟩, _⟩ := exists_cycleMin_sameCycle σ j; exact ⟨m, hm, hmj⟩
  unfold taylorForm; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hcycle σ, zsmul_eq_mul, zsmul_eq_mul]; ring

end TaylorFormCore

/-! ### 2. `d`-Dimensional Taylor Pseudocharacters and Matrix Trace Theorem -/

section TaylorPseudocharDef

/-- A **`d`-dimensional Taylor–Rouquier pseudocharacter** `T : G → A` from a monoid `G` to a
commutative ring `A`: a central function with `T 1 = d` whose `(d + 1)`-st Taylor alternating
form `S_{d+1}(T)` vanishes identically. -/
structure TaylorPseudochar (G A : Type*) [Monoid G] [CommRing A] (d : ℕ) where
  /-- Underlying trace function `G → A`. -/
  toFun : G → A
  /-- Normalization at the identity: `T 1 = d`. -/
  map_one' : toFun 1 = (d : A)
  /-- Centrality: `T (g * h) = T (h * g)` for all `g, h ∈ G`. -/
  comm' : ∀ g h : G, toFun (g * h) = toFun (h * g)
  /-- Vanishing of Taylor's alternating `(d + 1)`-form `S_{d+1}(T) = 0`. -/
  taylorForm_eq_zero' : ∀ g : Fin (d + 1) → G, taylorForm (d + 1) toFun g = 0

variable {G A : Type*} [Monoid G] [CommRing A]

/-- Coercion allowing a `TaylorPseudochar G A d` to be applied directly as `T g`. -/
instance instCoeFunTaylorPseudochar {d : ℕ} :
    CoeFun (TaylorPseudochar G A d) (fun _ ↦ G → A) where
  coe T := T.toFun

/-- Extensionality for `TaylorPseudochar`. -/
@[ext] theorem TaylorPseudochar.ext {d : ℕ} {T₁ T₂ : TaylorPseudochar G A d}
    (h : ∀ g, T₁ g = T₂ g) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; funext g; exact h g

/-- Normalization `T 1 = d` for any `d`-dimensional Taylor pseudocharacter. -/
@[simp] theorem TaylorPseudochar.map_one {d : ℕ} (T : TaylorPseudochar G A d) :
    T 1 = (d : A) := T.map_one'

/-- Centrality `T (g * h) = T (h * g)` for any Taylor pseudocharacter. -/
theorem TaylorPseudochar.comm {d : ℕ} (T : TaylorPseudochar G A d) (g h : G) :
    T (g * h) = T (h * g) := T.comm' g h

/-- Vanishing of `S_{d+1}(T)` for any `d`-dimensional Taylor pseudocharacter. -/
@[simp] theorem TaylorPseudochar.taylorForm_eq_zero {d : ℕ} (T : TaylorPseudochar G A d)
    (g : Fin (d + 1) → G) : taylorForm (d + 1) T g = 0 := T.taylorForm_eq_zero' g

/-- Vanishing of `taylorForm m T` for all `m > d`. -/
theorem TaylorPseudochar.taylorForm_eq_zero_of_gt {d m : ℕ} (T : TaylorPseudochar G A d)
    (hdm : d < m) (g : Fin m → G) : taylorForm m T g = 0 :=
  taylorForm_eq_zero_of_le T.comm hdm T.taylorForm_eq_zero g

/-- Explicit `S_2(T; x, y) = 0` identity (`T(x y) = T(x) T(y)`) for `d = 1`. -/
theorem TaylorPseudochar.map_mul_of_dim_one (T : TaylorPseudochar G A 1) (x y : G) :
    T (x * y) = T x * T y := by
  have h := T.taylorForm_eq_zero ![x, y]; rw [taylorForm_two] at h
  exact (sub_eq_zero.mp h).symm

/-- Explicit `S_3(T; x, y, z) = 0` identity for any `2`-dimensional Taylor pseudocharacter. -/
theorem TaylorPseudochar.taylorForm_three_eq_zero (T : TaylorPseudochar G A 2) (x y z : G) :
    T x * T y * T z - T (x * y) * T z - T (x * z) * T y - T (y * z) * T x +
      T (x * y * z) + T (x * z * y) = 0 := by
  have h := T.taylorForm_eq_zero ![x, y, z]; rwa [taylorForm_three] at h

/-- Explicit `S_4(T; x, y, z, w) = 0` identity for any `3`-dimensional Taylor pseudocharacter. -/
theorem TaylorPseudochar.taylorForm_four_eq_zero (T : TaylorPseudochar G A 3) (x y z w : G) :
    T x * T y * T z * T w - T (x * y) * T z * T w - T (x * z) * T y * T w - T (x * w) * T y * T z
      - T (y * z) * T x * T w - T (y * w) * T x * T z - T (z * w) * T x * T y
      + T (x * y) * T (z * w) + T (x * z) * T (y * w) + T (x * w) * T (y * z)
      + T (x * y * z) * T w + T (x * z * y) * T w + T (x * y * w) * T z + T (x * w * y) * T z
      + T (x * z * w) * T y + T (x * w * z) * T y + T (y * z * w) * T x + T (y * w * z) * T x
      - T (x * y * z * w) - T (x * y * w * z) - T (x * z * y * w) - T (x * z * w * y)
      - T (x * w * y * z) - T (x * w * z * y) = 0 := by
  have h := T.taylorForm_eq_zero ![x, y, z, w]; rwa [taylorForm_four] at h

private theorem list_range_map_eq_ofFn {α : Type*} :
    ∀ (m : ℕ) (f : ℕ → α), (List.range m).map f = List.ofFn fun r : Fin m ↦ f r.val
  | 0, _ => rfl
  | m + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.ofFn_succ]
    congr 1; exact list_range_map_eq_ofFn m (fun r ↦ f (r + 1))

private theorem list_matrix_prod_apply {d : ℕ} :
    ∀ (k : ℕ) (M : Fin (k + 1) → Matrix (Fin d) (Fin d) A) (x₀ y : Fin d),
      ((List.ofFn M).prod) x₀ y =
        ∑ f : Fin k → Fin d,
          (∏ r : Fin (k + 1),
            M r (if h : r.val = 0 then x₀ else f ⟨r.val - 1, by omega⟩)
              (if h : r.val < k then f ⟨r.val, h⟩ else y))
  | 0, M, x₀, y => by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fintype.sum_unique, Fin.prod_univ_one]
    rfl
  | k + 1, M, x₀, y => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_matrix_prod_apply k (fun i ↦ M i.succ)]
    rw [Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum _ _ _, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin d)) _ _ fun ⟨z, f⟩ ↦ ?_
    simp only [Fin.consEquiv_apply]
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    congr 1
    · refine Fin.cases (by simp) (fun j ↦ ?_) r
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      exact (Fin.cons_succ (α := fun _ ↦ Fin d) z f j).symm
    · by_cases hlt : r.val < k
      · simp only [hlt, Fin.val_succ, Nat.add_lt_add_iff_right, ↓reduceDIte]
        exact (Fin.cons_succ (α := fun _ ↦ Fin d) z f ⟨r.val, hlt⟩).symm
      · simp only [hlt, Fin.val_succ, Nat.add_lt_add_iff_right, ↓reduceDIte]

private theorem trace_cycleWord_matrix {d n : ℕ}
    (σ : Equiv.Perm (Fin n)) (m : Fin n) (M : Fin n → Matrix (Fin d) (Fin d) A) :
    Matrix.trace (cycleWord σ m M) =
      ∑ a : { j : Fin n // j ∈ orbitFinset σ m } → Fin d,
        ∏ r : { j : Fin n // j ∈ orbitFinset σ m }, M r.val (a r)
          (a ⟨σ r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp r.2).2⟩⟩) := by
  have hpos : 0 < cycleLen σ m := cycleLen_pos σ m
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  let N : Fin (k + 1) → Matrix (Fin d) (Fin d) A := fun r ↦ M ((σ ^ r.val) m)
  have hword : cycleWord σ m M = (List.ofFn N).prod := by
    unfold cycleWord; rw [hk]; exact congrArg List.prod (list_range_map_eq_ofFn (k + 1) _)
  rw [hword, Matrix.trace]; simp only [Matrix.diag_apply, list_matrix_prod_apply]
  let eIdx : Fin (k + 1) ≃ { j : Fin n // j ∈ orbitFinset σ m } :=
    Equiv.ofBijective
      (fun r ↦ ⟨(σ ^ r.val) m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(r.val : ℤ), by simp⟩⟩⟩)
      ⟨fun a b hab ↦ Fin.ext ((pow_cycleLen_eq_self σ m).2 a.val b.val
          (hk ▸ a.2) (hk ▸ b.2) (congrArg Subtype.val hab)),
        fun ⟨j, hj⟩ ↦ by
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hj).2.exists_nat_pow_eq
          have hlt : q % cycleLen σ m < k + 1 := by
            rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.mod_lt q hpos
          exact ⟨⟨q % cycleLen σ m, hlt⟩, Subtype.ext ((pow_mod_cycleLen σ m q).trans hq)⟩⟩
  rw [← Fintype.sum_prod_type']
  let eFun : Fin d × (Fin k → Fin d) ≃ ({ j : Fin n // j ∈ orbitFinset σ m } → Fin d) :=
    (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin d)).trans (Equiv.arrowCongr eIdx (Equiv.refl _))
  have heFun : ∀ (p : Fin d × (Fin k → Fin d)) (s : Fin (k + 1)),
      eFun p (eIdx s) = Fin.cons (α := fun _ ↦ Fin d) p.1 p.2 s := fun ⟨x₀, f⟩ s ↦ by simp [eFun]
  refine Fintype.sum_equiv eFun _ _ fun ⟨x₀, f⟩ ↦ ?_
  rw [← Equiv.prod_comp eIdx]; refine Finset.prod_congr rfl fun r _ ↦ ?_
  have heq_l : eFun (x₀, f) (eIdx r) = if h : r.val = 0 then x₀ else f ⟨r.val - 1, by omega⟩ := by
    rw [heFun]; refine Fin.cases (by simp) (fun _ ↦ by simp) r
  have heq_r :
      eFun (x₀, f) ⟨σ (eIdx r).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp (eIdx r).2).2⟩⟩ =
      if h : r.val < k then f ⟨r.val, h⟩ else x₀ := by
    by_cases hr : r.val < k
    · have hnext : (⟨σ (eIdx r).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp (eIdx r).2).2⟩⟩ :
          { j : Fin n // j ∈ orbitFinset σ m }) = eIdx (⟨r.val, hr⟩ : Fin k).succ :=
        Subtype.ext (by change σ ((σ ^ r.val) m) = (σ ^ (r.val + 1)) m
                        rw [pow_succ', Equiv.Perm.mul_apply])
      rw [hnext, heFun, Fin.cons_succ]; simp only [hr, ↓reduceDIte]
    · have hwrap : (⟨σ (eIdx r).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp (eIdx r).2).2⟩⟩ :
          { j : Fin n // j ∈ orbitFinset σ m }) = eIdx 0 :=
        Subtype.ext (by
          change σ ((σ ^ r.val) m) = (σ ^ 0) m
          rw [← Equiv.Perm.mul_apply, ← pow_succ', show r.val = k by omega,
            show k + 1 = cycleLen σ m from hk.symm, (pow_cycleLen_eq_self σ m).1, pow_zero,
            Equiv.Perm.coe_one, id_eq])
      rw [hwrap, heFun, Fin.cons_zero]; simp only [hr, ↓reduceDIte]
  rw [heq_l, heq_r]; rfl

/-- **Cycle-product expansion for matrix traces** (all dimensions `d` and lengths `n`):
`cycleProd Matrix.trace σ M = ∑ a : Fin n → Fin d, ∏ r : Fin n, M r (a r) (a (σ r))`. -/
theorem cycleProd_matrixTrace {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Fin n → Matrix (Fin d) (Fin d) A) :
    cycleProd Matrix.trace σ M =
      ∑ a : Fin n → Fin d, ∏ r : Fin n, M r (a r) (a (σ r)) := by
  unfold cycleProd
  rw [Finset.prod_congr rfl fun m _ ↦ trace_cycleWord_matrix σ m M, ← Finset.prod_coe_sort,
    Fintype.prod_sum]
  let eOrb : (Σ m : { m : Fin n // m ∈ cycleMins σ }, { j : Fin n // j ∈ orbitFinset σ m.val }) ≃
      Fin n :=
    Equiv.ofBijective (fun p ↦ p.2.val)
      ⟨fun ⟨⟨m₁, hm₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨m₂, hm₂⟩, ⟨j₂, hj₂⟩⟩ heq ↦ by
        dsimp at heq; subst heq
        have hm : m₁ = m₂ := (exists_cycleMin_sameCycle σ j₁).unique
          ⟨hm₁, (Finset.mem_filter.mp hj₁).2⟩ ⟨hm₂, (Finset.mem_filter.mp hj₂).2⟩
        subst hm; rfl,
      fun j ↦ by
        obtain ⟨m, ⟨hm, hmj⟩, _⟩ := exists_cycleMin_sameCycle σ j
        exact ⟨⟨⟨m, hm⟩, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩⟩⟩, rfl⟩⟩
  let ePi : (∀ m : { m : Fin n // m ∈ cycleMins σ },
      { j : Fin n // j ∈ orbitFinset σ m.val } → Fin d) ≃ (Fin n → Fin d) :=
    { toFun := fun f j ↦ f (eOrb.symm j).1 (eOrb.symm j).2
      invFun := fun a m r ↦ a (eOrb ⟨m, r⟩)
      left_inv := fun f ↦ by funext m r; dsimp only; rw [eOrb.symm_apply_apply]
      right_inv := fun a ↦ by funext j; dsimp only; rw [eOrb.apply_symm_apply] }
  refine Fintype.sum_equiv ePi _ _ fun f ↦ ?_
  rw [← Equiv.prod_comp eOrb, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  have hl : ePi f (eOrb ⟨m, r⟩) = f m r := by dsimp [ePi]; rw [eOrb.symm_apply_apply]
  have hnext : σ (eOrb ⟨m, r⟩) = eOrb ⟨m, ⟨σ r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp r.2).2⟩⟩⟩ := rfl
  have hr : ePi f (σ (eOrb ⟨m, r⟩)) = f m ⟨σ r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Equiv.Perm.sameCycle_apply_right.mpr (Finset.mem_filter.mp r.2).2⟩⟩ := by
    rw [hnext]; dsimp [ePi]; rw [eOrb.symm_apply_apply]
  rw [hl, hr]; rfl

/-- **Unconditional Amitsur–Procesi–Taylor trace identity in every dimension `d : ℕ`**:
for every commutative ring `A` and any `M : Fin (d + 1) → Matrix (Fin d) (Fin d) A`,
`taylorForm (d + 1) Matrix.trace M = 0`. -/
theorem taylorForm_matrixTrace_eq_zero (d : ℕ) (M : Fin (d + 1) → Matrix (Fin d) (Fin d) A) :
    taylorForm (d + 1) Matrix.trace M = 0 := by
  unfold taylorForm; simp_rw [cycleProd_matrixTrace, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun s r ↦ M r (a r) (a s)
  have hdet : ∑ σ : Equiv.Perm (Fin (d + 1)),
      (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin (d + 1), M r (a r) (a (σ r)) = N.det := by
    rw [Matrix.det_apply]; rfl
  rw [hdet]
  obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a
    (by simp : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)))
  exact Matrix.det_zero_of_row_eq hne (funext fun r ↦ by simp [N, heq])

/-- **Matrix-representation trace pseudocharacter** (every dimension `d : ℕ`):
for any `ρ : G →* Matrix (Fin d) (Fin d) A`, `g ↦ (ρ g).trace` is a `d`-dimensional
`TaylorPseudochar G A d`. -/
@[expose] def TaylorPseudochar.ofMatrixRep (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) A) :
    TaylorPseudochar G A d where
  toFun g := (ρ g).trace
  map_one' := by simp
  comm' g h := by rw [map_mul, map_mul, Matrix.trace_mul_comm]
  taylorForm_eq_zero' g := by
    rw [taylorForm_comp ρ]; exact taylorForm_matrixTrace_eq_zero d (ρ ∘ g)

/-- Pointwise evaluation of `TaylorPseudochar.ofMatrixRep`. -/
@[simp] theorem TaylorPseudochar.ofMatrixRep_apply (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) A)
    (g : G) : TaylorPseudochar.ofMatrixRep d ρ g = (ρ g).trace := rfl

/-- Explicit `2 × 2` matrix trace corollary: `S_3(tr ∘ ρ; g₁, g₂, g₃) = 0`. -/
theorem taylorForm_three_matrixTrace_eq_zero (ρ : G →* Matrix (Fin 2) (Fin 2) A) (g₁ g₂ g₃ : G) :
    taylorForm 3 (fun g ↦ (ρ g).trace) ![g₁, g₂, g₃] = 0 :=
  (TaylorPseudochar.ofMatrixRep 2 ρ).taylorForm_eq_zero ![g₁, g₂, g₃]

/-- Explicit `3 × 3` matrix trace corollary: `S_4(tr ∘ ρ; g₁, g₂, g₃, g₄) = 0`. -/
theorem taylorForm_four_matrixTrace_eq_zero (ρ : G →* Matrix (Fin 3) (Fin 3) A)
    (g₁ g₂ g₃ g₄ : G) : taylorForm 4 (fun g ↦ (ρ g).trace) ![g₁, g₂, g₃, g₄] = 0 :=
  (TaylorPseudochar.ofMatrixRep 3 ρ).taylorForm_eq_zero ![g₁, g₂, g₃, g₄]

end TaylorPseudocharDef

/-! ### 3. Functoriality: Base Change, Pullback, Character Twists, and Character Sums -/

section FunctorialityAndSums

variable {G A : Type*} [Monoid G] [CommRing A]

/-- **Base change** of a `d`-dimensional Taylor pseudocharacter along `f : A →+* B`. -/
@[expose] def TaylorPseudochar.map {B : Type*} [CommRing B] {d : ℕ} (T : TaylorPseudochar G A d)
    (f : A →+* B) : TaylorPseudochar G B d where
  toFun g := f (T g)
  map_one' := by rw [T.map_one, map_natCast]
  comm' g h := by rw [T.comm]
  taylorForm_eq_zero' g := by rw [taylorForm_map, T.taylorForm_eq_zero, map_zero]
/-- Pointwise evaluation of base change `T.map f`. -/
@[simp] theorem TaylorPseudochar.map_apply {B : Type*} [CommRing B] {d : ℕ}
    (T : TaylorPseudochar G A d) (f : A →+* B) (g : G) : T.map f g = f (T g) := rfl
/-- **Pullback** of a `d`-dimensional Taylor pseudocharacter along `φ : H →* G`. -/
@[expose] def TaylorPseudochar.comp {H : Type*} [Monoid H] {d : ℕ} (T : TaylorPseudochar G A d)
    (φ : H →* G) : TaylorPseudochar H A d where
  toFun h := T (φ h)
  map_one' := by rw [MonoidHom.map_one]; exact T.map_one
  comm' h₁ h₂ := by rw [MonoidHom.map_mul, MonoidHom.map_mul]; exact T.comm (φ h₁) (φ h₂)
  taylorForm_eq_zero' h := by rw [taylorForm_comp]; exact T.taylorForm_eq_zero (φ ∘ h)
/-- Pointwise evaluation of pullback `T.comp φ`. -/
@[simp] theorem TaylorPseudochar.comp_apply {H : Type*} [Monoid H] {d : ℕ}
    (T : TaylorPseudochar G A d) (φ : H →* G) (h : H) : T.comp φ h = T (φ h) := rfl
/-- **Twist** of a `d`-dimensional Taylor pseudocharacter by `χ : G →* A`. -/
@[expose] def TaylorPseudochar.twist {d : ℕ} (T : TaylorPseudochar G A d) (χ : G →* A) :
    TaylorPseudochar G A d where
  toFun g := χ g * T g
  map_one' := by rw [MonoidHom.map_one, one_mul]; exact T.map_one
  comm' g h := by rw [MonoidHom.map_mul, MonoidHom.map_mul, mul_comm (χ g) (χ h), T.comm]
  taylorForm_eq_zero' g := by rw [taylorForm_twist, T.taylorForm_eq_zero, mul_zero]
/-- Pointwise evaluation of character twist `T.twist χ`. -/
@[simp] theorem TaylorPseudochar.twist_apply {d : ℕ} (T : TaylorPseudochar G A d) (χ : G →* A)
    (g : G) : T.twist χ g = χ g * T g := rfl
/-- Every `1`-dimensional character `χ : G →* A` is a `1`-dimensional Taylor pseudocharacter. -/
@[expose] def TaylorPseudochar.ofChar (χ : G →* A) : TaylorPseudochar G A 1 where
  toFun := χ
  map_one' := by simp
  comm' g h := by rw [map_mul, map_mul, mul_comm]
  taylorForm_eq_zero' g := by
    have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    rw [hg, taylorForm_two, map_mul, sub_self]
/-- Pointwise evaluation of `TaylorPseudochar.ofChar`. -/
@[simp] theorem TaylorPseudochar.ofChar_apply (χ : G →* A) (g : G) :
    TaylorPseudochar.ofChar χ g = χ g := rfl
/-- Every `1`-dimensional Taylor pseudocharacter is canonically a monoid homomorphism `G →* A`. -/
@[expose] def TaylorPseudochar.toMonoidHom (T : TaylorPseudochar G A 1) : G →* A where
  toFun := T
  map_one' := by simp
  map_mul' := T.map_mul_of_dim_one
/-- Pointwise evaluation of `TaylorPseudochar.toMonoidHom`. -/
@[simp] theorem TaylorPseudochar.toMonoidHom_apply (T : TaylorPseudochar G A 1) (g : G) :
    T.toMonoidHom g = T g := rfl
/-- **Sum of two characters** `χ₁ + χ₂` as a `2`-dimensional Taylor pseudocharacter. -/
@[expose] def TaylorPseudochar.ofTwoChars (χ₁ χ₂ : G →* A) : TaylorPseudochar G A 2 where
  toFun g := χ₁ g + χ₂ g
  map_one' := by simp; norm_num
  comm' g h := by simp [map_mul, mul_comm]
  taylorForm_eq_zero' g := by
    have hg : g = ![g 0, g 1, g 2] := by ext i; fin_cases i <;> rfl
    rw [hg, taylorForm_three]; simp only [map_mul]; ring
/-- Pointwise evaluation of `TaylorPseudochar.ofTwoChars`. -/
@[simp] theorem TaylorPseudochar.ofTwoChars_apply (χ₁ χ₂ : G →* A) (g : G) :
    TaylorPseudochar.ofTwoChars χ₁ χ₂ g = χ₁ g + χ₂ g := rfl

/-- **Direct sum of a `1`-dimensional character and a `2`-dimensional Taylor pseudocharacter**
`χ + T₂` as a `3`-dimensional Taylor pseudocharacter. -/
@[expose] def TaylorPseudochar.addCharTwo (χ : G →* A) (T₂ : TaylorPseudochar G A 2) :
    TaylorPseudochar G A 3 where
  toFun g := χ g + T₂ g
  map_one' := by rw [MonoidHom.map_one, T₂.map_one]; norm_num
  comm' g h := by rw [MonoidHom.map_mul, MonoidHom.map_mul, mul_comm (χ g) (χ h), T₂.comm]
  taylorForm_eq_zero' g := by
    have hg : g = ![g 0, g 1, g 2, g 3] := by ext i; fin_cases i <;> rfl
    rw [hg, taylorForm_four]
    have h4 := T₂.taylorForm_eq_zero_of_gt (by decide : 2 < 4) ![g 0, g 1, g 2, g 3]
    rw [taylorForm_four] at h4
    have h30 := T₂.taylorForm_three_eq_zero (g 1) (g 2) (g 3)
    have h31 := T₂.taylorForm_three_eq_zero (g 0) (g 2) (g 3)
    have h32 := T₂.taylorForm_three_eq_zero (g 0) (g 1) (g 3)
    have h33 := T₂.taylorForm_three_eq_zero (g 0) (g 1) (g 2)
    simp only [map_mul]
    linear_combination h4 + χ (g 0) * h30 + χ (g 1) * h31 + χ (g 2) * h32 + χ (g 3) * h33

/-- Pointwise evaluation of `TaylorPseudochar.addCharTwo`. -/
@[simp] theorem TaylorPseudochar.addCharTwo_apply (χ : G →* A) (T₂ : TaylorPseudochar G A 2)
    (g : G) : TaylorPseudochar.addCharTwo χ T₂ g = χ g + T₂ g := rfl

/-- **Sum of three characters** `χ₁ + χ₂ + χ₃` as a `3`-dimensional Taylor pseudocharacter. -/
@[expose] def TaylorPseudochar.ofThreeChars (χ₁ χ₂ χ₃ : G →* A) : TaylorPseudochar G A 3 :=
  TaylorPseudochar.addCharTwo χ₁ (TaylorPseudochar.ofTwoChars χ₂ χ₃)

/-- Pointwise evaluation of `TaylorPseudochar.ofThreeChars`. -/
@[simp] theorem TaylorPseudochar.ofThreeChars_apply (χ₁ χ₂ χ₃ : G →* A) (g : G) :
    TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃ g = χ₁ g + (χ₂ g + χ₃ g) := rfl

end FunctorialityAndSums

/-! ### 4. Dimension `2` Determinant Reconstruction and `2D` Cayley–Hamilton -/

section DimTwoDeterminant

variable {G A : Type*} [Monoid G] [CommRing A]

/-- Denominator-free doubled determinant `D₂(T, g) = T(g)^2 - T(g^2)`. -/
@[expose] def twiceDetTwo (T : G → A) (g : G) : A := T g ^ 2 - T (g ^ 2)

/-- Pointwise evaluation formula for `twiceDetTwo`. -/
theorem twiceDetTwo_apply (T : G → A) (g : G) : twiceDetTwo T g = T g ^ 2 - T (g ^ 2) := rfl

/-- At the identity, `twiceDetTwo T 1 = 2` for any `2`-dimensional Taylor pseudocharacter. -/
@[simp] theorem twiceDetTwo_one (T : TaylorPseudochar G A 2) : twiceDetTwo T 1 = 2 := by
  unfold twiceDetTwo; rw [one_pow, T.map_one]; norm_num

/-- **Cleared `2D` Cayley–Hamilton trace identity** (no invertibility of `2` required):
`2 * T(g^2 * h) = 2 * T(g) * T(g * h) - twiceDetTwo T g * T(h)`. -/
theorem twice_cayleyHamilton_two (T : TaylorPseudochar G A 2) (g h : G) :
    2 * T (g ^ 2 * h) = 2 * T g * T (g * h) - twiceDetTwo T g * T h := by
  have hs := T.taylorForm_three_eq_zero g h g
  rw [show T (g * h * g) = T (g ^ 2 * h) by rw [T.comm (g * h) g, ← mul_assoc, sq],
    show T (g * g * h) = T (g ^ 2 * h) by rw [sq], T.comm h g,
    show T (g * g) = T (g ^ 2) by rw [sq]] at hs
  unfold twiceDetTwo; linear_combination hs

/-- **Cleared `2D` determinant multiplicativity** (valid over EVERY commutative ring `A`, directly
from `S_3(T) = 0`): `2 * twiceDetTwo T (g * h) = twiceDetTwo T g * twiceDetTwo T h`. -/
theorem twice_twiceDetTwo_mul (T : TaylorPseudochar G A 2) (g h : G) :
    2 * twiceDetTwo T (g * h) = twiceDetTwo T g * twiceDetTwo T h := by
  have hch1 := twice_cayleyHamilton_two T g h
  have hch2 := twice_cayleyHamilton_two T g (h ^ 2)
  have hs := T.taylorForm_three_eq_zero (g * h) g h
  have ha1 : T (g * h * g * h) = T ((g * h) ^ 2) := by simp only [sq, mul_assoc]
  have ha2 : T (g * h * h * g) = T (g ^ 2 * h ^ 2) := by
    rw [T.comm (g * h * h) g]; simp only [sq, mul_assoc]
  have ha3 : T (g * h * g) = T (g ^ 2 * h) := by rw [T.comm (g * h) g, ← mul_assoc, sq]
  have ha4 : T (g * h * h) = T (g * h ^ 2) := by rw [mul_assoc, sq]
  rw [ha1, ha2, ha3, ha4] at hs; unfold twiceDetTwo at hch1 hch2 ⊢
  linear_combination -2 * hs + hch2 - T h * hch1

/-- For any `2 × 2` matrix `M`, `twiceDetTwo Matrix.trace M = 2 * M.det`. -/
theorem twiceDetTwo_matrix (M : Matrix (Fin 2) (Fin 2) A) :
    twiceDetTwo Matrix.trace M = 2 * M.det := by
  unfold twiceDetTwo
  rw [show M ^ 2 = M * M from sq M, Matrix.det_fin_two, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- For a character sum `χ₁ + χ₂`, `twiceDetTwo (χ₁ + χ₂) g = 2 * (χ₁ g * χ₂ g)`. -/
theorem twiceDetTwo_ofTwoChars (χ₁ χ₂ : G →* A) (g : G) :
    twiceDetTwo (TaylorPseudochar.ofTwoChars χ₁ χ₂) g = 2 * (χ₁ g * χ₂ g) := by
  unfold twiceDetTwo; simp only [TaylorPseudochar.ofTwoChars_apply, map_pow]; ring

/-- **Reconstructed `2`-dimensional determinant homomorphism** `detTwo T : G →* A` when `2` is
invertible in `A`: `detTwo T g = ⅟2 * (T g ^ 2 - T (g ^ 2))` (Taylor 1991, §1; Rouquier 1996). -/
@[expose] def detTwo [Invertible (2 : A)] (T : TaylorPseudochar G A 2) : G →* A where
  toFun g := ⅟(2 : A) * twiceDetTwo T g
  map_one' := by rw [twiceDetTwo_one, invOf_mul_self]
  map_mul' g h := by
    calc ⅟(2 : A) * twiceDetTwo T (g * h)
        = ⅟(2 : A) * (⅟(2 : A) * (2 * twiceDetTwo T (g * h))) := by
            rw [← mul_assoc (⅟(2 : A)) 2, invOf_mul_self, one_mul]
      _ = ⅟(2 : A) * (⅟(2 : A) * (twiceDetTwo T g * twiceDetTwo T h)) := by
            rw [twice_twiceDetTwo_mul]
      _ = (⅟(2 : A) * twiceDetTwo T g) * (⅟(2 : A) * twiceDetTwo T h) := by ring

/-- Formula for `detTwo T g`. -/
theorem detTwo_apply [Invertible (2 : A)] (T : TaylorPseudochar G A 2) (g : G) :
    detTwo T g = ⅟(2 : A) * (T g ^ 2 - T (g ^ 2)) := rfl

/-- Unit-valued determinant homomorphism `detTwoUnits T : G →* Aˣ` when `G` is a group. -/
@[expose] def detTwoUnits {G' : Type*} [Group G'] [Invertible (2 : A)]
    (T : TaylorPseudochar G' A 2) : G' →* Aˣ :=
  Units.liftRight (detTwo T) (fun g ↦ ⟨detTwo T g, detTwo T g⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩)
    (fun _ ↦ rfl)

/-- Underlying ring element of `detTwoUnits T g`. -/
@[simp] theorem detTwoUnits_coe {G' : Type*} [Group G'] [Invertible (2 : A)]
    (T : TaylorPseudochar G' A 2) (g : G') : ((detTwoUnits T g : Aˣ) : A) = detTwo T g := rfl

/-- **`2`-dimensional Cayley–Hamilton trace identity** when `2` is invertible. -/
theorem cayleyHamilton_two [Invertible (2 : A)] (T : TaylorPseudochar G A 2) (g h : G) :
    T (g ^ 2 * h) - T g * T (g * h) + detTwo T g * T h = 0 := by
  have h2 := twice_cayleyHamilton_two T g h
  have hi : ⅟(2 : A) * 2 = 1 := invOf_mul_self 2
  calc T (g ^ 2 * h) - T g * T (g * h) + detTwo T g * T h
      = ⅟(2 : A) * (2 * T (g ^ 2 * h) - (2 * T g * T (g * h) - twiceDetTwo T g * T h)) := by
          rw [detTwo_apply]; unfold twiceDetTwo
          linear_combination (T (g ^ 2 * h) - T g * T (g * h)) * (-hi)
    _ = 0 := by rw [h2, sub_self, mul_zero]

/-- Exact agreement of `detTwo` with `Matrix.det` for all `2 × 2` matrix representations. -/
@[simp] theorem detTwo_ofMatrixRep [Invertible (2 : A)] (ρ : G →* Matrix (Fin 2) (Fin 2) A)
    (g : G) : detTwo (TaylorPseudochar.ofMatrixRep 2 ρ) g = (ρ g).det := by
  rw [detTwo_apply]; change ⅟(2 : A) * ((ρ g).trace ^ 2 - (ρ (g ^ 2)).trace) = (ρ g).det
  rw [map_pow]; have hm := twiceDetTwo_matrix (ρ g); unfold twiceDetTwo at hm
  rw [hm, ← mul_assoc, invOf_mul_self, one_mul]

/-- Exact agreement of `detTwo` with `χ₁ * χ₂` for two-character sums. -/
@[simp] theorem detTwo_ofTwoChars [Invertible (2 : A)] (χ₁ χ₂ : G →* A) (g : G) :
    detTwo (TaylorPseudochar.ofTwoChars χ₁ χ₂) g = χ₁ g * χ₂ g := by
  rw [detTwo_apply]; have hc := twiceDetTwo_ofTwoChars χ₁ χ₂ g; unfold twiceDetTwo at hc
  rw [hc, ← mul_assoc, invOf_mul_self, one_mul]

/-- Base-change compatibility of `detTwo`. -/
theorem detTwo_map {B : Type*} [CommRing B] [Invertible (2 : A)] [Invertible (2 : B)]
    (T : TaylorPseudochar G A 2) (f : A →+* B) (g : G) :
    detTwo (T.map f) g = f (detTwo T g) := by
  have hf2 : f (⅟(2 : A)) = ⅟(2 : B) := (invOf_eq_right_inv <| by
    rw [← map_ofNat f 2, ← map_mul, mul_invOf_self, map_one]).symm
  simp only [detTwo_apply, TaylorPseudochar.map_apply, map_mul, map_sub, map_pow, hf2]

/-- Twisting law for `detTwo`: `detTwo (T.twist χ) g = χ g ^ 2 * detTwo T g`. -/
theorem detTwo_twist [Invertible (2 : A)] (T : TaylorPseudochar G A 2) (χ : G →* A) (g : G) :
    detTwo (T.twist χ) g = χ g ^ 2 * detTwo T g := by
  simp only [detTwo_apply, TaylorPseudochar.twist_apply, map_pow]; ring

/-- Reconstructed quadratic characteristic polynomial of a `2`-dimensional pseudocharacter. -/
@[expose] noncomputable def charpolyTwo [Invertible (2 : A)] (T : TaylorPseudochar G A 2)
    (g : G) : A[X] :=
  X ^ 2 - C (T g) * X + C (detTwo T g)

/-- Exact agreement of `charpolyTwo` with `Matrix.charpoly` for every `2 × 2` representation. -/
theorem charpolyTwo_ofMatrixRep [Invertible (2 : A)] (ρ : G →* Matrix (Fin 2) (Fin 2) A) (g : G) :
    charpolyTwo (TaylorPseudochar.ofMatrixRep 2 ρ) g = (ρ g).charpoly := by
  unfold charpolyTwo; rw [TaylorPseudochar.ofMatrixRep_apply, detTwo_ofMatrixRep]
  unfold Matrix.charpoly
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne (ρ g) 0 1 (by decide),
    Matrix.charmatrix_apply_ne (ρ g) 1 0 (by decide), Matrix.diag_apply, map_add, map_sub, map_mul]
  ring

end DimTwoDeterminant

/-! ### 5. Dimension `3` Newton Characteristic Coefficients and `Matrix.charpoly` -/

section DimThreeNewton

variable {G A : Type*} [Monoid G] [CommRing A]

/-- First Newton coefficient `e₁(T, g) = T(g)`. -/
@[expose] def newtonE1 (T : G → A) (g : G) : A := T g

/-- Cleared second Newton coefficient `2 * e₂(T, g) = T(g)^2 - T(g^2)`. -/
@[expose] def twiceNewtonE2 (T : G → A) (g : G) : A := T g ^ 2 - T (g ^ 2)

/-- Cleared third Newton coefficient `6 * e₃(T, g) = T(g)^3 - 3 T(g) T(g^2) + 2 T(g^3)`. -/
@[expose] def sixNewtonE3 (T : G → A) (g : G) : A :=
  T g ^ 3 - 3 * T g * T (g ^ 2) + 2 * T (g ^ 3)

/-- Explicit formula for `Matrix.charpoly` of any `3 × 3` matrix over any commutative ring `A`. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) A) :
    M.charpoly =
      X ^ 3 - C M.trace * X ^ 2 +
        C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
            M 1 1 * M 2 2 - M 1 2 * M 2 1) * X - C M.det := by
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne M 0 1 (by decide), Matrix.charmatrix_apply_ne M 0 2 (by decide),
    Matrix.charmatrix_apply_ne M 1 0 (by decide), Matrix.charmatrix_apply_ne M 1 2 (by decide),
    Matrix.charmatrix_apply_ne M 2 0 (by decide), Matrix.charmatrix_apply_ne M 2 1 (by decide),
    Matrix.diag_apply, map_add, map_sub, map_mul]; ring

/-- Cleared Newton `e₂` identity for every `3 × 3` matrix `M` over any commutative ring `A`. -/
theorem twiceNewtonE2_matrix (M : Matrix (Fin 3) (Fin 3) A) :
    twiceNewtonE2 Matrix.trace M = 2 * M.charpoly.coeff 1 := by
  rw [charpoly_fin_three]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
    show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_add, mul_one, sub_zero]
  unfold twiceNewtonE2; rw [show M ^ 2 = M * M from sq M, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Cleared Newton `e₃` identity for every `3 × 3` matrix `M` over any commutative ring `A`. -/
theorem sixNewtonE3_matrix (M : Matrix (Fin 3) (Fin 3) A) :
    sixNewtonE3 Matrix.trace M = 6 * M.det := by
  unfold sixNewtonE3
  rw [show M ^ 2 = M * M from sq M, show M ^ 3 = M * M * M by rw [pow_succ, sq],
    Matrix.det_fin_three, Matrix.trace, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- **Cleared `3D` Cayley–Hamilton trace identity** directly from `S_4(T; g, g, g, h) = 0`. -/
theorem six_cayleyHamilton_three (T : TaylorPseudochar G A 3) (g h : G) :
    6 * T (g ^ 3 * h) - 6 * newtonE1 T g * T (g ^ 2 * h) +
      3 * twiceNewtonE2 T g * T (g * h) - sixNewtonE3 T g * T h = 0 := by
  have hs := T.taylorForm_four_eq_zero g g g h
  have h3g : g * g * g = g ^ 3 := by rw [pow_succ, sq]
  have h3h1 : T (g * g * g * h) = T (g ^ 3 * h) := by rw [h3g]
  have h3h2 : T (g * g * h * g) = T (g ^ 3 * h) := by
    rw [T.comm (g * g * h) g, ← mul_assoc, ← mul_assoc, h3g]
  have h3h3 : T (g * h * g * g) = T (g ^ 3 * h) := by
    rw [show g * h * g * g = (g * h) * (g * g) by rw [mul_assoc], T.comm, ← mul_assoc, h3g]
  have h2h1 : T (g * g * h) = T (g ^ 2 * h) := by rw [sq]
  have h2h2 : T (g * h * g) = T (g ^ 2 * h) := by rw [T.comm (g * h) g, ← mul_assoc, sq]
  have h3 : T (g * g * g) = T (g ^ 3) := by rw [h3g]
  have h2 : T (g * g) = T (g ^ 2) := by rw [sq]
  rw [h3h1, h3h2, h3h3, h2h1, h2h2, h3, h2] at hs
  unfold newtonE1 twiceNewtonE2 sixNewtonE3; linear_combination -hs

/-- Second Newton coefficient `e₂(T, g) = ⅟2 * (T(g)^2 - T(g^2))` (`2` invertible). -/
@[expose] def newtonE2 [Invertible (2 : A)] (T : G → A) (g : G) : A :=
  ⅟(2 : A) * twiceNewtonE2 T g

/-- Third Newton coefficient `e₃(T, g) = ⅟2 * ⅟3 * (T(g)^3 - 3 T(g) T(g^2) + 2 T(g^3))`
(`2` and `3`, equivalently `6`, invertible). -/
@[expose] def newtonE3 [Invertible (2 : A)] [Invertible (3 : A)] (T : G → A) (g : G) : A :=
  ⅟(2 : A) * ⅟(3 : A) * sixNewtonE3 T g

/-- Reconstructed cubic characteristic polynomial `X^3 - e₁ X^2 + e₂ X - e₃`. -/
@[expose] noncomputable def charpolyThree [Invertible (2 : A)] [Invertible (3 : A)]
    (T : G → A) (g : G) : A[X] :=
  X ^ 3 - C (newtonE1 T g) * X ^ 2 + C (newtonE2 T g) * X - C (newtonE3 T g)

/-- Identity evaluation `(e₁(1), e₂(1), e₃(1)) = (3, 3, 1)` for `d = 3`. -/
theorem newton_three_one [Invertible (2 : A)] [Invertible (3 : A)] (T : TaylorPseudochar G A 3) :
    newtonE1 T 1 = 3 ∧ newtonE2 T 1 = 3 ∧ newtonE3 T 1 = 1 := by
  have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
  have h3 : (3 : A) * ⅟(3 : A) = 1 := mul_invOf_self 3
  refine ⟨by simp [newtonE1], ?_, ?_⟩
  · unfold newtonE2 twiceNewtonE2; rw [one_pow, T.map_one]; linear_combination 3 * h2
  · unfold newtonE3 sixNewtonE3; rw [one_pow, one_pow, T.map_one]
    linear_combination (3 * ⅟(3 : A)) * h2 + h3

/-- **`3`-dimensional Cayley–Hamilton trace identity** when `2` and `3` (`6`) are invertible. -/
theorem cayleyHamilton_three [Invertible (2 : A)] [Invertible (3 : A)]
    (T : TaylorPseudochar G A 3) (g h : G) :
    T (g ^ 3 * h) - newtonE1 T g * T (g ^ 2 * h) + newtonE2 T g * T (g * h) -
      newtonE3 T g * T h = 0 := by
  have h6 := six_cayleyHamilton_three T g h
  have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
  have h3 : (3 : A) * ⅟(3 : A) = 1 := mul_invOf_self 3
  unfold newtonE2 newtonE3
  calc T (g ^ 3 * h) - newtonE1 T g * T (g ^ 2 * h) +
        ⅟(2 : A) * twiceNewtonE2 T g * T (g * h) -
        ⅟(2 : A) * ⅟(3 : A) * sixNewtonE3 T g * T h
      = ⅟(2 : A) * ⅟(3 : A) * (6 * T (g ^ 3 * h) - 6 * newtonE1 T g * T (g ^ 2 * h) +
          3 * twiceNewtonE2 T g * T (g * h) - sixNewtonE3 T g * T h) := by
          linear_combination
            (T (g ^ 3 * h) - newtonE1 T g * T (g ^ 2 * h)) * (-(3 * ⅟(3 : A)) * h2 - h3) +
            ⅟(2 : A) * twiceNewtonE2 T g * T (g * h) * (-h3)
    _ = 0 := by rw [h6, mul_zero]

/-- Exact Newton `e₂` match with `Matrix.charpoly.coeff 1` for every `3 × 3` representation. -/
@[simp] theorem newtonE2_ofMatrixRep [Invertible (2 : A)] (ρ : G →* Matrix (Fin 3) (Fin 3) A)
    (g : G) : newtonE2 (TaylorPseudochar.ofMatrixRep 3 ρ) g = (ρ g).charpoly.coeff 1 := by
  unfold newtonE2 twiceNewtonE2
  change ⅟(2 : A) * ((ρ g).trace ^ 2 - (ρ (g ^ 2)).trace) = (ρ g).charpoly.coeff 1
  rw [map_pow]; have hm := twiceNewtonE2_matrix (ρ g); unfold twiceNewtonE2 at hm
  rw [hm, ← mul_assoc, invOf_mul_self, one_mul]

/-- Exact Newton `e₃` match with `Matrix.det` for every `3 × 3` representation. -/
@[simp] theorem newtonE3_ofMatrixRep [Invertible (2 : A)] [Invertible (3 : A)]
    (ρ : G →* Matrix (Fin 3) (Fin 3) A) (g : G) :
    newtonE3 (TaylorPseudochar.ofMatrixRep 3 ρ) g = (ρ g).det := by
  unfold newtonE3 sixNewtonE3
  change ⅟(2 : A) * ⅟(3 : A) *
    ((ρ g).trace ^ 3 - 3 * (ρ g).trace * (ρ (g ^ 2)).trace + 2 * (ρ (g ^ 3)).trace) = (ρ g).det
  rw [map_pow, map_pow]; have hm := sixNewtonE3_matrix (ρ g); unfold sixNewtonE3 at hm; rw [hm]
  have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
  have h3 : (3 : A) * ⅟(3 : A) = 1 := mul_invOf_self 3
  linear_combination (ρ g).det * ((3 * ⅟(3 : A)) * h2 + h3)

/-- **Exact match between `charpolyThree` and `Matrix.charpoly`** for every `3 × 3` matrix
representation `ρ : G →* Matrix (Fin 3) (Fin 3) A` when `6` is invertible. -/
theorem charpolyThree_ofMatrixRep [Invertible (2 : A)] [Invertible (3 : A)]
    (ρ : G →* Matrix (Fin 3) (Fin 3) A) (g : G) :
    charpolyThree (TaylorPseudochar.ofMatrixRep 3 ρ) g = (ρ g).charpoly := by
  unfold charpolyThree
  rw [newtonE2_ofMatrixRep, newtonE3_ofMatrixRep, charpoly_fin_three (ρ g)]
  simp only [newtonE1, TaylorPseudochar.ofMatrixRep_apply, coeff_sub, coeff_add, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C]; norm_num

/-- Newton coefficients `(e₁, e₂, e₃)` of a `3`-character sum `χ₁ + χ₂ + χ₃`. -/
theorem newton_ofThreeChars [Invertible (2 : A)] [Invertible (3 : A)] (χ₁ χ₂ χ₃ : G →* A)
    (g : G) :
    newtonE1 (TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃) g = χ₁ g + χ₂ g + χ₃ g ∧
      newtonE2 (TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃) g =
        χ₁ g * χ₂ g + χ₁ g * χ₃ g + χ₂ g * χ₃ g ∧
      newtonE3 (TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃) g = χ₁ g * χ₂ g * χ₃ g := by
  have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
  have h3 : (3 : A) * ⅟(3 : A) = 1 := mul_invOf_self 3
  refine ⟨by unfold newtonE1; simp [add_assoc], ?_, ?_⟩
  · unfold newtonE2 twiceNewtonE2; simp only [TaylorPseudochar.ofThreeChars_apply, map_pow]
    linear_combination (χ₁ g * χ₂ g + χ₁ g * χ₃ g + χ₂ g * χ₃ g) * h2
  · unfold newtonE3 sixNewtonE3; simp only [TaylorPseudochar.ofThreeChars_apply, map_pow]
    linear_combination (χ₁ g * χ₂ g * χ₃ g) * ((3 * ⅟(3 : A)) * h2 + h3)

/-- Characteristic polynomial factorization for a `3`-character sum `χ₁ + χ₂ + χ₃`. -/
theorem charpolyThree_ofThreeChars [Invertible (2 : A)] [Invertible (3 : A)]
    (χ₁ χ₂ χ₃ : G →* A) (g : G) :
    charpolyThree (TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃) g =
      (X - C (χ₁ g)) * (X - C (χ₂ g)) * (X - C (χ₃ g)) := by
  obtain ⟨h1, h2, h3⟩ := newton_ofThreeChars χ₁ χ₂ χ₃ g
  unfold charpolyThree; rw [h1, h2, h3]; simp only [map_add, map_mul]; ring

/-- Base-change compatibility of `charpolyThree`. -/
theorem charpolyThree_map {B : Type*} [CommRing B] [Invertible (2 : A)] [Invertible (3 : A)]
    [Invertible (2 : B)] [Invertible (3 : B)] (T : TaylorPseudochar G A 3) (f : A →+* B) (g : G) :
    charpolyThree (T.map f) g = (charpolyThree T g).map f := by
  have hf2 : f (⅟(2 : A)) = ⅟(2 : B) := (invOf_eq_right_inv <| by
    rw [← map_ofNat f 2, ← map_mul, mul_invOf_self, map_one]).symm
  have hf3 : f (⅟(3 : A)) = ⅟(3 : B) := (invOf_eq_right_inv <| by
    rw [← map_ofNat f 3, ← map_mul, mul_invOf_self, map_one]).symm
  unfold charpolyThree newtonE1 newtonE2 newtonE3 twiceNewtonE2 sixNewtonE3
  simp only [TaylorPseudochar.map_apply, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
    map_sub, map_add, map_mul, map_pow, map_ofNat, hf2, hf3]

/-- Twisting laws for `(e₁, e₂, e₃)`: `e_k(χ · T, g) = χ(g)^k * e_k(T, g)`. -/
theorem newton_twist [Invertible (2 : A)] [Invertible (3 : A)] (T : TaylorPseudochar G A 3)
    (χ : G →* A) (g : G) :
    newtonE1 (T.twist χ) g = χ g * newtonE1 T g ∧
      newtonE2 (T.twist χ) g = χ g ^ 2 * newtonE2 T g ∧
      newtonE3 (T.twist χ) g = χ g ^ 3 * newtonE3 T g := by
  refine ⟨by unfold newtonE1; exact TaylorPseudochar.twist_apply T χ g, ?_, ?_⟩
  · unfold newtonE2 twiceNewtonE2; simp only [TaylorPseudochar.twist_apply, map_pow]; ring
  · unfold newtonE3 sixNewtonE3; simp only [TaylorPseudochar.twist_apply, map_pow]; ring

end DimThreeNewton

/-! ### 6. Closed Concrete Realizations and Sharp Counterexamples -/

section ConcreteRealizations

/-- Explicit `2 × 2` standard irreducible representation `S_3 →* M_2(ℚ)`. -/
@[expose] def s3StdMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℚ :=
  let v : Fin 3 → Fin 2 → ℚ := ![ ![1, 0], ![0, 1], ![-1, -1] ]
  Matrix.of fun i j ↦ v (σ (Fin.castSucc j)) i

/-- Multiplicativity of the `2 × 2` standard representation `s3StdMat` of `S_3`. -/
theorem s3StdMat_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3StdMat (σ * τ) = s3StdMat σ * s3StdMat τ := by
  let v : Fin 3 → Fin 2 → ℚ := ![ ![1, 0], ![0, 1], ![-1, -1] ]
  have hsum : ∀ (x : Fin 3) (i : Fin 2),
      v x 0 * v (σ 0) i + v x 1 * v (σ 1) i = v (σ x) i := fun x i ↦ by
    fin_cases x
    · simp [v]
    · simp [v]
    · have htot : ∑ k : Fin 3, v (σ k) i = 0 := by
        rw [Equiv.sum_comp σ (fun k ↦ v k i), Fin.sum_univ_three]; fin_cases i <;> simp [v]
      rw [Fin.sum_univ_three] at htot
      change (-1 : ℚ) * v (σ 0) i + (-1 : ℚ) * v (σ 1) i = v (σ 2) i; linarith
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; unfold s3StdMat
  simp only [Matrix.of_apply, Equiv.Perm.mul_apply]
  simpa [v, mul_comm] using (hsum (τ j.castSucc) i).symm

/-- Bundled `2 × 2` standard representation `S_3 →* Matrix (Fin 2) (Fin 2) ℚ`. -/
@[expose] def s3StdRep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun := s3StdMat
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [s3StdMat]
  map_mul' := s3StdMat_mul

/-- Explicit `SL_2(ℤ)` modular-generator representation on `FreeMonoid (Fin 2)`. -/
@[expose] def sl2IntFreeRep : FreeMonoid (Fin 2) →* Matrix (Fin 2) (Fin 2) ℤ :=
  FreeMonoid.lift ![ !![0, -1; 1, 0], !![1, 1; 0, 1] ]

/-- Explicit `3 × 3` upper-triangular `GL_3(ℚ)` representation on `Multiplicative ℕ`. -/
@[expose] def upperTri3RatRep : Multiplicative ℕ →* Matrix (Fin 3) (Fin 3) ℚ where
  toFun n := (!![(1 : ℚ), 1, 2; 0, 2, 1; 0, 0, 3]) ^ (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, pow_add]

/-- Explicit `3 × 3` permutation matrix representation `S_3 →* Matrix (Fin 3) (Fin 3) ℚ`. -/
@[expose] def s3Perm3Rep : Equiv.Perm (Fin 3) →* Matrix (Fin 3) (Fin 3) ℚ where
  toFun σ := Matrix.of fun i j ↦ if σ j = i then (1 : ℚ) else 0
  map_one' := by
    ext i j; by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  map_mul' σ τ := by
    ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Equiv.Perm.mul_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (τ j)]
    · simp only [↓reduceIte]; rfl
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Concrete Realization 1 (`GL_2(ℚ)` standard representation of `S_3`)**: verifies `T(1) = 2`,
`T((0 1)) = 0`, `T((0 1 2)) = -1`, `S_3(T) = 0`, exact determinant multiplicativity, and
`charpolyTwo`. -/
theorem gl2Rat_s3_pseudochar_evals :
    let T := TaylorPseudochar.ofMatrixRep 2 s3StdRep
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let r : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    T 1 = 2 ∧ T s = 0 ∧ T r = -1 ∧ taylorForm 3 T ![r, s, r * s] = 0 ∧
      detTwo T s = -1 ∧ detTwo T r = 1 ∧ detTwo T (r * s) = detTwo T r * detTwo T s ∧
      charpolyTwo T r = X ^ 2 + X + 1 := by
  intro T s r
  have hs_tr : T s = 0 := by
    simp [T, s3StdRep, s3StdMat, Matrix.trace, Fin.sum_univ_two,
      show s 0 = 1 by decide, show s 1 = 0 by decide]
  have hr_tr : T r = -1 := by
    simp [T, s3StdRep, s3StdMat, Matrix.trace, Fin.sum_univ_two,
      show r 0 = 1 by decide, show r 1 = 2 by decide]
  have hs_det : detTwo T s = -1 := by
    rw [detTwo_ofMatrixRep, Matrix.det_fin_two]
    simp [s3StdRep, s3StdMat, show s 0 = 1 by decide, show s 1 = 0 by decide]
  have hr_det : detTwo T r = 1 := by
    rw [detTwo_ofMatrixRep, Matrix.det_fin_two]
    simp [s3StdRep, s3StdMat, show r 0 = 1 by decide, show r 1 = 2 by decide]
  refine ⟨T.map_one, hs_tr, hr_tr, T.taylorForm_eq_zero ![r, s, r * s], hs_det, hr_det,
    map_mul (detTwo T) r s, ?_⟩
  unfold charpolyTwo; rw [hr_tr, hr_det]; simp only [map_neg, map_one]; ring

/-- **Concrete Realization 2 (`SL_2(ℤ)` modular generators on `FreeMonoid (Fin 2)`)**: verifies
`S_3(T) = 0`, integer `twiceDetTwo = 2`, and rational base change `detTwo = 1`. -/
theorem sl2Int_freeMonoid_pseudochar_evals :
    let T := TaylorPseudochar.ofMatrixRep 2 sl2IntFreeRep
    let gS : FreeMonoid (Fin 2) := FreeMonoid.of 0
    let gT : FreeMonoid (Fin 2) := FreeMonoid.of 1
    let TQ := T.map (Int.castRingHom ℚ)
    T 1 = 2 ∧ T gS = 0 ∧ T gT = 2 ∧ T (gS * gT) = 1 ∧ taylorForm 3 T ![gS, gT, gS * gT] = 0 ∧
      twiceDetTwo T gS = 2 ∧ twiceDetTwo T gT = 2 ∧ twiceDetTwo T (gS * gT) = 2 ∧
      detTwo TQ gS = 1 ∧ detTwo TQ gT = 1 ∧ detTwo TQ (gS * gT) = 1 := by
  intro T gS gT TQ
  have hS : sl2IntFreeRep gS = !![0, -1; 1, 0] := by simp [sl2IntFreeRep, gS]
  have hT : sl2IntFreeRep gT = !![1, 1; 0, 1] := by simp [sl2IntFreeRep, gT]
  have hST : sl2IntFreeRep (gS * gT) = !![0, -1; 1, 1] := by
    rw [map_mul, hS, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ∀ x, (sl2IntFreeRep x).det = 1 → twiceDetTwo T x = 2 := fun x hx ↦ by
    rw [show twiceDetTwo T x = twiceDetTwo Matrix.trace (sl2IntFreeRep x) by
      simp [twiceDetTwo, T, map_pow], twiceDetTwo_matrix, hx]; norm_num
  have hdS := hd gS (by rw [hS, Matrix.det_fin_two_of]; norm_num)
  have hdT := hd gT (by rw [hT, Matrix.det_fin_two_of]; norm_num)
  have hdST := hd (gS * gT) (by rw [hST, Matrix.det_fin_two_of]; norm_num)
  have hdetQ : ∀ x, twiceDetTwo T x = 2 → detTwo TQ x = 1 := fun x hx ↦ by
    rw [detTwo_apply]; simp only [TQ, TaylorPseudochar.map_apply, ← map_pow, ← map_sub]
    change ⅟(2 : ℚ) * (Int.castRingHom ℚ) (twiceDetTwo T x) = 1; rw [hx]; norm_num
  refine ⟨T.map_one, by simp [T, hS, Matrix.trace, Fin.sum_univ_two],
    by simp [T, hT, Matrix.trace, Fin.sum_univ_two],
    by simp [T, hST, Matrix.trace, Fin.sum_univ_two],
    T.taylorForm_eq_zero ![gS, gT, gS * gT], hdS, hdT, hdST,
    hdetQ gS hdS, hdetQ gT hdT, hdetQ (gS * gT) hdST⟩

/-- **Concrete Realization 3 (`3 × 3` upper-triangular & diagonal `GL_3(ℚ)` representation)**:
verifies `S_4 = 0`, Newton `(e₁, e₂, e₃) = (6, 11, 6)`, exact `Matrix.charpoly` match, and
agreement with the `3`-character sum `1 + 2^n + 3^n`. -/
theorem upperTri3Rat_pseudochar_evals :
    let T := TaylorPseudochar.ofMatrixRep 3 upperTri3RatRep
    let χ₁ : Multiplicative ℕ →* ℚ :=
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ by ring }
    let χ₂ : Multiplicative ℕ →* ℚ :=
      { toFun := fun n ↦ (2 : ℚ) ^ (Multiplicative.toAdd n),
        map_one' := by simp, map_mul' := fun a b ↦ by simp [toAdd_mul, pow_add] }
    let χ₃ : Multiplicative ℕ →* ℚ :=
      { toFun := fun n ↦ (3 : ℚ) ^ (Multiplicative.toAdd n),
        map_one' := by simp, map_mul' := fun a b ↦ by simp [toAdd_mul, pow_add] }
    let g := Multiplicative.ofAdd (1 : ℕ)
    taylorForm 4 T ![1, g, g ^ 2, g ^ 3] = 0 ∧
      newtonE1 T g = 6 ∧ newtonE2 T g = 11 ∧ newtonE3 T g = 6 ∧
      charpolyThree T g = (upperTri3RatRep g).charpoly ∧
      charpolyThree T g = (X - 1) * (X - 2) * (X - 3) ∧
      T g = TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃ g ∧
      T (g ^ 2) = TaylorPseudochar.ofThreeChars χ₁ χ₂ χ₃ (g ^ 2) := by
  intro T χ₁ χ₂ χ₃ g
  have hM : upperTri3RatRep g = !![(1 : ℚ), 1, 2; 0, 2, 1; 0, 0, 3] := by simp [upperTri3RatRep, g]
  have hM2 : upperTri3RatRep (g ^ 2) = !![(1 : ℚ), 3, 9; 0, 4, 5; 0, 0, 9] := by
    rw [map_pow, hM, sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM3 : upperTri3RatRep (g ^ 3) = !![(1 : ℚ), 7, 32; 0, 8, 19; 0, 0, 27] := by
    rw [map_pow, hM, pow_succ,
      show (!![(1 : ℚ), 1, 2; 0, 2, 1; 0, 0, 3]) ^ 2 = !![1, 3, 9; 0, 4, 5; 0, 0, 9] by
        simpa [map_pow, hM] using hM2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have ht1 : T g = 6 := by simp [T, hM, Matrix.trace, Fin.sum_univ_three]; norm_num
  have ht2 : T (g ^ 2) = 14 := by simp [T, hM2, Matrix.trace, Fin.sum_univ_three]; norm_num
  have ht3 : T (g ^ 3) = 36 := by simp [T, hM3, Matrix.trace, Fin.sum_univ_three]; norm_num
  have he2 : newtonE2 T g = 11 := by unfold newtonE2 twiceNewtonE2; rw [ht1, ht2]; norm_num
  have he3 : newtonE3 T g = 6 := by unfold newtonE3 sixNewtonE3; rw [ht1, ht2, ht3]; norm_num
  refine ⟨T.taylorForm_eq_zero ![1, g, g ^ 2, g ^ 3], ht1, he2, he3,
    charpolyThree_ofMatrixRep upperTri3RatRep g, ?_,
    by rw [ht1]; simp [χ₁, χ₂, χ₃, g]; norm_num, by rw [ht2]; simp [χ₁, χ₂, χ₃, g]; norm_num⟩
  unfold charpolyThree; rw [show newtonE1 T g = 6 from ht1, he2, he3]; simp only [map_ofNat]; ring

/-- **Concrete Realization 4 (Non-abelian `S_3` `3 × 3` permutation representation over `ℚ`)**:
verifies `S_4 = 0`, exact Newton invariants on transpositions and `3`-cycles, exact
`Matrix.charpoly` match, and exact decomposition `T_perm = 1 + T_std`. -/
theorem s3_perm3Rat_pseudochar_evals :
    let T := TaylorPseudochar.ofMatrixRep 3 s3Perm3Rep
    let Tstd := TaylorPseudochar.ofMatrixRep 2 s3StdRep
    let triv : Equiv.Perm (Fin 3) →* ℚ :=
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (one_mul 1).symm }
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let r : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    taylorForm 4 T ![1, s, r, s * r] = 0 ∧
      (newtonE1 T s = 1 ∧ newtonE2 T s = -1 ∧ newtonE3 T s = -1) ∧
      (newtonE1 T r = 0 ∧ newtonE2 T r = 0 ∧ newtonE3 T r = 1) ∧
      charpolyThree T r = (s3Perm3Rep r).charpoly ∧ charpolyThree T r = X ^ 3 - 1 ∧
      T = TaylorPseudochar.addCharTwo triv Tstd := by
  intro T Tstd triv s r
  have htr : ∀ σ : Equiv.Perm (Fin 3), T σ = 1 + Tstd σ := fun σ ↦ by
    have hdiag : T σ = ∑ i : Fin 3, (if σ i = i then (1 : ℚ) else 0) := by
      simp [T, s3Perm3Rep, Matrix.trace]
    rw [hdiag, Fin.sum_univ_three]
    simp only [Tstd, TaylorPseudochar.ofMatrixRep_apply, s3StdRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, s3StdMat, Matrix.of_apply,
      Fin.castSucc_zero, Fin.castSucc_one]
    have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize σ 0 = a at hne01 hne02 ⊢; generalize σ 1 = b at hne01 hne12 ⊢
    generalize σ 2 = c at hne02 hne12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hne01 | exact absurd rfl hne02 | exact absurd rfl hne12 | norm_num
  have hs1 : T s = 1 := by
    rw [htr]; simp [Tstd, s3StdRep, s3StdMat, Matrix.trace, Fin.sum_univ_two,
      show s 0 = 1 by decide, show s 1 = 0 by decide]
  have hs2 : T (s ^ 2) = 3 := by
    rw [show s ^ 2 = 1 by ext i; fin_cases i <;> decide, T.map_one]; norm_num
  have hs3 : T (s ^ 3) = 1 := by rw [show s ^ 3 = s by ext i; fin_cases i <;> decide, hs1]
  have hr1 : T r = 0 := by
    rw [htr]; simp [Tstd, s3StdRep, s3StdMat, Matrix.trace, Fin.sum_univ_two,
      show r 0 = 1 by decide, show r 1 = 2 by decide]
  have hr2 : T (r ^ 2) = 0 := by
    rw [htr]; simp [Tstd, s3StdRep, s3StdMat, Matrix.trace, Fin.sum_univ_two,
      show (r ^ 2) 0 = 2 by decide, show (r ^ 2) 1 = 0 by decide]
  have hr3 : T (r ^ 3) = 3 := by
    rw [show r ^ 3 = 1 by ext i; fin_cases i <;> decide, T.map_one]; norm_num
  have hre2 : newtonE2 T r = 0 := by unfold newtonE2 twiceNewtonE2; rw [hr1, hr2]; norm_num
  have hre3 : newtonE3 T r = 1 := by unfold newtonE3 sixNewtonE3; rw [hr1, hr2, hr3]; norm_num
  refine ⟨T.taylorForm_eq_zero ![1, s, r, s * r],
    ⟨hs1, by unfold newtonE2 twiceNewtonE2; rw [hs1, hs2]; norm_num,
      by unfold newtonE3 sixNewtonE3; rw [hs1, hs2, hs3]; norm_num⟩,
    ⟨hr1, hre2, hre3⟩, charpolyThree_ofMatrixRep s3Perm3Rep r, ?_,
    by ext σ; simpa [triv] using htr σ⟩
  unfold charpolyThree; rw [show newtonE1 T r = 0 from hr1, hre2, hre3]
  simp only [map_zero, map_one, zero_mul, sub_zero, add_zero]

/-- **Sharp Counterexample 1 (Dimension sharpness)**: the `3 × 3` identity trace `T(g) = 3`
satisfies centrality and `S_4(T) = 0`, yet fails `S_3(T; 1, 1, 1) = 6 ≠ 0` and `T(1) = 3 ≠ 2`. -/
theorem counterexample_id3_fails_taylorForm_three :
    let T : Unit → ℚ := fun _ ↦ 3
    (∀ g h, T (g * h) = T (h * g)) ∧ taylorForm 4 T ![(), (), (), ()] = 0 ∧
      taylorForm 3 T ![(), (), ()] = 6 ∧ taylorForm 3 T ![(), (), ()] ≠ 0 ∧ T 1 ≠ (2 : ℚ) := by
  intro T
  have hcomm : ∀ g h : Unit, T (g * h) = T (h * g) := fun _ _ ↦ rfl
  have h3 : taylorForm 3 T ![(), (), ()] = 6 := by rw [taylorForm_three]; norm_num [T]
  exact ⟨hcomm, by rw [taylorForm_four]; norm_num [T], h3,
    by rw [h3]; norm_num, by norm_num [T]⟩

/-- **Sharp Counterexample 2 (Centrality sharpness)**: a normalized function `f : S_3 → ℚ` with
`f(1) = 2` breaking centrality `f(g * h) = f(h * g)` on non-commuting transpositions. -/
theorem counterexample_noncentral_s3 :
    let f : Equiv.Perm (Fin 3) → ℚ := fun σ ↦ 2 + (σ 0 : ℚ)
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let h : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    f 1 = 2 ∧ f (g * h) = 3 ∧ f (h * g) = 4 ∧ f (g * h) ≠ f (h * g) := by
  intro f g h
  have h2 : f (g * h) = 3 := by simp [f, show (g * h) 0 = 1 by decide]; norm_num
  have h3 : f (h * g) = 4 := by simp [f, show (h * g) 0 = 2 by decide]; norm_num
  exact ⟨by simp [f], h2, h3, by rw [h2, h3]; norm_num⟩

/-- **Sharp Counterexample 3 (Necessity of `S_3(T) = 0` for determinant multiplicativity)**:
on `Multiplicative (ZMod 3)`, the central function `T(1) = 2`, `T(g) = 0` (`g ≠ 1`) has
`T(1) = 2` and `det₂(1) = 1`, yet fails `S_3(T; g, g, g) = 4 ≠ 0` and breaks determinant
multiplicativity `det₂(g * g^2) = 1 ≠ 0 = det₂(g) * det₂(g^2)`. -/
theorem counterexample_failing_s3_breaks_det_mul :
    let T : Multiplicative (ZMod 3) → ℚ := fun x ↦ if x = 1 then 2 else 0
    let d : Multiplicative (ZMod 3) → ℚ := fun x ↦ ⅟(2 : ℚ) * (T x ^ 2 - T (x ^ 2))
    let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    T 1 = 2 ∧ (∀ x y, T (x * y) = T (y * x)) ∧ d 1 = 1 ∧
      taylorForm 3 T ![g, g, g] = 4 ∧ taylorForm 3 T ![g, g, g] ≠ 0 ∧
      d (g * g ^ 2) = 1 ∧ d g * d (g ^ 2) = 0 ∧ d (g * g ^ 2) ≠ d g * d (g ^ 2) := by
  intro T d g
  have hcomm : ∀ x y : Multiplicative (ZMod 3), T (x * y) = T (y * x) := fun x y ↦ by rw [mul_comm]
  have hg_ne : g ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) (by simpa [g] using congrArg Multiplicative.toAdd h)
  have hg2_ne : g ^ 2 ≠ 1 := fun h ↦
    (by decide : (1 + 1 : ZMod 3) ≠ 0) (by simpa [g, sq] using congrArg Multiplicative.toAdd h)
  have hg3 : g * g ^ 2 = 1 := Multiplicative.toAdd.injective (by
    simp only [toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one, g, toAdd_ofAdd]
    decide)
  have hg4 : (g ^ 2) ^ 2 = g := Multiplicative.toAdd.injective (by
    simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, g, toAdd_ofAdd]; decide)
  have hTg : T g = 0 := by simp [T, hg_ne]
  have hTg2 : T (g ^ 2) = 0 := by simp [T, hg2_ne]
  have hT1 : T 1 = 2 := by simp [T]
  have hs3 : taylorForm 3 T ![g, g, g] = 4 := by
    rw [taylorForm_three, show g * g = g ^ 2 from (sq g).symm,
      show g ^ 2 * g = 1 by rw [mul_comm, hg3], hTg, hTg2, hT1]; norm_num
  have hd1 : d 1 = 1 := by simp [d, T]; norm_num
  have hdg : d g = 0 := by simp [d, hTg, hTg2]
  have hdg2 : d (g ^ 2) = 0 := by simp [d, hg4, hTg, hTg2]
  refine ⟨hT1, hcomm, hd1, hs3, by rw [hs3]; norm_num, by rw [hg3, hd1],
    by rw [hdg, hdg2, mul_zero], by rw [hg3, hd1, hdg, hdg2, mul_zero]; norm_num⟩

end ConcreteRealizations

end PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility
