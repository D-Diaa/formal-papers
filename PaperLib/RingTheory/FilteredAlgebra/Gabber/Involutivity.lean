/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical
public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Induction
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Semiclassical

import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Gabber's Involutivity Theorem for Filtered Algebras

This module deduces Gabber's Involutivity Theorem (`Algebra.Filtration.characteristicIdeal` is
coisotropic for `Algebra.Filtration.semiclassicalBracket hd`) from the central-deformation theorem
`PaperLib.Gabber.gabber_central_deformation` proved in `Induction.lean`.

## Proof outline
Given an exhaustive almost-commutative `ℕ`-filtered `R`-algebra `(A, F)` over a `ℚ`-algebra `R`
with commutator degree `d ≥ 1` (`hd : HasCommutatorDegree F d`) and Noetherian associated graded
ring `AssociatedGraded F`, and a finitely generated `A`-module `M`:
1. Pick a good filtration `Γ` on `M`.
2. Form the Rees algebra `ReesSubalg F = ⨁_{k ≥ 0} F_k t^k ⊆ A[t]` and its quotient
   `ReesQuot F d = ReesSubalg F / (t^d)`. Since `[F_i, F_j] = 0` for `i + j < d` and
   `[F_i, F_j] ⊆ F_{i+j-d}` for `d ≤ i + j`, commutators in `ReesSubalg F` are divisible by
   `s = t^d`, so `ReesQuot F d` is commutative and `ReesQuot F d ⧸ (t) ≃+* AssociatedGraded F`.
   As `t^d = 0` in `ReesQuot F d`, `isNoetherianRing_of_nilpotent_quot` shows `ReesQuot F d` is
   Noetherian.
3. Form the Rees module `ReesMod Γ = ⨁_{k ≥ 0} Γ_k t^k`, finitely generated over `ReesSubalg F`
   by `isGoodModuleFiltration_iff_exists_generators`, with `t^d` regular on `ReesMod Γ`.
4. After `ULift`ing to a common universe `max u₂ u₃`, apply `gabber_central_deformation` and
   project along `π_t : ReesQuot F d ↠ AssociatedGraded F` (whose kernel is nilpotent `(t)`),
   identifying the central-deformation bracket with `semiclassicalBracket hd` and the annihilator
   radical with `characteristicRadical F Γ`.

## References
* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103** (1981),
  no. 3, 445--468, Theorem I, DOI `10.2307/2374101`.
-/

public section

namespace PaperLib.Gabber

open scoped DirectSum CentralDeformation
open Algebra.Filtration

section ReesConstruction

universe u₁ u₂ u₃

variable {R : Type u₁} {A : Type u₂} [CommRing R] [_root_.Algebra ℚ R] [Ring A] [_root_.Algebra R A]
variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem addMonoidAlgebra_coeff_mul {R' M : Type*} [Semiring R'] [AddMonoid M]
    [DecidableEq M] (f g : AddMonoidAlgebra R' M) (k : M) :
    (f * g).coeff k =
      f.coeff.sum fun i a ↦ g.coeff.sum fun j b ↦ if i + j = k then a * b else 0 := by
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.single_apply]

/-- The Rees subring `⨁_{k : ℕ} F_k t^k` inside `AddMonoidAlgebra A ℕ`. -/
private def reesSubring : Subring (AddMonoidAlgebra A ℕ) where
  carrier := { f : AddMonoidAlgebra A ℕ | ∀ k : ℕ, f.coeff k ∈ F k }
  mul_mem' {f g} hf hg k := by
    change (f * g).coeff k ∈ F k
    rw [addMonoidAlgebra_coeff_mul]
    refine Submodule.sum_mem (F k) fun i _ ↦ Submodule.sum_mem (F k) fun j _ ↦ ?_
    dsimp only
    by_cases h : i + j = k
    · simp only [h, ↓reduceIte]
      have hmem : f.coeff i * g.coeff j ∈ F (i + j) := SetLike.mul_mem_graded (hf i) (hg j)
      exact h ▸ hmem
    · simp only [h, ↓reduceIte]; exact zero_mem _
  one_mem' k := by
    change (1 : AddMonoidAlgebra A ℕ).coeff k ∈ F k
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact SetLike.one_mem_graded F
    · exact zero_mem _
  add_mem' {f g} hf hg k := by
    change (f + g).coeff k ∈ F k
    rw [AddMonoidAlgebra.coeff_add]; exact (F k).add_mem (hf k) (hg k)
  zero_mem' k := by
    change (0 : AddMonoidAlgebra A ℕ).coeff k ∈ F k
    rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem (F k)
  neg_mem' {f} hf k := by
    change (-f).coeff k ∈ F k
    rw [AddMonoidAlgebra.coeff_neg]; exact (F k).neg_mem (hf k)

omit [_root_.Algebra ℚ R] in
private theorem reesSubring_coeff_mem (f : reesSubring F) (k : ℕ) : f.1.coeff k ∈ F k := f.2 k

/-- Monomial `a t^k` in `reesSubring F`. -/
private noncomputable def reesSingle (k : ℕ) (a : A) (ha : a ∈ F k) : reesSubring F :=
  ⟨AddMonoidAlgebra.single k a, fun n ↦ by
    rw [AddMonoidAlgebra.coeff_single]
    by_cases h : k = n
    · subst h; simpa only [Finsupp.single_eq_same] using ha
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact zero_mem _⟩

omit [_root_.Algebra ℚ R] in
private theorem reesSingle_mul (i j : ℕ) (a b : A) (ha : a ∈ F i) (hb : b ∈ F j) :
    reesSingle F i a ha * reesSingle F j b hb =
      reesSingle F (i + j) (a * b) (SetLike.mul_mem_graded ha hb) := by
  apply Subtype.ext
  change AddMonoidAlgebra.single i a * AddMonoidAlgebra.single j b =
    AddMonoidAlgebra.single (i + j) (a * b)
  exact AddMonoidAlgebra.single_mul_single (R := A) (M := ℕ) (m₁ := i) (m₂ := j) a b

omit [_root_.Algebra ℚ R] in
private theorem reesSingle_add (k : ℕ) (a b : A) (ha : a ∈ F k) (hb : b ∈ F k) :
    reesSingle F k a ha + reesSingle F k b hb =
      reesSingle F k (a + b) ((F k).add_mem ha hb) := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext n
  change (AddMonoidAlgebra.single k a + AddMonoidAlgebra.single k b).coeff n =
    (AddMonoidAlgebra.single k (a + b)).coeff n
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_add]
  rfl

/-- `ℚ`-algebra structure on `reesSubring F` via degree-`0` scalars. -/
@[instance_reducible]
private noncomputable def algebraRatReesSubring : _root_.Algebra ℚ (reesSubring F) :=
  algebraOfCentralHom
    { toFun := fun q ↦ reesSingle F 0 (algebraMap R A (algebraMap ℚ R q))
        (Algebra.Filtration.algebraMap_mem_zero F _)
      map_one' := by
        apply Subtype.ext; simp [reesSingle, AddMonoidAlgebra.one_def]
      map_mul' := fun q₁ q₂ ↦ by
        rw [reesSingle_mul]; apply Subtype.ext; simp [map_mul]
      map_zero' := by apply Subtype.ext; simp [reesSingle]
      map_add' := fun q₁ q₂ ↦ by
        rw [reesSingle_add]; apply Subtype.ext; simp [map_add] }
    (fun q f ↦ by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
      change (AddMonoidAlgebra.single 0 (algebraMap R A (algebraMap ℚ R q)) * f.1).coeff k =
        (f.1 * AddMonoidAlgebra.single 0 (algebraMap R A (algebraMap ℚ R q))).coeff k
      rw [addMonoidAlgebra_coeff_mul, addMonoidAlgebra_coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hR : (f.1.coeff.sum fun i a ↦ (Finsupp.single 0 (algebraMap R A (algebraMap ℚ R q))).sum
          fun j b ↦ if i + j = k then a * b else 0) =
          f.1.coeff.sum fun i a ↦ if i + 0 = k then a * algebraMap R A (algebraMap ℚ R q) else 0 :=
        Finsupp.sum_congr fun i _ ↦ Finsupp.sum_single_index (by simp)
      rw [hR]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp only [zero_add, add_zero]
      split_ifs
      · exact _root_.Algebra.commutes _ _
      · rfl)

/-- The Rees variable `t = 1 · t^1` in `reesSubring F`. -/
private noncomputable def reesT : reesSubring F :=
  reesSingle F 1 1 (mono F (Nat.zero_le 1) (SetLike.one_mem_graded F))

omit [_root_.Algebra ℚ R] in
private theorem reesT_pow (n : ℕ) :
    reesT F ^ n = reesSingle F n 1 (mono F (Nat.zero_le n) (SetLike.one_mem_graded F)) := by
  induction n with
  | zero => apply Subtype.ext; simp [reesSingle, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, reesT, reesSingle_mul]
    apply Subtype.ext; simp [reesSingle]

omit [_root_.Algebra ℚ R] in
private theorem reesT_pow_mul_apply (n : ℕ) (f : reesSubring F) (k : ℕ) :
    (reesT F ^ n * f).1.coeff k = if n ≤ k then f.1.coeff (k - n) else 0 := by
  rw [reesT_pow]
  change (AddMonoidAlgebra.single n (1 : A) * f.1).coeff k = _
  rw [addMonoidAlgebra_coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    rw [Finsupp.sum_eq_single (k - n)
      (fun j _ hj ↦ by have hne : n + j ≠ k := by omega
                       simp only [hne, ↓reduceIte])
      (fun _ ↦ by simp)]
    have heq : n + (k - n) = k := by omega
    simp only [heq, ↓reduceIte, one_mul]
  · simp only [hnk, ↓reduceIte]
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : n + j ≠ k := by omega
      simp only [hne, ↓reduceIte]

omit [_root_.Algebra ℚ R] in
private theorem reesT_pow_central (n : ℕ) (f : reesSubring F) :
    reesT F ^ n * f = f * reesT F ^ n := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
  rw [reesT_pow_mul_apply, reesT_pow]
  change (if n ≤ k then f.1.coeff (k - n) else 0) =
    (f.1 * AddMonoidAlgebra.single n (1 : A)).coeff k
  rw [addMonoidAlgebra_coeff_mul, AddMonoidAlgebra.coeff_single]
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    rw [Finsupp.sum_eq_single (k - n)
      (fun i _ hi ↦ by
        rw [Finsupp.sum_single_index (by simp)]
        have hne : i + n ≠ k := by omega
        simp only [hne, ↓reduceIte])
      (fun _ ↦ by
        rw [Finsupp.sum_single_index (by simp)]
        have heq : k - n + n = k := by omega
        simp only [heq, ↓reduceIte, zero_mul])]
    rw [Finsupp.sum_single_index (by simp)]
    have heq : k - n + n = k := by omega
    simp only [heq, ↓reduceIte, mul_one]
  · simp only [hnk, ↓reduceIte]
    symm
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Finsupp.sum_single_index (by simp)]
      have hne : i + n ≠ k := by omega
      simp only [hne, ↓reduceIte]

omit [_root_.Algebra ℚ R] in
private theorem reesT_pow_reg (n : ℕ) {f : reesSubring F} (h : reesT F ^ n * f = 0) : f = 0 := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
  have hk := congrArg (fun g : reesSubring F ↦ g.1.coeff (n + k)) h
  rw [reesT_pow_mul_apply] at hk
  have hle : n ≤ n + k := Nat.le_add_right n k
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left] at hk
  exact hk

/-- Shift a Rees element down by `n` degrees when its first `n` coefficients vanish and higher
coefficients lie in `F (k - n)`. -/
private noncomputable def reesShift (n : ℕ) (f : reesSubring F)
    (_hlow : ∀ k < n, f.1.coeff k = 0) (hhigh : ∀ k, f.1.coeff (n + k) ∈ F k) : reesSubring F := by
  classical
  refine ⟨AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (f.1.coeff.support.image fun k ↦ k - n) (fun k ↦ f.1.coeff (n + k)) ?_),
    hhigh⟩
  intro k hk
  refine Finset.mem_image.mpr ⟨n + k, Finsupp.mem_support_iff.mpr hk, Nat.add_sub_cancel_left n k⟩

omit [_root_.Algebra ℚ R] in
private theorem reesT_pow_mul_reesShift (n : ℕ) (f : reesSubring F)
    (hlow : ∀ k < n, f.1.coeff k = 0) (hhigh : ∀ k, f.1.coeff (n + k) ∈ F k) :
    reesT F ^ n * reesShift F n f hlow hhigh = f := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
  rw [reesT_pow_mul_apply]
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    change f.1.coeff (n + (k - n)) = f.1.coeff k
    rw [Nat.add_sub_cancel' hnk]
  · simp only [hnk, ↓reduceIte]
    exact (hlow k (Nat.lt_of_not_ge hnk)).symm

/-- Congruence `f ≡ g (mod t^d)` on `reesSubring F`. -/
private def reesCon (d : ℕ) : RingCon (reesSubring F) where
  r f g := ∃ h : reesSubring F, f - g = reesT F ^ d * h
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := fun ⟨h, hh⟩ ↦ ⟨-h, by rw [mul_neg, ← hh, neg_sub]⟩
      trans := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦ ⟨h₁ + h₂, by rw [mul_add, ← h₁', ← h₂']; abel⟩ }
  add' := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦ ⟨h₁ + h₂, by rw [mul_add, ← h₁', ← h₂']; abel⟩
  mul' := fun {a₁ b₁ a₂ b₂} ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦
    ⟨h₁ * a₂ + b₁ * h₂, by
      rw [mul_add, ← mul_assoc, ← h₁', ← mul_assoc, reesT_pow_central F d b₁, mul_assoc, ← h₂']
      simp only [sub_mul, mul_sub]; abel⟩

/-- Quotient ring `ReesSubalg F / (t^d)`. -/
private abbrev ReesQuot (d : ℕ) : Type u₂ := (reesCon F d).Quotient

/-- Quotient homomorphism `reesSubring F →+* ReesQuot F d`. -/
private noncomputable def reesMk (d : ℕ) : reesSubring F →+* ReesQuot F d := (reesCon F d).mk'

omit [_root_.Algebra ℚ R] in
private theorem reesMk_surj (d : ℕ) : Function.Surjective (reesMk F d) :=
  (reesCon F d).mk'_surjective

omit [_root_.Algebra ℚ R] in
private theorem reesMk_eq_zero_iff (d : ℕ) (f : reesSubring F) :
    reesMk F d f = 0 ↔ ∃ h : reesSubring F, f = reesT F ^ d * h := by
  rw [← map_zero (reesMk F d)]
  change (f : ReesQuot F d) = ((0 : reesSubring F) : ReesQuot F d) ↔ _
  rw [RingCon.eq]
  change (∃ h, f - 0 = reesT F ^ d * h) ↔ _
  simp only [sub_zero]

omit [_root_.Algebra ℚ R] in
/-- Commutators in `reesSubring F` are divisible by `t^d` when `HasCommutatorDegree F d`. -/
private theorem rees_commutator_div {d : ℕ} (hd : HasCommutatorDegree F d)
    (f g : reesSubring F) : ∃ h : reesSubring F, f * g - g * f = reesT F ^ d * h := by
  have hlow : ∀ k < d, (f * g - g * f).1.coeff k = 0 := fun k hk ↦ by
    change (f.1 * g.1 - g.1 * f.1).coeff k = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, addMonoidAlgebra_coeff_mul,
      addMonoidAlgebra_coeff_mul]
    have hcomm_sum :
        (g.1.coeff.sum fun j b ↦ f.1.coeff.sum fun i a ↦ if j + i = k then b * a else 0) =
        (f.1.coeff.sum fun i a ↦ g.1.coeff.sum fun j b ↦ if i + j = k then b * a else 0) := by
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      rw [Nat.add_comm j i]
    rw [hcomm_sum, sub_eq_zero]
    refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
    split_ifs with hij
    · exact sub_eq_zero.mp (hd.commutator_eq_zero_of_lt (f.2 i) (g.2 j) (by omega))
    · rfl
  have hhigh : ∀ k : ℕ, (f * g - g * f).1.coeff (d + k) ∈ F k := fun k ↦ by
    change (f.1 * g.1 - g.1 * f.1).coeff (d + k) ∈ F k
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, addMonoidAlgebra_coeff_mul,
      addMonoidAlgebra_coeff_mul]
    have hcomm_sum :
        (g.1.coeff.sum fun j b ↦ f.1.coeff.sum fun i a ↦ if j + i = d + k then b * a else 0) =
        (f.1.coeff.sum fun i a ↦ g.1.coeff.sum fun j b ↦ if i + j = d + k then b * a else 0) := by
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      rw [Nat.add_comm j i]
    rw [hcomm_sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem (F k) fun i _ ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem (F k) fun j _ ↦ ?_
    split_ifs with hij
    · have hmem := hd.commutator_mem_of_le (f.2 i) (g.2 j) (by omega : d ≤ i + j)
      have hdeg : i + j - d = k := by omega
      rwa [hdeg] at hmem
    · rw [sub_self]; exact zero_mem _
  exact ⟨reesShift F d (f * g - g * f) hlow hhigh,
    (reesT_pow_mul_reesShift F d (f * g - g * f) hlow hhigh).symm⟩

/-- `ReesQuot F d` is commutative when `HasCommutatorDegree F d`. -/
@[instance_reducible]
private noncomputable def commRingReesQuot {d : ℕ} (hd : HasCommutatorDegree F d) :
    CommRing (ReesQuot F d) where
  mul_comm x y := by
    obtain ⟨f, rfl⟩ := reesMk_surj F d x
    obtain ⟨g, rfl⟩ := reesMk_surj F d y
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, reesMk_eq_zero_iff]
    exact rees_commutator_div F hd f g

/-- `ℚ`-algebra structure on `ReesQuot F d`. -/
@[instance_reducible]
private noncomputable def algebraRatReesQuot {d : ℕ} (hd : HasCommutatorDegree F d) :
    let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
    _root_.Algebra ℚ (ReesQuot F d) :=
  let _ : _root_.Algebra ℚ (reesSubring F) := algebraRatReesSubring F
  let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
  RingHom.toAlgebra ((reesMk F d).comp (algebraMap ℚ (reesSubring F)))

/-- Projection `reesSubring F →+* AssociatedGraded F` sending `∑ a_k t^k ↦ ∑ symbol k a_k`. -/
private noncomputable def reesToGr :
    reesSubring F →+* AssociatedGraded F where
  toFun f := ∑ k ∈ f.1.coeff.support, symbol F k ⟨f.1.coeff k, reesSubring_coeff_mem F f k⟩
  map_one' := by
    have hsupp : ((1 : reesSubring F).1.coeff.support) ⊆ {0} := by
      intro k hk
      rw [Finsupp.mem_support_iff] at hk
      change (1 : AddMonoidAlgebra A ℕ).coeff k ≠ 0 at hk
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hk
      by_cases h : 0 = k
      · exact Finset.mem_singleton.mpr h.symm
      · simp [h] at hk
    rw [Finset.sum_subset hsupp (fun k _ hk ↦ by
      rw [symbol_eq_zero_iff]
      change (1 : reesSubring F).1.coeff k ∈ prev F k
      rw [Finsupp.notMem_support_iff.mp hk]; exact zero_mem _), Finset.sum_singleton]
    have h1 : (1 : reesSubring F).1.coeff 0 = (1 : A) := by
      change (1 : AddMonoidAlgebra A ℕ).coeff 0 = 1
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [show (⟨(1 : reesSubring F).1.coeff 0, reesSubring_coeff_mem F 1 0⟩ : F 0) =
      ⟨1, SetLike.one_mem_graded F⟩ from Subtype.ext h1, symbol_one]
  map_mul' f g := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, symbol_mul_symbol]
    ext n
    have hsum_apply : ∀ (s : Finset ℕ) (h : ℕ → AssociatedGraded F),
        (∑ i ∈ s, h i) n = ∑ i ∈ s, (h i) n := by
      intro s h
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    rw [hsum_apply]
    simp_rw [hsum_apply]
    have hsym_n : ∀ (k : ℕ) (x : F k),
        (symbol F k x) n = if h : k = n then
          h ▸ principalSymbol F k x else 0 := fun k x ↦ by
      rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp only [hkn, ↓reduceDIte, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
    have hL : (∑ k ∈ (f * g).1.coeff.support,
          (symbol F k ⟨(f * g).1.coeff k, reesSubring_coeff_mem F (f * g) k⟩) n) =
        principalSymbol F n ⟨(f * g).1.coeff n, reesSubring_coeff_mem F (f * g) n⟩ := by
      by_cases hn : n ∈ (f * g).1.coeff.support
      · rw [Finset.sum_eq_single n
          (fun k _ hkn ↦ by rw [hsym_n]; simp only [hkn, ↓reduceDIte])
          (fun hnot ↦ absurd hn hnot), hsym_n]
        simp only [↓reduceDIte]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
            have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
            rw [hsym_n]; simp only [hkn, ↓reduceDIte]]
        have h0 : (f * g).1.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
        symm
        rw [principalSymbol_eq_zero_iff]
        change (f * g).1.coeff n ∈ prev F n
        rw [h0]; exact zero_mem _
    rw [hL]
    have hterm : ∀ i ∈ f.1.coeff.support, ∀ j ∈ g.1.coeff.support,
        (symbol F (i + j) ⟨f.1.coeff i * g.1.coeff j,
          SetLike.mul_mem_graded (reesSubring_coeff_mem F f i) (reesSubring_coeff_mem F g j)⟩) n =
        principalSymbol F n ⟨if i + j = n then f.1.coeff i * g.1.coeff j else 0, by
          split_ifs with hij
          · exact hij ▸ SetLike.mul_mem_graded (f.2 i) (g.2 j)
          · exact zero_mem _⟩ := fun i _ j _ ↦ by
      rw [hsym_n]
      by_cases hij : i + j = n
      · subst hij; simp
      · simp only [hij, ↓reduceDIte, ↓reduceIte]
        symm; exact map_zero _
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
    simp_rw [← map_sum]
    congr 1
    apply Subtype.ext
    change (f.1 * g.1).coeff n =
      ((F n).subtype) (∑ i ∈ f.1.coeff.support, ∑ j ∈ g.1.coeff.support, _)
    rw [map_sum]
    simp_rw [map_sum]
    rw [addMonoidAlgebra_coeff_mul, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum]
    rfl
  map_zero' := by simp
  map_add' f g := by
    classical
    let S : Finset ℕ := f.1.coeff.support ∪ g.1.coeff.support
    have hpad : ∀ u : reesSubring F, u.1.coeff.support ⊆ S →
        (∑ k ∈ u.1.coeff.support, symbol F k ⟨u.1.coeff k, reesSubring_coeff_mem F u k⟩) =
        ∑ k ∈ S, symbol F k ⟨u.1.coeff k, reesSubring_coeff_mem F u k⟩ := fun u hS ↦ by
      refine Finset.sum_subset hS fun k _ hk ↦ ?_
      rw [symbol_eq_zero_iff]
      change u.1.coeff k ∈ prev F k
      rw [Finsupp.notMem_support_iff.mp hk]; exact zero_mem _
    have hsupp_add : (f + g).1.coeff.support ⊆ S := by
      change (f.1 + g.1).coeff.support ⊆ S
      rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
    rw [hpad (f + g) hsupp_add, hpad f Finset.subset_union_left,
      hpad g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_add]; congr 1

omit [_root_.Algebra ℚ R] in
private theorem reesToGr_single (k : ℕ) (a : A) (ha : a ∈ F k) :
    reesToGr F (reesSingle F k a ha) = symbol F k ⟨a, ha⟩ := by
  change ∑ n ∈ (reesSingle F k a ha).1.coeff.support,
    symbol F n ⟨(reesSingle F k a ha).1.coeff n, reesSubring_coeff_mem F _ n⟩ = symbol F k ⟨a, ha⟩
  have hsupp : (reesSingle F k a ha).1.coeff.support ⊆ {k} := by
    intro n hn
    rw [Finsupp.mem_support_iff] at hn
    change (AddMonoidAlgebra.single k a).coeff n ≠ 0 at hn
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hn
    by_cases h : k = n
    · exact Finset.mem_singleton.mpr h.symm
    · simp [h] at hn
  rw [Finset.sum_subset hsupp (fun n _ hn ↦ by
    rw [symbol_eq_zero_iff]
    change (reesSingle F k a ha).1.coeff n ∈ prev F n
    rw [Finsupp.notMem_support_iff.mp hn]; exact zero_mem _), Finset.sum_singleton]
  congr 1; apply Subtype.ext
  change (AddMonoidAlgebra.single k a).coeff k = a
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

omit [_root_.Algebra ℚ R] in
private theorem reesToGr_reesT_pow_mul {d : ℕ} (hd : 1 ≤ d)
    (h : reesSubring F) : reesToGr F (reesT F ^ d * h) = 0 := by
  change ∑ k ∈ (reesT F ^ d * h).1.coeff.support,
    symbol F k ⟨(reesT F ^ d * h).1.coeff k, reesSubring_coeff_mem F _ k⟩ = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [symbol_eq_zero_iff]
  change (reesT F ^ d * h).1.coeff k ∈ prev F k
  rw [reesT_pow_mul_apply]
  split_ifs with hdk
  · cases k with
    | zero => omega
    | succ k' =>
      rw [prev_succ]
      exact mono F (by omega : k' + 1 - d ≤ k') (h.2 (k' + 1 - d))
  · exact zero_mem _

/-- Induced surjective ring hom `π_t : ReesQuot F d →+* AssociatedGraded F`. -/
private noncomputable def reesQuotToGr {d : ℕ} (hd : HasCommutatorDegree F d) :
    ReesQuot F d →+* AssociatedGraded F :=
  RingCon.lift (reesCon F d) (reesToGr F) (fun {f g} ⟨h, hh⟩ ↦ by
    change reesToGr F f = reesToGr F g
    rw [← sub_eq_zero, ← map_sub, hh]
    exact reesToGr_reesT_pow_mul F hd.one_le h)

omit [_root_.Algebra ℚ R] in
private theorem reesQuotToGr_mk {d : ℕ} (hd : HasCommutatorDegree F d)
    (f : reesSubring F) : reesQuotToGr F hd (reesMk F d f) = reesToGr F f := rfl

omit [_root_.Algebra ℚ R] in
private theorem reesQuotToGr_surj {d : ℕ} (hd : HasCommutatorDegree F d) :
    Function.Surjective (reesQuotToGr F hd) := fun z ↦ by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨x₁, rfl⟩ := ih₁; obtain ⟨x₂, rfl⟩ := ih₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  | of k u =>
    obtain ⟨⟨a, ha⟩, rfl⟩ := principalSymbol_surjective F k u
    refine ⟨reesMk F d (reesSingle F k a ha), ?_⟩
    rw [reesQuotToGr_mk, reesToGr_single]; rfl

omit [_root_.Algebra ℚ R] in
private theorem ker_reesQuotToGr {d : ℕ} (hd : HasCommutatorDegree F d) :
    let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
    RingHom.ker (reesQuotToGr F hd) = Ideal.span {reesMk F d (reesT F)} := by
  let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
  dsimp only
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := reesMk_surj F d x
    rw [RingHom.mem_ker, reesQuotToGr_mk] at hx
    have hcoeff : ∀ k : ℕ, f.1.coeff k ∈ prev F k := fun k ↦ by
      have hk := congrArg (fun z : AssociatedGraded F ↦ z k) hx
      rw [DirectSum.zero_apply] at hk
      have hsum_eq : (reesToGr F f) k = principalSymbol F k ⟨f.1.coeff k, f.2 k⟩ := by
        change (∑ n ∈ f.1.coeff.support,
          symbol F n ⟨f.1.coeff n, reesSubring_coeff_mem F f n⟩) k = _
        have hsum_apply : ∀ (s : Finset ℕ) (h : ℕ → AssociatedGraded F),
            (∑ i ∈ s, h i) k = ∑ i ∈ s, (h i) k := by
          intro s h
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
        rw [hsum_apply]
        by_cases hks : k ∈ f.1.coeff.support
        · rw [Finset.sum_eq_single k
            (fun n _ hnk ↦ by
              simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
              exact DirectSum.of_eq_of_ne _ _ _ hnk.symm)
            (fun hnot ↦ absurd hks hnot)]
          simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · rw [Finset.sum_eq_zero fun n hn ↦ by
              have hnk : n ≠ k := fun h ↦ hks (h ▸ hn)
              simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
              exact DirectSum.of_eq_of_ne _ _ _ hnk.symm]
          symm
          rw [principalSymbol_eq_zero_iff]
          change f.1.coeff k ∈ prev F k
          rw [Finsupp.notMem_support_iff.mp hks]; exact zero_mem _
      rw [hsum_eq] at hk
      exact (principalSymbol_eq_zero_iff F ⟨f.1.coeff k, f.2 k⟩).mp hk
    have hlow : ∀ k < 1, f.1.coeff k = 0 := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 := hcoeff 0
      rwa [prev_zero, Submodule.mem_bot] at h0
    have hhigh : ∀ k : ℕ, f.1.coeff (1 + k) ∈ F k := fun k ↦ by
      have hk1 : 1 + k = k + 1 := by omega
      rw [hk1]
      have h1 := hcoeff (k + 1)
      rwa [prev_succ] at h1
    let g : reesSubring F := reesShift F 1 f hlow hhigh
    have hfg : f = reesT F * g := by
      have h1 := reesT_pow_mul_reesShift F 1 f hlow hhigh
      rw [pow_one] at h1
      exact h1.symm
    rw [hfg, map_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, reesQuotToGr_mk]
    have h1 := reesToGr_reesT_pow_mul F (d := 1) le_rfl 1
    rwa [pow_one, mul_one] at h1

omit [_root_.Algebra ℚ R] in
/-- `ReesQuot F d` is Noetherian whenever `AssociatedGraded F` is Noetherian. -/
private theorem isNoetherianRing_reesQuot {d : ℕ} (hd : HasCommutatorDegree F d)
    [IsNoetherianRing (AssociatedGraded F)] :
    let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
    IsNoetherianRing (ReesQuot F d) := by
  let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
  dsimp only
  let tQ : ReesQuot F d := reesMk F d (reesT F)
  have htQ_pow : tQ ^ d = 0 := by
    change (reesMk F d (reesT F)) ^ d = 0
    rw [← map_pow, reesMk_eq_zero_iff]
    exact ⟨1, (mul_one _).symm⟩
  let e : (ReesQuot F d ⧸ RingHom.ker (reesQuotToGr F hd)) ≃+* AssociatedGraded F :=
    RingHom.quotientKerEquivOfSurjective (reesQuotToGr_surj F hd)
  have hQ_ker : IsNoetherianRing (ReesQuot F d ⧸ RingHom.ker (reesQuotToGr F hd)) :=
    isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  have hQ_span : IsNoetherianRing (ReesQuot F d ⧸ Ideal.span {tQ}) :=
    isNoetherianRing_of_surjective _ _
      (Ideal.quotEquivOfEq (ker_reesQuotToGr F hd)).toRingHom
      (Ideal.quotEquivOfEq (ker_reesQuotToGr F hd)).surjective
  exact isNoetherianRing_of_nilpotent_quot tQ htQ_pow hQ_span

end ReesConstruction

/-! ### 2. Rees Module of a Good Module Filtration -/

section ReesModule

universe u₁ u₂ u₃

variable {R : Type u₁} {A : Type u₂} {M : Type u₃}
  [CommRing R] [_root_.Algebra ℚ R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]

/-- The Rees module `⨁_{k : ℕ} Γ_k t^k` inside `ℕ →₀ M`. -/
private def reesModSubgroup : AddSubgroup (ℕ →₀ M) where
  carrier := { m : ℕ →₀ M | ∀ k : ℕ, m k ∈ Γ k }
  add_mem' {_ _} h₁ h₂ k := (Γ k).add_mem (h₁ k) (h₂ k)
  zero_mem' k := zero_mem (Γ k)
  neg_mem' {_} hm k := (Γ k).neg_mem (hm k)

/-- Monomial `x t^k` in `reesModSubgroup Γ`. -/
private noncomputable def reesModSingle (k : ℕ) (x : M) (hx : x ∈ Γ k) : reesModSubgroup Γ :=
  ⟨Finsupp.single k x, fun n ↦ by
    by_cases h : k = n
    · subst h; simpa only [Finsupp.single_eq_same] using hx
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact zero_mem _⟩

/-- Graded scalar multiplication `(f • m)_n = ∑_{i+j=n} f_i • m_j` on `ℕ →₀ M`. -/
private noncomputable def reesRawSMul (f : AddMonoidAlgebra A ℕ) (m : ℕ →₀ M) : ℕ →₀ M :=
  f.coeff.sum fun i a ↦ m.sum fun j x ↦ Finsupp.single (i + j) (a • x)

private theorem reesRawSMul_apply (f : AddMonoidAlgebra A ℕ) (m : ℕ →₀ M) (k : ℕ) :
    reesRawSMul f m k = f.coeff.sum fun i a ↦ m.sum fun j x ↦ if i + j = k then a • x else 0 := by
  dsimp only [reesRawSMul]
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.single_apply]

private theorem reesRawSMul_single_single (i j : ℕ) (a : A) (x : M) :
    reesRawSMul (AddMonoidAlgebra.single i a) (Finsupp.single j x) =
      Finsupp.single (i + j) (a • x) := by
  dsimp only [reesRawSMul]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

omit [_root_.Algebra ℚ R] [IsScalarTower R A M] in
private theorem reesModSubgroup_coeff_mem (m : reesModSubgroup Γ) (k : ℕ) : m.1 k ∈ Γ k := m.2 k

omit [_root_.Algebra ℚ R] [IsScalarTower R A M] in
private theorem reesRawSMul_mem {f : reesSubring F} {m : reesModSubgroup Γ} (k : ℕ) :
    reesRawSMul f.1 m.1 k ∈ Γ k := by
  rw [reesRawSMul_apply]
  refine Submodule.sum_mem (Γ k) fun i _ ↦ Submodule.sum_mem (Γ k) fun j _ ↦ ?_
  dsimp only
  split_ifs with h
  · exact h ▸ SetLike.GradedSMul.smul_mem (f.2 i) (m.2 j)
  · exact zero_mem _

/-- `Module (reesSubring F) (reesModSubgroup Γ)` via graded convolution. -/
@[instance_reducible]
private noncomputable def moduleReesMod : Module (reesSubring F) (reesModSubgroup Γ) where
  smul f m := ⟨reesRawSMul f.1 m.1, reesRawSMul_mem F Γ⟩
  one_smul m := by
    apply Subtype.ext; ext k
    change reesRawSMul (1 : AddMonoidAlgebra A ℕ) m.1 k = m.1 k
    rw [reesRawSMul_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum_eq_single k
      (fun j _ hjk ↦ by have hne : 0 + j ≠ k := by omega
                        simp only [hne, ↓reduceIte])
      (fun _ ↦ by simp)]
    simp
  mul_smul f g m := by
    apply Subtype.ext; ext k
    change reesRawSMul (f.1 * g.1) m.1 k = reesRawSMul f.1 (reesRawSMul g.1 m.1) k
    have hlin_f : ∀ (u v : AddMonoidAlgebra A ℕ) (x : ℕ →₀ M),
        reesRawSMul (u + v) x k = reesRawSMul u x k + reesRawSMul v x k := fun u v x ↦ by
      simp only [reesRawSMul_apply, AddMonoidAlgebra.coeff_add]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [add_smul])]
    have hlin_m : ∀ (u : AddMonoidAlgebra A ℕ) (x y : ℕ →₀ M),
        reesRawSMul u (x + y) k = reesRawSMul u x k + reesRawSMul u y k := fun u x y ↦ by
      simp only [reesRawSMul_apply]
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        split_ifs <;> simp [smul_add])]
    have h0_f : ∀ x : ℕ →₀ M, reesRawSMul (0 : AddMonoidAlgebra A ℕ) x k = 0 := fun x ↦ by
      simp [reesRawSMul_apply]
    have h0_m : ∀ u : AddMonoidAlgebra A ℕ, reesRawSMul u (0 : ℕ →₀ M) k = 0 := fun u ↦ by
      simp [reesRawSMul_apply]
    generalize f.1 = f0, g.1 = g0, m.1 = m0
    induction f0 using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, h0_f, h0_f]
    | add f₁ f₂ ih₁ ih₂ => rw [add_mul, hlin_f, hlin_f, ih₁, ih₂]
    | single i a =>
      induction g0 using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [mul_zero, h0_f]
        have h00 : reesRawSMul (0 : AddMonoidAlgebra A ℕ) m0 = 0 := by
          ext n; simp [reesRawSMul_apply]
        rw [h00, h0_m]
      | add g₁ g₂ ih₁ ih₂ =>
        rw [mul_add, hlin_f]
        have hadd_m : reesRawSMul (g₁ + g₂) m0 = reesRawSMul g₁ m0 + reesRawSMul g₂ m0 := by
          ext n
          simp only [Finsupp.add_apply, reesRawSMul_apply, AddMonoidAlgebra.coeff_add]
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs <;> simp [add_smul])]
        rw [hadd_m, hlin_m, ih₁, ih₂]
      | single j b =>
        induction m0 using Finsupp.induction with
        | zero =>
          rw [h0_m]
          have h00 : reesRawSMul (AddMonoidAlgebra.single j b) (0 : ℕ →₀ M) = 0 := by
            ext n; simp [reesRawSMul_apply]
          rw [h00, h0_m]
        | single_add l x m' _ _ ihm =>
          rw [hlin_m]
          have hadd_m2 : reesRawSMul (AddMonoidAlgebra.single j b) (Finsupp.single l x + m') =
              reesRawSMul (AddMonoidAlgebra.single j b) (Finsupp.single l x) +
                reesRawSMul (AddMonoidAlgebra.single j b) m' := by
            ext n
            simp only [Finsupp.add_apply, reesRawSMul_apply]
            rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
              split_ifs <;> simp [smul_add])]
          rw [hadd_m2, hlin_m, ihm]
          congr 1
          rw [AddMonoidAlgebra.single_mul_single, reesRawSMul_single_single,
            reesRawSMul_single_single, reesRawSMul_single_single, Nat.add_assoc, mul_smul]
  smul_zero f := by
    apply Subtype.ext; ext k; change reesRawSMul f.1 0 k = 0; simp [reesRawSMul_apply]
  smul_add f m₁ m₂ := by
    apply Subtype.ext; ext k
    change reesRawSMul f.1 (m₁.1 + m₂.1) k = reesRawSMul f.1 m₁.1 k + reesRawSMul f.1 m₂.1 k
    simp only [reesRawSMul_apply]
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp [smul_add])]
  add_smul f g m := by
    apply Subtype.ext; ext k
    change reesRawSMul (f.1 + g.1) m.1 k = reesRawSMul f.1 m.1 k + reesRawSMul g.1 m.1 k
    simp only [reesRawSMul_apply, AddMonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [add_smul])]
  zero_smul m := by
    apply Subtype.ext; ext k
    change reesRawSMul (0 : reesSubring F).1 m.1 k = (0 : ℕ →₀ M) k
    simp [reesRawSMul_apply]

omit [_root_.Algebra ℚ R] [IsScalarTower R A M] in
private theorem reesSingle_smul_reesModSingle (i j : ℕ) (a : A) (ha : a ∈ F i)
    (x : M) (hx : x ∈ Γ j) :
    let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
    reesSingle F i a ha • reesModSingle Γ j x hx =
      reesModSingle Γ (i + j) (a • x) (SetLike.GradedSMul.smul_mem ha hx) := by
  let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
  apply Subtype.ext
  exact reesRawSMul_single_single i j a x

omit [_root_.Algebra ℚ R] [IsScalarTower R A M] in
private theorem reesT_pow_smul_apply (n : ℕ) (m : reesModSubgroup Γ) (k : ℕ) :
    let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
    ((reesT F ^ n) • m).1 k = if n ≤ k then m.1 (k - n) else 0 := by
  let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
  change reesRawSMul (reesT F ^ n).1 m.1 k = _
  rw [reesT_pow, reesRawSMul_apply]
  change (AddMonoidAlgebra.single n (1 : A)).coeff.sum _ = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    rw [Finsupp.sum_eq_single (k - n)
      (fun j _ hj ↦ by have hne : n + j ≠ k := by omega
                       simp only [hne, ↓reduceIte])
      (fun _ ↦ by simp)]
    have heq : n + (k - n) = k := by omega
    simp only [heq, ↓reduceIte, one_smul]
  · simp only [hnk, ↓reduceIte]
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : n + j ≠ k := by omega
      simp only [hne, ↓reduceIte]

omit [_root_.Algebra ℚ R] [IsScalarTower R A M] in
private theorem reesT_pow_smul_reg (n : ℕ) :
    let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
    ∀ m : reesModSubgroup Γ, (reesT F ^ n) • m = 0 → m = 0 := by
  let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
  dsimp only
  intro m hm
  apply Subtype.ext; ext k
  have hk := congrArg (fun x : reesModSubgroup Γ ↦ x.1 (n + k)) hm
  rw [reesT_pow_smul_apply F Γ n m (n + k)] at hk
  have hle : n ≤ n + k := Nat.le_add_right n k
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left] at hk
  exact hk

omit [_root_.Algebra ℚ R] in
/-- Finite generation of `reesModSubgroup Γ` over `reesSubring F` for any good filtration `Γ`. -/
private theorem moduleFinite_reesMod (hgood : IsGoodModuleFiltration F Γ) :
    let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
    Module.Finite (reesSubring F) (reesModSubgroup Γ) := by
  classical
  let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
  dsimp only
  have _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff F Γ).mp hgood).1
  obtain ⟨r, k, m, hgen⟩ := (isGoodModuleFiltration_iff_exists_generators F Γ).mp hgood
  let gens : Finset (reesModSubgroup Γ) :=
    Finset.univ.image fun i : Fin r ↦ reesModSingle Γ (k i) (m i).1 (m i).2
  refine Module.finite_def.mpr
    (Submodule.fg_def.mpr ⟨(gens : Set (reesModSubgroup Γ)),
      Finset.finite_toSet gens, eq_top_iff.mpr fun x _ ↦ ?_⟩)
  have hsingle : ∀ (n : ℕ) (y : M) (hy : y ∈ Γ n),
      reesModSingle Γ n y hy ∈ Submodule.span (reesSubring F) (gens : Set (reesModSubgroup Γ)) := by
    intro n y hy
    have hex : ∃ hy' : y ∈ Γ n, reesModSingle Γ n y hy' ∈
        Submodule.span (reesSubring F) (gens : Set (reesModSubgroup Γ)) := by
      rw [hgen n] at hy
      refine Submodule.iSup_induction (motive := fun z ↦ ∃ hz : z ∈ Γ n,
          reesModSingle Γ n z hz ∈ Submodule.span (reesSubring F) (gens : Set (reesModSubgroup Γ)))
        (p := fun i : Fin r ↦ ⨆ (_ : k i ≤ n),
          (F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).1).restrictScalars R))
        hy ?_ ?_ ?_
      · intro i z hz
        refine Submodule.iSup_induction (motive := fun w ↦ ∃ hw : w ∈ Γ n,
            reesModSingle Γ n w hw ∈
              Submodule.span (reesSubring F) (gens : Set (reesModSubgroup Γ)))
          (p := fun _ : k i ≤ n ↦
            (F (n - k i)).map ((LinearMap.toSpanSingleton A M (m i).1).restrictScalars R))
          hz ?_ ?_ ?_
        · intro hki w hw
          rcases hw with ⟨a, ha, rfl⟩
          have hdeg : n - k i + k i = n := Nat.sub_add_cancel hki
          have hwn : a • (m i).1 ∈ Γ n := hdeg ▸ SetLike.GradedSMul.smul_mem ha (m i).2
          refine ⟨hwn, ?_⟩
          have heq : reesModSingle Γ n (a • (m i).1) hwn =
              reesSingle F (n - k i) a ha • reesModSingle Γ (k i) (m i).1 (m i).2 := by
            rw [reesSingle_smul_reesModSingle]
            apply Subtype.ext; simp [reesModSingle, hdeg]
          change reesModSingle Γ n (a • (m i).1) hwn ∈ _
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        · refine ⟨zero_mem _, ?_⟩
          have : reesModSingle Γ n 0 (zero_mem _) = 0 := by apply Subtype.ext; simp [reesModSingle]
          rw [this]; exact zero_mem _
        · rintro w₁ w₂ ⟨hw₁, h₁⟩ ⟨hw₂, h₂⟩
          refine ⟨(Γ n).add_mem hw₁ hw₂, ?_⟩
          have heq : reesModSingle Γ n (w₁ + w₂) ((Γ n).add_mem hw₁ hw₂) =
              reesModSingle Γ n w₁ hw₁ + reesModSingle Γ n w₂ hw₂ := by
            apply Subtype.ext; exact Finsupp.single_add n w₁ w₂
          rw [heq]; exact Submodule.add_mem _ h₁ h₂
      · refine ⟨zero_mem _, ?_⟩
        have : reesModSingle Γ n 0 (zero_mem _) = 0 := by apply Subtype.ext; simp [reesModSingle]
        rw [this]; exact zero_mem _
      · rintro z₁ z₂ ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩
        refine ⟨(Γ n).add_mem hz₁ hz₂, ?_⟩
        have heq : reesModSingle Γ n (z₁ + z₂) ((Γ n).add_mem hz₁ hz₂) =
            reesModSingle Γ n z₁ hz₁ + reesModSingle Γ n z₂ hz₂ := by
          apply Subtype.ext; exact Finsupp.single_add n z₁ z₂
        rw [heq]; exact Submodule.add_mem _ h₁ h₂
    rcases hex with ⟨_, h⟩
    exact h
  have hx_sum : x = ∑ n ∈ x.1.support, reesModSingle Γ n (x.1 n) (x.2 n) := by
    apply Subtype.ext
    change x.1 = (AddSubgroup.subtype (reesModSubgroup Γ))
      (∑ n ∈ x.1.support, reesModSingle Γ n (x.1 n) (x.2 n))
    rw [map_sum]
    exact (Finsupp.sum_single x.1).symm
  rw [hx_sum]
  exact Submodule.sum_mem _ fun n _ ↦ hsingle n (x.1 n) (x.2 n)

end ReesModule

/-! ### 3. Universe Lift and Proof of Gabber's Involutivity Theorem -/

section MainTheorem

universe u₁ u₂ u₃

/-- Direct `sorry`-free proof of **Gabber's Involutivity Theorem** for any good module filtration:
`Algebra.Filtration.characteristicRadical F Γ` is coisotropic for
`Algebra.Filtration.semiclassicalBracket hd`. -/
theorem gabber_characteristicRadical_isCoisotropic {R : Type u₁} {A : Type u₂} {M : Type u₃}
    [CommRing R] [_root_.Algebra ℚ R] [Ring A] [_root_.Algebra R A]
    (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {d : ℕ} (hd : HasCommutatorDegree F d)
    [IsAlmostCommutative F] [IsNoetherianRing (AssociatedGraded F)]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration F Γ) :
    LinearMap.IsCoisotropicIdeal (semiclassicalBracket hd) (characteristicRadical F Γ) := by
  classical
  -- Step 1: Set up the `ULift`ed central deformation `D` in universe `max u₂ u₃`.
  let _ : _root_.Algebra ℚ (reesSubring F) := algebraRatReesSubring F
  let _ : CommRing (ReesQuot F d) := commRingReesQuot F hd
  let _ : _root_.Algebra ℚ (ReesQuot F d) := algebraRatReesQuot F hd
  have _ : IsNoetherianRing (ReesQuot F d) := isNoetherianRing_reesQuot F hd
  let _ : Module (reesSubring F) (reesModSubgroup Γ) := moduleReesMod F Γ
  have _ : Module.Finite (reesSubring F) (reesModSubgroup Γ) := moduleFinite_reesMod F Γ hgood
  let A' : Type (max u₂ u₃) := ULift.{u₃} (reesSubring F)
  let C' : Type (max u₂ u₃) := ULift.{u₃} (ReesQuot F d)
  let M' : Type (max u₂ u₃) := ULift.{u₂} (reesModSubgroup Γ)
  let eA : A' ≃+* reesSubring F := ULift.ringEquiv
  let eC : C' ≃+* ReesQuot F d := ULift.ringEquiv
  let _ : _root_.Algebra ℚ A' :=
    algebraOfCentralHom (eA.symm.toRingHom.comp (algebraMap ℚ (reesSubring F))) (fun q a ↦ by
      apply eA.injective
      change algebraMap ℚ (reesSubring F) q * eA a = eA a * algebraMap ℚ (reesSubring F) q
      exact _root_.Algebra.commutes q (eA a))
  let _ : _root_.Algebra ℚ C' :=
    RingHom.toAlgebra (eC.symm.toRingHom.comp (algebraMap ℚ (ReesQuot F d)))
  have _ : IsNoetherianRing C' :=
    isNoetherianRing_of_surjective _ _ eC.symm.toRingHom eC.symm.surjective
  let _ : Module A' M' :=
    { smul := fun a m ↦ ULift.up (a.down • m.down)
      one_smul := fun m ↦ by cases m; simp
      mul_smul := fun a b m ↦ by cases a; cases b; cases m; simp [mul_smul]
      smul_zero := fun a ↦ by cases a; simp
      smul_add := fun a m₁ m₂ ↦ by cases a; cases m₁; cases m₂; simp [smul_add]
      add_smul := fun a b m ↦ by cases a; cases b; cases m; simp [add_smul]
      zero_smul := fun m ↦ by cases m; simp }
  have _ : Module.Finite A' M' := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := reesSubring F) (M := reesModSubgroup Γ)
    refine Module.finite_def.mpr (Submodule.fg_def.mpr
      ⟨(S.image ULift.up : Set M'), Finset.finite_toSet _, eq_top_iff.mpr fun x _ ↦ ?_⟩)
    have hx : x.down ∈ Submodule.span (reesSubring F) (S : Set (reesModSubgroup Γ)) := by
      rw [hS]; trivial
    have hmem : ∀ y, y ∈ Submodule.span (reesSubring F) (S : Set (reesModSubgroup Γ)) →
        ULift.up y ∈ Submodule.span A' ((S.image ULift.up : Finset M') : Set M') := fun y hy ↦ by
      refine Submodule.span_induction (fun z hz ↦ Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))
        (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun a _ _ hy' ↦ Submodule.smul_mem _ (ULift.up a) hy') hy
    simpa using hmem x.down hx
  let D : CentralDeformation A' C' :=
    { s := ULift.up (reesT F ^ d)
      s_central := fun a ↦ by
        change _ = _; apply eA.injective; exact reesT_pow_central F d a.down
      s_reg := fun a ha ↦ by
        have h0 : reesT F ^ d * a.down = 0 := congrArg ULift.down ha
        exact ULift.ext (reesT_pow_reg F d h0)
      π := (eC.symm.toRingHom.comp (reesMk F d)).comp eA.toRingHom
      π_surj := fun c ↦ by
        obtain ⟨f, hf⟩ := reesMk_surj F d c.down
        exact ⟨ULift.up f, ULift.ext hf⟩
      ker_π := fun a ↦ by
        change ULift.up (reesMk F d a.down) = ULift.up 0 ↔ _
        rw [ULift.up.injEq, reesMk_eq_zero_iff]
        constructor
        · rintro ⟨h, hh⟩; exact ⟨ULift.up h, ULift.ext hh⟩
        · rintro ⟨b, hb⟩; exact ⟨b.down, congrArg ULift.down hb⟩ }
  have hsM' : ∀ m : M', D.s • m = 0 → m = 0 := fun m hm ↦ by
    have h0 : (reesT F ^ d) • m.down = 0 := congrArg ULift.down hm
    exact ULift.ext (reesT_pow_smul_reg F Γ d m.down h0)
  -- Step 3: Bracket projection `π_t (D.bracket x y) = semiclassicalBracket hd (π_t x) (π_t y)`.
  let π_t : C' →+* AssociatedGraded F := (reesQuotToGr F hd).comp eC.toRingHom
  have hπ_t_surj : Function.Surjective π_t :=
    (reesQuotToGr_surj F hd).comp eC.surjective
  have hbracket : ∀ x y : C', π_t (D.bracket x y) = semiclassicalBracket hd (π_t x) (π_t y) := by
    intro x y
    obtain ⟨a, rfl⟩ := D.π_surj x
    obtain ⟨b, rfl⟩ := D.π_surj y
    have hsingle : ∀ (i j : ℕ) (u v : A) (hu : u ∈ F i) (hv : v ∈ F j),
        π_t (D.bracket (D.π (ULift.up (reesSingle F i u hu)))
          (D.π (ULift.up (reesSingle F j v hv)))) =
        semiclassicalBracket hd (symbol F i ⟨u, hu⟩) (symbol F j ⟨v, hv⟩) := by
      intro i j u v hu hv
      let fa := reesSingle F i u hu
      let fb := reesSingle F j v hv
      by_cases hij : i + j < d
      · have hcomm : ULift.up fa * ULift.up fb - ULift.up fb * ULift.up fa = D.s * 0 := by
          rw [mul_zero]
          apply ULift.ext; apply Subtype.ext
          change AddMonoidAlgebra.single i u * AddMonoidAlgebra.single j v -
            AddMonoidAlgebra.single j v * AddMonoidAlgebra.single i u = 0
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            Nat.add_comm j i]
          apply AddMonoidAlgebra.ext; ext k
          rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero,
            AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply]
          change (Finsupp.single (i + j) (u * v)) k - (Finsupp.single (i + j) (v * u)) k = 0
          rw [← Finsupp.sub_apply, ← Finsupp.single_sub,
            hd.commutator_eq_zero_of_lt hu hv hij, Finsupp.single_zero, Finsupp.zero_apply]
        rw [D.bracket_π _ _ 0 hcomm, map_zero, map_zero,
          semiclassicalBracket_symbol_of_lt hd ⟨u, hu⟩ ⟨v, hv⟩ hij]
      · have hle : d ≤ i + j := Nat.le_of_not_lt hij
        let fc := reesSingle F (i + j - d) (u * v - v * u) (hd.commutator_mem_of_le hu hv hle)
        have hcomm : ULift.up fa * ULift.up fb - ULift.up fb * ULift.up fa = D.s * ULift.up fc := by
          apply ULift.ext; apply Subtype.ext
          change AddMonoidAlgebra.single i u * AddMonoidAlgebra.single j v -
            AddMonoidAlgebra.single j v * AddMonoidAlgebra.single i u = (reesT F ^ d * fc).1
          rw [reesT_pow, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            Nat.add_comm j i]
          change AddMonoidAlgebra.single (i + j) (u * v) -
              AddMonoidAlgebra.single (i + j) (v * u) =
            AddMonoidAlgebra.single d (1 : A) *
              AddMonoidAlgebra.single (i + j - d) (u * v - v * u)
          rw [AddMonoidAlgebra.single_mul_single, one_mul, Nat.add_sub_cancel' hle]
          apply AddMonoidAlgebra.ext; ext k
          rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, ← Finsupp.single_sub]
        rw [D.bracket_π _ _ (ULift.up fc) hcomm, semiclassicalBracket_symbol_of_le hd _ _ hle]
        change reesToGr F fc = _
        exact reesToGr_single F (i + j - d) (u * v - v * u) _
    have hsum_a : a.down = ∑ i ∈ a.down.1.coeff.support,
        reesSingle F i (a.down.1.coeff i) (reesSubring_coeff_mem F a.down i) := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext
      change a.down.1.coeff = ((reesSubring F).subtype
        (∑ i ∈ a.down.1.coeff.support,
          reesSingle F i (a.down.1.coeff i) (reesSubring_coeff_mem F a.down i))).coeff
      rw [map_sum, AddMonoidAlgebra.coeff_sum]
      simp only [reesSingle]
      exact (Finsupp.sum_single a.down.1.coeff).symm
    have hsum_b : b.down = ∑ j ∈ b.down.1.coeff.support,
        reesSingle F j (b.down.1.coeff j) (reesSubring_coeff_mem F b.down j) := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext
      change b.down.1.coeff = ((reesSubring F).subtype
        (∑ j ∈ b.down.1.coeff.support,
          reesSingle F j (b.down.1.coeff j) (reesSubring_coeff_mem F b.down j))).coeff
      rw [map_sum, AddMonoidAlgebra.coeff_sum]
      simp only [reesSingle]
      exact (Finsupp.sum_single b.down.1.coeff).symm
    have ha_eq : D.π a = ∑ i ∈ a.down.1.coeff.support,
        D.π (ULift.up (reesSingle F i (a.down.1.coeff i) (reesSubring_coeff_mem F a.down i))) := by
      have ha_sum : a = ∑ i ∈ a.down.1.coeff.support,
          ULift.up (reesSingle F i (a.down.1.coeff i) (reesSubring_coeff_mem F a.down i)) := by
        apply eA.injective
        calc eA a = a.down := rfl
          _ = ∑ i ∈ a.down.1.coeff.support,
                reesSingle F i (a.down.1.coeff i) (reesSubring_coeff_mem F a.down i) := hsum_a
          _ = ∑ i ∈ a.down.1.coeff.support,
                eA (ULift.up (reesSingle F i (a.down.1.coeff i)
                  (reesSubring_coeff_mem F a.down i))) := rfl
          _ = eA (∑ i ∈ a.down.1.coeff.support,
                ULift.up (reesSingle F i (a.down.1.coeff i)
                  (reesSubring_coeff_mem F a.down i))) := (map_sum eA _ _).symm
      conv_lhs => rw [ha_sum]
      rw [map_sum]
    have hb_eq : D.π b = ∑ j ∈ b.down.1.coeff.support,
        D.π (ULift.up (reesSingle F j (b.down.1.coeff j) (reesSubring_coeff_mem F b.down j))) := by
      have hb_sum : b = ∑ j ∈ b.down.1.coeff.support,
          ULift.up (reesSingle F j (b.down.1.coeff j) (reesSubring_coeff_mem F b.down j)) := by
        apply eA.injective
        calc eA b = b.down := rfl
          _ = ∑ j ∈ b.down.1.coeff.support,
                reesSingle F j (b.down.1.coeff j) (reesSubring_coeff_mem F b.down j) := hsum_b
          _ = ∑ j ∈ b.down.1.coeff.support,
                eA (ULift.up (reesSingle F j (b.down.1.coeff j)
                  (reesSubring_coeff_mem F b.down j))) := rfl
          _ = eA (∑ j ∈ b.down.1.coeff.support,
                ULift.up (reesSingle F j (b.down.1.coeff j)
                  (reesSubring_coeff_mem F b.down j))) := (map_sum eA _ _).symm
      conv_lhs => rw [hb_sum]
      rw [map_sum]
    have hbr_sum_l : ∀ (s : Finset ℕ) (g : ℕ → C') (w : C'),
        D.bracket (∑ i ∈ s, g i) w = ∑ i ∈ s, D.bracket (g i) w := fun s g w ↦ by
      induction s using Finset.induction_on with
      | empty => simp [D.bracket_zero_left]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, D.bracket_add_left, ih]
    have hbr_sum_r : ∀ (s : Finset ℕ) (v : C') (g : ℕ → C'),
        D.bracket v (∑ j ∈ s, g j) = ∑ j ∈ s, D.bracket v (g j) := fun s v g ↦ by
      induction s using Finset.induction_on with
      | empty => simp [D.bracket_zero_right]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, D.bracket_add_right, ih]
    rw [ha_eq, hb_eq, hbr_sum_l, map_sum, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbr_sum_r, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsingle i j (a.down.1.coeff i) (b.down.1.coeff j)
      (reesSubring_coeff_mem F a.down i) (reesSubring_coeff_mem F b.down j)]
    have hpi_s : ∀ (k : ℕ) (w : A) (hw : w ∈ F k),
        π_t (D.π (ULift.up (reesSingle F k w hw))) = symbol F k ⟨w, hw⟩ := fun k w hw ↦ by
      change reesToGr F (reesSingle F k w hw) = _
      exact reesToGr_single F k w hw
    rw [hpi_s, hpi_s]
  -- Step 4: Projection `φ : D.ModTrunc M' 0 → AssociatedGradedModule Γ` and radical correspondence.
  let φRaw : reesModSubgroup Γ → AssociatedGradedModule Γ := fun m ↦
    ∑ k ∈ m.1.support, moduleSymbol Γ k ⟨m.1 k, reesModSubgroup_coeff_mem Γ m k⟩
  have hφRaw_add : ∀ m₁ m₂, φRaw (m₁ + m₂) = φRaw m₁ + φRaw m₂ := fun m₁ m₂ ↦ by
    dsimp only [φRaw]
    let S : Finset ℕ := m₁.1.support ∪ m₂.1.support
    have hpad : ∀ u : reesModSubgroup Γ, u.1.support ⊆ S →
        (∑ k ∈ u.1.support, moduleSymbol Γ k ⟨u.1 k, reesModSubgroup_coeff_mem Γ u k⟩) =
        ∑ k ∈ S, moduleSymbol Γ k ⟨u.1 k, reesModSubgroup_coeff_mem Γ u k⟩ := fun u hS ↦ by
      refine Finset.sum_subset hS fun k _ hk ↦ ?_
      rw [moduleSymbol_eq_zero_iff]
      change u.1 k ∈ modulePrev Γ k
      rw [Finsupp.notMem_support_iff.mp hk]; exact zero_mem _
    rw [hpad (m₁ + m₂) Finsupp.support_add, hpad m₁ Finset.subset_union_left,
      hpad m₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_add]; rfl
  have hφRaw_single : ∀ (k : ℕ) (x : M) (hx : x ∈ Γ k),
      φRaw (reesModSingle Γ k x hx) = moduleSymbol Γ k ⟨x, hx⟩ := fun k x hx ↦ by
    dsimp only [φRaw]
    by_cases hx0 : x = 0
    · subst hx0
      have hsupp : (reesModSingle Γ k (0 : M) hx).1.support = ∅ := by
        change (Finsupp.single k (0 : M)).support = ∅; simp
      rw [hsupp, Finset.sum_empty]
      symm
      rw [moduleSymbol_eq_zero_iff]
      exact zero_mem _
    · have hsupp : (reesModSingle Γ k x hx).1.support = {k} := by
        change (Finsupp.single k x).support = {k}
        ext n
        simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
        by_cases hkn : k = n
        · subst hkn; simp [hx0]
        · simp [hkn, Ne.symm hkn]
      rw [hsupp, Finset.sum_singleton]
      congr 1; apply Subtype.ext
      change (Finsupp.single k x) k = x
      exact Finsupp.single_eq_same
  have hφRaw_smul : ∀ (f : reesSubring F) (m : reesModSubgroup Γ),
      φRaw (f • m) = reesToGr F f • φRaw m := fun f m ↦ by
    have hf_sum : f = ∑ i ∈ f.1.coeff.support,
        reesSingle F i (f.1.coeff i) (reesSubring_coeff_mem F f i) := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext
      change f.1.coeff = ((reesSubring F).subtype
        (∑ i ∈ f.1.coeff.support,
          reesSingle F i (f.1.coeff i) (reesSubring_coeff_mem F f i))).coeff
      rw [map_sum, AddMonoidAlgebra.coeff_sum]
      simp only [reesSingle]
      exact (Finsupp.sum_single f.1.coeff).symm
    have hm_sum : m = ∑ j ∈ m.1.support,
        reesModSingle Γ j (m.1 j) (reesModSubgroup_coeff_mem Γ m j) := by
      apply Subtype.ext
      change m.1 = (AddSubgroup.subtype (reesModSubgroup Γ))
        (∑ j ∈ m.1.support, reesModSingle Γ j (m.1 j) (reesModSubgroup_coeff_mem Γ m j))
      rw [map_sum]; exact (Finsupp.sum_single m.1).symm
    have hφ_sum : ∀ (s : Finset ℕ) (g : ℕ → reesModSubgroup Γ),
        φRaw (∑ i ∈ s, g i) = ∑ i ∈ s, φRaw (g i) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => dsimp only [φRaw]; simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hφRaw_add, ih]
    rw [hf_sum, hm_sum, Finset.sum_smul, hφ_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, hφ_sum, hφ_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reesSingle_smul_reesModSingle, hφRaw_single, hφRaw_single, reesToGr_single,
      symbol_smul_moduleSymbol]
  have hφRaw_s : ∀ m : reesModSubgroup Γ, φRaw ((reesT F ^ d) • m) = 0 := fun m ↦ by
    rw [hφRaw_smul]
    have h0 := reesToGr_reesT_pow_mul F hd.one_le 1
    rw [mul_one] at h0
    rw [h0, zero_smul]
  -- Descend `φRaw` to `φ : D.ModTrunc M' 0 → AssociatedGradedModule Γ`.
  let φ : D.ModTrunc M' 0 → AssociatedGradedModule Γ := fun z ↦
    φRaw (D.mkModTrunc_surj (M := M') 0 z).choose.down
  have hφ_mk : ∀ m : M', φ (D.mkModTrunc M' 0 m) = φRaw m.down := fun m ↦ by
    dsimp only [φ]
    set m' := (D.mkModTrunc_surj (M := M') 0 (D.mkModTrunc M' 0 m)).choose
    have hspec : D.mkModTrunc M' 0 m' = D.mkModTrunc M' 0 m :=
      (D.mkModTrunc_surj (M := M') 0 (D.mkModTrunc M' 0 m)).choose_spec
    have hsub0 : D.mkModTrunc M' 0 (m' - m) = 0 := by
      rw [map_sub, hspec, sub_self]
    obtain ⟨w, hw⟩ := (D.mkModTrunc_eq_zero_iff (M := M') 0).mp hsub0
    rw [pow_one] at hw
    have hsub : m'.down - m.down = (reesT F ^ d) • w.down := congrArg ULift.down hw
    have h1 : m'.down = m.down + (reesT F ^ d) • w.down := eq_add_of_sub_eq' hsub
    rw [h1, hφRaw_add, hφRaw_s, add_zero]
  have hφ_zero : φ 0 = 0 := by
    have hz : (0 : D.ModTrunc M' 0) = D.mkModTrunc M' 0 0 := (map_zero _).symm
    rw [hz, hφ_mk]
    dsimp only [φRaw]; simp
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, hφ_zero⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂
      refine ⟨u₁ + u₂, ?_⟩
      obtain ⟨m₁, rfl⟩ := D.mkModTrunc_surj (M := M') 0 u₁
      obtain ⟨m₂, rfl⟩ := D.mkModTrunc_surj (M := M') 0 u₂
      rw [← map_add, hφ_mk, hφ_mk, hφ_mk]
      exact hφRaw_add m₁.down m₂.down
    | of k v =>
      obtain ⟨⟨x, hx⟩, rfl⟩ := modulePrincipalSymbol_surjective Γ k v
      refine ⟨D.mkModTrunc M' 0 (ULift.up (reesModSingle Γ k x hx)), ?_⟩
      rw [hφ_mk, hφRaw_single]; rfl
  have hφ_smul : ∀ (c : C') (z : D.ModTrunc M' 0), φ (c • z) = π_t c • φ z := fun c z ↦ by
    obtain ⟨a, rfl⟩ := D.π_surj c
    obtain ⟨m, rfl⟩ := D.mkModTrunc_surj (M := M') 0 z
    rw [D.modTruncZero_smul_C, hφ_mk, hφ_mk]
    exact hφRaw_smul a.down m.down
  -- Kernel of `φ`: if `φ z = 0`, then `z ∈ tQuot • D.ModTrunc M' 0`.
  let tC : C' := D.π (ULift.up (reesT F))
  have htC_pow : tC ^ d = 0 := by
    change (D.π (ULift.up (reesT F))) ^ d = 0
    rw [← map_pow]
    have hpow : (ULift.up (reesT F) : A') ^ d = D.s := by
      apply ULift.ext; rfl
    rw [hpow, D.map_s]
  have hker_φ : ∀ z : D.ModTrunc M' 0, φ z = 0 → ∃ w : D.ModTrunc M' 0, z = tC • w := by
    intro z hz
    obtain ⟨m, rfl⟩ := D.mkModTrunc_surj (M := M') 0 z
    rw [hφ_mk] at hz
    have hcoeff : ∀ k : ℕ, m.down.1 k ∈ modulePrev Γ k := fun k ↦ by
      have hk := congrArg (fun u : AssociatedGradedModule Γ ↦ u k) hz
      rw [DirectSum.zero_apply] at hk
      have hsum_eq : (φRaw m.down) k =
          modulePrincipalSymbol Γ k ⟨m.down.1 k, reesModSubgroup_coeff_mem Γ m.down k⟩ := by
        dsimp only [φRaw]
        have hsum_apply : ∀ (s : Finset ℕ) (h : ℕ → AssociatedGradedModule Γ),
            (∑ i ∈ s, h i) k = ∑ i ∈ s, (h i) k := by
          intro s h
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
        rw [hsum_apply]
        by_cases hks : k ∈ m.down.1.support
        · rw [Finset.sum_eq_single k
            (fun n _ hnk ↦ by
              simp only [moduleSymbol_def, LinearMap.comp_apply,
                DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hnk.symm])
            (fun hnot ↦ absurd hks hnot)]
          simp only [moduleSymbol_def, LinearMap.comp_apply,
            DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · rw [Finset.sum_eq_zero fun n hn ↦ by
              have hkn : k ≠ n := fun h ↦ hks (h ▸ hn)
              simp only [moduleSymbol_def, LinearMap.comp_apply,
                DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkn]]
          symm
          rw [modulePrincipalSymbol_eq_zero_iff]
          change m.down.1 k ∈ modulePrev Γ k
          rw [Finsupp.notMem_support_iff.mp hks]; exact zero_mem _
      rw [hsum_eq] at hk
      exact (modulePrincipalSymbol_eq_zero_iff Γ
        ⟨m.down.1 k, reesModSubgroup_coeff_mem Γ m.down k⟩).mp hk
    let m1 : reesModSubgroup Γ :=
      ⟨Finsupp.onFinset (m.down.1.support.image fun k ↦ k - 1) (fun k ↦ m.down.1 (k + 1)) (by
        intro k hk
        exact Finset.mem_image.mpr ⟨k + 1, Finsupp.mem_support_iff.mpr hk, Nat.add_sub_cancel k 1⟩),
        fun k ↦ by
          have hk1 := hcoeff (k + 1)
          rwa [modulePrev_succ] at hk1⟩
    have hm_eq : m.down = reesT F • m1 := by
      apply Subtype.ext; ext k
      have h1 := reesT_pow_smul_apply F Γ 1 m1 k
      rw [pow_one] at h1
      rw [h1]
      cases k with
      | zero =>
        have hnot : ¬ (1 ≤ 0) := by omega
        simp only [hnot, ↓reduceIte]
        have h0 := hcoeff 0
        rwa [modulePrev_zero, Submodule.mem_bot] at h0
      | succ k' =>
        have hle : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
        simp only [hle, ↓reduceIte]
        rfl
    refine ⟨D.mkModTrunc M' 0 (ULift.up m1), ?_⟩
    rw [D.modTruncZero_smul_C (ULift.up (reesT F)) (ULift.up m1)]
    congr 1
    exact ULift.ext hm_eq
  -- Radical correspondence between `Ann_{C'}(D.ModTrunc M' 0)` and `characteristicRadical F Γ`.
  have hrad_iff : ∀ c : C',
      c ∈ (Module.annihilator C' (D.ModTrunc M' 0)).radical ↔
        π_t c ∈ characteristicRadical F Γ := fun c ↦ by
    rw [Ideal.mem_radical_iff, mem_characteristicRadical_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun y ↦ ?_⟩
      obtain ⟨z, rfl⟩ := hφ_surj y
      rw [← map_pow, ← hφ_smul, Module.mem_annihilator.mp hn z, hφ_zero]
    · rintro ⟨n, hn⟩
      refine ⟨n * d, ?_⟩
      rw [Module.mem_annihilator]
      have hstep : ∀ k : ℕ, ∀ z : D.ModTrunc M' 0,
          ∃ w : D.ModTrunc M' 0, (c ^ n) ^ k • z = tC ^ k • w := fun k ↦ by
        induction k with
        | zero => intro z; exact ⟨z, by simp⟩
        | succ k ih =>
          intro z
          obtain ⟨w, hw⟩ := ih z
          rw [pow_succ', mul_smul, hw, smul_comm]
          have hφ0 : φ (c ^ n • w) = 0 := by
            rw [hφ_smul, map_pow]; exact hn (φ w)
          obtain ⟨w', hw'⟩ := hker_φ _ hφ0
          rw [hw', ← mul_smul, ← pow_succ]
          exact ⟨w', rfl⟩
      intro z
      obtain ⟨w, hw⟩ := hstep d z
      rw [pow_mul, hw, htC_pow, zero_smul]
  -- Step 5: Apply `gabber_central_deformation` and project via `π_t`.
  rw [LinearMap.isCoisotropicIdeal_iff]
  intro x hx y hy
  obtain ⟨cx, rfl⟩ := hπ_t_surj x
  obtain ⟨cy, rfl⟩ := hπ_t_surj y
  have hcx : cx ∈ (Module.annihilator C' (D.ModTrunc M' 0)).radical := (hrad_iff cx).mpr hx
  have hcy : cy ∈ (Module.annihilator C' (D.ModTrunc M' 0)).radical := (hrad_iff cy).mpr hy
  have hbr := gabber_central_deformation D M' hsM' cx hcx cy hcy
  rw [← hbracket cx cy]
  exact (hrad_iff (D.bracket cx cy)).mp hbr

end MainTheorem

end PaperLib.Gabber
