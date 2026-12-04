module

public import PaperLib.Algebra.DifferentialGraded.LInfinity.Basic
public import PaperLib.Algebra.Lie.Conformal.Cochain

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Nijenhuis--Richardson Composition and Bracket on Conformal Cochains

This module defines the Nijenhuis--Richardson unshuffle composition `f ⋄ g` (`LieConformal.nrComp`)
and graded commutator bracket `[f, g]_NR` (`LieConformal.nrBracket`) on conformal cochains
`C^*(A, A)` over an arbitrary commutative ring `R`, verifies conformal sesquilinearity and
conformal skew-symmetry of `f ⋄ g`, and proves bilinearity, arity-transport naturality, zero-arity
vanishing, and graded skew-symmetry of `[f, g]_NR`, under standard Lean axioms.

## Main declarations

* `LieConformal.nrInnerSubst`, `LieConformal.nrOuterSubst`, `LieConformal.nrOuterTuple`,
  `LieConformal.nrOuterLinear`, `LieConformal.nrSummand`:
  polynomial substitutions and individual unshuffle summands of `f ⋄ g`.
* `LieConformal.nrComp`, `LieConformal.nrComp_def`, `LieConformal.nrComp_of_zero_left`,
  `LieConformal.nrComp_of_zero_right`, `LieConformal.nrComp_cast_left`,
  `LieConformal.nrComp_cast_right`:
  the Nijenhuis--Richardson composition product `f ⋄ g : Cochain R A A (m + n - 1)`.
* `LieConformal.nrBracket`, `LieConformal.nrBracket_def`, `LieConformal.nrBracket_apply`,
  `LieConformal.nrBracket_cast_left`, `LieConformal.nrBracket_cast_right`,
  `LieConformal.nrBracket_skew`, `LieConformal.nrBracket_of_zero_left`,
  `LieConformal.nrBracket_of_zero_right`:
  the Nijenhuis--Richardson graded Lie bracket `[f, g]_NR` and its graded skew-symmetry.
-/

public section

open scoped Polynomial TensorProduct BigOperators
open PaperLib

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-! ### 1. Polynomial substitutions for Nijenhuis--Richardson summands -/

section NijenhuisRichardson
variable (R : Type*) [CommRing R]

/-- Inner polynomial substitution for a Nijenhuis--Richardson summand of arities `(m, n)`. -/
noncomputable def nrInnerSubst (m n : ℕ) (σ : Equiv.Perm (Fin (m + n - 1))) :
    MvPolynomial (Fin (n - 1)) R →ₐ[R] MvPolynomial (Option (Fin (m + n - 1 - 1))) R :=
  MvPolynomial.aeval (fun j : Fin (n - 1) ↦
    if h : j.1 < m + n - 1 then lambdaTuple R (m + n - 1) (σ ⟨j.1, h⟩) else 0)

/-- Definitional unfolding of `LieConformal.nrInnerSubst`. -/
theorem nrInnerSubst_def (m n : ℕ) (σ : Equiv.Perm (Fin (m + n - 1))) :
    nrInnerSubst R m n σ = MvPolynomial.aeval (fun j : Fin (n - 1) ↦
      if h : j.1 < m + n - 1 then lambdaTuple R (m + n - 1) (σ ⟨j.1, h⟩) else 0) := by rfl

/-- Action of `LieConformal.nrInnerSubst` on polynomial variables `MvPolynomial.X j`. -/
@[simp, grind =] theorem nrInnerSubst_X {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (j : Fin (n - 1)) :
    nrInnerSubst R m n σ (MvPolynomial.X j) =
      lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩) := by
  simp [nrInnerSubst_def, show j.1 < m + n - 1 by omega]

/-- Outer polynomial substitution for a Nijenhuis--Richardson summand of arities `(m, n)`. -/
noncomputable def nrOuterSubst (m n : ℕ) (σ : Equiv.Perm (Fin (m + n - 1))) :
    MvPolynomial (Fin (m - 1)) R →ₐ[R] MvPolynomial (Option (Fin (m + n - 1 - 1))) R :=
  MvPolynomial.aeval (fun r : Fin (m - 1) ↦
    if r.1 = 0 then
      if hn : n ≤ m + n - 1 then
        ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, lt_of_lt_of_le j.2 hn⟩)
      else 0
    else if hr : n + r.1 - 1 < m + n - 1 then
      lambdaTuple R (m + n - 1) (σ ⟨n + r.1 - 1, hr⟩) else 0)

/-- Definitional unfolding of `LieConformal.nrOuterSubst`. -/
theorem nrOuterSubst_def (m n : ℕ) (σ : Equiv.Perm (Fin (m + n - 1))) :
    nrOuterSubst R m n σ = MvPolynomial.aeval (fun r : Fin (m - 1) ↦
      if r.1 = 0 then
        if hn : n ≤ m + n - 1 then
          ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, lt_of_lt_of_le j.2 hn⟩)
        else 0
      else if hr : n + r.1 - 1 < m + n - 1 then
        lambdaTuple R (m + n - 1) (σ ⟨n + r.1 - 1, hr⟩) else 0) := by rfl

/-- Action of `LieConformal.nrOuterSubst` on polynomial variables `MvPolynomial.X r`. -/
@[simp, grind =] theorem nrOuterSubst_X {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (r : Fin (m - 1)) :
    nrOuterSubst R m n σ (MvPolynomial.X r) =
      if r.1 = 0 then ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)
      else lambdaTuple R (m + n - 1) (σ ⟨n + r.1 - 1, by omega⟩) := by
  simp only [nrOuterSubst_def, MvPolynomial.aeval_X]
  split_ifs with h0 hle hlt <;> first | rfl | omega

/-- Action of `substLift R (nrOuterSubst R m n σ)` on `lambdaTuple R m a`. -/
theorem substLift_nrOuterSubst_lambdaTuple {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (a : Fin m) :
    substLift R (nrOuterSubst R m n σ) (lambdaTuple R m a) =
      if _ha : a.1 = 0 then ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)
      else lambdaTuple R (m + n - 1) (σ ⟨n + a.1 - 1, by omega⟩) := by
  by_cases hlt : a.1 < m - 1
  · rw [lambdaTuple_of_lt R hlt, substLift_X_some, nrOuterSubst_X R hm hn]
    by_cases h0 : a.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
  · have haeq : a.1 = m - 1 := by omega
    rw [lambdaTuple_of_eq R haeq, map_sub, map_neg, map_sum, substLift_X_none]
    by_cases hm2 : 2 ≤ m
    · have ha0 : a.1 ≠ 0 := by omega
      simp only [ha0, ↓reduceDIte, substLift_X_some, nrOuterSubst_X R hm hn]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      have htot : (∑ r : Fin (d + 2 - 1),
            if r.1 = 0 then ∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)
            else lambdaTuple R (d + 2 + n - 1) (σ ⟨n + r.1 - 1, by omega⟩)) +
          lambdaTuple R (d + 2 + n - 1) (σ ⟨n + a.1 - 1, by omega⟩) = -MvPolynomial.X none := by
        have h1 : (∑ r : Fin (d + 2 - 1),
              if r.1 = 0 then ∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)
              else lambdaTuple R (d + 2 + n - 1) (σ ⟨n + r.1 - 1, by omega⟩)) =
            (∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
              ∑ t : Fin d, lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩) := by
          calc (∑ r : Fin (d + 2 - 1),
                  if r.1 = 0 then ∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)
                  else lambdaTuple R (d + 2 + n - 1) (σ ⟨n + r.1 - 1, by omega⟩))
              = ∑ x : Fin (d + 1),
                  if x.1 = 0 then ∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)
                  else lambdaTuple R (d + 2 + n - 1) (σ ⟨n + x.1 - 1, by omega⟩) :=
                Fintype.sum_equiv (finCongr (by omega : d + 2 - 1 = d + 1)) _ _ fun _ ↦ rfl
            _ = (∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
                  ∑ t : Fin d, lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩) := by
                rw [Fin.sum_univ_succ]
                simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false]
                congr 1
        have h2 : (∑ t : Fin d, lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩)) +
              lambdaTuple R (d + 2 + n - 1) (σ ⟨n + a.1 - 1, by omega⟩) =
            ∑ t : Fin (d + 1), lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩) := by
          rw [Fin.sum_univ_castSucc]; congr 1
          exact congrArg (lambdaTuple R (d + 2 + n - 1) ∘ σ) (Fin.ext (by simp; omega))
        have h3 : (∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
              ∑ t : Fin (d + 1), lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩) =
            ∑ i : Fin (n + (d + 1)), lambdaTuple R (d + 2 + n - 1) (σ ⟨i.1, by omega⟩) :=
          (Fin.sum_univ_add (fun i : Fin (n + (d + 1)) ↦
            lambdaTuple R (d + 2 + n - 1) (σ ⟨i.1, by omega⟩))).symm
        have h4 : (∑ i : Fin (n + (d + 1)), lambdaTuple R (d + 2 + n - 1) (σ ⟨i.1, by omega⟩)) =
            ∑ i : Fin (d + 2 + n - 1), lambdaTuple R (d + 2 + n - 1) (σ i) :=
          Fintype.sum_equiv (finCongr (by omega : n + (d + 1) = d + 2 + n - 1)) _ _ fun i ↦
            congrArg (lambdaTuple R (d + 2 + n - 1) ∘ σ) (Fin.ext rfl)
        calc (∑ r : Fin (d + 2 - 1),
                if r.1 = 0 then ∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)
                else lambdaTuple R (d + 2 + n - 1) (σ ⟨n + r.1 - 1, by omega⟩)) +
              lambdaTuple R (d + 2 + n - 1) (σ ⟨n + a.1 - 1, by omega⟩)
            = ((∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
                ∑ t : Fin d, lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩)) +
              lambdaTuple R (d + 2 + n - 1) (σ ⟨n + a.1 - 1, by omega⟩) := by rw [h1]
          _ = (∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
                ((∑ t : Fin d, lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩)) +
                lambdaTuple R (d + 2 + n - 1) (σ ⟨n + a.1 - 1, by omega⟩)) := add_assoc _ _ _
          _ = (∑ j : Fin n, lambdaTuple R (d + 2 + n - 1) (σ ⟨j.1, by omega⟩)) +
                ∑ t : Fin (d + 1), lambdaTuple R (d + 2 + n - 1) (σ ⟨n + t.1, by omega⟩) := by
              rw [h2]
          _ = ∑ i : Fin (n + (d + 1)), lambdaTuple R (d + 2 + n - 1) (σ ⟨i.1, by omega⟩) := h3
          _ = ∑ i : Fin (d + 2 + n - 1), lambdaTuple R (d + 2 + n - 1) (σ i) := h4
          _ = -MvPolynomial.X none := sum_lambdaTuple_perm R (by omega) σ
      rw [eq_sub_of_add_eq htot]; abel
    · have hm1 : m = 1 := by omega
      subst hm1; have ha0 : a.1 = 0 := by omega
      simp only [ha0, ↓reduceDIte]
      have h0 : ∑ r : Fin (1 - 1), substLift R (nrOuterSubst R 1 n σ) (MvPolynomial.X (some r)) =
          0 := Finset.sum_eq_zero fun r _ ↦ Fin.elim0 r
      rw [h0, neg_zero, zero_sub, ← sum_lambdaTuple_perm R (by omega : 1 ≤ 1 + n - 1) σ]
      exact (Fintype.sum_equiv (finCongr (by omega : n = 1 + n - 1)) _ _ fun j ↦
        congrArg (lambdaTuple R (1 + n - 1) ∘ σ) (Fin.ext rfl)).symm

/-- Evaluation of `MvPolynomial.aeval` on `lambdaTuple R k b` when `none` maps to `-∑ j, f j` and
`some r` maps to `f r`. -/
theorem aeval_lambdaTuple {k N : ℕ} (hk : 1 ≤ k) (f : Fin k → MvPolynomial (Option (Fin (N - 1))) R)
    (b : Fin k) :
    MvPolynomial.aeval (fun o : Option (Fin (k - 1)) ↦
        o.elim (-(∑ j : Fin k, f j)) (fun r ↦ f ⟨r.1, by omega⟩)) (lambdaTuple R k b) = f b := by
  cases k with
  | zero => omega
  | succ d =>
    by_cases hb : b.1 < d
    · rw [lambdaTuple_of_lt R hb]; simp
    · obtain rfl : b = Fin.last d := Fin.ext (by simp; omega)
      rw [lambdaTuple_of_eq R (by simp)]
      simp only [map_sub, map_neg, map_sum, MvPolynomial.aeval_X, Option.elim_some,
        Option.elim_none, Fin.sum_univ_castSucc]
      have hsub : (∑ x : Fin (d + 1 - 1), f ⟨x.1, by omega⟩) =
          ∑ x : Fin d, f x.castSucc := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsub]; abel

private lemma nrInnerLift_lambdaTuple {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (b : Fin n) :
    MvPolynomial.aeval (fun o : Option (Fin (n - 1)) ↦
        o.elim (-(∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)))
          (nrInnerSubst R m n σ ∘ MvPolynomial.X))
      (lambdaTuple R n b) = lambdaTuple R (m + n - 1) (σ ⟨b.1, by omega⟩) := by
  have hfun : (fun o : Option (Fin (n - 1)) ↦
      o.elim (-(∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)))
        (nrInnerSubst R m n σ ∘ MvPolynomial.X)) =
      (fun o : Option (Fin (n - 1)) ↦
        o.elim (-(∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)))
          (fun r ↦ lambdaTuple R (m + n - 1) (σ ⟨r.1, by omega⟩))) := by
    funext o; cases o <;> simp [nrInnerSubst_X R hm hn]
  rw [hfun]; exact aeval_lambdaTuple R hn (fun j : Fin n ↦ lambdaTuple R (m + n - 1)
    (σ ⟨j.1, by omega⟩)) b

/-! ### 2. Block permutations and unshuffle projections -/

section BlockUnshuffle

private lemma mem_unshuffle_iff {p N : ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ Equiv.Perm.unshuffleFinset p N ↔
      (∀ ⦃a b : Fin N⦄, a.1 < p → b.1 < p → a.1 < b.1 → (σ a).1 < (σ b).1) ∧
      (∀ ⦃a b : Fin N⦄, p ≤ a.1 → p ≤ b.1 → a.1 < b.1 → (σ a).1 < (σ b).1) := by
  rw [Equiv.Perm.mem_unshuffleFinset, Equiv.Perm.isUnshuffle_iff]; simp only [Fin.lt_def]

private def blockPerm (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) : Equiv.Perm (Fin N) :=
  (finCongr (Nat.add_sub_of_le hn)).permCongr (Equiv.Perm.finSumPerm α β)

private lemma blockPerm_sign (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) :
    Equiv.Perm.sign (blockPerm n N hn α β) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
  rw [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_finSumPerm]

private lemma blockPerm_mul (n N : ℕ) (hn : n ≤ N)
    (α₁ α₂ : Equiv.Perm (Fin n)) (β₁ β₂ : Equiv.Perm (Fin (N - n))) :
    blockPerm n N hn (α₁ * α₂) (β₁ * β₂) =
      blockPerm n N hn α₁ β₁ * blockPerm n N hn α₂ β₂ := by
  rw [blockPerm, blockPerm, blockPerm, ← Equiv.Perm.finSumPerm_mul]
  ext i; simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

private lemma blockPerm_one (n N : ℕ) (hn : n ≤ N) : blockPerm n N hn 1 1 = 1 := by
  ext i; simp [blockPerm, Equiv.permCongr_apply]

private lemma blockPerm_apply_left_val (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) {i : Fin N} (hi : i.1 < n) :
    blockPerm n N hn α β i = ⟨(α ⟨i.1, hi⟩).1, lt_of_lt_of_le (α ⟨i.1, hi⟩).2 hn⟩ := by
  conv_lhs =>
    rw [show i = finCongr (Nat.add_sub_of_le hn) (Fin.castAdd (N - n) ⟨i.1, hi⟩) from Fin.ext rfl]
  rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.finSumPerm_apply_castAdd]; rfl

private lemma blockPerm_apply_right_val (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) {i : Fin N} (hi : n ≤ i.1) :
    blockPerm n N hn α β i = ⟨n + (β ⟨i.1 - n, by omega⟩).1, by omega⟩ := by
  conv_lhs =>
    rw [show i = finCongr (Nat.add_sub_of_le hn) (Fin.natAdd n ⟨i.1 - n, by omega⟩) from
      Fin.ext (by simp [Nat.add_sub_of_le hi])]
  rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.finSumPerm_apply_natAdd]; rfl

private def padZero {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) : Equiv.Perm (Fin k) :=
  blockPerm 1 k hk 1 δ

private lemma padZero_sign {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) :
    Equiv.Perm.sign (padZero hk δ) = Equiv.Perm.sign δ := by
  rw [padZero, blockPerm_sign, Equiv.Perm.sign_one, one_mul]

private lemma padZero_val {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) (i : Fin k) :
    (padZero hk δ i).1 = if hi : i.1 = 0 then 0 else (δ ⟨i.1 - 1, by omega⟩).1 + 1 := by
  by_cases hi : i.1 = 0
  · simp [hi, padZero, blockPerm_apply_left_val 1 k hk 1 δ (by omega : i.1 < 1)]
  · simp [hi, padZero, blockPerm_apply_right_val 1 k hk 1 δ (by omega : 1 ≤ i.1)]; omega

private noncomputable def unshuffleProj (n N : ℕ) (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  π * blockPerm n N hn (Tuple.sort (fun j : Fin n ↦ π ⟨j.1, lt_of_lt_of_le j.2 hn⟩))
    (Tuple.sort (fun k : Fin (N - n) ↦ π ⟨n + k.1, by omega⟩))

private lemma unshuffleProj_mem (n N : ℕ) (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    unshuffleProj n N hn π ∈ Equiv.Perm.unshuffleFinset n N := by
  rw [mem_unshuffle_iff]
  let fl : Fin n → Fin N := fun j ↦ π ⟨j.1, lt_of_lt_of_le j.2 hn⟩
  let fr : Fin (N - n) → Fin N := fun k ↦ π ⟨n + k.1, by omega⟩
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have hm := Tuple.monotone_sort fl (Fin.le_def.mpr hab.le : (⟨a.1, ha⟩ : Fin n) ≤ ⟨b.1, hb⟩)
    have hv (i : Fin N) (hi : i.1 < n) :
        unshuffleProj n N hn π i = fl (Tuple.sort fl ⟨i.1, hi⟩) := by
      simp [unshuffleProj, fl, blockPerm_apply_left_val n N hn _ _ hi]
    rw [Function.comp_apply, Function.comp_apply, ← hv a ha, ← hv b hb] at hm
    exact lt_of_le_of_ne hm
      (Fin.val_ne_of_ne ((unshuffleProj n N hn π).injective.ne (Fin.ne_of_lt hab)))
  · have hm := Tuple.monotone_sort fr (Fin.le_def.mpr (by dsimp; omega) :
      (⟨a.1 - n, by omega⟩ : Fin (N - n)) ≤ ⟨b.1 - n, by omega⟩)
    have hv (i : Fin N) (hi : n ≤ i.1) :
        unshuffleProj n N hn π i = fr (Tuple.sort fr ⟨i.1 - n, by omega⟩) := by
      simp [unshuffleProj, fr, blockPerm_apply_right_val n N hn _ _ hi]
    rw [Function.comp_apply, Function.comp_apply, ← hv a ha, ← hv b hb] at hm
    exact lt_of_le_of_ne hm
      (Fin.val_ne_of_ne ((unshuffleProj n N hn π).injective.ne (Fin.ne_of_lt hab)))

private lemma eq_of_unshuffle_mul_blockPerm {n N : ℕ} (hn : n ≤ N)
    {σ₁ σ₂ : Equiv.Perm (Fin N)} (h₁ : σ₁ ∈ Equiv.Perm.unshuffleFinset n N)
    (h₂ : σ₂ ∈ Equiv.Perm.unshuffleFinset n N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n)))
    (heq : σ₁ = σ₂ * blockPerm n N hn α β) : σ₁ = σ₂ := by
  rw [mem_unshuffle_iff] at h₁ h₂
  have hα : α = 1 := (Equiv.Perm.monotone_iff _).mp fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    by_contra hgt; push Not at hgt
    have h1 := @h₁.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ i.2 j.2 hlt
    have h2 := @h₂.1 ⟨(α j).1, by omega⟩ ⟨(α i).1, by omega⟩ (α j).2 (α i).2 hgt
    rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      blockPerm_apply_left_val n N hn α β i.2, blockPerm_apply_left_val n N hn α β j.2] at h1
    exact lt_asymm h1 h2
  have hβ : β = 1 := (Equiv.Perm.monotone_iff _).mp fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    by_contra hgt; push Not at hgt
    have h1 := @h₁.2 ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩ (by simp) (by simp)
      (by dsimp; have := Fin.lt_def.mp hlt; omega)
    have h2 := @h₂.2 ⟨n + (β j).1, by omega⟩ ⟨n + (β i).1, by omega⟩ (by simp) (by simp)
      (by dsimp; have := Fin.lt_def.mp hgt; omega)
    rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      blockPerm_apply_right_val n N hn α β (by simp),
      blockPerm_apply_right_val n N hn α β (by simp)] at h1
    simp only [Nat.add_sub_cancel_left, Fin.eta] at h1; exact lt_asymm h1 h2
  subst hα hβ; rw [heq, blockPerm_one, mul_one]

private lemma unshuffleProj_left_inv {n N : ℕ} (hn : n ≤ N) (τ : Equiv.Perm (Fin N))
    {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ Equiv.Perm.unshuffleFinset n N) :
    unshuffleProj n N hn (τ⁻¹ * unshuffleProj n N hn (τ * σ)) = σ := by
  let α₁ := Tuple.sort (fun j : Fin n ↦ (τ * σ) ⟨j.1, lt_of_lt_of_le j.2 hn⟩)
  let β₁ := Tuple.sort (fun k : Fin (N - n) ↦ (τ * σ) ⟨n + k.1, by omega⟩)
  let p₁ := unshuffleProj n N hn (τ * σ)
  let α₂ := Tuple.sort (fun j : Fin n ↦ (τ⁻¹ * p₁) ⟨j.1, lt_of_lt_of_le j.2 hn⟩)
  let β₂ := Tuple.sort (fun k : Fin (N - n) ↦ (τ⁻¹ * p₁) ⟨n + k.1, by omega⟩)
  refine eq_of_unshuffle_mul_blockPerm hn (unshuffleProj_mem n N hn _) hσ (α₁ * α₂) (β₁ * β₂) ?_
  change τ⁻¹ * (τ * σ * blockPerm n N hn α₁ β₁) * blockPerm n N hn α₂ β₂ =
    σ * blockPerm n N hn (α₁ * α₂) (β₁ * β₂)
  simp only [blockPerm_mul, mul_assoc, inv_mul_cancel_left]
end BlockUnshuffle

/-! ### 3. Nijenhuis--Richardson composition `nrComp` and bracket `nrBracket` -/

section NRCompDef
variable {R} {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]

/-- Outer `m`-tuple placing `u : A` at slot `0` and the remaining `(m - 1)` inputs at slots
`1, ..., m - 1` along `σ`. -/
def nrOuterTuple {m n : ℕ} (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A)
    (u : A) (a : Fin m) : A :=
  if ha : a.1 = 0 then u else x (σ ⟨n + (a.1 - 1), by omega⟩)

omit [AddCommGroup A] in
/-- Definitional unfolding of `LieConformal.nrOuterTuple`. -/
theorem nrOuterTuple_def {m n : ℕ} (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A)
    (u : A) (a : Fin m) :
    nrOuterTuple σ x u a = if ha : a.1 = 0 then u else x (σ ⟨n + (a.1 - 1), by omega⟩) := by rfl

omit [AddCommGroup A] in
/-- Updating slot `0` of `LieConformal.nrOuterTuple` replaces the outer argument `u`. -/
theorem nrOuterTuple_update_zero {m n : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + n - 1)))
    (x : Fin (m + n - 1) → A) (u v : A) :
    Function.update (nrOuterTuple σ x u) ⟨0, hm⟩ v = nrOuterTuple σ x v := funext fun a ↦ by
  by_cases ha : a.1 = 0
  · rw [show a = ⟨0, hm⟩ from Fin.ext ha]; simp [nrOuterTuple_def]
  · simp [nrOuterTuple_def, ha, show a ≠ ⟨0, hm⟩ from fun h ↦ ha (congrArg Fin.val h)]

/-- `R`-linear map evaluating a conformal `m`-cochain `f` at slot `0` with remaining slots
populated from `x` along `σ`. -/
noncomputable def nrOuterLinear {m n : ℕ} (hm : 1 ≤ m) (f : Cochain R A A m)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) :
    A →ₗ[R] (MvPolynomial (Fin (m - 1)) R ⊗[R] A) where
  toFun u := f (nrOuterTuple σ x u)
  map_add' u₁ u₂ := by
    simpa [nrOuterTuple_update_zero hm] using f.map_update_add (nrOuterTuple σ x 0) ⟨0, hm⟩ u₁ u₂
  map_smul' r u := by
    simpa [nrOuterTuple_update_zero hm] using f.map_update_smul (nrOuterTuple σ x 0) ⟨0, hm⟩ r u

/-- Pointwise evaluation of `LieConformal.nrOuterLinear`. -/
@[simp] theorem nrOuterLinear_apply {m n : ℕ} (hm : 1 ≤ m) (f : Cochain R A A m)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) (u : A) :
    nrOuterLinear hm f σ x u = f (nrOuterTuple σ x u) := by rfl

private lemma nrOuterLinear_partial {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Cochain R A A m)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) (u : A) :
    evalSubst R A (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x (partialOp R A u)) =
      actPoly R (Fin (m + n - 1 - 1)) A
        (-(∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)))
        (evalSubst R A (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x u)) := by
  rw [nrOuterLinear_apply, nrOuterLinear_apply,
    ← nrOuterTuple_update_zero hm σ x u (partialOp R A u),
    show partialOp R A u = partialOp R A (nrOuterTuple σ x u ⟨0, hm⟩) by simp [nrOuterTuple_def],
    f.map_partial, evalSubst_actPoly, map_neg, substLift_nrOuterSubst_lambdaTuple R hm hn]; simp

omit [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A] in
private lemma split_update_lt {m n : ℕ} [DecidableEq (Fin (m + n - 1))] (hm : 1 ≤ m) (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin (m + n - 1))} {a : Fin (m + n - 1)} (hb : (σ⁻¹ a).1 < n)
    (x : Fin (m + n - 1) → A) (w z : A) :
    nrOuterTuple (m := m) (n := n) σ (Function.update x a w) z = nrOuterTuple σ x z ∧
      (fun j : Fin n ↦ Function.update x a w (σ ⟨j.1, by omega⟩)) =
        Function.update (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩)) ⟨(σ⁻¹ a).1, hb⟩ w := by
  have hinv : σ (σ⁻¹ a) = a := σ.apply_symm_apply a
  refine ⟨funext fun c ↦ ?_, funext fun j ↦ ?_⟩
  · by_cases hc : c.1 = 0
    · simp [nrOuterTuple_def, hc]
    · simp only [nrOuterTuple_def, hc, ↓reduceDIte]
      exact Function.update_of_ne (fun heq ↦ by
        have hv := congrArg Fin.val (σ.injective (heq.trans hinv.symm))
        dsimp only at hv; omega) _ _
  · by_cases hj : j = ⟨(σ⁻¹ a).1, hb⟩
    · subst hj
      rw [show (⟨(σ⁻¹ a).1, by omega⟩ : Fin (m + n - 1)) = σ⁻¹ a from Fin.ext rfl,
        hinv, Function.update_self, Function.update_self]
    · have hne : σ ⟨j.1, by omega⟩ ≠ a := fun heq ↦ hj <| Fin.ext <| by
        have hv := congrArg Fin.val (σ.injective (heq.trans hinv.symm))
        dsimp only at hv ⊢; omega
      rw [Function.update_of_ne hne, Function.update_of_ne hj]

omit [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A] in
private lemma split_update_ge {m n : ℕ} [DecidableEq (Fin (m + n - 1))] (hm : 1 ≤ m) (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin (m + n - 1))} {a : Fin (m + n - 1)} (hb : ¬ (σ⁻¹ a).1 < n)
    (x : Fin (m + n - 1) → A) (w z : A) :
    (fun j : Fin n ↦ Function.update x a w (σ ⟨j.1, by omega⟩)) =
        (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩)) ∧
      nrOuterTuple (m := m) (n := n) σ (Function.update x a w) z =
        Function.update (nrOuterTuple σ x z) ⟨(σ⁻¹ a).1 - n + 1, by omega⟩ w := by
  have hge : n ≤ (σ⁻¹ a).1 := not_lt.mp hb
  have hinv : σ (σ⁻¹ a) = a := σ.apply_symm_apply a
  let c₀ : Fin m := ⟨(σ⁻¹ a).1 - n + 1, by omega⟩
  refine ⟨funext fun (j : Fin n) ↦ Function.update_of_ne (fun heq ↦ by
    have hv := congrArg Fin.val (σ.injective (heq.trans hinv.symm))
    dsimp only at hv; omega) _ _, funext fun c ↦ ?_⟩
  by_cases hc0 : c.1 = 0
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [c₀]; omega))]
    simp [nrOuterTuple_def, hc0]
  · by_cases hcc : c = c₀
    · subst hcc
      have hσ : σ ⟨n + (c₀.1 - 1), by omega⟩ = a :=
        (congrArg σ (Fin.ext (show n + ((σ⁻¹ a).1 - n + 1 - 1) = (σ⁻¹ a).1 by omega))).trans hinv
      rw [Function.update_self]; simp only [nrOuterTuple_def, hc0, ↓reduceDIte, hσ]
      rw [Function.update_self]
    · have hne : σ ⟨n + (c.1 - 1), by omega⟩ ≠ a := fun heq ↦ hcc <| Fin.ext <| by
        have hv := congrArg Fin.val (σ.injective (heq.trans hinv.symm))
        dsimp only at hv; change c.1 = (σ⁻¹ a).1 - n + 1; omega
      rw [Function.update_of_ne hcc]; simp [nrOuterTuple_def, hc0, Function.update_of_ne hne]

/-- Individual unshuffle summand of `nrComp f g`. -/
noncomputable def nrSummand {m n : ℕ} (hm : 1 ≤ m) (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) :
    MvPolynomial (Fin (m + n - 1 - 1)) R ⊗[R] A :=
  applySubstMulti R (nrInnerSubst R m n σ) (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x)
    (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩)))

/-- Definitional unfolding of `LieConformal.nrSummand`. -/
theorem nrSummand_def {m n : ℕ} (hm : 1 ≤ m) (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) :
    nrSummand hm f g σ x =
      applySubstMulti R (nrInnerSubst R m n σ) (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x)
        (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩))) := by rfl

private lemma applySubstMulti_smul_fun {σ₁ σ₂ τ M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (r : R) (F : M →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N)) (z : MvPolynomial σ₁ R ⊗[R] M) :
    applySubstMulti R ψ₁ ψ₂ (r • F) z = r • applySubstMulti R ψ₁ ψ₂ F z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [applySubstMulti_tmul, map_smul]
  | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

/-- Additivity of `LieConformal.nrSummand` under single-slot updates of the input tuple. -/
theorem nrSummand_update_add {m n : ℕ} [DecidableEq (Fin (m + n - 1))] (hm : 1 ≤ m)
    (hn : 1 ≤ n) (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) (a : Fin (m + n - 1))
    (u v : A) :
    nrSummand hm f g σ (Function.update x a (u + v)) =
      nrSummand hm f g σ (Function.update x a u) +
        nrSummand hm f g σ (Function.update x a v) := by
  by_cases hb : (σ⁻¹ a).1 < n
  · have hF (w : A) : nrOuterLinear hm f σ (Function.update x a w) = nrOuterLinear hm f σ x := by
      ext z; exact congrArg f (split_update_lt hm hn hb x w z).1
    dsimp only [nrSummand]
    rw [hF, hF, hF, (split_update_lt (m := m) hm hn hb x (u + v) 0).2,
      (split_update_lt (m := m) hm hn hb x u 0).2, (split_update_lt (m := m) hm hn hb x v 0).2,
      g.map_update_add, map_add]
  · have hF : nrOuterLinear hm f σ (Function.update x a (u + v)) =
        nrOuterLinear hm f σ (Function.update x a u) +
          nrOuterLinear hm f σ (Function.update x a v) := by
      ext z; simp only [nrOuterLinear_apply, LinearMap.add_apply,
        (split_update_ge hm hn hb x _ z).2, f.map_update_add]
    dsimp only [nrSummand]
    rw [(split_update_ge hm hn hb x (u + v) 0).1, (split_update_ge hm hn hb x u 0).1,
      (split_update_ge hm hn hb x v 0).1, hF, applySubstMulti_add_fun]

/-- `R`-homogeneity of `LieConformal.nrSummand` under single-slot updates of the input tuple. -/
theorem nrSummand_update_smul {m n : ℕ} [DecidableEq (Fin (m + n - 1))] (hm : 1 ≤ m)
    (hn : 1 ≤ n) (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) (a : Fin (m + n - 1))
    (r : R) (u : A) :
    nrSummand hm f g σ (Function.update x a (r • u)) =
      r • nrSummand hm f g σ (Function.update x a u) := by
  by_cases hb : (σ⁻¹ a).1 < n
  · have hF (w : A) : nrOuterLinear hm f σ (Function.update x a w) = nrOuterLinear hm f σ x := by
      ext z; exact congrArg f (split_update_lt hm hn hb x w z).1
    dsimp only [nrSummand]
    rw [hF, hF, (split_update_lt (m := m) hm hn hb x (r • u) 0).2,
      (split_update_lt (m := m) hm hn hb x u 0).2, g.map_update_smul, map_smul]
  · have hF : nrOuterLinear hm f σ (Function.update x a (r • u)) =
        r • nrOuterLinear hm f σ (Function.update x a u) := by
      ext z; simp only [nrOuterLinear_apply, LinearMap.smul_apply,
        (split_update_ge hm hn hb x _ z).2, f.map_update_smul]
    dsimp only [nrSummand]
    rw [(split_update_ge hm hn hb x (r • u) 0).1, (split_update_ge hm hn hb x u 0).1, hF,
      applySubstMulti_smul_fun]

private lemma nrSummand_partial {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Cochain R A A m)
    (g : Cochain R A A n) (σ : Equiv.Perm (Fin (m + n - 1)))
    (a : Fin (m + n - 1)) (x : Fin (m + n - 1) → A) :
    nrSummand hm f g σ (Function.update x a (partialOp R A (x a))) =
      actPoly R (Fin (m + n - 1 - 1)) A (-lambdaTuple R (m + n - 1) a)
        (nrSummand hm f g σ x) := by
  by_cases hb : (σ⁻¹ a).1 < n
  · have hF : nrOuterLinear hm f σ (Function.update x a (partialOp R A (x a))) =
        nrOuterLinear hm f σ x := by ext z; exact congrArg f (split_update_lt hm hn hb x _ z).1
    have hσa : σ ⟨(σ⁻¹ a).1, by omega⟩ = a :=
      (congrArg σ (Fin.ext rfl)).trans (σ.apply_symm_apply a)
    dsimp only [nrSummand]
    rw [hF, (split_update_lt (m := m) hm hn hb x (partialOp R A (x a)) 0).2]
    conv_lhs => rw [show x a = x (σ ⟨(σ⁻¹ a).1, by omega⟩) by rw [hσa]]
    rw [g.map_partial, applySubstMulti_actPoly R _ _ _ _ (nrOuterLinear_partial hm hn f σ x),
      map_neg, nrInnerLift_lambdaTuple R hm hn σ ⟨(σ⁻¹ a).1, hb⟩, hσa]
  · have hge : n ≤ (σ⁻¹ a).1 := not_lt.mp hb
    have hσk : σ ⟨n + ((σ⁻¹ a).1 - n + 1 - 1), by omega⟩ = a :=
      (congrArg σ (Fin.ext (show n + ((σ⁻¹ a).1 - n + 1 - 1) = (σ⁻¹ a).1 by omega))).trans
        (σ.apply_symm_apply a)
    have hF (z : A) : evalSubst R A (nrOuterSubst R m n σ)
          (nrOuterLinear hm f σ (Function.update x a (partialOp R A (x a))) z) =
        actPoly R (Fin (m + n - 1 - 1)) A (-lambdaTuple R (m + n - 1) a)
          (evalSubst R A (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x z)) := by
      have harg : partialOp R A (x a) =
          partialOp R A (nrOuterTuple σ x z ⟨(σ⁻¹ a).1 - n + 1, by omega⟩) :=
        congrArg (partialOp R A) <| by
          simp only [nrOuterTuple_def, show (⟨(σ⁻¹ a).1 - n + 1, by omega⟩ : Fin m).1 ≠ 0 by
            dsimp; omega, ↓reduceDIte]
          exact congrArg x hσk.symm
      rw [nrOuterLinear_apply, nrOuterLinear_apply,
        (split_update_ge hm hn hb x (partialOp R A (x a)) z).2, harg, f.map_partial,
        evalSubst_actPoly, map_neg, substLift_nrOuterSubst_lambdaTuple R hm hn]
      simp only [show (⟨(σ⁻¹ a).1 - n + 1, by omega⟩ : Fin m).1 ≠ 0 by dsimp; omega, ↓reduceDIte]
      have hσk' : σ ⟨n + ((σ⁻¹ a).1 - n + 1) - 1, by omega⟩ = a := hσk
      rw [hσk']
    dsimp only [nrSummand]; rw [(split_update_ge hm hn hb x _ 0).1]
    induction (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩))) using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [applySubstMulti_tmul, applySubstMulti_tmul, hF,
        ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]

private lemma evalSubst_nrSummand_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n)
    (τ σ : Equiv.Perm (Fin (m + n - 1))) (x : Fin (m + n - 1) → A) :
    evalSubst R A (permSubstAlgHom R (m + n - 1) τ) (nrSummand hm f g σ (x ∘ τ)) =
      nrSummand hm f g (τ * σ) x := by
  dsimp only [nrSummand]; rw [evalSubst_applySubstMulti]
  have hin : (substLift R (permSubstAlgHom R (m + n - 1) τ)).comp (nrInnerSubst R m n σ) =
      nrInnerSubst R m n (τ * σ) := MvPolynomial.algHom_ext fun j ↦ by
    simp [nrInnerSubst_X R hm hn, substLift_permSubstAlgHom_lambdaTuple, Equiv.Perm.mul_apply]
  have hout : (substLift R (permSubstAlgHom R (m + n - 1) τ)).comp (nrOuterSubst R m n σ) =
      nrOuterSubst R m n (τ * σ) := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm hn, nrOuterSubst_X R hm hn]; split_ifs
    · simp only [map_sum, substLift_permSubstAlgHom_lambdaTuple, Equiv.Perm.mul_apply]
    · rw [substLift_permSubstAlgHom_lambdaTuple]; rfl
  rw [hin, hout]; rfl

private lemma nrSummand_blockPerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) (σ : Equiv.Perm (Fin (m + n - 1)))
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (m + n - 1 - n)))
    (x : Fin (m + n - 1) → A) :
    Equiv.Perm.sign (σ * blockPerm n (m + n - 1) (by omega) α β) •
        nrSummand hm f g (σ * blockPerm n (m + n - 1) (by omega) α β) x =
      Equiv.Perm.sign σ • nrSummand hm f g σ x := by
  let bp := blockPerm n (m + n - 1) (by omega) α β
  have hbp_l (j : Fin n) : (σ * bp) ⟨j.1, by omega⟩ = σ ⟨(α j).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockPerm_apply_left_val n (m + n - 1) (by omega) α β j.2]
  have hbp_r (k : Fin (m + n - 1 - n)) :
      (σ * bp) ⟨n + k.1, by omega⟩ = σ ⟨n + (β k).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockPerm_apply_right_val n (m + n - 1) (by omega) α β (by simp)]
    exact congrArg σ (Fin.ext (by simp))
  let β0 : Equiv.Perm (Fin (m - 1)) :=
    (finCongr (by omega : m - 1 = m + n - 1 - n)).symm.permCongr β
  let β' : Equiv.Perm (Fin m) := padZero hm β0
  have hβ0 (k : Fin (m - 1)) : (β0 k).1 = (β ⟨k.1, by omega⟩).1 := rfl
  have hβ'_sign : Equiv.Perm.sign β' = Equiv.Perm.sign β := by
    simp [β', padZero_sign, β0, Equiv.Perm.sign_permCongr]
  have hout_F (u : A) :
      evalSubst R A (nrOuterSubst R m n σ) (nrOuterLinear hm f σ x u) =
        Equiv.Perm.sign β • evalSubst R A (nrOuterSubst R m n (σ * bp))
          (nrOuterLinear hm f (σ * bp) x u) := by
    have htuple : nrOuterTuple σ x u ∘ ⇑β' = nrOuterTuple (σ * bp) x u := funext fun a ↦ by
      by_cases ha : a.1 = 0
      · simp [β', padZero_val, ha, nrOuterTuple_def]
      · simp only [Function.comp_apply, β', padZero_val, ha, ↓reduceDIte, hβ0, nrOuterTuple_def,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        exact congrArg x (hbp_r ⟨a.1 - 1, by omega⟩).symm
    rw [nrOuterLinear_apply, nrOuterLinear_apply, f.map_perm β' (nrOuterTuple σ x u), htuple,
      hβ'_sign, lm_units_smul, ← LinearMap.comp_apply (evalSubst R A (nrOuterSubst R m n σ)),
      evalSubst_comp]
    have halg : (substLift R (nrOuterSubst R m n σ)).comp (permSubstAlgHom R m β') =
        nrOuterSubst R m n (σ * bp) := MvPolynomial.algHom_ext fun r ↦ by
      rw [AlgHom.comp_apply, permSubstAlgHom_X, substLift_nrOuterSubst_lambdaTuple R hm hn,
        nrOuterSubst_X R hm hn]
      by_cases hr : r.1 = 0
      · have h0 : (β' ⟨0, by omega⟩).1 = 0 := by simp [β', padZero_val]
        simp only [hr, ↓reduceIte]
        split_ifs with h1
        · calc ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩)
              = ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨(α j).1, by omega⟩) :=
                (Equiv.sum_comp α (fun j : Fin n ↦
                  lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩))).symm
            _ = ∑ j : Fin n, lambdaTuple R (m + n - 1) ((σ * bp) ⟨j.1, by omega⟩) :=
                Finset.sum_congr rfl fun j _ ↦ congrArg (lambdaTuple R (m + n - 1)) (hbp_l j).symm
        · exact absurd h0 h1
      · have hne : (β' ⟨r.1, by omega⟩).1 ≠ 0 := by simp [β', padZero_val, hr]
        simp only [hr, ↓reduceIte]
        split_ifs with h1
        · exact absurd h1 hne
        · simp only [β', padZero_val, hr, ↓reduceDIte, hβ0]
          exact congrArg (lambdaTuple R (m + n - 1)) <| (hbp_r ⟨r.1 - 1, by omega⟩).symm.trans <|
            congrArg (σ * bp) (Fin.ext (by dsimp; omega))
    rw [halg]
  have hstep1 : nrSummand hm f g σ x =
      Equiv.Perm.sign β • applySubstMulti R (nrInnerSubst R m n σ) (nrOuterSubst R m n (σ * bp))
        (nrOuterLinear hm f (σ * bp) x) (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩))) := by
    dsimp [nrSummand]
    induction (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩))) using TensorProduct.inductionOn with
    | tmul _ _ => rw [applySubstMulti_tmul, hout_F, lm_units_smul, applySubstMulti_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  have hxin : (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩)) ∘ ⇑α =
      (fun j : Fin n ↦ x ((σ * bp) ⟨j.1, by omega⟩)) := funext fun j ↦ by simp [hbp_l]
  have hsum_eq : ∑ j : Fin n, lambdaTuple R (m + n - 1) ((σ * bp) ⟨j.1, by omega⟩) =
      ∑ j : Fin n, lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩) := by
    simpa only [hbp_l] using
      Equiv.sum_comp α (fun j : Fin n ↦ lambdaTuple R (m + n - 1) (σ ⟨j.1, by omega⟩))
  have hstep2 : applySubstMulti R (nrInnerSubst R m n σ) (nrOuterSubst R m n (σ * bp))
      (nrOuterLinear hm f (σ * bp) x) (g (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩))) =
      Equiv.Perm.sign α • nrSummand hm f g (σ * bp) x := by
    rw [g.map_perm α (fun j : Fin n ↦ x (σ ⟨j.1, by omega⟩)), hxin, lm_units_smul,
      applySubstMulti_evalSubst R (nrInnerSubst R m n σ) (nrOuterSubst R m n (σ * bp))
        (permSubstAlgHom R n α) (nrOuterLinear hm f (σ * bp) x) _
        (nrOuterLinear_partial hm hn f (σ * bp) x)]
    have halg : (MvPolynomial.aeval (fun o : Option (Fin (n - 1)) ↦
          o.elim (-(∑ j : Fin n, lambdaTuple R (m + n - 1) ((σ * bp) ⟨j.1, by omega⟩)))
            (nrInnerSubst R m n σ ∘ MvPolynomial.X))).comp (permSubstAlgHom R n α) =
        nrInnerSubst R m n (σ * bp) := MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, permSubstAlgHom_X, hsum_eq,
        nrInnerLift_lambdaTuple R hm hn σ (α ⟨j.1, by omega⟩), nrInnerSubst_X R hm hn]
      exact congrArg (lambdaTuple R (m + n - 1))
        ((hbp_l ⟨j.1, by omega⟩).trans (congrArg σ (Fin.ext rfl))).symm
    rw [halg]; rfl
  rw [hstep1, hstep2, smul_smul, smul_smul, Equiv.Perm.sign_mul, blockPerm_sign,
    mul_comm (Equiv.Perm.sign α) (Equiv.Perm.sign β), mul_assoc]

private noncomputable def nrCompAux {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) : Cochain R A A (m + n - 1) :=
  Cochain.mk
    { toFun := fun x ↦ ∑ σ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1),
        Equiv.Perm.sign σ • nrSummand hm f g σ x
      map_update_add' := fun x a u v ↦ (Finset.sum_congr rfl fun σ _ ↦ by
        rw [nrSummand_update_add hm hn, smul_add]).trans Finset.sum_add_distrib
      map_update_smul' := fun x a r u ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [nrSummand_update_smul hm hn, Units.smul_def, Units.smul_def, smul_comm] }
    (fun _ ↦ by omega)
    (fun a x ↦ by
      simp only [MultilinearMap.coe_mk, nrSummand_partial hm hn, map_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ (lm_units_smul _ _ _).symm)
    (fun τ x ↦ by
      simp only [MultilinearMap.coe_mk, map_sum, Finset.smul_sum]
      have hlhs (σ : Equiv.Perm (Fin (m + n - 1))) :
          Equiv.Perm.sign τ • (evalSubst R A (permSubstAlgHom R (m + n - 1) τ))
              (Equiv.Perm.sign σ • nrSummand hm f g σ (x ∘ τ)) =
            Equiv.Perm.sign (τ * σ) • nrSummand hm f g (τ * σ) x := by
        rw [lm_units_smul, smul_smul, ← Equiv.Perm.sign_mul, evalSubst_nrSummand_comp hm hn]
      rw [Finset.sum_congr rfl fun σ _ ↦ hlhs σ]; symm
      refine Finset.sum_bij (fun σ _ ↦ unshuffleProj n (m + n - 1) (by omega) (τ * σ))
        (fun σ _ ↦ unshuffleProj_mem n (m + n - 1) (by omega) (τ * σ))
        (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
          have h1 := unshuffleProj_left_inv (by omega) τ hσ₁
          rw [heq] at h1; exact h1.symm.trans (unshuffleProj_left_inv (by omega) τ hσ₂))
        (fun σ' hσ' ↦ ⟨unshuffleProj n (m + n - 1) (by omega) (τ⁻¹ * σ'),
          unshuffleProj_mem n (m + n - 1) (by omega) (τ⁻¹ * σ'),
          unshuffleProj_left_inv (by omega) τ⁻¹ hσ'⟩)
        (fun σ _ ↦ (nrSummand_blockPerm hm hn f g (τ * σ) _ _ x).symm))

private lemma nrCompAux_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) (x : Fin (m + n - 1) → A) :
    nrCompAux hm hn f g x = ∑ σ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1),
      Equiv.Perm.sign σ • nrSummand hm f g σ x :=
  Cochain.mk_apply _ _ _ _ x

/-- The Nijenhuis--Richardson composition product `f ⋄ g : Cochain R A A (m + n - 1)` of conformal
cochains `f ∈ C^m(A, A)` and `g ∈ C^n(A, A)`, bilinear in `(f, g)`. -/
noncomputable def nrComp {m n : ℕ} :
    Cochain R A A m →ₗ[R] Cochain R A A n →ₗ[R] Cochain R A A (m + n - 1) where
  toFun f :=
    { toFun := fun g ↦ if hm : 1 ≤ m then if hn : 1 ≤ n then nrCompAux hm hn f g else 0 else 0
      map_add' := fun g₁ g₂ ↦ by
        ext x; split_ifs with hm hn <;> simp [nrCompAux_apply, nrSummand, map_add, smul_add,
          Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        ext x; split_ifs with hm hn
        · rw [Cochain.smul_apply, nrCompAux_apply, nrCompAux_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            simp only [nrSummand, Cochain.smul_apply, map_smul, RingHom.id_apply, Units.smul_def,
              smul_comm r]
        · simp
        · simp }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Cochain.add_apply]
    split_ifs with hm hn
    · simp only [nrCompAux_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hlin : nrOuterLinear hm (f₁ + f₂) σ x =
          nrOuterLinear hm f₁ σ x + nrOuterLinear hm f₂ σ x := by ext u; rfl
      simp only [nrSummand, hlin, applySubstMulti_add_fun, smul_add]
    · simp
    · simp
  map_smul' r f := LinearMap.ext fun g ↦ by
    ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Cochain.smul_apply,
      RingHom.id_apply]
    split_ifs with hm hn
    · simp only [nrCompAux_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hlin : nrOuterLinear hm (r • f) σ x = r • nrOuterLinear hm f σ x := by ext u; rfl
      simp only [nrSummand, hlin, applySubstMulti_smul_fun, Units.smul_def, smul_comm r]
    · simp
    · simp

/-- Explicit unshuffle expansion of `LieConformal.nrComp` for positive arities. -/
theorem nrComp_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) (x : Fin (m + n - 1) → A) :
    nrComp f g x = ∑ σ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1),
      Equiv.Perm.sign σ • nrSummand hm f g σ x := by
  change (if hm' : 1 ≤ m then if hn' : 1 ≤ n then nrCompAux hm' hn' f g else 0 else 0) x = _
  simp only [hm, hn, ↓reduceDIte, nrCompAux_apply]

/-- Composition with a `0`-cochain on the left vanishes. -/
@[simp] theorem nrComp_of_zero_left {n : ℕ} (f : Cochain R A A 0) (g : Cochain R A A n) :
    nrComp f g = 0 := by
  ext x; change (if hm : 1 ≤ 0 then if hn : 1 ≤ n then nrCompAux hm hn f g else 0 else 0) x = 0
  simp

/-- Composition with a `0`-cochain on the right vanishes. -/
@[simp] theorem nrComp_of_zero_right {m : ℕ} (f : Cochain R A A m) (g : Cochain R A A 0) :
    nrComp f g = 0 := by
  ext x; change (if hm : 1 ≤ m then if hn : 1 ≤ 0 then nrCompAux hm hn f g else 0 else 0) x = 0
  by_cases hm : 1 ≤ m <;> simp [hm]

/-- Left arity-transport naturality for `LieConformal.nrComp`. -/
theorem nrComp_cast_left {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (f : Cochain R A A m₁)
    (g : Cochain R A A n) :
    nrComp (Cochain.cast hm f) g = Cochain.cast (congrArg (· + n - 1) hm) (nrComp f g) := by
  subst hm; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- Right arity-transport naturality for `LieConformal.nrComp`. -/
theorem nrComp_cast_right {m n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Cochain R A A m)
    (g : Cochain R A A n₁) :
    nrComp f (Cochain.cast hn g) =
      Cochain.cast (congrArg (fun k ↦ m + k - 1) hn) (nrComp f g) := by
  subst hn; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- The Nijenhuis--Richardson graded commutator bracket `[f, g]_NR` of conformal cochains
`f ∈ C^m(A, A)` and `g ∈ C^n(A, A)` of shifted degrees `m - 1` and `n - 1`. -/
noncomputable def nrBracket {m n : ℕ} :
    Cochain R A A m →ₗ[R] Cochain R A A n →ₗ[R] Cochain R A A (m + n - 1) where
  toFun f :=
    { toFun := fun g ↦
        nrComp f g - (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
          Cochain.cast (by rw [Nat.add_comm] : n + m - 1 = m + n - 1) (nrComp g f)
      map_add' := fun g₁ g₂ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel
      map_smul' := fun r g ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub,
          smul_comm (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow r] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]; abel
  map_smul' r f := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      map_smul, smul_sub, smul_comm (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow r]

/-- Definitional expansion of `LieConformal.nrBracket`. -/
theorem nrBracket_def {m n : ℕ} (f : Cochain R A A m) (g : Cochain R A A n) :
    nrBracket f g = nrComp f g - (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
      Cochain.cast (by rw [Nat.add_comm] : n + m - 1 = m + n - 1) (nrComp g f) := by rfl

/-- Pointwise evaluation of `LieConformal.nrBracket`. -/
@[simp, grind =] theorem nrBracket_apply {m n : ℕ} (f : Cochain R A A m) (g : Cochain R A A n)
    (x : Fin (m + n - 1) → A) :
    nrBracket f g x = nrComp f g x - (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
      Cochain.cast (by rw [Nat.add_comm] : n + m - 1 = m + n - 1) (nrComp g f) x := by rfl

/-- Left arity-transport naturality for `LieConformal.nrBracket`. -/
theorem nrBracket_cast_left {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (f : Cochain R A A m₁)
    (g : Cochain R A A n) :
    nrBracket (Cochain.cast hm f) g = Cochain.cast (congrArg (· + n - 1) hm) (nrBracket f g) := by
  subst hm; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- Right arity-transport naturality for `LieConformal.nrBracket`. -/
theorem nrBracket_cast_right {m n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Cochain R A A m)
    (g : Cochain R A A n₁) :
    nrBracket f (Cochain.cast hn g) =
      Cochain.cast (congrArg (fun k ↦ m + k - 1) hn) (nrBracket f g) := by
  subst hn; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- Graded skew-symmetry of `nrBracket` with shifted degrees `m - 1` and `n - 1`. -/
theorem nrBracket_skew {m n : ℕ} (f : Cochain R A A m) (g : Cochain R A A n) :
    Cochain.cast (by rw [Nat.add_comm] : n + m - 1 = m + n - 1) (nrBracket g f) =
      -((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow • nrBracket f g) := by
  rw [nrBracket_def, nrBracket_def, map_sub, Units.smul_def, map_zsmul, ← Units.smul_def,
    show (((n : ℤ) - 1) * ((m : ℤ) - 1)).negOnePow =
      (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow from by rw [mul_comm],
    Cochain.cast_cast, smul_sub, smul_smul, Int.units_mul_self, one_smul, neg_sub]

/-- Nijenhuis--Richardson bracket with a `0`-cochain on the left vanishes. -/
@[simp] theorem nrBracket_of_zero_left {n : ℕ} (f : Cochain R A A 0) (g : Cochain R A A n) :
    nrBracket f g = 0 := by
  rw [nrBracket_def, nrComp_of_zero_left, nrComp_of_zero_right, map_zero, smul_zero, sub_zero]

/-- Nijenhuis--Richardson bracket with a `0`-cochain on the right vanishes. -/
@[simp] theorem nrBracket_of_zero_right {m : ℕ} (f : Cochain R A A m) (g : Cochain R A A 0) :
    nrBracket f g = 0 := by
  rw [nrBracket_def, nrComp_of_zero_right, nrComp_of_zero_left, map_zero, smul_zero, sub_zero]

end NRCompDef

end NijenhuisRichardson

end LieConformal
