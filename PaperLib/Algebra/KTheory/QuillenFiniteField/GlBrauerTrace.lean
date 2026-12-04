/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomChern
public import PaperLib.RepresentationTheory.Homological.Mackey

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Monomial Brauer Traces and Character-Invariant Mackey Descent to `GL_N(𝔽_q)`

Building on `GlCohomChern` and `Mackey.equivStableOfIsUnitIndex`, this module proves the
monomial-matrix Brauer eigenvalue trace formula `brauerRootSum_charpoly_monomialMatrix` and
constructs character-invariant Mackey descent `glChernClass` of Brauer-lift Chern classes from
coprime-index subgroups `P ≤ GL_N(F)` to `H^{2j}(GL_N(F); ZMod ℓ)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
* R. Brauer, *A characterization of the characters of groups of finite order*, Ann. of Math. (2)
  **57** (1953), 357–377.
-/

public noncomputable section

open CategoryTheory ContinuousLinearMap
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 2. Monomial-Matrix Characteristic Polynomial and Brauer Trace -/

section MonomialBrauerTrace

/-- Subgroup of `M`-th roots of unity in `Eˣ`. -/
@[expose] def rootsOfUnitySubgroup (E : Type*) [Field E] (M : ℕ) : Subgroup Eˣ where
  carrier := {u : Eˣ | u ^ M = 1}
  mul_mem' := fun {a b} ha hb ↦ by rw [Set.mem_ofPred_eq, mul_pow, ha, hb, mul_one]
  one_mem' := one_pow M
  inv_mem' := fun {a} ha ↦ by rw [Set.mem_ofPred_eq, inv_pow, ha, inv_one]

@[simp]
theorem mem_rootsOfUnitySubgroup {E : Type*} [Field E] {M : ℕ} {u : Eˣ} :
    u ∈ rootsOfUnitySubgroup E M ↔ u ^ M = 1 := by rfl

/-- Monomial matrix `e_j ↦ w j • e_{σ j}` over any ring `R`. -/
@[expose] def monomialMatrix {α R : Type*} [DecidableEq α] [Zero R] (σ : Equiv.Perm α) (w : α → R) :
    Matrix α α R :=
  fun i j ↦ if i = σ j then w j else 0

@[simp]
theorem monomialMatrix_apply {α R : Type*} [DecidableEq α] [Zero R] (σ : Equiv.Perm α)
    (w : α → R) (i j : α) :
    monomialMatrix σ w i j = if i = σ j then w j else 0 := by rfl

theorem trace_monomialMatrix {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (σ : Equiv.Perm α) (w : α → R) :
    Matrix.trace (monomialMatrix σ w) = ∑ j : α, if j = σ j then w j else 0 := by
  simp [Matrix.trace, Matrix.diag, monomialMatrix]

/-- Standard `L`-cycle permutation `r ↦ r + 1 (mod L)` on `Fin L`. -/
private def cyclePerm (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) where
  toFun i := ⟨(i.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  invFun i := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  left_inv i := Fin.ext <| by
    dsimp only
    have hL := NeZero.pos L; have hi := i.isLt
    by_cases h : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + L - 1 = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = L := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := Fin.ext <| by
    dsimp only
    have hL := NeZero.pos L; have hi := i.isLt
    by_cases h : i.val = 0
    · have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, zero_add, h1, show L - 1 + 1 = L by omega, Nat.mod_self]
    · have h1 : (i.val - 1) % L = i.val - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right, h1,
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma sign_cyclePerm : ∀ m : ℕ,
    Equiv.Perm.sign (cyclePerm (m + 1)) = (-1 : ℤˣ) ^ m
  | 0 => by
    have h1 : cyclePerm 1 = 1 := by ext i; fin_cases i; rfl
    rw [h1, map_one, pow_zero]
  | m + 1 => by
    let eShift : Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin (m + 2)) :=
      fun σ ↦ Equiv.Perm.viaFintypeEmbedding σ (Fin.succEmb (m + 1))
    have hfac : cyclePerm (m + 2) =
        Equiv.swap (0 : Fin (m + 2)) ⟨1, by omega⟩ * eShift (cyclePerm (m + 1)) := by
      ext i
      rw [Equiv.Perm.mul_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h0 : eShift (cyclePerm (m + 1)) 0 = 0 := by
          apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
          rintro ⟨x, hx⟩; exact Fin.succ_ne_zero x hx
        rw [h0, Equiv.swap_apply_left]
        dsimp only [cyclePerm, Equiv.coe_fn_mk, Fin.val_zero]
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · have hs : eShift (cyclePerm (m + 1)) j.succ = (cyclePerm (m + 1) j).succ :=
          Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
        rw [hs]
        by_cases hj : j.val + 1 < m + 1
        · have hc : (cyclePerm (m + 1) j).val = j.val + 1 := Nat.mod_eq_of_lt hj
          have hne0 : (cyclePerm (m + 1) j).succ ≠ 0 := Fin.succ_ne_zero _
          have hne1 : (cyclePerm (m + 1) j).succ ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp [hc] at this
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          dsimp only [cyclePerm, Equiv.coe_fn_mk, Fin.val_succ]
          rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)]
        · have hjeq : j.val + 1 = m + 1 := by have := j.isLt; omega
          have hc0 : cyclePerm (m + 1) j = 0 := Fin.ext (by
            change (j.val + 1) % (m + 1) = 0; rw [hjeq, Nat.mod_self])
          rw [hc0, show (0 : Fin (m + 1)).succ = ⟨1, by omega⟩ from rfl, Equiv.swap_apply_right]
          dsimp only [cyclePerm, Equiv.coe_fn_mk, Fin.val_succ]
          rw [show j.val + 1 + 1 = m + 2 by omega, Nat.mod_self]; rfl
    rw [hfac, map_mul, Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; simp at this),
      Equiv.Perm.viaFintypeEmbedding_sign, sign_cyclePerm m, pow_succ']

private lemma charpoly_cycleMatrix {E : Type*} [Field E] :
    ∀ (m : ℕ) (u : Fin (m + 1) → E),
      (monomialMatrix (cyclePerm (m + 1)) u).charpoly =
        Polynomial.X ^ (m + 1) - Polynomial.C (∏ r : Fin (m + 1), u r)
  | 0, u => by
    classical
    have hdiag : monomialMatrix (cyclePerm 1) u = Matrix.diagonal u := by
      ext i j; fin_cases i; fin_cases j; simp [monomialMatrix, cyclePerm]
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_one, Fin.prod_univ_one, pow_one]
  | m + 1, u => by
    classical
    let L := m + 2
    let c := cyclePerm L
    have hc_ne : ∀ j : Fin L, c j ≠ j := fun j h ↦ by
      have hv := congrArg Fin.val h
      change (j.val + 1) % (m + 2) = j.val at hv
      have hj := j.isLt
      by_cases hlt : j.val + 1 < m + 2
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show j.val + 1 = m + 2 by omega, Nat.mod_self] at hv; omega
    have hdet : (monomialMatrix c u).charpoly =
        ∑ τ : Equiv.Perm (Fin L),
          (Equiv.Perm.sign τ : Polynomial E) *
            ∏ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) (τ j) j := by
      rw [Matrix.charpoly, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    have hsupp : ∀ τ : Equiv.Perm (Fin L), τ ≠ 1 → τ ≠ c →
        (Equiv.Perm.sign τ : Polynomial E) *
          ∏ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) (τ j) j = 0 := by
      intro τ h1 hc
      suffices ∃ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) (τ j) j = 0 by
        rcases this with ⟨j, hj⟩
        rw [Finset.prod_eq_zero (f := fun k ↦ (Matrix.charmatrix (monomialMatrix c u)) (τ k) k)
          (Finset.mem_univ j) hj, mul_zero]
      by_contra hall
      push Not at hall
      have hchoice : ∀ j : Fin L, τ j = j ∨ τ j = c j := fun j ↦ by
        by_contra hneither
        push Not at hneither
        apply hall j
        simp [Matrix.charmatrix, Matrix.diagonal, monomialMatrix, hneither.1, hneither.2]
      by_cases hfix : ∃ j₀ : Fin L, τ j₀ = j₀
      · rcases hfix with ⟨j₀, hj₀⟩
        have hall_fix : ∀ k : ℕ, τ ((c⁻¹ ^ k) j₀) = (c⁻¹ ^ k) j₀ := fun k ↦ by
          induction k with
          | zero => simpa using hj₀
          | succ k ih =>
            set a := (c⁻¹ ^ (k + 1)) j₀
            have hca : c a = (c⁻¹ ^ k) j₀ := by
              dsimp only [a]
              rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel,
                Equiv.Perm.coe_one, id_eq]
            rcases hchoice a with ha | ha
            · exact ha
            · exfalso
              have hinj : τ a = τ (c a) := by rw [ha, hca, ih]
              exact hc_ne a (τ.injective hinj).symm
        apply h1; ext1 j
        have hreach : ∃ k : ℕ, (c⁻¹ ^ k) j₀ = j := by
          refine ⟨(j₀.val + L - j.val) % L, ?_⟩
          have hpow : ∀ t : ℕ, ((c⁻¹ ^ t) j₀).val = (j₀.val + t * (L - 1)) % L := fun t ↦ by
            induction t with
            | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
            | succ t iht =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              change (((c⁻¹ ^ t) j₀).val + L - 1) % L = _
              rw [iht]
              have _hL1 : 1 ≤ L := by omega
              have hadd : (j₀.val + t * (L - 1)) % L + L - 1 =
                  (j₀.val + t * (L - 1)) % L + (L - 1) := by omega
              rw [hadd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; ring
          apply Fin.ext
          rw [hpow]
          set d := (j₀.val + L - j.val) % L
          have hd_mod : (j₀.val + d * (L - 1)) % L = j.val % L := by
            have h1 : (j₀.val + d * (L - 1) + d) % L = (j₀.val + d * L) % L := by
              have hmul : d * (L - 1) + d = d * L := by
                have hL1 : L - 1 + 1 = L := by omega
                calc d * (L - 1) + d = d * (L - 1 + 1) := by ring
                  _ = d * L := by rw [hL1]
              congr 1; omega
            have h2 : (j₀.val + d * L) % L = j₀.val % L := by rw [Nat.add_mul_mod_self_right]
            have h3 : (j.val + d) % L = j₀.val % L := by
              dsimp only [d]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : j.val + (j₀.val + L - j.val) = j₀.val + L := by
                have := j.isLt; omega
              rw [this, Nat.add_mod_right]
            have hcong : (j₀.val + d * (L - 1) + d) % L = (j.val + d) % L := by
              rw [h1, h2, h3]
            have hmod : ∀ a b t : ℕ, (a + t) % L = (b + t) % L → a % L = b % L := by
              intro a b t ht
              have _hL0 : 0 < L := by omega
              have hz : ((a + t : ℕ) : ZMod L) = ((b + t : ℕ) : ZMod L) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ht
              rw [Nat.cast_add, Nat.cast_add, add_right_cancel_iff] at hz
              exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
            exact hmod _ _ d hcong
          rw [hd_mod, Nat.mod_eq_of_lt j.isLt]
        rcases hreach with ⟨k, rfl⟩
        exact hall_fix k
      · push Not at hfix
        apply hc; ext1 j
        exact (hchoice j).resolve_left (hfix j)
    have h1_ne_c : (1 : Equiv.Perm (Fin L)) ≠ c := fun h ↦
      hc_ne 0 (by simpa using (Equiv.Perm.ext_iff.mp h 0).symm)
    rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin L)) c h1_ne_c
      (fun τ _ hne ↦ hsupp τ hne.1 hne.2)
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin L)) : Polynomial E) *
        ∏ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) j j = Polynomial.X ^ L := by
      rw [map_one, Units.val_one, Int.cast_one, one_mul]
      have hfac : ∀ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) j j = Polynomial.X :=
        fun j ↦ by simp [Matrix.charmatrix, Matrix.diagonal, monomialMatrix, (hc_ne j).symm]
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have htermc : (Equiv.Perm.sign c : Polynomial E) *
        ∏ j : Fin L, (Matrix.charmatrix (monomialMatrix c u)) (c j) j =
        -Polynomial.C (∏ j : Fin L, u j) := by
      have hfac : ∀ j : Fin L,
          (Matrix.charmatrix (monomialMatrix c u)) (c j) j = -Polynomial.C (u j) := fun j ↦ by
        simp [Matrix.charmatrix, Matrix.diagonal, monomialMatrix, hc_ne j]
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin, ← map_prod Polynomial.C, sign_cyclePerm (m + 1)]
      push_cast
      rw [← mul_assoc, ← pow_add, show (m + 1) + (m + 2) = 2 * (m + 1) + 1 by ring,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [hterm1, htermc, sub_eq_add_neg]

/-- Brauer eigenvalue trace of a polynomial `f : Polynomial E` with respect to
`θ : rootsOfUnitySubgroup E M →* ℂˣ`. -/
@[expose] def brauerRootSum {E : Type*} [Field E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) (f : Polynomial E) : ℂ :=
  let _ := Classical.decEq E
  (f.roots.map fun r ↦
    if h : r ^ M = 1 ∧ r ≠ 0 then
      (θ ⟨Units.mk0 r h.2, mem_rootsOfUnitySubgroup.mpr (Units.ext (by simpa using h.1))⟩ : ℂ)
    else 0).sum

theorem brauerRootSum_eq {E : Type*} [Field E] [DecidableEq E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) (f : Polynomial E) :
    brauerRootSum M θ f =
      (f.roots.map fun r ↦
        if h : r ^ M = 1 ∧ r ≠ 0 then
          (θ ⟨Units.mk0 r h.2, mem_rootsOfUnitySubgroup.mpr (Units.ext (by simpa using h.1))⟩ : ℂ)
        else 0).sum := by
  unfold brauerRootSum
  convert rfl

@[simp]
theorem brauerRootSum_C {E : Type*} [Field E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) (c : E) :
    brauerRootSum M θ (Polynomial.C c) = 0 := by
  classical
  unfold brauerRootSum
  simp

@[simp]
theorem brauerRootSum_one {E : Type*} [Field E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) :
    brauerRootSum M θ 1 = 0 := by
  rw [← map_one Polynomial.C, brauerRootSum_C]

theorem brauerRootSum_mul {E : Type*} [Field E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) {f g : Polynomial E} (hfg : f * g ≠ 0) :
    brauerRootSum M θ (f * g) = brauerRootSum M θ f + brauerRootSum M θ g := by
  classical
  unfold brauerRootSum
  rw [Polynomial.roots_mul hfg, Multiset.map_add, Multiset.sum_add]

@[simp]
theorem brauerRootSum_X_sub_C {E : Type*} [Field E] (M : ℕ)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) (u : rootsOfUnitySubgroup E M) :
    brauerRootSum M θ (Polynomial.X - Polynomial.C (u.1 : E)) = (θ u : ℂ) := by
  classical
  unfold brauerRootSum
  rw [Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton]
  have huM : ((u.1 : E)) ^ M = 1 := by
    have := congrArg (fun x : Eˣ ↦ (x : E)) u.2
    simpa using this
  have h : ((u.1 : E)) ^ M = 1 ∧ (u.1 : E) ≠ 0 := ⟨huM, u.1.ne_zero⟩
  rw [dite_eq_left h]
  congr 2; ext; rfl

private lemma brauerRootSum_cyclePoly {E : Type*} [Field E] [IsAlgClosed E]
    (M L : ℕ) (hL : 1 ≤ L) (hLM : L ∣ M) (hME : (M : E) ≠ 0)
    (θ : rootsOfUnitySubgroup E M →* ℂˣ) (hθ : Function.Injective θ)
    (c : E) (hc : c ^ (M / L) = 1) :
    brauerRootSum M θ (Polynomial.X ^ L - Polynomial.C c) =
      if h1 : L = 1 then
        (θ ⟨Units.mk0 c (by
          intro hc0; rw [h1, Nat.div_one] at hc
          have hMpos : 1 ≤ M := by
            by_contra h0; push Not at h0
            have hM0 : M = 0 := by omega
            subst hM0; exact hME (by simp)
          rw [hc0, zero_pow (by omega)] at hc; exact zero_ne_one hc),
          by rw [h1, Nat.div_one] at hc; exact Units.ext (by simpa using hc)⟩ : ℂ)
      else 0 := by
  classical
  by_cases h1 : L = 1
  · subst h1
    rw [dite_eq_left rfl, pow_one]
    have hc1 : c ^ M = 1 := by simpa using hc
    have hc0 : c ≠ 0 := fun h ↦ by
      have hM0 : M ≠ 0 := fun h0 ↦ hME (by simp [h0])
      rw [h, zero_pow hM0] at hc1; exact zero_ne_one hc1
    exact brauerRootSum_X_sub_C M θ ⟨Units.mk0 c hc0, Units.ext (by simpa using hc1)⟩
  · rw [dite_eq_right h1]
    have hL2 : 2 ≤ L := by omega
    have hLE : (L : E) ≠ 0 := fun h0 ↦ by
      rcases hLM with ⟨k, rfl⟩
      exact hME (by rw [Nat.cast_mul, h0, zero_mul])
    have hc0 : c ≠ 0 := fun h ↦ by
      have hq : M / L ≠ 0 := fun h0 ↦ by
        have hM0 : M = 0 := by rw [← Nat.mul_div_cancel' hLM, h0, mul_zero]
        exact hME (by simp [hM0])
      rw [h, zero_pow hq] at hc; exact zero_ne_one hc
    -- Root `ζ₀` of `X^L - C c` in algebraically closed `E`:
    have hdeg : (Polynomial.X ^ L - Polynomial.C c : Polynomial E).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < L)]; exact_mod_cast (by omega : L ≠ 0)
    obtain ⟨ζ₀, hζ₀⟩ := IsAlgClosed.exists_root _ hdeg
    have hζ₀L : ζ₀ ^ L = c := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hζ₀)
    have hζ₀M : ζ₀ ^ M = 1 := by
      rw [← Nat.mul_div_cancel' hLM, pow_mul, hζ₀L, hc]
    have hζ₀0 : ζ₀ ≠ 0 := fun h ↦ hc0 (by rw [← hζ₀L, h, zero_pow (by omega)])
    -- Primitive `L`-th root of unity `ω ∈ E` (since `(L : E) ≠ 0` and `E` is algebraically closed):
    have hsep : (Polynomial.X ^ L - Polynomial.C (1 : E) : Polynomial E).Separable :=
      Polynomial.separable_X_pow_sub_C (1 : E) hLE one_ne_zero
    obtain ⟨ω, hω⟩ : ∃ ω : E, IsPrimitiveRoot ω L := by
      have hcard : (Polynomial.X ^ L - Polynomial.C (1 : E) : Polynomial E).roots.card = L := by
        rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
      have hnd : (Polynomial.X ^ L - Polynomial.C (1 : E) : Polynomial E).roots.Nodup :=
        Polynomial.nodup_roots hsep
      let S : Finset E := (Polynomial.X ^ L - Polynomial.C (1 : E) : Polynomial E).roots.toFinset
      have hScard : S.card = L := by
        rw [Multiset.toFinset_card_of_nodup hnd, hcard]
      have hSsub : ∀ x ∈ S, x ^ L = 1 := fun x hx ↦ by
        have hr := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : E))).mp
          (Multiset.mem_toFinset.mp hx)
        exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)
      have hU_mem : ∀ u : rootsOfUnitySubgroup E L, (u.1 : E) ∈ S := fun u ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : E)), Polynomial.IsRoot]
        have huL : (u.1 : E) ^ L = 1 := by
          have := congrArg (fun x : Eˣ ↦ (x : E)) u.2
          simpa using this
        simp [huL]
      have hinj1 : Function.Injective (fun u : rootsOfUnitySubgroup E L ↦
          (⟨(u.1 : E), hU_mem u⟩ : S)) :=
        fun a b hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab))
      have hfinU : Finite (rootsOfUnitySubgroup E L) := Finite.of_injective _ hinj1
      let _ : Fintype (rootsOfUnitySubgroup E L) := Fintype.ofFinite _
      have hcycU : IsCyclic (rootsOfUnitySubgroup E L) :=
        isCyclic_of_injective_ringHom
          { toFun := fun u ↦ (u.1 : E), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
          (Units.val_injective.comp Subtype.val_injective)
      obtain ⟨g, hg⟩ := hcycU.exists_generator
      have hinj2 : Function.Injective (fun x : S ↦
          (⟨Units.mk0 x.1 (fun hx0 ↦ by
            have h1 := hSsub x.1 x.2; rw [hx0, zero_pow (by omega)] at h1
            exact zero_ne_one h1),
            Units.ext (by simpa using hSsub x.1 x.2)⟩ : rootsOfUnitySubgroup E L)) :=
        fun a b hab ↦ Subtype.ext (congrArg (fun u : rootsOfUnitySubgroup E L ↦ (u.1 : E)) hab)
      have hcard_u : Fintype.card (rootsOfUnitySubgroup E L) = L :=
        le_antisymm (by simpa [hScard] using Fintype.card_le_of_injective _ hinj1)
          (by simpa [hScard] using Fintype.card_le_of_injective _ hinj2)
      have hord : orderOf g = L := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
      have hord_u : orderOf (g.1 : Eˣ) = L := (Subgroup.orderOf_coe g).trans hord
      have hord_e : orderOf ((g.1 : Eˣ) : E) = L := orderOf_units.trans hord_u
      exact ⟨(g.1 : E), IsPrimitiveRoot.iff_orderOf.mpr hord_e⟩
    have hωM : ω ^ M = 1 := by
      rw [← Nat.mul_div_cancel' hLM, pow_mul, hω.pow_eq_one, one_pow]
    have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
    -- Factor `X ^ L - C c = ∏ r : Fin L, (X - C (ζ₀ * ω ^ r))`!
    have hfac : Polynomial.X ^ L - Polynomial.C c =
        ∏ r : Fin L, (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val)) := by
      have hmon1 : (Polynomial.X ^ L - Polynomial.C c : Polynomial E).Monic :=
        Polynomial.monic_X_pow_sub_C c (by omega)
      have hmon2 : (∏ r : Fin L, (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdvd_all : (∏ r : Fin L, (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val))) ∣
          (Polynomial.X ^ L - Polynomial.C c) := by
        refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ ?_
        · intro r₁ _ r₂ _ hne
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr ?_))
          intro heq
          have hpow := mul_left_cancel₀ hζ₀0 heq
          exact hne (Fin.ext (hω.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr r₁.isLt))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr r₂.isLt)) hpow))
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow, hζ₀L,
            ← pow_mul, mul_comm r.val L, pow_mul, hω.pow_eq_one, one_pow, mul_one, sub_self]
      have hdeg_eq : (∏ r : Fin L, (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val))).natDegree =
          (Polynomial.X ^ L - Polynomial.C c).natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
          Polynomial.natDegree_X_pow_sub_C]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd_all hdeg_eq.ge
    rw [hfac]
    have hprod_sum : ∀ s : Finset (Fin L),
        brauerRootSum M θ (∏ r ∈ s, (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val))) =
          ∑ r ∈ s, brauerRootSum M θ (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, brauerRootSum_mul, ih]
        refine mul_ne_zero (Polynomial.X_sub_C_ne_zero _) ?_
        exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hprod_sum Finset.univ]
    let u₀ : rootsOfUnitySubgroup E M := ⟨Units.mk0 ζ₀ hζ₀0, Units.ext (by simpa using hζ₀M)⟩
    let uω : rootsOfUnitySubgroup E M := ⟨Units.mk0 ω hω0, Units.ext (by simpa using hωM)⟩
    have hterm : ∀ r : Fin L,
        brauerRootSum M θ (Polynomial.X - Polynomial.C (ζ₀ * ω ^ r.val)) =
          (θ u₀ : ℂ) * (θ uω : ℂ) ^ r.val := fun r ↦ by
      have h := brauerRootSum_X_sub_C M θ (u₀ * uω ^ r.val)
      have heq : (((u₀ * uω ^ r.val).1 : Eˣ) : E) = ζ₀ * ω ^ r.val := by
        simp [u₀, uω]
      rw [heq] at h
      rw [h, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hθω_ne : (θ uω : ℂ) ≠ 1 := fun h1' ↦ by
      have hu1 : θ uω = θ 1 := Units.ext (by simpa using h1')
      have hω1 : ω = 1 := congrArg (fun u : rootsOfUnitySubgroup E M ↦ (u.1 : E)) (hθ hu1)
      have hord := hω.eq_orderOf
      rw [hω1, orderOf_one] at hord
      omega
    have hθωL : (θ uω : ℂ) ^ L = 1 := by
      have hpow : uω ^ L = 1 := Subtype.ext (Units.ext (by simpa [uω] using hω.pow_eq_one))
      have := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (by rw [← map_pow θ, hpow, map_one] : θ uω ^ L = 1)
      simpa using this
    rw [geom_sum_eq hθω_ne, hθωL, sub_self, zero_div, mul_zero]

/-- **Monomial-Matrix Brauer Trace Theorem**: for any finite type `α`, any monomial matrix
`A = monomialMatrix σ w` over an algebraically closed field `E` with `(M : E) ≠ 0`, `A ^ M = 1`,
and any injective `θ : rootsOfUnitySubgroup E M →* ℂˣ`, the Brauer eigenvalue trace of `A.charpoly`
equals the complex matrix trace `Matrix.trace (monomialMatrix σ (θ ∘ w))`. -/
theorem brauerRootSum_charpoly_monomialMatrix {E : Type*} [Field E] [IsAlgClosed E]
    (M : ℕ) (hME : (M : E) ≠ 0) (θ : rootsOfUnitySubgroup E M →* ℂˣ) (hθ : Function.Injective θ) :
    ∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∀ (σ : Equiv.Perm α) (w : α → rootsOfUnitySubgroup E M),
        (monomialMatrix σ (fun j ↦ ((w j).1 : E))) ^ M = 1 →
        brauerRootSum M θ (monomialMatrix σ (fun j ↦ ((w j).1 : E))).charpoly =
          Matrix.trace (monomialMatrix σ (fun j ↦ (θ (w j) : ℂ))) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ hcard σ w hpow
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have h1 : (monomialMatrix σ (fun j ↦ ((w j).1 : E))).charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      rw [h1, trace_monomialMatrix, Finset.sum_eq_zero (fun j _ ↦ isEmptyElim j)]
      simp [brauerRootSum]
    · have : Nonempty α := Fintype.card_pos_iff.mp (hcard ▸ hn)
      obtain ⟨a₀⟩ := ‹Nonempty α›
      generalize hLeq : Function.minimalPeriod σ a₀ = L
      have hpow_iter : ∀ k : ℕ, (σ ^ k) a₀ = σ^[k] a₀ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, Function.iterate_succ_apply']
      have hLpos : 0 < L := hLeq ▸ Function.minimalPeriod_pos_of_mem_periodicPts (by
        have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
        exact ⟨orderOf σ, hfin.orderOf_pos, by
          change σ^[orderOf σ] a₀ = a₀
          rw [← hpow_iter, pow_orderOf_eq_one]; rfl⟩)
      have : NeZero L := ⟨hLpos.ne'⟩
      -- Orbit `C = { (σ ^ r) a₀ | r : Fin L }` of `a₀` under `σ`:
      let f : Fin L → α := fun r ↦ (σ ^ r.val) a₀
      have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ Fin.ext <| by
        by_contra hne
        wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
        · exact this r₂ r₁ heq.symm (Ne.symm hne) (by omega)
        have hd_pos : 0 < r₂.val - r₁.val := by omega
        have hd_lt : r₂.val - r₁.val < Function.minimalPeriod σ a₀ := by
          have := r₂.isLt; omega
        have hper : Function.IsPeriodicPt σ (r₂.val - r₁.val) a₀ := by
          change σ^[r₂.val - r₁.val] a₀ = a₀
          rw [← hpow_iter]
          apply (σ ^ r₁.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
          exact heq.symm
        exact absurd (hper.minimalPeriod_le hd_pos) (not_le.mpr hd_lt)
      have hf_step : ∀ r : Fin L, σ (f r) = f (cyclePerm L r) := fun r ↦ by
        dsimp only [f]
        have hcv : (cyclePerm L r).val = (r.val + 1) % L := rfl
        rw [hcv, ← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases h : r.val + 1 < L
        · rw [Nat.mod_eq_of_lt h]
        · have heq : r.val + 1 = L := by have := r.isLt; omega
          rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, hpow_iter, ← hLeq]
          exact Function.iterate_minimalPeriod (f := σ) (x := a₀)
      let S : Set α := Set.range f
      have hS_inv : ∀ x : α, σ x ∈ S ↔ x ∈ S := fun x ↦ by
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨(cyclePerm L)⁻¹ r, σ.injective ?_⟩
          rw [hf_step, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq, hr]
        · rintro ⟨r, rfl⟩; exact ⟨cyclePerm L r, (hf_step r).symm⟩
      -- Complement type `β = {x : α // x ∉ S}` with induced permutation `σ₂`:
      let β := {x : α // x ∉ S}
      let eSplit : Fin L ⊕ β ≃ α :=
        { toFun := Sum.elim f Subtype.val
          invFun := fun x ↦ if hx : x ∈ S then
              Sum.inl (Classical.choose hx)
            else Sum.inr ⟨x, hx⟩
          left_inv := fun z ↦ by
            rcases z with r | ⟨x, hx⟩
            · have hm : f r ∈ S := ⟨r, rfl⟩
              dsimp only [Sum.elim]
              rw [dite_eq_left hm]
              exact congrArg Sum.inl (hf_inj (Classical.choose_spec hm))
            · dsimp only [Sum.elim]
              rw [dite_eq_right hx]
          right_inv := fun x ↦ by
            dsimp only
            by_cases hx : x ∈ S
            · rw [dite_eq_left hx, Sum.elim_inl]; exact Classical.choose_spec hx
            · rw [dite_eq_right hx, Sum.elim_inr] }
      have heSplit_inl : ∀ r : Fin L, eSplit (Sum.inl r) = f r := fun _ ↦ rfl
      have heSplit_inr : ∀ x : β, eSplit (Sum.inr x) = x.1 := fun _ ↦ rfl
      let σ₂ : Equiv.Perm β :=
        { toFun := fun x ↦ ⟨σ x.1, mt (hS_inv x.1).mp x.2⟩
          invFun := fun x ↦ ⟨σ⁻¹ x.1, fun h ↦ x.2 (by simpa using (hS_inv (σ⁻¹ x.1)).mpr h)⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
      have hσ₂_val : ∀ x : β, (σ₂ x).1 = σ x.1 := fun _ ↦ rfl
      let B₁ : Matrix (Fin L) (Fin L) E :=
        monomialMatrix (cyclePerm L) (fun r ↦ ((w (f r)).1 : E))
      let B₂ : Matrix β β E := monomialMatrix σ₂ (fun x ↦ ((w x.1).1 : E))
      have hreindex : Matrix.reindex eSplit.symm eSplit.symm
          (monomialMatrix σ (fun j ↦ ((w j).1 : E))) = Matrix.fromBlocks B₁ 0 0 B₂ := by
        ext (i | i) (j | j)
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₁, monomialMatrix, B₁, heSplit_inl]
          rw [hf_step j]
          by_cases h : i = cyclePerm L j
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h (hf_inj heq))]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, monomialMatrix, heSplit_inl, heSplit_inr]
          rw [ite_eq_right]
          intro heq; exact j.2 ((hS_inv j.1).mp ⟨i, heq⟩)
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, monomialMatrix, heSplit_inl, heSplit_inr]
          rw [ite_eq_right]
          intro heq; exact i.2 ⟨cyclePerm L j, (hf_step j).symm.trans heq.symm⟩
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₂, monomialMatrix, B₂, heSplit_inr]
          by_cases h : i = σ₂ j
          · rw [ite_eq_left h, ite_eq_left ((congrArg Subtype.val h).trans (hσ₂_val j))]
          · rw [ite_eq_right h,
              ite_eq_right (fun heq ↦ h (Subtype.ext (heq.trans (hσ₂_val j).symm)))]
      have hcp : (monomialMatrix σ (fun j ↦ ((w j).1 : E))).charpoly =
          B₁.charpoly * B₂.charpoly := by
        rw [← Matrix.charpoly_reindex eSplit.symm, hreindex, Matrix.charpoly_fromBlocks_zero₁₂]
      -- Deduce `B₁ ^ M = 1` and `B₂ ^ M = 1` from `A ^ M = 1` via `hreindex`:
      have hblock_pow : Matrix.fromBlocks (B₁ ^ M) 0 0 (B₂ ^ M) = 1 := by
        have h1 : ∀ k : ℕ, (Matrix.fromBlocks B₁ 0 0 B₂) ^ k =
            Matrix.fromBlocks (B₁ ^ k) 0 0 (B₂ ^ k) := fun k ↦ by
          induction k with
          | zero => simp [Matrix.fromBlocks_one]
          | succ k ihk =>
            rw [pow_succ, ihk, Matrix.fromBlocks_multiply]
            simp [pow_succ]
        have hreind_mul : ∀ X Y : Matrix α α E,
            Matrix.reindex eSplit.symm eSplit.symm X * Matrix.reindex eSplit.symm eSplit.symm Y =
              Matrix.reindex eSplit.symm eSplit.symm (X * Y) := fun X Y ↦ by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply,
            Equiv.symm_symm]
          exact eSplit.sum_comp (fun x ↦ X (eSplit i) x * Y x (eSplit j))
        have hreind_pow : ∀ k : ℕ,
            (Matrix.reindex eSplit.symm eSplit.symm
              (monomialMatrix σ (fun j ↦ ((w j).1 : E)))) ^ k =
            Matrix.reindex eSplit.symm eSplit.symm
              ((monomialMatrix σ (fun j ↦ ((w j).1 : E))) ^ k) := fun k ↦ by
          induction k with
          | zero =>
            simp [Matrix.reindex_apply]
          | succ k ihk =>
            rw [pow_succ, ihk, hreind_mul, ← pow_succ]
        rw [← h1 M, ← hreindex, hreind_pow M, hpow, Matrix.reindex_apply,
          Matrix.submatrix_one_equiv]
      have hB₁_pow : B₁ ^ M = 1 := by
        ext i j
        have h := congrArg (fun X : Matrix (Fin L ⊕ β) (Fin L ⊕ β) E ↦ X (Sum.inl i) (Sum.inl j))
          hblock_pow
        simpa [Matrix.one_apply] using h
      have hB₂_pow : B₂ ^ M = 1 := by
        ext i j
        have h := congrArg (fun X : Matrix (Fin L ⊕ β) (Fin L ⊕ β) E ↦ X (Sum.inr i) (Sum.inr j))
          hblock_pow
        simpa [Matrix.one_apply] using h
      -- From `B₁ ^ M = 1`, deduce `L ∣ M` and
      -- `(∏ r : Fin L, ((w (f r)).1 : E)) ^ (M / L) = 1`:
      have hB₁_vec : ∀ k : ℕ, (B₁ ^ k).mulVec (Pi.single (0 : Fin L) 1) =
          (((List.range k).map fun t ↦ ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod) •
            Pi.single ((cyclePerm L ^ k) 0) 1 := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, pow_zero, Matrix.one_mulVec, List.range_zero, List.map_nil, List.prod_nil,
            one_smul]; rfl
        | succ k ihk =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, pow_succ']
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, B₁, monomialMatrix,
            Pi.single_apply, Equiv.Perm.mul_apply, List.range_succ, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton]
          rw [Finset.sum_eq_single ((cyclePerm L ^ k) 0)]
          · by_cases hi : i = cyclePerm L ((cyclePerm L ^ k) 0)
            · rw [ite_eq_left hi, ite_eq_left rfl, ite_eq_left hi]; ring
            · rw [ite_eq_right hi, ite_eq_left rfl, ite_eq_right hi]; ring
          · intro x _ hne; rw [ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hcyc_pow : ∀ k : ℕ, ((cyclePerm L ^ k) (0 : Fin L)).val = k % L := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          change (((cyclePerm L ^ k) 0).val + 1) % L = (k + 1) % L
          rw [ihk, Nat.mod_add_mod]
      have hB₁_vecM : Pi.single (0 : Fin L) (1 : E) =
          (((List.range M).map fun t ↦ ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod) •
            Pi.single ((cyclePerm L ^ M) 0) 1 := by
        have h := hB₁_vec M
        rwa [hB₁_pow, Matrix.one_mulVec] at h
      have hB₁_M0 := congrFun hB₁_vecM ((cyclePerm L ^ M) 0)
      have hprod_ne : (((List.range M).map fun t ↦
          ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod) ≠ 0 := by
        have hne_list : ∀ xs : List ℕ,
            (xs.map fun t ↦ ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod ≠ 0 := fun xs ↦ by
          induction xs with
          | nil => simp
          | cons a as ihas =>
            simp only [List.map_cons, List.prod_cons]
            exact mul_ne_zero (w _).1.ne_zero ihas
        exact hne_list (List.range M)
      have hcyc_M0 : (cyclePerm L ^ M) 0 = 0 := by
        by_contra hne
        simp only [Pi.single_apply, ite_eq_right hne, Pi.smul_apply, smul_eq_mul,
          ↓reduceIte, mul_one] at hB₁_M0
        exact hprod_ne hB₁_M0.symm
      have hLM : L ∣ M := Nat.dvd_of_mod_eq_zero (by
        have := congrArg Fin.val hcyc_M0; rwa [hcyc_pow M] at this)
      have hprod_M : (((List.range M).map fun t ↦
          ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod) = 1 := by
        simpa [hcyc_M0] using hB₁_M0.symm
      have hcycle_prod : (∏ r : Fin L, ((w (f r)).1 : E)) ^ (M / L) = 1 := by
        have hsplit : ∀ q : ℕ, (((List.range (q * L)).map fun t ↦
            ((w (f ((cyclePerm L ^ t) 0))).1 : E)).prod) =
            (∏ r : Fin L, ((w (f r)).1 : E)) ^ q := fun q ↦ by
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [Nat.succ_mul, List.range_add, List.map_append, List.prod_append, ihq, pow_succ]
            congr 1
            rw [List.map_map, Fin.prod_univ_def]
            have hof : ((List.range L).map fun x ↦
                ((w (f ((cyclePerm L ^ (q * L + x)) 0))).1 : E)) =
                (List.finRange L).map (fun r : Fin L ↦ ((w (f r)).1 : E)) := by
              rw [List.ext_getElem_iff]
              refine ⟨by simp, fun i hi1 hi2 ↦ ?_⟩
              have hiL : i < L := by simpa using hi1
              simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
              have hval : (cyclePerm L ^ (q * L + i)) 0 = ⟨i, hiL⟩ := Fin.ext <| by
                rw [hcyc_pow, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hiL]
              exact congrArg (fun r : Fin L ↦ ((w (f r)).1 : E)) hval
            exact congrArg List.prod hof
        rw [← hsplit (M / L), Nat.div_mul_cancel hLM, hprod_M]
      -- Apply `charpoly_cycleMatrix` + `brauerRootSum_cyclePoly` to `B₁`, and `ih` to `B₂`!
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
      have hB₁_cp : B₁.charpoly =
          Polynomial.X ^ L - Polynomial.C (∏ r : Fin L, ((w (f r)).1 : E)) := by
        have haux : ∀ (k : ℕ) [NeZero k] (hk : k = m + 1) (f' : Fin k → α),
            (monomialMatrix (cyclePerm k) (fun r ↦ ((w (f' r)).1 : E))).charpoly =
              Polynomial.X ^ k - Polynomial.C (∏ r : Fin k, ((w (f' r)).1 : E)) := by
          intro k _ hk f'; subst hk; exact charpoly_cycleMatrix m (fun r ↦ ((w (f' r)).1 : E))
        exact haux L hm f
      have hcard_split : L + Fintype.card β = n := by
        rw [← hcard, ← Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_fin]
      have hB₂_ih := ih (Fintype.card β) (by omega) rfl σ₂ (fun x ↦ w x.1) hB₂_pow
      rw [hcp, brauerRootSum_mul M θ (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (Matrix.charpoly_monic _).ne_zero), hB₁_cp,
        brauerRootSum_cyclePoly M L hLpos hLM hME θ hθ _ hcycle_prod, hB₂_ih]
      -- Match complex trace on `α` split as `Fin L ⊕ β`:
      rw [trace_monomialMatrix, trace_monomialMatrix, ← eSplit.sum_comp, Fintype.sum_sum_type]
      congr 1
      · by_cases h1 : L = 1
        · have haux1 : ∀ (k : ℕ) [NeZero k] (hk : k = 1) (f' : Fin k → α)
              (hstep' : ∀ r : Fin k, σ (f' r) = f' (cyclePerm k r)),
              (θ ⟨Units.mk0 (∏ r : Fin k, ((w (f' r)).1 : E)) (by
                subst hk; simp only [Fin.prod_univ_one]; exact (w _).1.ne_zero),
                by
                  subst hk
                  change Units.mk0 (∏ r : Fin 1, ((w (f' r)).1 : E)) _ ^ M = 1
                  apply Units.ext
                  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
                    Fin.prod_univ_one]
                  have hwM : ((w (f' 0)).1 : Eˣ) ^ M = 1 := (w (f' 0)).2
                  simpa using congrArg Units.val hwM⟩ : ℂ) =
              ∑ r : Fin k, if f' r = σ (f' r) then (θ (w (f' r)) : ℂ) else 0 := by
            intro k _ hk f' hstep'; subst hk
            rw [Fin.sum_univ_one]
            have hfix : f' 0 = σ (f' 0) :=
              (congrArg f' (Fin.ext (by simp [cyclePerm]))).trans (hstep' 0).symm
            rw [ite_eq_left hfix]
            congr 2; ext; simp
          rw [dite_eq_left h1]
          simp only [heSplit_inl]
          exact haux1 L h1 f hf_step
        · rw [dite_eq_right h1]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp only [heSplit_inl]
          rw [ite_eq_right]
          intro hfix
          have hcyc_fix : cyclePerm L r = r := hf_inj ((hf_step r).symm.trans hfix.symm)
          have hv := congrArg Fin.val hcyc_fix
          change (r.val + 1) % L = r.val at hv
          by_cases hlt : r.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have heq : r.val + 1 = L := by have := r.isLt; omega
            rw [heq, Nat.mod_self] at hv; omega
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [heSplit_inr]
        by_cases h : x.1 = σ x.1
        · rw [ite_eq_left (Subtype.ext (h.trans (hσ₂_val x).symm)), ite_eq_left h]
        · rw [ite_eq_right (fun hx ↦ h ((congrArg Subtype.val hx).trans (hσ₂_val x))),
            ite_eq_right h]

end MonomialBrauerTrace

/-! ### 3. Character-Invariant Mackey Descent of `GL_N(F)` Chern Classes -/

section MackeyChernDescent

/-- Underlying algebraic `Representation ℂ G (Fin N → ℂ)` of a continuous representation
`ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ`. -/
def repFromCLM {G : Type} [Group G] {N : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) : Representation ℂ G (Fin N → ℂ) where
  toFun g := (ρ g).val.toLinearMap
  map_one' := by simp
  map_mul' g h := by simp [Units.val_mul]

@[simp]
theorem repFromCLM_apply {G : Type} [Group G] {N : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (g : G) (v : Fin N → ℂ) :
    repFromCLM ρ g v = (ρ g).val v := by rfl

/-- Algebraic `Representation.Equiv` on finite-dimensional `Fin N → ℂ` upgrades to equality of
`repChernClass`. -/
theorem repChernClass_eq_of_repEquiv (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G]
    {N₁ N₂ : ℕ} {ρ₁ : G →* ((Fin N₁ → ℂ) →L[ℂ] (Fin N₁ → ℂ))ˣ}
    {ρ₂ : G →* ((Fin N₂ → ℂ) →L[ℂ] (Fin N₂ → ℂ))ˣ}
    (e : (repFromCLM ρ₁).Equiv (repFromCLM ρ₂)) (j : ℕ) :
    repChernClass ℓ G ρ₁ j = repChernClass ℓ G ρ₂ j :=
  repChernClass_eq_of_equiv ℓ G e.toLinearEquiv.toContinuousLinearEquiv
    (fun g ↦ ContinuousLinearMap.ext fun v ↦ by
      have h := e.isIntertwining' g
      exact LinearMap.congr_fun h v) j

/-- **Character-Invariance Stability Theorem**: if `P ≤ G` is a subgroup of a finite group `G`
and `ρ : P →* GL_N(ℂ)` has character agreeing on `P` with a conjugation-invariant function
`χ : G → ℂ`, then every `repChernClass ℓ P ρ j` is `G`-stable in `H^{2j}(P; ZMod ℓ)`. -/
theorem repChernClass_isStableElement_of_character_eq (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type} [Group G] [Finite G] (P : Subgroup G) {N : ℕ}
    (ρ : P →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ)
    (χ : G → ℂ) (hχ_conj : ∀ g h : G, χ (g⁻¹ * h * g) = χ h)
    (hchar : ∀ h : P, (repFromCLM ρ).character h = χ h.1) (j : ℕ) :
    groupCohomology.IsStableElement P (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (2 * j)
      (repChernClass ℓ P ρ j) := by
  refine (groupCohomology.isStableElement_iff (H := P) (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    (n := 2 * j) (ξ := repChernClass ℓ P ρ j)).mpr fun g ↦ ?_
  let H : Subgroup P := (TauCeti.mackeySubgroup g P P).subgroupOf P
  have hchar_eq : (repFromCLM (ρ.comp H.subtype)).character =
      (repFromCLM (ρ.comp (TauCeti.mackeyToH g P P))).character := by
    funext x
    change (repFromCLM ρ).character (H.subtype x) =
      (repFromCLM ρ).character (TauCeti.mackeyToH g P P x)
    rw [hchar, hchar, Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply, hχ_conj]
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq
    (repFromCLM (ρ.comp H.subtype)) (repFromCLM (ρ.comp (TauCeti.mackeyToH g P P))) hchar_eq
  have heq := repChernClass_eq_of_repEquiv ℓ H e j
  rw [repChernClass_comp ℓ H.subtype ρ j, repChernClass_comp ℓ (TauCeti.mackeyToH g P P) ρ j] at heq
  rw [groupCohomology.mackeyConjRes_def]
  have hcongr1 : groupCohomology.map (TauCeti.mackeyToH g P P)
      (Rep.mackeyConjIso P P g (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).hom (2 * j) =
      groupCohomology.map (TauCeti.mackeyToH g P P)
        (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) (2 * j) :=
    groupCohomology.map_congr rfl (by rw [Rep.mackeyConjIso_hom_hom_toLinearMap]; rfl) (2 * j)
  have hcongr2 : groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.res P.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))))) (2 * j) =
      groupCohomology.map H.subtype (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) (2 * j) :=
    groupCohomology.map_congr rfl rfl (2 * j)
  have h1 := ConcreteCategory.congr_hom hcongr1 (repChernClass ℓ P ρ j)
  have h2 := ConcreteCategory.congr_hom hcongr2 (repChernClass ℓ P ρ j)
  exact h2.trans (heq.trans h1.symm)

/-- **Mackey Descent of `GL_N(F)` Chern Classes**: given a coprime-index subgroup `P ≤ GL_N(F)`
and a representation `ρ : P →* GL_N(ℂ)` whose character agrees with a `GL_N(F)`-conjugation-
invariant class function (for instance a monomial Brauer lift over `AlgebraicClosure F`), descends
`repChernClass ℓ P ρ j` uniquely to `glChernClass ∈ H^{2j}(GL_N(F); ZMod ℓ)`. -/
def glChernClass (ℓ : ℕ) [Fact ℓ.Prime] {G : Type} [Group G] [Finite G] (P : Subgroup G)
    (hcop : Nat.Coprime P.index ℓ) {N : ℕ} (ρ : P →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ)
    (χ : G → ℂ) (hχ_conj : ∀ g h : G, χ (g⁻¹ * h * g) = χ h)
    (hchar : ∀ h : P, (repFromCLM ρ).character h = χ h.1) (j : ℕ) :
    groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (2 * j) :=
  have hu : IsUnit (P.index : ZMod ℓ) := (ZMod.isUnit_iff_coprime P.index ℓ).mpr hcop
  (groupCohomology.equivStableOfIsUnitIndex P hu (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (2 * j)).symm
    ⟨repChernClass ℓ P ρ j,
      (groupCohomology.mem_stableSubmodule_iff (H := P) (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ))
        (n := 2 * j)).mpr
        (repChernClass_isStableElement_of_character_eq ℓ P ρ χ hχ_conj hchar j)⟩

theorem res_glChernClass_eq_repChernClass (ℓ : ℕ) [Fact ℓ.Prime] {G : Type} [Group G] [Finite G]
    (P : Subgroup G) (hcop : Nat.Coprime P.index ℓ) {N : ℕ}
    (ρ : P →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ)
    (χ : G → ℂ) (hχ_conj : ∀ g h : G, χ (g⁻¹ * h * g) = χ h)
    (hchar : ∀ h : P, (repFromCLM ρ).character h = χ h.1) (j : ℕ) :
    groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) P.subtype
        (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) (2 * j)
        (glChernClass ℓ P hcop ρ χ hχ_conj hchar j) =
      repChernClass ℓ P ρ j := by
  unfold glChernClass
  have hu : IsUnit (P.index : ZMod ℓ) := (ZMod.isUnit_iff_coprime P.index ℓ).mpr hcop
  have h := congrArg Subtype.val
    ((groupCohomology.equivStableOfIsUnitIndex P hu (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
      (2 * j)).apply_symm_apply
      ⟨repChernClass ℓ P ρ j,
        (groupCohomology.mem_stableSubmodule_iff (H := P) (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ))
          (n := 2 * j)).mpr
          (repChernClass_isStableElement_of_character_eq ℓ P ρ χ hχ_conj hchar j)⟩)
  have hcongr : groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) P.subtype
      (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) (2 * j) =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) P.subtype
        (𝟙 (Rep.res P.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) (2 * j) :=
    groupCohomology.map_congr rfl rfl (2 * j)
  exact (ConcreteCategory.congr_hom hcongr _).trans
    ((groupCohomology.coe_equivStableOfIsUnitIndex_apply P hu _ _ _).symm.trans h)

theorem glChernClass_gt (ℓ : ℕ) [Fact ℓ.Prime] {G : Type} [Group G] [Finite G]
    (P : Subgroup G) (hcop : Nat.Coprime P.index ℓ) {N j : ℕ}
    (ρ : P →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ)
    (χ : G → ℂ) (hχ_conj : ∀ g h : G, χ (g⁻¹ * h * g) = χ h)
    (hchar : ∀ h : P, (repFromCLM ρ).character h = χ h.1) (hj : N < j) :
    glChernClass ℓ P hcop ρ χ hχ_conj hchar j = 0 := by
  have hu : IsUnit (P.index : ZMod ℓ) := (ZMod.isUnit_iff_coprime P.index ℓ).mpr hcop
  apply (groupCohomology.equivStableOfIsUnitIndex P hu (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    (2 * j)).injective
  apply Subtype.ext
  rw [map_zero, ZeroMemClass.coe_zero, groupCohomology.coe_equivStableOfIsUnitIndex_apply]
  have hcongr : groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) P.subtype
      (𝟙 (Rep.res P.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) (2 * j) =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) P.subtype
        (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) (2 * j) :=
    groupCohomology.map_congr rfl rfl (2 * j)
  exact (ConcreteCategory.congr_hom hcongr _).trans
    ((res_glChernClass_eq_repChernClass ℓ P hcop ρ χ hχ_conj hchar j).trans
      (repChernClass_gt ℓ P ρ hj))

/-- **Restriction of `glChernClass` to Any Diagonalizable Subgroup `A ≤ P`**: yields the exact
`AlgebraicTopology.chernClass` of the character first Chern classes on `A`! -/
theorem res_glChernClass_diagCharRep (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] (hdvd : ℓ ∣ M)
    {G : Type} [Group G] [Finite G] (P : Subgroup G) (hcop : Nat.Coprime P.index ℓ)
    {N : ℕ} (ρ : P →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ)
    (χ : G → ℂ) (hχ_conj : ∀ g h : G, χ (g⁻¹ * h * g) = χ h)
    (hchar : ∀ h : P, (repFromCLM ρ).character h = χ h.1)
    {A : Type} [Group A] [Finite A] (ι : A →* P)
    (φ : Fin N → (A →* CyclicGrp M))
    (hdiag : (repFromCLM (ρ.comp ι)).Equiv
      (repFromCLM (diagCharRep (fun i ↦ (primitiveCyclicChar M).comp (φ i))))) (j : ℕ) :
    let ψ : Fin N → (A →* ℂˣ) := fun i ↦ (primitiveCyclicChar M).comp (φ i)
    let r : Fin N → Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) A) :=
      fun i ↦ ⟨repTopChern ℓ A (Bundle.characterRep (ψ i)),
        Subalgebra.mem_center_iff.mpr fun y ↦ (repTopChern_comm ℓ A _ y).symm⟩
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (P.subtype.comp ι)
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type))
          (2 * j) (glChernClass ℓ P hcop ρ χ hχ_conj hchar j)) =
      (AlgebraicTopology.chernClass r j).val := by
  intro ψ r
  rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
    groupCohomology.cohomologyRingMap_of,
    res_glChernClass_eq_repChernClass ℓ P hcop ρ χ hχ_conj hchar j,
    groupCohomology.cohomologyRingMap_of, ← repChernClass_comp ℓ ι ρ j,
    repChernClass_eq_of_repEquiv ℓ A hdiag j]
  exact repChernClass_diagCharRep ℓ M hdvd A φ j

/-- **Matrix-to-CLM Representation Constructor**: lifts a matrix representation
`M : G →* GL (Fin N) ℂ` to `G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ`, with character equal to
`Matrix.trace (M g).1`. -/
def clmRepOfMatrix {G : Type} [Group G] {N : ℕ} (M : G →* Matrix.GeneralLinearGroup (Fin N) ℂ) :
    G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ where
  toFun g :=
    { val := (Matrix.toLin' (M g).1).toContinuousLinearMap
      inv := (Matrix.toLin' (M g)⁻¹.1).toContinuousLinearMap
      val_inv := by
        ext v : 1
        simp only [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec_mulVec]
        have h1 : (M g).1 * (M g)⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel (M g))
        rw [h1, Matrix.one_mulVec]; rfl
      inv_val := by
        ext v : 1
        simp only [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec_mulVec]
        have h1 : (M g)⁻¹.1 * (M g).1 = 1 := congrArg Units.val (inv_mul_cancel (M g))
        rw [h1, Matrix.one_mulVec]; rfl }
  map_one' := by
    apply Units.ext; ext v : 1; simp
  map_mul' g h := by
    apply Units.ext; ext v : 1
    simp only [Units.val_mul, mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap', map_mul,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec]

@[simp]
theorem clmRepOfMatrix_apply {G : Type} [Group G] {N : ℕ}
    (M : G →* Matrix.GeneralLinearGroup (Fin N) ℂ) (g : G) (v : Fin N → ℂ) :
    (clmRepOfMatrix M g).val v = (M g).1.mulVec v := by rfl

theorem character_clmRepOfMatrix {G : Type} [Group G] {N : ℕ}
    (M : G →* Matrix.GeneralLinearGroup (Fin N) ℂ) (g : G) :
    (repFromCLM (clmRepOfMatrix M)).character g = Matrix.trace (M g).1 := by
  unfold Representation.character repFromCLM clmRepOfMatrix
  change LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' (M g).1) = Matrix.trace (M g).1
  exact Matrix.trace_toLin'_eq (M g).1

/-- **Monomial Brauer-Lift Class Function on `GL_N(F)`**:
`g ↦ brauerRootSum M θ (g.1.map ι).charpoly` is invariant under `GL_N(F)`-conjugation! -/
def glBrauerClassFn {F : Type} [Field F] (N M : ℕ)
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ) :
    Matrix.GeneralLinearGroup (Fin N) F → ℂ :=
  fun g ↦ brauerRootSum M θ (g.1.map (algebraMap F (AlgebraicClosure F))).charpoly

private lemma charpoly_units_conj_left {E : Type*} [CommRing E] {N : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin N) E) (M : Matrix (Fin N) (Fin N) E) :
    (U⁻¹.1 * M * U.1).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have h1 : U.1 * U⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel U)
  rw [h1, Matrix.one_mul]

private lemma charpoly_units_conj_right {E : Type*} [CommRing E] {N : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin N) E) (M : Matrix (Fin N) (Fin N) E) :
    (U.1 * M * U⁻¹.1).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have h1 : U⁻¹.1 * U.1 = 1 := congrArg Units.val (inv_mul_cancel U)
  rw [h1, Matrix.one_mul]

theorem glBrauerClassFn_conj {F : Type} [Field F] (N M : ℕ)
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ)
    (g h : Matrix.GeneralLinearGroup (Fin N) F) :
    glBrauerClassFn N M θ (g⁻¹ * h * g) = glBrauerClassFn N M θ h := by
  unfold glBrauerClassFn
  let ι := algebraMap F (AlgebraicClosure F)
  let gE : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F) :=
    Matrix.GeneralLinearGroup.map ι g
  have hmap : ((g⁻¹ * h * g).1).map ι = gE⁻¹.1 * (h.1.map ι) * gE.1 := by
    have hinv : (g⁻¹.1).map ι = gE⁻¹.1 := by
      change (Matrix.GeneralLinearGroup.map ι g⁻¹).1 = gE⁻¹.1
      rw [map_inv]
    simp only [Units.val_mul, Matrix.map_mul, hinv]
    rfl
  rw [hmap, charpoly_units_conj_left gE]

/-- **Monomial Brauer-Lift Character Match**: if a subgroup `P ≤ GL_N(F)` has a complex matrix
representation `ρM : P →* GL_N(ℂ)` such that every `h ∈ P` is conjugate over `AlgebraicClosure F`
to `monomialMatrix (σ h) (w h)` while `ρM h` is conjugate over `ℂ` to
`monomialMatrix (σ h) (θ ∘ w h)`, then `(repFromCLM (clmRepOfMatrix ρM)).character h =
glBrauerClassFn N M θ h.1`! -/
theorem character_eq_glBrauerClassFn_of_monomial {F : Type} [Field F]
    {N M : ℕ} (hME : (M : AlgebraicClosure F) ≠ 0)
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ) (hθ : Function.Injective θ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (ρM : P →* Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hmon : ∀ h : P, ∃ (σ : Equiv.Perm (Fin N))
        (w : Fin N → rootsOfUnitySubgroup (AlgebraicClosure F) M)
        (SE : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))
        (SC : Matrix.GeneralLinearGroup (Fin N) ℂ),
        SE.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * SE⁻¹.1 =
          monomialMatrix σ (fun j ↦ ((w j).1 : AlgebraicClosure F)) ∧
        SC.1 * (ρM h).1 * SC⁻¹.1 = monomialMatrix σ (fun j ↦ (θ (w j) : ℂ)) ∧
        (monomialMatrix σ (fun j ↦ ((w j).1 : AlgebraicClosure F))) ^ M = 1)
    (h : P) :
    (repFromCLM (clmRepOfMatrix ρM)).character h = glBrauerClassFn N M θ h.1 := by
  rcases hmon h with ⟨σ, w, SE, SC, hE, hC, hpow⟩
  rw [character_clmRepOfMatrix]
  unfold glBrauerClassFn
  have hcpE : (h.1.1.map (algebraMap F (AlgebraicClosure F))).charpoly =
      (monomialMatrix σ (fun j ↦ ((w j).1 : AlgebraicClosure F))).charpoly := by
    rw [← hE, charpoly_units_conj_right SE]
  have htrC : Matrix.trace (ρM h).1 = Matrix.trace (monomialMatrix σ (fun j ↦ (θ (w j) : ℂ))) := by
    have hinv : SC⁻¹.1 * SC.1 = 1 := congrArg Units.val (inv_mul_cancel SC)
    rw [← hC, Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
  rw [hcpE, htrC]
  exact (brauerRootSum_charpoly_monomialMatrix M hME θ hθ (Fintype.card_fin N) σ w hpow).symm

end MackeyChernDescent

end PaperLib.Algebra.KTheory.QuillenFiniteField
