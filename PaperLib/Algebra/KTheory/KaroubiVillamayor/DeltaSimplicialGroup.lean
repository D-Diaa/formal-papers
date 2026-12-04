/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Hom.Basic
public import PaperLib.Algebra.KTheory.DedekindHomologyStability
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Algebraic Simplex Rings, Simplicial Stable Linear Groups, and Higher Algebraic K-Groups

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258) and D. Quillen
(*Higher Algebraic K-Theory: I*, Lecture Notes in Math. **341**, Springer, 1973), this module
constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the contravariant algebraic simplex ring functor, the simplicial stable general linear group,
classical Karoubi–Villamayor–Quillen higher algebraic K-groups, and integral arithmetic general
linear group homology:

1. **Contravariant Algebraic Simplex Rings (`baryHom`)**:
   `baryHom`, `baryHom_C`, `baryHom_gen`, `baryHom_id`, and `baryHom_comp`.
2. **Simplicial Stable General Linear Group and Higher Algebraic K-Groups**:
   `cofaceOrder`, `codegenOrder`, `stableMap`, `stableMap_of`, `stableMap_id`, `stableMap_comp`,
   `deltaGroup`, `AlgebraicK`, and `instAlgebraicGroup`.
3. **Arithmetic General Linear Group Homology (`ArithHomology`)**:
   `ArithHomology`, `instArithGroup`, `instArithMod`, and `ground_delta_simplicial`.
-/

public noncomputable section

open CategoryTheory IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup

universe u

/-! ### 1. Contravariant Algebraic Simplex Rings (`baryHom`) -/

/-- Contravariant algebraic simplex ring homomorphism
`θ* : R[X_0, ..., X_{q-1}] → R[X_0, ..., X_{p-1}]` induced in cumulative barycentric coordinates by
any monotone map `θ : Fin (p + 1) →o Fin (q + 1)` (`\label{def:kv-dsg-bary}`). -/
@[expose] def baryHom (R : Type u) [CommRing R] {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (q + 1)) :
    MvPolynomial (Fin q) R →+* MvPolynomial (Fin p) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun b : Fin q ↦
    (if b.val < (θ 0).val then 1 else 0) +
      ∑ c : Fin p,
        if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
          MvPolynomial.X c
        else
          0

/-- Evaluation of `baryHom R θ` on a scalar `MvPolynomial.C r` (`\label{def:kv-dsg-bary}`). -/
@[simp]
theorem baryHom_C (R : Type u) [CommRing R] {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (q + 1)) (r : R) :
    baryHom R θ (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold baryHom
  exact MvPolynomial.eval₂Hom_C MvPolynomial.C _ r

/-- Evaluation of `baryHom R θ` on a generator `MvPolynomial.X b` (`\label{def:kv-dsg-bary}`). -/
@[simp]
theorem baryHom_gen (R : Type u) [CommRing R] {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (q + 1)) (b : Fin q) :
    baryHom R θ (MvPolynomial.X b) =
      (if b.val < (θ 0).val then 1 else 0) +
        ∑ c : Fin p,
          if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
            MvPolynomial.X c
          else
            0 := by
  unfold baryHom
  exact MvPolynomial.eval₂Hom_X' MvPolynomial.C _ b

private theorem exists_monotone_slot {q r : ℕ} (θ : Fin (q + 1) →o Fin (r + 1))
    {b : Fin r} (hlow : (θ 0).val ≤ b.val) (hhigh : b.val < (θ (Fin.last q)).val) :
    ∃ c : Fin q, (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val := by
  have hstep : ∀ k : ℕ, (hk : k ≤ q) → (θ ⟨k, Nat.lt_succ_of_le hk⟩).val ≤ b.val ∨
      ∃ c : Fin q, (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inl hlow
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with hle | hex
      · by_cases hlt : b.val < (θ ⟨m + 1, Nat.lt_succ_of_le hm⟩).val
        · exact Or.inr ⟨⟨m, hm⟩, hle, hlt⟩
        · exact Or.inl (le_of_not_gt hlt)
      · exact Or.inr hex
  rcases hstep q le_rfl with hlast | hex
  · exact absurd hhigh (not_lt_of_ge hlast)
  · exact hex

/-- Identity functoriality of `baryHom` (`\label{thm:kv-dsg-bary-functor}`). -/
@[simp]
theorem baryHom_id (R : Type u) [CommRing R] (p : ℕ) :
    baryHom R (OrderHom.id : Fin (p + 1) →o Fin (p + 1)) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · ext r
    unfold baryHom
    simp
  · intro b
    rw [baryHom_gen, RingHom.id_apply]
    change (if b.val < (0 : Fin (p + 1)).val then (1 : MvPolynomial (Fin p) R) else 0) +
      (∑ c : Fin p,
        if c.castSucc.val ≤ b.val ∧ b.val < c.succ.val then
          MvPolynomial.X c
        else 0) = MvPolynomial.X b
    have hnot : ¬ (b.val < 0) := Nat.not_lt_zero b.val
    simp only [Fin.val_zero, hnot, ite_false, zero_add, Fin.val_castSucc, Fin.val_succ]
    rw [Finset.sum_eq_single b]
    · have hcond : b.val ≤ b.val ∧ b.val < b.val + 1 := ⟨le_rfl, Nat.lt_succ_self b.val⟩
      simp only [hcond, and_self, ite_true]
    · intro c _ hne
      have hne_val : c.val ≠ b.val := Fin.val_ne_of_ne hne
      have hfalse : ¬ (c.val ≤ b.val ∧ b.val < c.val + 1) := by omega
      simp only [hfalse, ite_false]
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem

/-- Contravariant composition law `(baryHom R φ).comp (baryHom R θ) = baryHom R (θ.comp φ)`
(`\label{thm:kv-dsg-bary-functor}`). -/
theorem baryHom_comp (R : Type u) [CommRing R] {p q r : ℕ}
    (φ : Fin (p + 1) →o Fin (q + 1)) (θ : Fin (q + 1) →o Fin (r + 1)) :
    (baryHom R φ).comp (baryHom R θ) = baryHom R (θ.comp φ) := by
  apply MvPolynomial.ringHom_ext'
  · ext a
    unfold baryHom
    simp
  · intro b
    rw [RingHom.comp_apply, baryHom_gen, baryHom_gen]
    change (baryHom R φ)
        ((if b.val < (θ 0).val then 1 else 0) +
          ∑ c : Fin q,
            if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
              MvPolynomial.X c
            else 0) =
      (if b.val < (θ (φ 0)).val then 1 else 0) +
        ∑ d : Fin p,
          if (θ (φ d.castSucc)).val ≤ b.val ∧ b.val < (θ (φ d.succ)).val then
            MvPolynomial.X d
          else 0
    by_cases hlt₀ : b.val < (θ 0).val
    · have hcomp₀ : b.val < (θ (φ 0)).val :=
        lt_of_lt_of_le hlt₀ (θ.monotone (Fin.zero_le (φ 0)))
      have hsum_θ : (∑ c : Fin q,
          if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
            MvPolynomial.X (R := R) c
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hle₀ : (θ 0).val ≤ (θ c.castSucc).val := θ.monotone (Fin.zero_le _)
        have hfalse : ¬ ((θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val) := by omega
        simp only [hfalse, ite_false]
      have hsum_c : (∑ d : Fin p,
          if (θ (φ d.castSucc)).val ≤ b.val ∧ b.val < (θ (φ d.succ)).val then
            MvPolynomial.X (R := R) d
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have hle₀ : (θ 0).val ≤ (θ (φ d.castSucc)).val := θ.monotone (Fin.zero_le _)
        have hfalse : ¬ ((θ (φ d.castSucc)).val ≤ b.val ∧ b.val < (θ (φ d.succ)).val) := by
          omega
        simp only [hfalse, ite_false]
      simp only [hlt₀, hcomp₀, ite_true, hsum_θ, hsum_c, add_zero, map_one]
    · by_cases hge_last : (θ (Fin.last q)).val ≤ b.val
      · have hnot_comp₀ : ¬ (b.val < (θ (φ 0)).val) := by
          have h0 : (θ (φ 0)).val ≤ (θ (Fin.last q)).val := θ.monotone (Fin.le_last _)
          omega
        have hsum_θ : (∑ c : Fin q,
            if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
              MvPolynomial.X (R := R) c
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hle_l : (θ c.succ).val ≤ (θ (Fin.last q)).val := θ.monotone (Fin.le_last _)
          have hfalse : ¬ ((θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val) := by omega
          simp only [hfalse, ite_false]
        have hsum_c : (∑ d : Fin p,
            if (θ (φ d.castSucc)).val ≤ b.val ∧ b.val < (θ (φ d.succ)).val then
              MvPolynomial.X (R := R) d
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hle_l : (θ (φ d.succ)).val ≤ (θ (Fin.last q)).val := θ.monotone (Fin.le_last _)
          have hfalse : ¬ ((θ (φ d.castSucc)).val ≤ b.val ∧ b.val < (θ (φ d.succ)).val) := by
            omega
          simp only [hfalse, ite_false]
        simp only [hlt₀, hnot_comp₀, ite_false, hsum_θ, hsum_c, add_zero, map_zero]
      · obtain ⟨c₀, hc₀_low, hc₀_high⟩ :=
          exists_monotone_slot θ (le_of_not_gt hlt₀) (lt_of_not_ge hge_last)
        have hiff_le : ∀ v : Fin (q + 1), (θ v).val ≤ b.val ↔ v.val ≤ c₀.val := by
          intro v
          constructor
          · intro hv
            by_contra hgt
            have hsucc_le : c₀.succ ≤ v := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
            have hθ_le : (θ c₀.succ).val ≤ (θ v).val := θ.monotone hsucc_le
            omega
          · intro hv
            have hv_le : v ≤ c₀.castSucc := hv
            exact le_trans (θ.monotone hv_le) hc₀_low
        have hiff_lt : ∀ v : Fin (q + 1), b.val < (θ v).val ↔ c₀.val < v.val := by
          intro v
          have h := hiff_le v
          omega
        have hsum_θ : (∑ c : Fin q,
            if (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val then
              MvPolynomial.X (R := R) c
            else 0) = MvPolynomial.X c₀ := by
          rw [Finset.sum_eq_single c₀]
          · simp only [hc₀_low, hc₀_high, and_self, ite_true]
          · intro c _ hne
            have hne_val : c.val ≠ c₀.val := Fin.val_ne_of_ne hne
            have h1 := hiff_le c.castSucc
            have h2 := hiff_lt c.succ
            have hfalse : ¬ ((θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val) := by
              intro hboth
              have ha : c.val ≤ c₀.val := h1.mp hboth.1
              have hb : c₀.val < c.val + 1 := h2.mp hboth.2
              omega
            simp only [hfalse, ite_false]
          · intro hmem
            exact absurd (Finset.mem_univ c₀) hmem
        have hfirst : (if b.val < (θ 0).val then (1 : MvPolynomial (Fin q) R) else 0) = 0 := by
          simp only [hlt₀, ite_false]
        rw [hfirst, zero_add, hsum_θ, baryHom_gen]
        simp only [hiff_lt, hiff_le]

/-! ### 2. Simplicial `GL_∞(Δ^•(R))` and Classical Higher Algebraic K-Groups -/

/-- Value formula for `Fin.succAbove` (`\label{def:kv-dsg-karoubi}`). -/
theorem succAbove_val {n : ℕ} (p : Fin (n + 1)) (y : Fin n) :
    (p.succAbove y).val = if y.val < p.val then y.val else y.val + 1 := by
  rcases lt_or_ge y.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt p y h, Fin.val_castSucc]
    have hlt : y.val < p.val := h
    simp only [hlt, ite_true]
  · rw [Fin.succAbove_of_le_castSucc p y h, Fin.val_succ]
    have hnot : ¬ (y.val < p.val) := not_lt_of_ge (show p.val ≤ y.val from h)
    simp only [hnot, ite_false]

/-- Value formula for `Fin.predAbove` (`\label{def:kv-dsg-karoubi}`). -/
theorem predAbove_val {n : ℕ} (p : Fin n) (x : Fin (n + 1)) :
    (p.predAbove x).val = if x.val ≤ p.val then x.val else x.val - 1 := by
  rcases le_or_gt x p.castSucc with h | h
  · rw [Fin.predAbove_of_le_castSucc p x h, Fin.coe_castPred]
    have hle : x.val ≤ p.val := h
    simp only [hle, ite_true]
  · have hx0 : x ≠ 0 := Fin.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
    rw [Fin.predAbove_of_castSucc_lt p x h, Fin.val_pred x hx0]
    have hnot : ¬ (x.val ≤ p.val) := not_le_of_gt (show p.val < x.val from h)
    simp only [hnot, ite_false]

/-- Strictly monotone `j`-th coface inclusion `Fin (k + 1) →o Fin (k + 2)` skipping `j`
(`\label{def:kv-dsg-karoubi}`). -/
@[expose] def cofaceOrder (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) →o Fin (k + 2) where
  toFun := j.succAbove
  monotone' a b hab := by
    change (j.succAbove a).val ≤ (j.succAbove b).val
    rw [succAbove_val, succAbove_val]
    have hle : a.val ≤ b.val := hab
    split_ifs
    all_goals omega

/-- Monotone `j`-th codegeneracy projection `Fin (k + 2) →o Fin (k + 1)` collapsing `j` and `j + 1`
(`\label{def:kv-dsg-karoubi}`). -/
@[expose] def codegenOrder (k : ℕ) (j : Fin (k + 1)) : Fin (k + 2) →o Fin (k + 1) where
  toFun := j.predAbove
  monotone' a b hab := by
    change (j.predAbove a).val ≤ (j.predAbove b).val
    rw [predAbove_val, predAbove_val]
    have hle : a.val ≤ b.val := hab
    split_ifs
    all_goals omega

/-- Lower cosimplicial identity `(codegenOrder k j).comp (cofaceOrder k j.castSucc) = id`
(`\label{def:kv-dsg-karoubi}`). -/
theorem codegen_coface_cast (k : ℕ) (j : Fin (k + 1)) :
    (codegenOrder k j).comp (cofaceOrder k j.castSucc) = OrderHom.id := by
  ext x
  change (j.predAbove (j.castSucc.succAbove x)).val = x.val
  rw [predAbove_val, succAbove_val, Fin.val_castSucc]
  split_ifs
  all_goals omega

/-- Upper cosimplicial identity `(codegenOrder k j).comp (cofaceOrder k j.succ) = id`
(`\label{def:kv-dsg-karoubi}`). -/
theorem codegen_coface_succ (k : ℕ) (j : Fin (k + 1)) :
    (codegenOrder k j).comp (cofaceOrder k j.succ) = OrderHom.id := by
  ext x
  change (j.predAbove (j.succ.succAbove x)).val = x.val
  rw [predAbove_val, succAbove_val, Fin.val_succ]
  split_ifs
  all_goals omega

/-- Below-diagonal cosimplicial identity for `i ≤ j` (`\label{def:kv-dsg-karoubi}`). -/
theorem codegen_coface_lt (k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1))
    (hij : i.val ≤ j.val) :
    (codegenOrder (k + 1) j.succ).comp (cofaceOrder (k + 1) i.castSucc) =
      (cofaceOrder k i).comp (codegenOrder k j) := by
  ext x
  change (j.succ.predAbove (i.castSucc.succAbove x)).val =
    (i.succAbove (j.predAbove x)).val
  rw [predAbove_val, succAbove_val, succAbove_val, predAbove_val,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs
  all_goals omega

/-- Above-diagonal cosimplicial identity for `j < i` (`\label{def:kv-dsg-karoubi}`). -/
theorem codegen_coface_gt (k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1))
    (hij : j.val < i.val) :
    (codegenOrder (k + 1) j.castSucc).comp (cofaceOrder (k + 1) i.succ) =
      (cofaceOrder k i).comp (codegenOrder k j) := by
  ext x
  change (j.castSucc.predAbove (i.succ.succAbove x)).val =
    (i.succAbove (j.predAbove x)).val
  rw [predAbove_val, succAbove_val, succAbove_val, predAbove_val,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs
  all_goals omega

/-- Functorial group homomorphism `StableGeneralLinearGroup A →* StableGeneralLinearGroup B`
induced by a ring homomorphism `φ : A →+* B` (`\label{def:kv-dsg-karoubi}`). -/
@[expose] def stableMap {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    TauCeti.StableGeneralLinearGroup A →* TauCeti.StableGeneralLinearGroup B :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of B n).comp
      (Units.map (φ.mapMatrix (m := Fin n)).toMonoidHom))
    fun m n h u ↦ by
      simp only [MonoidHom.comp_apply, ← TauCeti.stabilizeGL_map,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

/-- Evaluation of `stableMap φ` on a finite-rank representative (`\label{def:kv-dsg-karoubi}`). -/
@[simp]
theorem stableMap_of {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ)
    (u : Matrix.GeneralLinearGroup (Fin n) A) :
    stableMap φ (TauCeti.StableGeneralLinearGroup.of A n u) =
      TauCeti.StableGeneralLinearGroup.of B n
        (Units.map (φ.mapMatrix (m := Fin n)).toMonoidHom u) := by
  unfold stableMap
  rw [TauCeti.StableGeneralLinearGroup.lift_of]
  rfl

/-- Identity functoriality of `stableMap` (`\label{def:kv-dsg-karoubi}`). -/
@[simp]
theorem stableMap_id (A : Type u) [Ring A] :
    stableMap (RingHom.id A) = MonoidHom.id (TauCeti.StableGeneralLinearGroup A) := by
  refine TauCeti.StableGeneralLinearGroup.hom_ext fun n ↦ MonoidHom.ext fun u ↦ ?_
  dsimp only [stableMap, MonoidHom.comp_apply, MonoidHom.id_apply]
  rw [TauCeti.StableGeneralLinearGroup.lift_of]
  simp

/-- Composition functoriality of `stableMap` (`\label{def:kv-dsg-karoubi}`). -/
theorem stableMap_comp {A B C : Type u} [Ring A] [Ring B] [Ring C]
    (ψ : B →+* C) (φ : A →+* B) :
    (stableMap ψ).comp (stableMap φ) = stableMap (ψ.comp φ) := by
  refine TauCeti.StableGeneralLinearGroup.hom_ext fun n ↦ MonoidHom.ext fun u ↦ ?_
  dsimp only [stableMap, MonoidHom.comp_apply]
  rw [TauCeti.StableGeneralLinearGroup.lift_of]
  dsimp only [MonoidHom.comp_apply]
  rw [TauCeti.StableGeneralLinearGroup.lift_of, TauCeti.StableGeneralLinearGroup.lift_of]
  dsimp only [MonoidHom.comp_apply]
  refine congrArg _ (Units.ext ?_)
  simp [Matrix.map_map]

/-- Simplicial stable general linear group `k ↦ GL_∞(Δ^k(R))` over the algebraic simplex
polynomial tower `MvPolynomial (Fin k) R` (`\label{def:kv-dsg-karoubi}`). -/
@[expose] def deltaGroup (R : Type u) [CommRing R] : SimplicialGroup.{u} where
  obj k := TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin k) R)
  face k j := stableMap (baryHom R (cofaceOrder k j))
  degen k j := stableMap (baryHom R (codegenOrder k j))
  face_castSucc k j x := by
    have h := DFunLike.congr_fun
      (stableMap_comp (baryHom R (cofaceOrder k j.castSucc))
        (baryHom R (codegenOrder k j))) x
    dsimp only [MonoidHom.comp_apply] at h
    rw [h, baryHom_comp, codegen_coface_cast, baryHom_id, stableMap_id]
    rfl
  face_succ k j x := by
    have h := DFunLike.congr_fun
      (stableMap_comp (baryHom R (cofaceOrder k j.succ))
        (baryHom R (codegenOrder k j))) x
    dsimp only [MonoidHom.comp_apply] at h
    rw [h, baryHom_comp, codegen_coface_succ, baryHom_id, stableMap_id]
    rfl
  face_lt_degen k i j x hij := by
    have h₁ := DFunLike.congr_fun
      (stableMap_comp (baryHom R (cofaceOrder (k + 1) i.castSucc))
        (baryHom R (codegenOrder (k + 1) j.succ))) x
    have h₂ := DFunLike.congr_fun
      (stableMap_comp (baryHom R (codegenOrder k j))
        (baryHom R (cofaceOrder k i))) x
    dsimp only [MonoidHom.comp_apply] at h₁ h₂
    rw [h₁, h₂, baryHom_comp, baryHom_comp, codegen_coface_lt k i j hij]
  face_gt_degen k i j x hij := by
    have h₁ := DFunLike.congr_fun
      (stableMap_comp (baryHom R (cofaceOrder (k + 1) i.succ))
        (baryHom R (codegenOrder (k + 1) j.castSucc))) x
    have h₂ := DFunLike.congr_fun
      (stableMap_comp (baryHom R (codegenOrder k j))
        (baryHom R (cofaceOrder k i))) x
    dsimp only [MonoidHom.comp_apply] at h₁ h₂
    rw [h₁, h₂, baryHom_comp, baryHom_comp, codegen_coface_gt k i j hij]

/-- Classical Karoubi–Villamayor–Quillen higher algebraic K-group
`K_m(R) = π_{m-1}(GL_∞(Δ^•(R)), 1)` for `2 ≤ m` (paired with `PUnit` in degrees `< 2`), canonically
isomorphic to Quillen's `K_m(R)` over regular Noetherian Dedekind rings
(`\label{def:kv-dsg-karoubi}`). -/
@[expose] def AlgebraicK (R : Type u) [CommRing R] : ℕ → Type u
  | 0 => PUnit
  | 1 => PUnit
  | n + 2 => mooreHomotopy (deltaGroup R) n

/-- Canonical `AddCommGroup` structure on `AlgebraicK R m` (`\label{def:kv-dsg-karoubi}`). -/
instance instAlgebraicGroup (R : Type u) [CommRing R] :
    ∀ m : ℕ, AddCommGroup (AlgebraicK R m)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | n + 2 => instMooreGroup (deltaGroup R) n

/-! ### 3. Arithmetic `GL_N(𝓞 F₀)` Group Homology -/

/-- Integral group homology `H_q(GL_N(𝓞 F₀), ℤ)` of the arithmetic general linear group over
`𝓞 F₀` (`\label{def:kv-dsg-homology}`). -/
@[expose] def ArithHomology (F₀ : Type) [Field F₀] (N q : ℕ) : Type :=
  (groupHomology (trivialGLRep ℤ N (𝓞 F₀) ℤ) q : Type)

/-- Canonical `AddCommGroup` structure on `ArithHomology F₀ N q`
(`\label{def:kv-dsg-homology}`). -/
instance instArithGroup (F₀ : Type) [Field F₀] (N q : ℕ) :
    AddCommGroup (ArithHomology F₀ N q) :=
  inferInstanceAs (AddCommGroup (groupHomology (trivialGLRep ℤ N (𝓞 F₀) ℤ) q : Type))

/-- Canonical `Module ℤ` structure on `ArithHomology F₀ N q` (`\label{def:kv-dsg-homology}`). -/
instance instArithMod (F₀ : Type) [Field F₀] (N q : ℕ) :
    Module ℤ (ArithHomology F₀ N q) :=
  inferInstanceAs (Module ℤ (groupHomology (trivialGLRep ℤ N (𝓞 F₀) ℤ) q : Type))

/-- Ground producer theorem exercising `baryHom`, `cofaceOrder`, `codegenOrder`, `stableMap`,
`deltaGroup`, `AlgebraicK`, and `ArithHomology` over `ℤ` and `ℚ`
(`\label{prop:kv-dsg-ground}`). -/
theorem ground_delta_simplicial :
    baryHom ℤ (OrderHom.id : Fin 2 →o Fin 2) (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      (codegenOrder 0 0).comp (cofaceOrder 0 0) = OrderHom.id ∧
      stableMap (RingHom.id ℤ) 1 = 1 ∧
      (deltaGroup ℤ).face 0 0 1 = 1 ∧
      (0 : AlgebraicK (𝓞 ℚ) 4) + 0 = 0 ∧
      (0 : ArithHomology ℚ 3 2) + 0 = 0 := by
  refine ⟨?_, codegen_coface_cast 0 0, map_one _, map_one _, add_zero _, add_zero _⟩
  rw [baryHom_id]
  rfl

end PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
