module

public import PaperLib.Algebra.KTheory.KubotaCocycle
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.TitsSystem.Bruhat.Uniqueness
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# Signed Tits–Bruhat Normal Forms and Monomial Cocycles

Given a field `F`, a commutative group `A`, and a Steinberg symbol `s : Fˣ → Fˣ → A`, this module
develops the arbitrary-rank matrix normal forms and monomial cocycle identities underlying
Matsumoto's central Bruhat extension on `GL (Fin m) F` (Matsumoto 1969 and Milnor 1971, Section 12):

* Signed Tits Weyl matrices `Algebra.KTheory.titsWeyl`, their left and right multiplication laws
  under adjacent transpositions, column-sign invariance on adjacent-rootpreserving permutations,
  and existence and uniqueness of the normalized Tits–Bruhat decomposition
  `M = j * titsWeyl F m w * diagGL d * u` in `GL (Fin m) F` when `Nontrivial Fˣ`.
* Closed-form torus and Weyl-torus cocycles `Algebra.KTheory.torusCocycle` and
  `Algebra.KTheory.weylTorusCocycle`, proving the torus 2-cocycle law, adjacent-reflection step
  identities, crossed bimultiplicativity, rank-one coroot cancellation, stabilization invariance,
  and nontriviality over `ℝ` via `TauCeti.hilbertSymbol`.

## Main declarations

* `Algebra.KTheory.titsSign`, `Algebra.KTheory.titsWeyl`, `Algebra.KTheory.pairUnits`,
  `Algebra.KTheory.titsWeyl_swap_eq_transvectionWeylElement`,
  `Algebra.KTheory.titsWeyl_swap_mul_of_lt`, `Algebra.KTheory.titsWeyl_swap_mul_of_gt`,
  `Algebra.KTheory.titsWeyl_mul_swap_of_lt`, `Algebra.KTheory.titsWeyl_mul_swap_of_gt`,
  `Algebra.KTheory.titsSign_eq_of_apply_adj`, `Algebra.KTheory.titsWeyl_conj_diagGL`,
  `Algebra.KTheory.titsWeyl_inv_conj_diagGL`, `Algebra.KTheory.titsWeyl_conj_transvectionUnit`,
  `Algebra.KTheory.titsWeyl_inv_conj_transvectionUnit`,
  `Algebra.KTheory.upperUnitriangular_mul_adj_apply`,
  `Algebra.KTheory.conj_titsWeyl_swap_mem_upperUnitriangular`: signed Tits Weyl representatives,
  root-conjugation formulas, and adjacent unipotent factorization.
* `Algebra.KTheory.exists_titsBruhat`, `Algebra.KTheory.bruhatPerm`, `Algebra.KTheory.bruhatDiag`,
  `Algebra.KTheory.bruhatLeftUnip`, `Algebra.KTheory.bruhatRightUnip`,
  `Algebra.KTheory.bruhat_spec`, `Algebra.KTheory.bruhat_unique`,
  `Algebra.KTheory.titsWeyl_swap_mul_transvectionUnit_eq`,
  `Algebra.KTheory.transvectionUnit_mul_titsWeyl_swap_eq`: unique normalized Tits–Bruhat
  coordinates and rank-one cell transitions on `GL (Fin m) F`.
* `Algebra.KTheory.torusCocycle`, `Algebra.KTheory.weylTorusCocycle`,
  `Algebra.KTheory.torusCocycle_cocycle`, `Algebra.KTheory.torusCocycle_mul_weylTorusCocycle`,
  `Algebra.KTheory.weylTorusCocycle_pairUnits_eq_one`, `Algebra.KTheory.torusCocycle_snoc_one`,
  `Algebra.KTheory.weylTorusCocycle_extend_snoc_one`,
  `Algebra.KTheory.torusCocycle_hilbert_neg_one`: monomial torus 2-cocycle and Weyl-torus cocycle.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace PaperLib.Algebra.KTheory

/-! ## Signed Tits Weyl matrices and unique normalized Tits–Bruhat decomposition -/

section TitsWeyl

/-- Column sign vector `ε_w(j) = (-1)^{#{i > j | w i < w j}}` in `Rˣ` for `w ∈ Perm (Fin m)`. -/
@[expose]
def titsSign (R : Type*) [Ring R] (m : ℕ) (w : Equiv.Perm (Fin m)) (j : Fin m) : Rˣ :=
  (-1 : Rˣ) ^ ((Finset.univ.filter fun i : Fin m ↦ j < i ∧ w i < w j).card)

/-- Signed Tits Weyl matrix `n(w) = permutationGL w * diagGL (titsSign R m w)` in `GL (Fin m) R`. -/
@[expose]
def titsWeyl (R : Type*) [CommRing R] (m : ℕ) (w : Equiv.Perm (Fin m)) :
    Matrix.GeneralLinearGroup (Fin m) R :=
  TauCeti.permutationGL w * TauCeti.diagGL (titsSign R m w)

/-- Definitional unfolding of `titsWeyl`. -/
theorem titsWeyl_def (R : Type*) [CommRing R] (m : ℕ) (w : Equiv.Perm (Fin m)) :
    titsWeyl R m w = TauCeti.permutationGL w * TauCeti.diagGL (titsSign R m w) := by
  rfl

/-- Unit vector on `Fin m` equal to `u` at `k`, `v` at `k'` (when `k' ≠ k`), and `1` elsewhere. -/
@[expose]
def pairUnits {R : Type*} [Monoid R] {m : ℕ} (k k' : Fin m) (u v : Rˣ) (i : Fin m) : Rˣ :=
  if i = k then u else if i = k' then v else 1

/-- Definitional unfolding of `pairUnits`. -/
theorem pairUnits_def {R : Type*} [Monoid R] {m : ℕ} (k k' : Fin m) (u v : Rˣ) :
    pairUnits k k' u v = fun i ↦ if i = k then u else if i = k' then v else 1 := by
  rfl

@[simp]
theorem titsSign_one (R : Type*) [Ring R] (m : ℕ) : titsSign R m 1 = 1 := by
  funext j
  rw [titsSign, Pi.one_apply]
  have h0 : ((Finset.univ : Finset (Fin m)).filter fun i ↦
      j < i ∧ (1 : Equiv.Perm (Fin m)) i < (1 : Equiv.Perm (Fin m)) j).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ lt_asymm h.1 h.2)
  rw [h0, pow_zero]

@[simp]
theorem titsWeyl_one (R : Type*) [CommRing R] (m : ℕ) : titsWeyl R m 1 = 1 := by
  simp [titsWeyl]

theorem adj_swap_lt_iff {m : ℕ} {k k' x y : Fin m} (hkk' : k.val + 1 = k'.val)
    (hne1 : ¬(x = k ∧ y = k')) (hne2 : ¬(x = k' ∧ y = k)) :
    Equiv.swap k k' x < Equiv.swap k k' y ↔ x < y := by
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hne1 hne2 ⊢
  split_ifs
  all_goals omega

theorem titsSign_adj_swap (R : Type*) [Ring R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) :
    titsSign R m (Equiv.swap k k') = pairUnits k k' (-1) 1 := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  funext j
  by_cases hjk : j = k
  · subst hjk
    have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦
        j < i ∧ Equiv.swap j k' i < Equiv.swap j k' j) = {k'} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hji, hsw⟩ ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hik'
        have hgt : k' < i := Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hji
          have := Fin.val_ne_of_ne hik'
          omega)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hji.ne' hik'] at hsw
        exact lt_asymm hgt hsw
      · subst hi
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact ⟨hklt, hklt⟩
    rw [titsSign, hset, Finset.card_singleton, pow_one]
    simp [pairUnits]
  · have h0 : ((Finset.univ : Finset (Fin m)).filter fun i ↦
        j < i ∧ Equiv.swap k k' i < Equiv.swap k k' j).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨hji, hsw⟩ ↦ by
        have h1 : ¬(i = k ∧ j = k') := by
          rintro ⟨rfl, rfl⟩
          exact lt_asymm hklt hji
        exact lt_asymm hji ((adj_swap_lt_iff hkk' h1 (fun h ↦ hjk h.2)).mp hsw))
    rw [titsSign, h0, pow_zero]
    simp [pairUnits, hjk]

private lemma coe_titsWeyl_swap_apply (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) (a b : Fin m) :
    ((titsWeyl R m (Equiv.swap k k') : Matrix.GeneralLinearGroup (Fin m) R) :
      Matrix (Fin m) (Fin m) R) a b =
      if a = k then (if b = k' then 1 else 0)
      else if a = k' then (if b = k then -1 else 0)
      else if a = b then 1 else 0 := by
  have hne : k ≠ k' := Fin.ne_of_val_ne (by omega)
  rw [titsWeyl, titsSign_adj_swap R hkk', Units.val_mul, TauCeti.permutationGL_coe,
    TauCeti.diagGL_coe, Matrix.mul_diagonal, Equiv.swap_inv, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  clear hkk'
  simp only [pairUnits, apply_ite Units.val, Units.val_neg, Units.val_one, Option.mem_def,
    Option.some.injEq, Equiv.swap_apply_def, ite_eq_iff]
  split_ifs
  all_goals
    try subst_vars
    first
    | tauto
    | ring

/-- For every adjacent pair `k, k'` with `k + 1 = k'`, `titsWeyl R m (Equiv.swap k k')` agrees
with `TauCeti.transvectionWeylElement`. -/
theorem titsWeyl_swap_eq_transvectionWeylElement (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) :
    titsWeyl R m (Equiv.swap k k') =
      TauCeti.transvectionWeylElement (Fin.ne_of_val_ne (by omega : k.val ≠ k'.val)) := by
  have hne : k ≠ k' := Fin.ne_of_val_ne (by omega)
  apply Units.ext
  rw [TauCeti.transvectionWeylElement_def, Units.val_mul, Units.val_mul,
    TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  have hprod : ((1 : Matrix (Fin m) (Fin m) R) + Matrix.single k k' 1) *
      (1 + Matrix.single k' k (-1)) * (1 + Matrix.single k k' 1) =
      1 - Matrix.single k k 1 - Matrix.single k' k' 1 +
        Matrix.single k k' 1 - Matrix.single k' k 1 := by
    have hkk : (Matrix.single k k' (1 : R) : Matrix (Fin m) (Fin m) R) *
        Matrix.single k' k 1 = Matrix.single k k 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have hk'k' : (Matrix.single k' k (1 : R) : Matrix (Fin m) (Fin m) R) *
        Matrix.single k k' 1 = Matrix.single k' k' 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have h01 : (Matrix.single k k' (1 : R) : Matrix (Fin m) (Fin m) R) *
        Matrix.single k k' 1 = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ hne.symm _
    have h02 : (Matrix.single k k (1 : R) : Matrix (Fin m) (Fin m) R) *
        Matrix.single k k' 1 = Matrix.single k k' 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [← Matrix.single_neg]
    simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, hkk, hk'k', h01, h02]
    abel
  rw [hprod]
  clear hprod
  ext a b
  rw [coe_titsWeyl_swap_apply R hkk']
  clear hkk'
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs
  all_goals
    try subst_vars
    first
    | tauto
    | abel

private lemma titsWeyl_mul_titsWeyl (R : Type*) [CommRing R] {m : ℕ}
    (w₁ w₂ : Equiv.Perm (Fin m)) :
    titsWeyl R m w₁ * titsWeyl R m w₂ =
      TauCeti.permutationGL (w₁ * w₂) *
        TauCeti.diagGL (fun j ↦ titsSign R m w₁ (w₂ j) * titsSign R m w₂ j) := by
  calc
    titsWeyl R m w₁ * titsWeyl R m w₂
      = TauCeti.permutationGL w₁ *
          (TauCeti.diagGL (titsSign R m w₁) * TauCeti.permutationGL w₂) *
          TauCeti.diagGL (titsSign R m w₂) := by simp only [titsWeyl, mul_assoc]
    _ = (TauCeti.permutationGL w₁ * TauCeti.permutationGL w₂) *
          (TauCeti.diagGL (fun j ↦ titsSign R m w₁ (w₂ j)) *
            TauCeti.diagGL (titsSign R m w₂)) := by
        rw [TauCeti.diagGL_mul_permutationGL]
        simp only [mul_assoc]
    _ = _ := by
        rw [← TauCeti.permutationGL.map_mul, ← TauCeti.diagGL.map_mul]
        rfl

/-- Left multiplication of `titsWeyl R m w` by an adjacent Weyl matrix when `w⁻¹ k < w⁻¹ k'`. -/
theorem titsWeyl_swap_mul_of_lt (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {w : Equiv.Perm (Fin m)} (hw : w.symm k < w.symm k') :
    titsWeyl R m (Equiv.swap k k') * titsWeyl R m w = titsWeyl R m (Equiv.swap k k' * w) := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  have hkne : k ≠ k' := hklt.ne
  let s_k := Equiv.swap k k'
  rw [titsWeyl_mul_titsWeyl, titsWeyl]
  congr 2
  funext j
  rw [titsSign_adj_swap R hkk']
  by_cases hwjk : w j = k
  · have hj_eq : j = w.symm k := by rw [← hwjk, Equiv.symm_apply_apply]
    have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦
        j < i ∧ (s_k * w) i < (s_k * w) j) =
        insert (w.symm k') ((Finset.univ : Finset (Fin m)).filter fun i ↦ j < i ∧ w i < w j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change (j < i ∧ s_k (w i) < s_k (w j)) ↔ i = w.symm k' ∨ (j < i ∧ w i < w j)
      by_cases hik' : i = w.symm k'
      · subst hik'
        simp [hj_eq, hw, s_k, hklt]
      · simp only [hik', false_or]
        have hwi : w i ≠ k' := fun h ↦ hik' (by rw [← h, Equiv.symm_apply_apply])
        exact and_congr_right fun _ ↦
          adj_swap_lt_iff hkk' (fun h ↦ hkne (hwjk.symm.trans h.2)) (fun h ↦ hwi h.1)
    have hnotmem : w.symm k' ∉ (Finset.univ : Finset (Fin m)).filter
        fun i ↦ j < i ∧ w i < w j := by simp [hwjk, hklt.not_gt]
    have hp : pairUnits k k' (-1 : Rˣ) 1 (w j) = -1 := by simp [pairUnits, hwjk]
    rw [hp, titsSign, titsSign, hset, Finset.card_insert_of_notMem hnotmem, pow_succ']
  · have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦
        j < i ∧ (s_k * w) i < (s_k * w) j) =
        (Finset.univ : Finset (Fin m)).filter fun i ↦ j < i ∧ w i < w j := by
      refine Finset.filter_congr fun i _ ↦ and_congr_right fun hji ↦ ?_
      change s_k (w i) < s_k (w j) ↔ w i < w j
      by_cases hwjk' : w j = k'
      · have hj_eq : j = w.symm k' := by rw [← hwjk', Equiv.symm_apply_apply]
        have hwik : w i ≠ k := fun h ↦
          lt_asymm hw (hj_eq ▸ (by rw [← h, Equiv.symm_apply_apply] : i = w.symm k) ▸ hji)
        exact adj_swap_lt_iff hkk' (fun h ↦ hwik h.1) (fun h ↦ hwjk h.2)
      · exact adj_swap_lt_iff hkk' (fun h ↦ hwjk' h.2) (fun h ↦ hwjk h.2)
    have hp1 : pairUnits k k' (-1 : Rˣ) 1 (w j) = 1 := by
      simp only [pairUnits, hwjk, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
    rw [hp1, one_mul, titsSign, titsSign, hset]

theorem titsWeyl_swap_sq (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) :
    titsWeyl R m (Equiv.swap k k') * titsWeyl R m (Equiv.swap k k') =
      TauCeti.diagGL (pairUnits k k' (-1) (-1)) := by
  have hne : k ≠ k' := Fin.ne_of_val_ne (by omega)
  rw [titsWeyl_mul_titsWeyl, Equiv.swap_mul_self, map_one, one_mul]
  congr 1
  funext i
  rw [titsSign_adj_swap R hkk']
  by_cases hik : i = k
  · subst hik
    simp [pairUnits, hne.symm]
  · by_cases hik' : i = k'
    · subst hik'
      simp [pairUnits, hne.symm]
    · simp [pairUnits, hik, hik', Equiv.swap_apply_of_ne_of_ne hik hik']

/-- Left multiplication of `titsWeyl R m w` by an adjacent Weyl matrix when `w⁻¹ k' < w⁻¹ k`. -/
theorem titsWeyl_swap_mul_of_gt (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {w : Equiv.Perm (Fin m)} (hw : w.symm k' < w.symm k) :
    titsWeyl R m (Equiv.swap k k') * titsWeyl R m w =
      TauCeti.diagGL (pairUnits k k' (-1) (-1)) * titsWeyl R m (Equiv.swap k k' * w) := by
  let s_k := Equiv.swap k k'
  have hsymm : ∀ x, (s_k * w).symm x = w.symm (s_k x) := fun x ↦
    (s_k * w).injective (by simp [s_k, Equiv.apply_symm_apply])
  have hw' : (s_k * w).symm k < (s_k * w).symm k' := by
    rw [hsymm, hsymm]
    simpa [s_k] using hw
  have hstep := titsWeyl_swap_mul_of_lt R hkk' hw'
  have hmul : s_k * (s_k * w) = w := by simp [s_k]
  rw [hmul] at hstep
  rw [← hstep, ← mul_assoc, titsWeyl_swap_sq R hkk']

/-- Right multiplication of `titsWeyl R m w` by an adjacent Weyl matrix when `w k < w k'`. -/
theorem titsWeyl_mul_swap_of_lt (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {w : Equiv.Perm (Fin m)} (hw : w k < w k') :
    titsWeyl R m w * titsWeyl R m (Equiv.swap k k') = titsWeyl R m (w * Equiv.swap k k') := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  let s_k := Equiv.swap k k'
  rw [titsWeyl_mul_titsWeyl, titsWeyl]
  congr 2
  funext j
  rw [titsSign_adj_swap R hkk']
  by_cases hjk : j = k
  · subst hjk
    have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦
        j < i ∧ (w * s_k) i < (w * s_k) j) =
        insert k' ((Finset.univ : Finset (Fin m)).filter fun i ↦ k' < i ∧ w i < w k') := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change (j < i ∧ w (s_k i) < w (s_k j)) ↔ i = k' ∨ (k' < i ∧ w i < w k')
      by_cases hik' : i = k'
      · subst hik'
        simp [s_k, hklt, hw]
      · simp only [hik', false_or]
        have hlt_iff : j < i ↔ k' < i := by
          simp only [Fin.lt_def, Fin.ext_iff] at hik' ⊢
          omega
        refine ⟨fun ⟨hji, hlt⟩ ↦ ?_, fun ⟨hk'i, hlt⟩ ↦ ?_⟩
        · have hk'i := hlt_iff.mp hji
          have hsw1 : s_k i = i := Equiv.swap_apply_of_ne_of_ne (hklt.trans hk'i).ne' hik'
          have hsw2 : s_k j = k' := Equiv.swap_apply_left j k'
          rw [hsw1, hsw2] at hlt
          exact ⟨hk'i, hlt⟩
        · have hsw1 : s_k i = i := Equiv.swap_apply_of_ne_of_ne (hklt.trans hk'i).ne' hik'
          have hsw2 : s_k j = k' := Equiv.swap_apply_left j k'
          rw [hsw1, hsw2]
          exact ⟨hlt_iff.mpr hk'i, hlt⟩
    have hnotmem : k' ∉ (Finset.univ : Finset (Fin m)).filter
        fun i ↦ k' < i ∧ w i < w k' := by simp
    have hsw : s_k j = k' := Equiv.swap_apply_left j k'
    have hp : pairUnits j k' (-1 : Rˣ) 1 j = -1 := by simp [pairUnits]
    rw [hsw, hp, titsSign, titsSign, hset, Finset.card_insert_of_notMem hnotmem, pow_succ',
      mul_comm]
  · by_cases hjk' : j = k'
    · have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦
          j < i ∧ (w * s_k) i < (w * s_k) j) =
          (Finset.univ : Finset (Fin m)).filter fun i ↦ k < i ∧ w i < w k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjk']
        change (k' < i ∧ w (s_k i) < w (s_k k')) ↔ k < i ∧ w i < w k
        by_cases hik' : i = k'
        · subst hik'
          simp [s_k, hw.not_gt]
        · have hlt_iff : k' < i ↔ k < i := by
            simp only [Fin.lt_def, Fin.ext_iff] at hik' ⊢
            omega
          refine ⟨fun ⟨hk'i, hlt⟩ ↦ ?_, fun ⟨hki, hlt⟩ ↦ ?_⟩
          · have hki := hlt_iff.mp hk'i
            have hsw1 : s_k i = i := Equiv.swap_apply_of_ne_of_ne hki.ne' hik'
            have hsw2 : s_k k' = k := Equiv.swap_apply_right k k'
            rw [hsw1, hsw2] at hlt
            exact ⟨hki, hlt⟩
          · have hsw1 : s_k i = i := Equiv.swap_apply_of_ne_of_ne hki.ne' hik'
            have hsw2 : s_k k' = k := Equiv.swap_apply_right k k'
            rw [hsw1, hsw2]
            exact ⟨hlt_iff.mpr hki, hlt⟩
      have hsw : s_k j = k := by rw [hjk', Equiv.swap_apply_right]
      have hp : pairUnits k k' (-1 : Rˣ) 1 j = 1 := by simp [pairUnits, hjk', hklt.ne.symm]
      rw [hsw, hp, mul_one, titsSign, titsSign, hset]
    · have hsw_j : s_k j = j := Equiv.swap_apply_of_ne_of_ne hjk hjk'
      have hcard : ((Finset.univ : Finset (Fin m)).filter fun i ↦
          j < i ∧ (w * s_k) i < (w * s_k) j).card =
          ((Finset.univ : Finset (Fin m)).filter fun i ↦ j < i ∧ w i < w j).card := by
        refine Finset.card_bij (fun i _ ↦ s_k i) ?_ (fun _ _ _ _ h ↦ s_k.injective h) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
            Function.comp_apply, hsw_j] at hi ⊢
          have hji := (adj_swap_lt_iff hkk' (fun h ↦ hjk h.1) (fun h ↦ hjk' h.1)).mpr hi.1
          change s_k j < s_k i at hji
          rw [hsw_j] at hji
          exact ⟨hji, hi.2⟩
        · intro i hi
          refine ⟨s_k i, ?_, Equiv.swap_apply_self k k' i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
            Function.comp_apply, hsw_j] at hi ⊢
          have hss : s_k (s_k i) = i := Equiv.swap_apply_self k k' i
          rw [hss]
          have hji := (adj_swap_lt_iff hkk' (fun h ↦ hjk h.1) (fun h ↦ hjk' h.1)).mpr hi.1
          change s_k j < s_k i at hji
          rw [hsw_j] at hji
          exact ⟨hji, hi.2⟩
      have hp : pairUnits k k' (-1 : Rˣ) 1 j = 1 := by simp [pairUnits, hjk, hjk']
      rw [hsw_j, hp, mul_one, titsSign, titsSign, hcard]

/-- Right multiplication of `titsWeyl R m w` by an adjacent Weyl matrix when `w k' < w k`. -/
theorem titsWeyl_mul_swap_of_gt (R : Type*) [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {w : Equiv.Perm (Fin m)} (hw : w k' < w k) :
    titsWeyl R m w * titsWeyl R m (Equiv.swap k k') =
      titsWeyl R m (w * Equiv.swap k k') * TauCeti.diagGL (pairUnits k k' (-1) (-1)) := by
  let s_k := Equiv.swap k k'
  have hw' : (w * s_k) k < (w * s_k) k' := by simpa [s_k] using hw
  have hstep := titsWeyl_mul_swap_of_lt R hkk' hw'
  have hmul : w * s_k * s_k = w := by simp [s_k]
  rw [hmul] at hstep
  rw [← hstep, mul_assoc, titsWeyl_swap_sq R hkk']

/-- Column signs at `k` and `k'` agree whenever `w` maps adjacent `(k, k')` to adjacent
`(l, l')`. -/
theorem titsSign_eq_of_apply_adj (R : Type*) [Ring R] {m : ℕ} {k k' l l' : Fin m}
    (hkk' : k.val + 1 = k'.val) (hll' : l.val + 1 = l'.val) {w : Equiv.Perm (Fin m)}
    (hwk : w k = l) (hwk' : w k' = l') :
    titsSign R m w k = titsSign R m w k' := by
  have hset : ((Finset.univ : Finset (Fin m)).filter fun i ↦ k < i ∧ w i < w k) =
      (Finset.univ : Finset (Fin m)).filter fun i ↦ k' < i ∧ w i < w k' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwk, hwk']
    by_cases hik' : i = k'
    · subst hik'
      rw [hwk']
      have hnot : ¬(l' < l) := by
        rw [Fin.lt_def]
        omega
      simp [hnot]
    · have hlt1 : k < i ↔ k' < i := by
        simp only [Fin.lt_def, Fin.ext_iff] at hik' ⊢
        omega
      rw [hlt1]
      refine and_congr_right fun hki ↦ ?_
      have hik : i ≠ k := fun h ↦ by
        subst h
        rw [Fin.lt_def] at hki
        omega
      have hwil : w i ≠ l := fun h ↦ hik (w.injective (h.trans hwk.symm))
      have hwil_val : (w i).val ≠ l.val := Fin.val_ne_of_ne hwil
      simp only [Fin.lt_def]
      omega
  rw [titsSign, titsSign, hset]

/-- Conjugating a diagonal matrix by `titsWeyl R m w` permutes diagonal entries by `w.symm`. -/
theorem titsWeyl_conj_diagGL (R : Type*) [CommRing R] {m : ℕ} (w : Equiv.Perm (Fin m))
    (d : Fin m → Rˣ) :
    titsWeyl R m w * TauCeti.diagGL d * (titsWeyl R m w)⁻¹ =
      TauCeti.diagGL (fun i ↦ d (w.symm i)) := by
  have hcomm : Commute (TauCeti.diagGL (titsSign R m w)) (TauCeti.diagGL d) := by
    rw [Commute, SemiconjBy, ← TauCeti.diagGL.map_mul, ← TauCeti.diagGL.map_mul, mul_comm]
  calc
    titsWeyl R m w * TauCeti.diagGL d * (titsWeyl R m w)⁻¹
      = TauCeti.permutationGL w *
          (TauCeti.diagGL (titsSign R m w) * TauCeti.diagGL d *
            (TauCeti.diagGL (titsSign R m w))⁻¹) *
          (TauCeti.permutationGL w)⁻¹ := by
        rw [titsWeyl]
        group
    _ = TauCeti.permutationGL w * TauCeti.diagGL d * (TauCeti.permutationGL w)⁻¹ := by
        rw [hcomm.eq, mul_inv_cancel_right]
    _ = TauCeti.diagGL (fun i ↦ d (w.symm i)) := by simp

/-- Conjugating a diagonal matrix by `(titsWeyl R m w)⁻¹` permutes diagonal entries by `w`. -/
theorem titsWeyl_inv_conj_diagGL (R : Type*) [CommRing R] {m : ℕ} (w : Equiv.Perm (Fin m))
    (d : Fin m → Rˣ) :
    (titsWeyl R m w)⁻¹ * TauCeti.diagGL d * titsWeyl R m w = TauCeti.diagGL (d ∘ ⇑w) := by
  have h := titsWeyl_conj_diagGL R w (d ∘ ⇑w)
  have hcomp : (fun i : Fin m ↦ (d ∘ ⇑w) (w.symm i)) = d := by
    ext i
    simp
  rw [hcomp] at h
  calc
    (titsWeyl R m w)⁻¹ * TauCeti.diagGL d * titsWeyl R m w
      = (titsWeyl R m w)⁻¹ * (titsWeyl R m w * TauCeti.diagGL (d ∘ ⇑w) *
          (titsWeyl R m w)⁻¹) * titsWeyl R m w := by rw [h]
    _ = TauCeti.diagGL (d ∘ ⇑w) := by group

/-- Conjugating `transvectionUnit hij c` by `titsWeyl R m w` relabels indices along `w` and scales
by `titsSign R m w i * (titsSign R m w j)⁻¹`. -/
theorem titsWeyl_conj_transvectionUnit (R : Type*) [CommRing R] {m : ℕ} (w : Equiv.Perm (Fin m))
    {i j : Fin m} (hij : i ≠ j) (c : R) :
    titsWeyl R m w * TauCeti.transvectionUnit hij c * (titsWeyl R m w)⁻¹ =
      TauCeti.transvectionUnit (w.injective.ne hij)
        ((titsSign R m w i : R) * c * ((titsSign R m w j)⁻¹ : Rˣ)) := by
  calc
    titsWeyl R m w * TauCeti.transvectionUnit hij c * (titsWeyl R m w)⁻¹
      = TauCeti.permutationGL w *
          (TauCeti.diagGL (titsSign R m w) * TauCeti.transvectionUnit hij c *
            (TauCeti.diagGL (titsSign R m w))⁻¹) *
          (TauCeti.permutationGL w)⁻¹ := by
        rw [titsWeyl]
        group
    _ = TauCeti.permutationGL w *
          TauCeti.transvectionUnit hij
            ((titsSign R m w i : R) * c * ((titsSign R m w j)⁻¹ : Rˣ)) *
          (TauCeti.permutationGL w)⁻¹ := by
        rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
    _ = TauCeti.transvectionUnit (w.injective.ne hij)
          ((titsSign R m w i : R) * c * ((titsSign R m w j)⁻¹ : Rˣ)) := by
        rw [TauCeti.permutationGL_mul_mul_inv, Equiv.reindexGL_transvectionUnit]

/-- Conjugating `transvectionUnit hij c` by `(titsWeyl R m w)⁻¹` relabels indices along `w.symm`. -/
theorem titsWeyl_inv_conj_transvectionUnit (R : Type*) [CommRing R] {m : ℕ}
    (w : Equiv.Perm (Fin m)) {i j : Fin m} (hij : i ≠ j) (c : R) :
    (titsWeyl R m w)⁻¹ * TauCeti.transvectionUnit hij c * titsWeyl R m w =
      TauCeti.transvectionUnit (w.symm.injective.ne hij)
        (((titsSign R m w (w.symm i))⁻¹ : Rˣ) * c * (titsSign R m w (w.symm j) : R)) := by
  calc
    (titsWeyl R m w)⁻¹ * TauCeti.transvectionUnit hij c * titsWeyl R m w
      = TauCeti.diagGL (titsSign R m w)⁻¹ *
          ((TauCeti.permutationGL w)⁻¹ * TauCeti.transvectionUnit hij c *
            TauCeti.permutationGL w) *
          (TauCeti.diagGL (titsSign R m w)⁻¹)⁻¹ := by
        rw [titsWeyl, map_inv]
        group
    _ = _ := by
        rw [TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL,
          TauCeti.diagGL_mul_transvectionUnit_mul_inv]
        simp only [Pi.inv_apply, inv_inv]

/-- On adjacent superdiagonal positions `(k, k + 1)`, upper-unitriangular matrix multiplication adds
entries: `(u₁ * u₂) k k' = u₁ k k' + u₂ k k'`. -/
theorem upperUnitriangular_mul_adj_apply {R : Type*} [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {u₁ u₂ : Matrix (Fin m) (Fin m) R}
    (hu₁ : u₁.IsUpperUnitriangular) (hu₂ : u₂.IsUpperUnitriangular) :
    (u₁ * u₂) k k' = u₁ k k' + u₂ k k' := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  have hkne : k ≠ k' := hklt.ne
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ k'⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase k).erase k', u₁ k x * u₂ x k' = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    rcases lt_or_gt_of_ne hx.2 with hxk | hkx
    · rw [hu₁.isUpperTriangular hxk, zero_mul]
    · have hk'x : k' < x := by
        have hxne : x.val ≠ k'.val := Fin.val_ne_of_ne hx.1
        have hkx_val := Fin.lt_def.mp hkx
        exact Fin.lt_def.mpr (by omega)
      rw [hu₂.isUpperTriangular hk'x, mul_zero]
  rw [hrest, add_zero, hu₁.apply_diag k, one_mul, hu₂.apply_diag k', mul_one, add_comm]

private lemma coe_diagGL_conj_apply {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → Rˣ)
    (v : Matrix.GeneralLinearGroup (Fin m) R) (a b : Fin m) :
    ((TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) :
      Matrix (Fin m) (Fin m) R) a b =
      (d a : R) * (v : Matrix (Fin m) (Fin m) R) a b * (((d b)⁻¹ : Rˣ) : R) := by
  rw [← map_inv TauCeti.diagGL d, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe,
    TauCeti.diagGL_coe, Matrix.mul_apply, Finset.sum_eq_single b, Matrix.mul_apply,
    Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    rw [Matrix.diagonal_apply_ne _ hxa.symm, zero_mul]
  · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
  · intro x _ hxb
    rw [Matrix.diagonal_apply_ne _ hxb, mul_zero]
  · exact fun hb ↦ False.elim (hb (Finset.mem_univ b))

private lemma conj_diagGL_mem_upperUnitriangular {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → Rˣ) {v : Matrix.GeneralLinearGroup (Fin m) R}
    (hv : v ∈ TauCeti.upperUnitriangularGroup (Fin m) R) :
    TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin m) R := by
  have hvU := TauCeti.UpperUnitriangularGroup.mem_iff.mp hv
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ (coe_diagGL_conj_apply d v i j).trans ?_,
    fun i ↦ (coe_diagGL_conj_apply d v i i).trans ?_⟩
  · rw [hvU.isUpperTriangular hji, mul_zero, zero_mul]
  · rw [hvU.apply_diag i, mul_one, Units.mul_inv]

private lemma conj_perm_swap_mem_upperUnitriangular {R : Type*} [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {v : Matrix.GeneralLinearGroup (Fin m) R}
    (hv : v ∈ TauCeti.upperUnitriangularGroup (Fin m) R)
    (hv0 : (v : Matrix (Fin m) (Fin m) R) k k' = 0) :
    (TauCeti.permutationGL (k := R) (Equiv.swap k k'))⁻¹ * v *
      TauCeti.permutationGL (k := R) (Equiv.swap k k') ∈
      TauCeti.upperUnitriangularGroup (Fin m) R := by
  have hvU := TauCeti.UpperUnitriangularGroup.mem_iff.mp hv
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
    by_cases hjk : j = k ∧ i = k'
    · rcases hjk with ⟨rfl, rfl⟩
      simpa using hv0
    · exact hvU.isUpperTriangular (by
        have hlt := (adj_swap_lt_iff hkk' (by tauto) ?_).mpr hji
        · exact hlt
        · rintro ⟨rfl, rfl⟩
          have hlt_val := Fin.lt_def.mp hji
          omega)
  · rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply, hvU.apply_diag]

/-- Conjugating `u ∈ upperUnitriangularGroup (Fin m) R` with `u k k' = 0` by `titsWeyl (swap k k')`
or its inverse stays in `upperUnitriangularGroup (Fin m) R`. -/
theorem conj_titsWeyl_swap_mem_upperUnitriangular {R : Type*} [CommRing R] {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {u : Matrix.GeneralLinearGroup (Fin m) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) R)
    (hu0 : (u : Matrix (Fin m) (Fin m) R) k k' = 0) :
    titsWeyl R m (Equiv.swap k k') * u * (titsWeyl R m (Equiv.swap k k'))⁻¹ ∈
        TauCeti.upperUnitriangularGroup (Fin m) R ∧
      (titsWeyl R m (Equiv.swap k k'))⁻¹ * u * titsWeyl R m (Equiv.swap k k') ∈
        TauCeti.upperUnitriangularGroup (Fin m) R := by
  let s_k := Equiv.swap k k'
  have hP_inv : TauCeti.permutationGL (k := R) s_k = (TauCeti.permutationGL (k := R) s_k)⁻¹ := by
    rw [← map_inv, Equiv.swap_inv]
  refine ⟨?_, ?_⟩
  · let v := TauCeti.diagGL (titsSign R m s_k) * u * (TauCeti.diagGL (titsSign R m s_k))⁻¹
    have hv : v ∈ TauCeti.upperUnitriangularGroup (Fin m) R :=
      conj_diagGL_mem_upperUnitriangular _ hu
    have hv0 : (v : Matrix (Fin m) (Fin m) R) k k' = 0 :=
      (coe_diagGL_conj_apply (titsSign R m s_k) u k k').trans
        (by rw [hu0, mul_zero, zero_mul])
    have hconj : titsWeyl R m s_k * u * (titsWeyl R m s_k)⁻¹ =
        (TauCeti.permutationGL (k := R) s_k)⁻¹ * v * TauCeti.permutationGL (k := R) s_k := by
      dsimp [v]
      rw [titsWeyl, mul_inv_rev]
      nth_rw 1 [hP_inv]
      nth_rw 2 [← hP_inv]
      group
    rw [hconj]
    exact conj_perm_swap_mem_upperUnitriangular hkk' hv hv0
  · have hP := conj_perm_swap_mem_upperUnitriangular hkk' hu hu0
    have hconj : (titsWeyl R m s_k)⁻¹ * u * titsWeyl R m s_k =
        TauCeti.diagGL (titsSign R m s_k)⁻¹ *
          ((TauCeti.permutationGL (k := R) s_k)⁻¹ * u * TauCeti.permutationGL (k := R) s_k) *
          (TauCeti.diagGL (titsSign R m s_k)⁻¹)⁻¹ := by
      rw [titsWeyl, map_inv]
      group
    rw [hconj]
    exact conj_diagGL_mem_upperUnitriangular _ hP

end TitsWeyl

section TitsBruhatDecomp

variable {F : Type*} [Field F] {m : ℕ}

/-- **Existence of Normalized Tits–Bruhat Coordinates** on `GL (Fin m) F`. -/
theorem exists_titsBruhat (M : Matrix.GeneralLinearGroup (Fin m) F) :
    ∃ (w : Equiv.Perm (Fin m)) (d : Fin m → Fˣ) (j : TauCeti.unitriangularInversionGroup F w)
      (u : TauCeti.upperUnitriangularGroup (Fin m) F),
      M = (j : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w * TauCeti.diagGL d *
        (u : Matrix.GeneralLinearGroup (Fin m) F) := by
  obtain ⟨w, hw⟩ := TauCeti.exists_mem_doubleCoset_permutationGL M
  obtain ⟨j, hj, b₀, hb₀, rfl⟩ := (TauCeti.mem_doubleCoset_permutationGL_iff w).mp hw
  have hsB : (TauCeti.diagGL (titsSign F m w))⁻¹ ∈ TauCeti.upperTriangularGroup (Fin m) F :=
    (TauCeti.upperTriangularGroup (Fin m) F).inv_mem
      (TauCeti.UpperTriangularGroup.diagonalTorus_le
        (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩))
  let b : Matrix.GeneralLinearGroup (Fin m) F := (TauCeti.diagGL (titsSign F m w))⁻¹ * b₀
  have hb : b ∈ TauCeti.upperTriangularGroup (Fin m) F := mul_mem hsB hb₀
  let d : Fin m → Fˣ := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩
  have hdB : (TauCeti.diagGL d)⁻¹ ∈ TauCeti.upperTriangularGroup (Fin m) F :=
    (TauCeti.upperTriangularGroup (Fin m) F).inv_mem
      (TauCeti.UpperTriangularGroup.diagonalTorus_le
        (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
  let u : Matrix.GeneralLinearGroup (Fin m) F := (TauCeti.diagGL d)⁻¹ * b
  have hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) F := by
    rw [← TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := ⟨u, mul_mem hdB hb⟩)]
    have hmul : (⟨u, mul_mem hdB hb⟩ : TauCeti.upperTriangularGroup (Fin m) F) =
        (TauCeti.UpperTriangularGroup.diagonalHom d)⁻¹ * ⟨b, hb⟩ :=
      Subtype.ext (by simp [u])
    rw [hmul, map_mul, map_inv, TauCeti.UpperTriangularGroup.diag_diagonalHom]
    exact inv_mul_cancel d
  refine ⟨w, d, ⟨j, hj⟩, ⟨u, hu⟩, ?_⟩
  simp only [titsWeyl, b, u]
  group

variable [Nontrivial Fˣ]

private lemma perm_eq_of_mem_doubleCoset {g : Matrix.GeneralLinearGroup (Fin m) F}
    {w₁ w₂ : Equiv.Perm (Fin m)}
    (h₁ : g ∈ DoubleCoset.doubleCoset (TauCeti.permutationGL (k := F) w₁)
      (TauCeti.upperTriangularGroup (Fin m) F) (TauCeti.upperTriangularGroup (Fin m) F))
    (h₂ : g ∈ DoubleCoset.doubleCoset (TauCeti.permutationGL (k := F) w₂)
      (TauCeti.upperTriangularGroup (Fin m) F) (TauCeti.upperTriangularGroup (Fin m) F)) :
    w₁ = w₂ := by
  obtain _ | n := m
  · exact Subsingleton.elim w₁ w₂
  · let T := TauCeti.glTitsSystem F n
    let e := TauCeti.glTitsSystemWeylGroupMulEquivPerm F n
    have hm1 : g ∈ T.bruhatCell (e.symm w₁) := by
      rw [TauCeti.glTitsSystemWeylGroupMulEquivPerm_symm_apply, T.bruhatCell_mk]
      simpa [T] using h₁
    have hm2 : g ∈ T.bruhatCell (e.symm w₂) := by
      rw [TauCeti.glTitsSystemWeylGroupMulEquivPerm_symm_apply, T.bruhatCell_mk]
      simpa [T] using h₂
    exact e.symm.injective (T.eq_of_mem_bruhatCell_of_mem hm1 hm2)

/-- **Uniqueness of Normalized Tits–Bruhat Coordinates** on `GL (Fin m) F` when `Nontrivial Fˣ`. -/
theorem bruhat_unique {w₁ w₂ : Equiv.Perm (Fin m)} {d₁ d₂ : Fin m → Fˣ}
    {j₁ : TauCeti.unitriangularInversionGroup F w₁}
    {j₂ : TauCeti.unitriangularInversionGroup F w₂}
    {u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin m) F}
    (h : (j₁ : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w₁ * TauCeti.diagGL d₁ *
        (u₁ : Matrix.GeneralLinearGroup (Fin m) F) =
      (j₂ : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w₂ * TauCeti.diagGL d₂ *
        (u₂ : Matrix.GeneralLinearGroup (Fin m) F)) :
    w₁ = w₂ ∧ d₁ = d₂ ∧ (j₁ : Matrix.GeneralLinearGroup (Fin m) F) = j₂ ∧ u₁ = u₂ := by
  let B := TauCeti.upperTriangularGroup (Fin m) F
  have hdiag_mem : ∀ t : Fin m → Fˣ, TauCeti.diagGL t ∈ B := fun t ↦
    TauCeti.UpperTriangularGroup.diagonalTorus_le
      (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩)
  have hb₁ : TauCeti.diagGL (titsSign F m w₁) * TauCeti.diagGL d₁ *
      (u₁ : Matrix.GeneralLinearGroup (Fin m) F) ∈ B :=
    mul_mem (mul_mem (hdiag_mem _) (hdiag_mem _))
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u₁.2)
  have hb₂ : TauCeti.diagGL (titsSign F m w₂) * TauCeti.diagGL d₂ *
      (u₂ : Matrix.GeneralLinearGroup (Fin m) F) ∈ B :=
    mul_mem (mul_mem (hdiag_mem _) (hdiag_mem _))
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u₂.2)
  have hcos₁ : (j₁ : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w₁ * TauCeti.diagGL d₁ *
      (u₁ : Matrix.GeneralLinearGroup (Fin m) F) ∈
      DoubleCoset.doubleCoset (TauCeti.permutationGL (k := F) w₁) B B := by
    rw [TauCeti.mem_doubleCoset_permutationGL_iff]
    exact ⟨j₁, j₁.2, _, hb₁, by simp [titsWeyl, mul_assoc]⟩
  have hcos₂ : (j₁ : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w₁ * TauCeti.diagGL d₁ *
      (u₁ : Matrix.GeneralLinearGroup (Fin m) F) ∈
      DoubleCoset.doubleCoset (TauCeti.permutationGL (k := F) w₂) B B := by
    rw [h, TauCeti.mem_doubleCoset_permutationGL_iff]
    exact ⟨j₂, j₂.2, _, hb₂, by simp [titsWeyl, mul_assoc]⟩
  have hw : w₁ = w₂ := perm_eq_of_mem_doubleCoset hcos₁ hcos₂
  subst hw
  have hperm : (j₁ : Matrix.GeneralLinearGroup (Fin m) F) * TauCeti.permutationGL w₁ *
      (TauCeti.diagGL (titsSign F m w₁) * TauCeti.diagGL d₁ *
        (u₁ : Matrix.GeneralLinearGroup (Fin m) F)) =
      (j₂ : Matrix.GeneralLinearGroup (Fin m) F) * TauCeti.permutationGL w₁ *
      (TauCeti.diagGL (titsSign F m w₁) * TauCeti.diagGL d₂ *
        (u₂ : Matrix.GeneralLinearGroup (Fin m) F)) := by
    simpa [titsWeyl, mul_assoc] using h
  obtain ⟨hj_eq, hb_eq⟩ := TauCeti.eq_and_eq_of_mul_permutationGL_mul_eq j₁.2 j₂.2 hb₁ hb₂ hperm
  have hdu : TauCeti.diagGL d₁ * (u₁ : Matrix.GeneralLinearGroup (Fin m) F) =
      TauCeti.diagGL d₂ * (u₂ : Matrix.GeneralLinearGroup (Fin m) F) := by
    apply mul_left_cancel (a := TauCeti.diagGL (titsSign F m w₁))
    simpa [mul_assoc] using hb_eq
  have hd_eq : d₁ = d₂ := by
    let bu₁ : B :=
      ⟨u₁, TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u₁.2⟩
    let bu₂ : B :=
      ⟨u₂, TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u₂.2⟩
    have hdu₁ : TauCeti.UpperTriangularGroup.diag bu₁ = 1 :=
      (TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := bu₁)).mpr u₁.2
    have hdu₂ : TauCeti.UpperTriangularGroup.diag bu₂ = 1 :=
      (TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := bu₂)).mpr u₂.2
    have hsub : TauCeti.UpperTriangularGroup.diagonalHom d₁ * bu₁ =
        TauCeti.UpperTriangularGroup.diagonalHom d₂ * bu₂ :=
      Subtype.ext (by simpa [bu₁, bu₂] using hdu)
    have hdiag := congrArg TauCeti.UpperTriangularGroup.diag hsub
    rw [map_mul, map_mul, TauCeti.UpperTriangularGroup.diag_diagonalHom,
      TauCeti.UpperTriangularGroup.diag_diagonalHom, hdu₁, hdu₂, mul_one, mul_one] at hdiag
    exact hdiag
  subst hd_eq
  exact ⟨rfl, rfl, hj_eq, Subtype.ext (mul_left_cancel hdu)⟩

omit [Nontrivial Fˣ] in
/-- Unique Weyl permutation coordinate `w ∈ Perm (Fin m)` of `M ∈ GL (Fin m) F`. -/
def bruhatPerm (M : Matrix.GeneralLinearGroup (Fin m) F) : Equiv.Perm (Fin m) :=
  (exists_titsBruhat M).choose

omit [Nontrivial Fˣ] in
/-- Unique diagonal torus coordinate `d : Fin m → Fˣ` of `M ∈ GL (Fin m) F`. -/
def bruhatDiag (M : Matrix.GeneralLinearGroup (Fin m) F) : Fin m → Fˣ :=
  (exists_titsBruhat M).choose_spec.choose

omit [Nontrivial Fˣ] in
/-- Unique left inversion-unipotent coordinate `j ∈ U_w` of `M ∈ GL (Fin m) F`. -/
def bruhatLeftUnip (M : Matrix.GeneralLinearGroup (Fin m) F) :
    TauCeti.unitriangularInversionGroup F (bruhatPerm M) :=
  (exists_titsBruhat M).choose_spec.choose_spec.choose

omit [Nontrivial Fˣ] in
/-- Unique right unipotent coordinate `u ∈ U` of `M ∈ GL (Fin m) F`. -/
def bruhatRightUnip (M : Matrix.GeneralLinearGroup (Fin m) F) :
    TauCeti.upperUnitriangularGroup (Fin m) F :=
  (exists_titsBruhat M).choose_spec.choose_spec.choose_spec.choose

omit [Nontrivial Fˣ] in
/-- Defining factorization identity for the normalized Tits–Bruhat coordinates of `M`. -/
theorem bruhat_spec (M : Matrix.GeneralLinearGroup (Fin m) F) :
    M = (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m (bruhatPerm M) *
      TauCeti.diagGL (bruhatDiag M) *
      (bruhatRightUnip M : Matrix.GeneralLinearGroup (Fin m) F) :=
  (exists_titsBruhat M).choose_spec.choose_spec.choose_spec.choose_spec

/-- Characterization of `bruhatPerm`, `bruhatDiag`, `bruhatLeftUnip`, and `bruhatRightUnip`. -/
theorem bruhatCoords_eq_of_eq {M : Matrix.GeneralLinearGroup (Fin m) F} {w : Equiv.Perm (Fin m)}
    {d : Fin m → Fˣ} {j : TauCeti.unitriangularInversionGroup F w}
    {u : TauCeti.upperUnitriangularGroup (Fin m) F}
    (hM : M = (j : Matrix.GeneralLinearGroup (Fin m) F) * titsWeyl F m w * TauCeti.diagGL d *
      (u : Matrix.GeneralLinearGroup (Fin m) F)) :
    bruhatPerm M = w ∧ bruhatDiag M = d ∧
      (bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) = j ∧ bruhatRightUnip M = u :=
  bruhat_unique ((bruhat_spec M).symm.trans hM)

omit [Nontrivial Fˣ] in
private lemma mul_one_add_single_apply (M : Matrix (Fin m) (Fin m) F) (i j : Fin m) (c : F)
    (a b : Fin m) :
    (M * (1 + Matrix.single i j c)) a b = M a b + if b = j then M a i * c else 0 := by
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.single_apply, eq_comm]
  · intro x _ hxi
    have h0 : Matrix.single i j c x b = 0 := by simp [hxi.symm]
    rw [h0, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

omit [Nontrivial Fˣ] in
private lemma one_add_single_mul_apply (M : Matrix (Fin m) (Fin m) F) (i j : Fin m) (c : F)
    (a b : Fin m) :
    ((1 + Matrix.single i j c) * M) a b = M a b + if a = i then c * M j b else 0 := by
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.single_apply, eq_comm]
  · intro x _ hxj
    have h0 : Matrix.single i j c a x = 0 := by simp [hxj.symm]
    rw [h0, zero_mul]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

omit [Nontrivial Fˣ] in
/-- Rank-one left Bruhat cell transition: for `r ≠ 0` and adjacent `k, k'`,
`n(s_k) * e_{k, k'}(r) = e_{k, k'}(-r⁻¹) * diag(pairUnits k k' (-r⁻¹) (-r)) * e_{k', k}(r⁻¹)`. -/
theorem titsWeyl_swap_mul_transvectionUnit_eq {k k' : Fin m} (hkk' : k.val + 1 = k'.val) {r : F}
    (hr : r ≠ 0) :
    titsWeyl F m (Equiv.swap k k') *
        TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k.val ≠ k'.val)) r =
      TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k.val ≠ k'.val)) (-r⁻¹) *
        TauCeti.diagGL (pairUnits k k' (-(Units.mk0 r hr)⁻¹) (-Units.mk0 r hr)) *
        TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k'.val ≠ k.val)) (r⁻¹) := by
  have hkne : k ≠ k' := Fin.ne_of_val_ne (by omega)
  apply Units.ext
  ext a b
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.diagGL_coe,
    mul_one_add_single_apply, one_add_single_mul_apply, Matrix.diagonal_apply,
    coe_titsWeyl_swap_apply F hkk', pairUnits, apply_ite Units.val, Units.val_neg,
    Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
  clear hkk'
  split_ifs
  all_goals
    try subst_vars
    first
    | tauto
    | exact by
        field_simp
        ring

omit [Nontrivial Fˣ] in
/-- Rank-one right Bruhat cell transition: for `q ≠ 0` and adjacent `k, k'`,
`e_{k, k'}(q) * n(s_k) = e_{k', k}(q⁻¹) * diag(pairUnits k k' (-q) (-q⁻¹)) * e_{k, k'}(-q⁻¹)`. -/
theorem transvectionUnit_mul_titsWeyl_swap_eq {k k' : Fin m} (hkk' : k.val + 1 = k'.val) {q : F}
    (hq : q ≠ 0) :
    TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k.val ≠ k'.val)) q *
        titsWeyl F m (Equiv.swap k k') =
      TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k'.val ≠ k.val)) (q⁻¹) *
        TauCeti.diagGL (pairUnits k k' (-Units.mk0 q hq) (-(Units.mk0 q hq)⁻¹)) *
        TauCeti.transvectionUnit (Fin.ne_of_val_ne (by omega : k.val ≠ k'.val)) (-q⁻¹) := by
  have hkne : k ≠ k' := Fin.ne_of_val_ne (by omega)
  apply Units.ext
  ext a b
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.diagGL_coe,
    mul_one_add_single_apply, one_add_single_mul_apply, Matrix.diagonal_apply,
    coe_titsWeyl_swap_apply F hkk', pairUnits, apply_ite Units.val, Units.val_neg,
    Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
  clear hkk'
  split_ifs
  all_goals
    try subst_vars
    first
    | tauto
    | exact by
        field_simp
        ring

end TitsBruhatDecomp

/-! ## Monomial torus 2-cocycle and Weyl-torus conjugation cocycle -/

section MonomialCocycles

variable {F : Type*} [Field F] {A : Type*} [CommGroup A]

/-- Closed-form diagonal torus 2-cocycle `β_m(d₁, d₂) = ∏_{i ≤ j} s(d₁ i, d₂ j)`. -/
def torusCocycle (s : Fˣ → Fˣ → A) (m : ℕ) (d₁ d₂ : Fin m → Fˣ) : A :=
  ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≤ p.2), s (d₁ p.1) (d₂ p.2)

/-- Definitional unfolding of `torusCocycle`. -/
theorem torusCocycle_def (s : Fˣ → Fˣ → A) (m : ℕ) (d₁ d₂ : Fin m → Fˣ) :
    torusCocycle s m d₁ d₂ =
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≤ p.2),
        s (d₁ p.1) (d₂ p.2) := by
  rfl

/-- `torusCocycle` is multiplicative in its first vector argument. -/
theorem torusCocycle_mul_left {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (d₁ d₂ d₃ : Fin m → Fˣ) :
    torusCocycle s m (d₁ * d₂) d₃ = torusCocycle s m d₁ d₃ * torusCocycle s m d₂ d₃ := by
  simp only [torusCocycle, Pi.mul_apply, hs.map_mul_left, Finset.prod_mul_distrib]

/-- `torusCocycle` is multiplicative in its second vector argument. -/
theorem torusCocycle_mul_right {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (d₁ d₂ d₃ : Fin m → Fˣ) :
    torusCocycle s m d₁ (d₂ * d₃) = torusCocycle s m d₁ d₂ * torusCocycle s m d₁ d₃ := by
  simp only [torusCocycle, Pi.mul_apply, hs.map_mul_right, Finset.prod_mul_distrib]

@[simp]
theorem torusCocycle_one_left {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (d : Fin m → Fˣ) : torusCocycle s m 1 d = 1 := by
  simp [torusCocycle, hs.map_one_left]

@[simp]
theorem torusCocycle_one_right {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (d : Fin m → Fˣ) : torusCocycle s m d 1 = 1 := by
  simp [torusCocycle, hs.map_one_right]

/-- **Torus 2-Cocycle Law**: `β_m(d₁, d₂) * β_m(d₁ * d₂, d₃) = β_m(d₂, d₃) * β_m(d₁, d₂ * d₃)`. -/
theorem torusCocycle_cocycle {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (d₁ d₂ d₃ : Fin m → Fˣ) :
    torusCocycle s m d₁ d₂ * torusCocycle s m (d₁ * d₂) d₃ =
      torusCocycle s m d₂ d₃ * torusCocycle s m d₁ (d₂ * d₃) := by
  rw [torusCocycle_mul_left hs, torusCocycle_mul_right hs]
  set x := torusCocycle s m d₁ d₂
  set y := torusCocycle s m d₁ d₃
  set z := torusCocycle s m d₂ d₃
  simp only [mul_assoc, mul_comm]

/-- Closed-form Weyl-torus conjugation cocycle
`η_m(w, u) = ∏_{a < b, w⁻¹ b < w⁻¹ a} s(u b, -u a)`. -/
def weylTorusCocycle (s : Fˣ → Fˣ → A) (m : ℕ) (w : Equiv.Perm (Fin m)) (u : Fin m → Fˣ) : A :=
  ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1),
    s (u p.2) (-u p.1)

/-- At the identity permutation, `weylTorusCocycle` equals `1`. -/
@[simp]
theorem weylTorusCocycle_one (s : Fˣ → Fˣ → A) (m : ℕ) (u : Fin m → Fˣ) :
    weylTorusCocycle s m 1 u = 1 :=
  Finset.prod_eq_one fun _ hp ↦ absurd (Finset.mem_filter.mp hp).2.2
    (lt_asymm (Finset.mem_filter.mp hp).2.1)

/-- Right adjacent-reflection step for `weylTorusCocycle` when `w k < w k'`. -/
theorem weylTorusCocycle_mul_swap_of_lt (s : Fˣ → Fˣ → A) {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) {w : Equiv.Perm (Fin m)} (hw : w k < w k') (u : Fin m → Fˣ) :
    weylTorusCocycle s m (w * Equiv.swap k k') u =
      weylTorusCocycle s m w u * s (u (w k')) (-u (w k)) := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  let s_k := Equiv.swap k k'
  have hsymm : ∀ x, (w * s_k).symm x = s_k (w.symm x) := fun x ↦
    (w * s_k).injective (by simp [s_k, Equiv.apply_symm_apply])
  have hset : (Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p ↦ p.1 < p.2 ∧ (w * s_k).symm p.2 < (w * s_k).symm p.1) =
      insert (w k, w k') ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
      hsymm]
    by_cases hab_eq : a = w k ∧ b = w k'
    · rcases hab_eq with ⟨rfl, rfl⟩
      simp [s_k, hw, hklt]
    · simp only [hab_eq, false_or]
      refine and_congr_right fun hab ↦ ?_
      have hne1 : ¬(w.symm b = k ∧ w.symm a = k') := by
        rintro ⟨hb, ha⟩
        have hb' : b = w k := by rw [← hb, Equiv.apply_symm_apply]
        have ha' : a = w k' := by rw [← ha, Equiv.apply_symm_apply]
        exact lt_asymm hw (ha' ▸ hb' ▸ hab)
      have hne2 : ¬(w.symm b = k' ∧ w.symm a = k) := by
        rintro ⟨hb, ha⟩
        exact hab_eq ⟨by rw [← ha, Equiv.apply_symm_apply], by rw [← hb, Equiv.apply_symm_apply]⟩
      exact adj_swap_lt_iff hkk' hne1 hne2
  have hnotmem : (w k, w k') ∉ (Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1) := by simp [hklt.not_gt]
  rw [weylTorusCocycle, weylTorusCocycle, hset, Finset.prod_insert hnotmem, mul_comm]

/-- On a single adjacent transposition `s_k`, `weylTorusCocycle` equals `s (u k') (-u k)`. -/
theorem weylTorusCocycle_swap (s : Fˣ → Fˣ → A) {m : ℕ} {k k' : Fin m}
    (hkk' : k.val + 1 = k'.val) (u : Fin m → Fˣ) :
    weylTorusCocycle s m (Equiv.swap k k') u = s (u k') (-u k) := by
  have hklt : (1 : Equiv.Perm (Fin m)) k < (1 : Equiv.Perm (Fin m)) k' := by
    change k < k'
    exact Fin.lt_def.mpr (by omega)
  simpa using weylTorusCocycle_mul_swap_of_lt s hkk' hklt u

/-- Left adjacent-reflection step for `weylTorusCocycle` when `w⁻¹ l < w⁻¹ l'`. -/
theorem weylTorusCocycle_swap_mul_of_lt (s : Fˣ → Fˣ → A) {m : ℕ} {l l' : Fin m}
    (hll' : l.val + 1 = l'.val) {w : Equiv.Perm (Fin m)} (hw : w.symm l < w.symm l')
    (u : Fin m → Fˣ) :
    weylTorusCocycle s m (Equiv.swap l l' * w) u =
      s (u l') (-u l) * weylTorusCocycle s m w (u ∘ Equiv.swap l l') := by
  have hllt : l < l' := Fin.lt_def.mpr (by omega)
  let s_l := Equiv.swap l l'
  have hsymm : ∀ x, (s_l * w).symm x = w.symm (s_l x) := fun x ↦
    (s_l * w).injective (by simp [s_l, Equiv.apply_symm_apply])
  let S₀ := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1)
  let S₁ := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p ↦ p.1 < p.2 ∧ (s_l * w).symm p.2 < (s_l * w).symm p.1)
  have hmem_ll : (l, l') ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
    simpa [s_l] using ⟨hllt, hw⟩
  have hbij : ∏ p ∈ S₁.erase (l, l'), s (u p.2) (-u p.1) =
      ∏ p ∈ S₀, s ((u ∘ s_l) p.2) (-(u ∘ s_l) p.1) := by
    refine Finset.prod_bij (fun p _ ↦ (s_l p.1, s_l p.2)) ?_
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
        Prod.ext (s_l.injective (Prod.mk.inj h).1) (s_l.injective (Prod.mk.inj h).2))
      ?_ (fun ⟨_, _⟩ _ ↦ by simp [s_l])
    · rintro ⟨a, b⟩ hp
      simp only [S₁, S₀, Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_filter,
        Finset.mem_univ, true_and, hsymm] at hp ⊢
      have h2 : ¬(a = l' ∧ b = l) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hllt hp.2.1
      exact ⟨(adj_swap_lt_iff hll' hp.1 h2).mpr hp.2.1, hp.2.2⟩
    · rintro ⟨a, b⟩ hp
      refine ⟨(s_l a, s_l b), ?_, by simp [s_l]⟩
      simp only [S₀, S₁, Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_filter,
        Finset.mem_univ, true_and, hsymm] at hp ⊢
      have hss : ∀ x, s_l (s_l x) = x := Equiv.swap_apply_self l l'
      rw [hss, hss]
      have h1 : ¬(a = l ∧ b = l') := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hw hp.2
      have h2 : ¬(a = l' ∧ b = l) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hllt hp.1
      refine ⟨fun h ↦ ?_, (adj_swap_lt_iff hll' h1 h2).mpr hp.1, hp.2⟩
      have ha : a = l' := by simpa [s_l] using congrArg s_l h.1
      have hb : b = l := by simpa [s_l] using congrArg s_l h.2
      exact h2 ⟨ha, hb⟩
  change ∏ p ∈ S₁, s (u p.2) (-u p.1) = _
  rw [← Finset.mul_prod_erase S₁ _ hmem_ll, hbij]
  rfl

private lemma torusCocycle_comp_swap_ratio {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} {k k' : Fin m} (hkk' : k.val + 1 = k'.val) (v₁ v₂ : Fin m → Fˣ) :
    torusCocycle s m v₁ v₂ * s (v₁ k' * v₂ k') (-(v₁ k * v₂ k)) =
      s (v₁ k') (-v₁ k) * s (v₂ k') (-v₂ k) *
        torusCocycle s m (v₁ ∘ Equiv.swap k k') (v₂ ∘ Equiv.swap k k') := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  let s_k := Equiv.swap k k'
  let P := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≤ p.2
  let P₀ := P.erase (k, k')
  have hmem_kk' : (k, k') ∈ P := by simp [P, hklt.le]
  have hbij : ∏ p ∈ P₀, s (v₁ p.1) (v₂ p.2) = ∏ p ∈ P₀, s (v₁ (s_k p.1)) (v₂ (s_k p.2)) := by
    have hmem_map : ∀ a b : Fin m, (a, b) ∈ P₀ → (s_k a, s_k b) ∈ P₀ := by
      intro a b hp
      simp only [P₀, P, Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      refine ⟨fun h ↦ ?_, ?_⟩
      · have ha : a = k' := by simpa [s_k] using congrArg s_k h.1
        have hb : b = k := by simpa [s_k] using congrArg s_k h.2
        have hkk : k' ≤ k := by
          rw [← ha, ← hb]
          exact hp.2
        exact (lt_irrefl k (lt_of_lt_of_le hklt hkk)).elim
      · rcases eq_or_lt_of_le hp.2 with rfl | hab
        · exact le_rfl
        · have h2 : ¬(a = k' ∧ b = k) := by
            rintro ⟨rfl, rfl⟩
            exact lt_asymm hklt hab
          exact ((adj_swap_lt_iff hkk' hp.1 h2).mpr hab).le
    refine Finset.prod_bij (fun p _ ↦ (s_k p.1, s_k p.2)) (fun ⟨a, b⟩ hp ↦ hmem_map a b hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
        Prod.ext (s_k.injective (Prod.mk.inj h).1) (s_k.injective (Prod.mk.inj h).2))
      (fun ⟨a, b⟩ hp ↦ ⟨(s_k a, s_k b), hmem_map a b hp, by simp [s_k]⟩)
      (fun ⟨_, _⟩ _ ↦ by simp [s_k])
  have hlhs : torusCocycle s m v₁ v₂ = s (v₁ k) (v₂ k') * ∏ p ∈ P₀, s (v₁ p.1) (v₂ p.2) :=
    (Finset.mul_prod_erase P (fun p ↦ s (v₁ p.1) (v₂ p.2)) hmem_kk').symm
  have hrhs : torusCocycle s m (v₁ ∘ s_k) (v₂ ∘ s_k) =
      s (v₁ k') (v₂ k) * ∏ p ∈ P₀, s (v₁ (s_k p.1)) (v₂ (s_k p.2)) := by
    rw [torusCocycle]
    have he := (Finset.mul_prod_erase P (fun p ↦ s ((v₁ ∘ s_k) p.1) ((v₂ ∘ s_k) p.2)) hmem_kk').symm
    simpa [P, P₀, s_k, Function.comp_apply] using he
  rw [hlhs, hrhs, hbij]
  have hfactor : s (v₁ k) (v₂ k') * s (v₁ k' * v₂ k') (-(v₁ k * v₂ k)) =
      s (v₁ k') (-v₁ k) * s (v₂ k') (-v₂ k) * s (v₁ k') (v₂ k) := by
    have hn1 : (-(v₁ k * v₂ k) : Fˣ) = (-v₁ k) * v₂ k := Units.ext (by simp)
    have hn2 : (-(v₁ k * v₂ k) : Fˣ) = v₁ k * (-v₂ k) := Units.ext (by simp)
    rw [hs.map_mul_left]
    nth_rw 1 [hn1]
    rw [hn2, hs.map_mul_right, hs.map_mul_right, hs.symm (v₂ k') (v₁ k)]
    set q₁ := s (v₁ k') (v₂ k)
    set q₂ := s (v₁ k') (-v₁ k)
    set q₃ := s (v₂ k') (v₁ k)
    set q₄ := s (v₂ k') (-v₂ k)
    calc
      q₃⁻¹ * (q₂ * q₁ * (q₃ * q₄)) = (q₃⁻¹ * q₃) * (q₂ * q₄ * q₁) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = q₂ * q₄ * q₁ := by rw [inv_mul_cancel, one_mul]
  set R_prod := ∏ p ∈ P₀, s (v₁ (s_k p.1)) (v₂ (s_k p.2))
  calc
    (s (v₁ k) (v₂ k') * R_prod) * s (v₁ k' * v₂ k') (-(v₁ k * v₂ k))
      = (s (v₁ k) (v₂ k') * s (v₁ k' * v₂ k') (-(v₁ k * v₂ k))) * R_prod := by
          simp only [mul_assoc, mul_comm R_prod]
    _ = s (v₁ k') (-v₁ k) * s (v₂ k') (-v₂ k) * (s (v₁ k') (v₂ k) * R_prod) := by
          rw [hfactor, mul_assoc]

/-- **Crossed Bimultiplicativity of `torusCocycle` and `weylTorusCocycle`**. -/
theorem torusCocycle_mul_weylTorusCocycle {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (m : ℕ) (w : Equiv.Perm (Fin m)) (u₁ u₂ : Fin m → Fˣ) :
    torusCocycle s m u₁ u₂ * weylTorusCocycle s m w (u₁ * u₂) =
      weylTorusCocycle s m w u₁ * weylTorusCocycle s m w u₂ *
        torusCocycle s m (u₁ ∘ w) (u₂ ∘ w) := by
  obtain _ | n := m
  · rw [Subsingleton.elim w 1]
    simp
  · have hstep : ∀ (v : Equiv.Perm (Fin (n + 1))) (i : Fin n),
        (torusCocycle s (n + 1) u₁ u₂ * weylTorusCocycle s (n + 1) v (u₁ * u₂) =
          weylTorusCocycle s (n + 1) v u₁ * weylTorusCocycle s (n + 1) v u₂ *
            torusCocycle s (n + 1) (u₁ ∘ ⇑v) (u₂ ∘ ⇑v)) →
        torusCocycle s (n + 1) u₁ u₂ *
            weylTorusCocycle s (n + 1) (v * Equiv.swap i.castSucc i.succ) (u₁ * u₂) =
          weylTorusCocycle s (n + 1) (v * Equiv.swap i.castSucc i.succ) u₁ *
            weylTorusCocycle s (n + 1) (v * Equiv.swap i.castSucc i.succ) u₂ *
            torusCocycle s (n + 1) (u₁ ∘ ⇑(v * Equiv.swap i.castSucc i.succ))
              (u₂ ∘ ⇑(v * Equiv.swap i.castSucc i.succ)) := by
      intro v i ih
      let k := i.castSucc
      let k' := i.succ
      have hkk' : k.val + 1 = k'.val := by simp [k, k']
      have hkne : k ≠ k' := Fin.ne_of_val_ne (by omega)
      rcases lt_or_gt_of_ne (v.injective.ne hkne) with hlt | hgt
      · rw [weylTorusCocycle_mul_swap_of_lt s hkk' hlt (u₁ * u₂),
          weylTorusCocycle_mul_swap_of_lt s hkk' hlt u₁,
          weylTorusCocycle_mul_swap_of_lt s hkk' hlt u₂]
        have hrat := torusCocycle_comp_swap_ratio hs hkk' (u₁ ∘ ⇑v) (u₂ ∘ ⇑v)
        have hcomp₁ : (u₁ ∘ ⇑v) ∘ ⇑(Equiv.swap k k') = u₁ ∘ ⇑(v * Equiv.swap k k') := by rfl
        have hcomp₂ : (u₂ ∘ ⇑v) ∘ ⇑(Equiv.swap k k') = u₂ ∘ ⇑(v * Equiv.swap k k') := by rfl
        rw [hcomp₁, hcomp₂] at hrat
        simp only [Function.comp_apply] at hrat
        calc
          torusCocycle s (n + 1) u₁ u₂ *
              (weylTorusCocycle s (n + 1) v (u₁ * u₂) * s ((u₁ * u₂) (v k')) (-(u₁ * u₂) (v k)))
            = weylTorusCocycle s (n + 1) v u₁ * weylTorusCocycle s (n + 1) v u₂ *
                (torusCocycle s (n + 1) (u₁ ∘ ⇑v) (u₂ ∘ ⇑v) *
                  s (u₁ (v k') * u₂ (v k')) (-(u₁ (v k) * u₂ (v k)))) := by
              rw [← mul_assoc, ih]
              simp only [Pi.mul_apply, mul_assoc]
          _ = _ := by
              rw [hrat]
              set a₁ := weylTorusCocycle s (n + 1) v u₁
              set a₂ := weylTorusCocycle s (n + 1) v u₂
              set b₁ := s (u₁ (v k')) (-u₁ (v k))
              set b₂ := s (u₂ (v k')) (-u₂ (v k))
              set c₀ := torusCocycle s (n + 1) (u₁ ∘ ⇑(v * Equiv.swap k k'))
                (u₂ ∘ ⇑(v * Equiv.swap k k'))
              simp only [mul_assoc, mul_left_comm]
      · let v' : Equiv.Perm (Fin (n + 1)) := v * Equiv.swap k k'
        have hlt' : v' k < v' k' := by simpa [v'] using hgt
        have hv_eq : v = v' * Equiv.swap k k' := by simp [v']
        rw [hv_eq, weylTorusCocycle_mul_swap_of_lt s hkk' hlt' (u₁ * u₂),
          weylTorusCocycle_mul_swap_of_lt s hkk' hlt' u₁,
          weylTorusCocycle_mul_swap_of_lt s hkk' hlt' u₂] at ih
        have hrat := torusCocycle_comp_swap_ratio hs hkk' (u₁ ∘ ⇑v') (u₂ ∘ ⇑v')
        have hcomp₁ : (u₁ ∘ ⇑v') ∘ ⇑(Equiv.swap k k') = u₁ ∘ ⇑v := by
          rw [hv_eq]
          rfl
        have hcomp₂ : (u₂ ∘ ⇑v') ∘ ⇑(Equiv.swap k k') = u₂ ∘ ⇑v := by
          rw [hv_eq]
          rfl
        have hcomp₁' : u₁ ∘ ⇑(v' * Equiv.swap k k') = u₁ ∘ ⇑v := by rw [← hv_eq]
        have hcomp₂' : u₂ ∘ ⇑(v' * Equiv.swap k k') = u₂ ∘ ⇑v := by rw [← hv_eq]
        rw [hcomp₁, hcomp₂] at hrat
        rw [hcomp₁', hcomp₂'] at ih
        simp only [Function.comp_apply] at hrat
        apply mul_right_cancel (b := s (u₁ (v' k') * u₂ (v' k')) (-(u₁ (v' k) * u₂ (v' k))))
        calc
          torusCocycle s (n + 1) u₁ u₂ * weylTorusCocycle s (n + 1) v' (u₁ * u₂) *
              s (u₁ (v' k') * u₂ (v' k')) (-(u₁ (v' k) * u₂ (v' k)))
            = weylTorusCocycle s (n + 1) v' u₁ * s (u₁ (v' k')) (-u₁ (v' k)) *
                (weylTorusCocycle s (n + 1) v' u₂ * s (u₂ (v' k')) (-u₂ (v' k))) *
                torusCocycle s (n + 1) (u₁ ∘ ⇑v) (u₂ ∘ ⇑v) := by
              rw [mul_assoc]
              exact ih
          _ = weylTorusCocycle s (n + 1) v' u₁ * weylTorusCocycle s (n + 1) v' u₂ *
                (s (u₁ (v' k')) (-u₁ (v' k)) * s (u₂ (v' k')) (-u₂ (v' k)) *
                  torusCocycle s (n + 1) (u₁ ∘ ⇑v) (u₂ ∘ ⇑v)) := by
              set a₁ := weylTorusCocycle s (n + 1) v' u₁
              set a₂ := weylTorusCocycle s (n + 1) v' u₂
              set b₁ := s (u₁ (v' k')) (-u₁ (v' k))
              set b₂ := s (u₂ (v' k')) (-u₂ (v' k))
              set c₀ := torusCocycle s (n + 1) (u₁ ∘ ⇑v) (u₂ ∘ ⇑v)
              simp only [mul_assoc, mul_left_comm]
          _ = _ := by rw [← hrat, ← mul_assoc]
    have hw_mem : w⁻¹ ∈ Submonoid.closure
        (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    suffices hinv : ∀ z : Equiv.Perm (Fin (n + 1)),
        z ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) →
        torusCocycle s (n + 1) u₁ u₂ * weylTorusCocycle s (n + 1) (z⁻¹) (u₁ * u₂) =
          weylTorusCocycle s (n + 1) (z⁻¹) u₁ * weylTorusCocycle s (n + 1) (z⁻¹) u₂ *
            torusCocycle s (n + 1) (u₁ ∘ ⇑(z⁻¹ : Equiv.Perm (Fin (n + 1))))
              (u₂ ∘ ⇑(z⁻¹ : Equiv.Perm (Fin (n + 1)))) by
      simpa using hinv w⁻¹ hw_mem
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one =>
        simp
    | mul_left x hx y _ ih =>
        obtain ⟨i, rfl⟩ := hx
        have hinv_eq : (Equiv.swap i.castSucc i.succ * y)⁻¹ =
            y⁻¹ * Equiv.swap i.castSucc i.succ := by
          rw [_root_.mul_inv_rev, Equiv.swap_inv]
        rw [hinv_eq]
        exact hstep y⁻¹ i ih

/-- **Rank-One Coroot Cancellation**: whenever `u = pairUnits l l' u₁ u₂` has `u₁ * u₂ = 1` on an
adjacent pair `l, l'` and `w` maps adjacent `k, k'` to `l, l'`, `weylTorusCocycle` equals `1`. -/
theorem weylTorusCocycle_pairUnits_eq_one {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} {k k' l l' : Fin m} (hkk' : k.val + 1 = k'.val) (hll' : l.val + 1 = l'.val)
    {w : Equiv.Perm (Fin m)} (hwk : w k = l) (hwk' : w k' = l')
    {u₁ u₂ : Fˣ} (hu : u₁ * u₂ = 1) :
    weylTorusCocycle s m w (pairUnits l l' u₁ u₂) = 1 := by
  have hklt : k < k' := Fin.lt_def.mpr (by omega)
  have hllt : l < l' := Fin.lt_def.mpr (by omega)
  have hlne : l ≠ l' := hllt.ne
  have hsymm_l : w.symm l = k := by rw [← hwk, Equiv.symm_apply_apply]
  have hsymm_l' : w.symm l' = k' := by rw [← hwk', Equiv.symm_apply_apply]
  let u := pairUnits l l' u₁ u₂
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1)
  let A_idx := (Finset.univ : Finset (Fin m)).filter (fun a ↦ a < l ∧ k' < w.symm a)
  have hprod_rest : ∏ p ∈ S.filter (fun p ↦ ¬(p.2 = l ∨ p.2 = l')), s (u p.2) (-u p.1) = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp2 := (Finset.mem_filter.mp hp).2
    have hu1 : u p.2 = 1 := by simp [u, pairUnits, not_or.mp hp2]
    rw [hu1, hs.map_one_left]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.2 = l ∨ p.2 = l')
    (fun p ↦ s (u p.2) (-u p.1))).symm
  change ∏ p ∈ S, s (u p.2) (-u p.1) = 1
  rw [hsplit, hprod_rest, mul_one]
  have hdisj : Disjoint (S.filter fun p ↦ p.2 = l) (S.filter fun p ↦ p.2 = l') :=
    Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
      hlne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hunion : S.filter (fun p ↦ p.2 = l ∨ p.2 = l') =
      (S.filter fun p ↦ p.2 = l) ∪ (S.filter fun p ↦ p.2 = l') := by
    ext p
    simp [and_or_left]
  rw [hunion, Finset.prod_union hdisj]
  have hSl : ∏ p ∈ S.filter (fun p ↦ p.2 = l), s (u p.2) (-u p.1) =
      ∏ a ∈ A_idx, s (u l) (-u a) := by
    refine Finset.prod_bij (fun p _ ↦ p.1) ?_
      (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h ↦ by
        dsimp only at h
        exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
      ?_ (fun ⟨a, b⟩ hp ↦ by rw [(Finset.mem_filter.mp hp).2])
    · rintro ⟨a, b⟩ hp
      simp only [S, A_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hab, hinv⟩, rfl⟩
      rw [hsymm_l] at hinv
      have hne_k' : (w.symm a).val ≠ k'.val := Fin.val_ne_of_ne fun h ↦
        lt_asymm hllt ((by rw [← hwk', ← h, Equiv.apply_symm_apply] : a = l') ▸ hab)
      have hinv_val := Fin.lt_def.mp hinv
      exact ⟨hab, Fin.lt_def.mpr (by omega)⟩
    · intro a ha
      simp only [A_idx, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨(a, l), ?_, rfl⟩
      simp [S, ha.1, hsymm_l, hklt.trans ha.2]
  have hSl' : ∏ p ∈ S.filter (fun p ↦ p.2 = l'), s (u p.2) (-u p.1) =
      ∏ a ∈ A_idx, s (u l') (-u a) := by
    refine Finset.prod_bij (fun p _ ↦ p.1) ?_
      (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h ↦ by
        dsimp only at h
        exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
      ?_ (fun ⟨a, b⟩ hp ↦ by rw [(Finset.mem_filter.mp hp).2])
    · rintro ⟨a, b⟩ hp
      simp only [S, A_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hab, hinv⟩, rfl⟩
      rw [hsymm_l'] at hinv
      have hal : a.val ≠ l.val := Fin.val_ne_of_ne fun h ↦ by
        subst h
        exact lt_asymm hklt (hsymm_l ▸ hinv)
      have hab_val := Fin.lt_def.mp hab
      exact ⟨Fin.lt_def.mpr (by omega), hinv⟩
    · intro a ha
      simp only [A_idx, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨(a, l'), ?_, rfl⟩
      simp [S, ha.1.trans hllt, hsymm_l', ha.2]
  rw [hSl, hSl', ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha ↦ ?_
  have ha_lt := (Finset.mem_filter.mp ha).2.1
  have hua : u a = 1 := by simp [u, pairUnits, ha_lt.ne, (ha_lt.trans hllt).ne]
  have hul : u l = u₁ := by simp [u, pairUnits]
  have hul' : u l' = u₂ := by simp [u, pairUnits, hlne.symm]
  rw [hua, hul, hul', ← hs.map_mul_left, hu, hs.map_one_left]

/-- Extending two unit vectors by `1` at `Fin.last m` preserves `torusCocycle`. -/
theorem torusCocycle_snoc_one {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (m : ℕ) (d₁ d₂ : Fin m → Fˣ) :
    torusCocycle s (m + 1) (Fin.snoc d₁ (1 : Fˣ)) (Fin.snoc d₂ (1 : Fˣ)) =
      torusCocycle s m d₁ d₂ := by
  let d₁' : Fin (m + 1) → Fˣ := Fin.snoc d₁ (1 : Fˣ)
  let d₂' : Fin (m + 1) → Fˣ := Fin.snoc d₂ (1 : Fˣ)
  let P_big := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1 ≤ p.2
  have hsplit := (Finset.prod_filter_mul_prod_filter_not P_big (fun p ↦ p.2 ≠ Fin.last m)
    (fun p ↦ s (d₁' p.1) (d₂' p.2))).symm
  have hrest : ∏ p ∈ P_big.filter (fun p ↦ ¬p.2 ≠ Fin.last m), s (d₁' p.1) (d₂' p.2) = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp2 : p.2 = Fin.last m := not_not.mp (Finset.mem_filter.mp hp).2
    have hd2 : d₂' p.2 = 1 := by simp [d₂', hp2]
    rw [hd2, hs.map_one_right]
  change ∏ p ∈ P_big, s (d₁' p.1) (d₂' p.2) = _
  rw [hsplit, hrest, mul_one, torusCocycle]
  symm
  refine Finset.prod_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1)
        (Fin.castSucc_injective m (Prod.mk.inj h).2))
    ?_ (fun ⟨_, _⟩ _ ↦ by simp [d₁', d₂', Fin.snoc_castSucc])
  · rintro ⟨a, b⟩ hp
    simp only [P_big, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨Fin.castSucc_le_castSucc_iff.mpr hp, Fin.castSucc_ne_last b⟩
  · rintro ⟨a, b⟩ hp
    simp only [P_big, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · refine ⟨(a', b'), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.castSucc_le_castSucc_iff.mp hp.1
      · exact absurd hp.1 (Fin.castSucc_lt_last b').not_ge
    · exact absurd rfl hp.2

/-- Extending `w` by fixing `Fin.last m` and `u` by `1` at `Fin.last m` preserves
`weylTorusCocycle`. -/
theorem weylTorusCocycle_extend_snoc_one (s : Fˣ → Fˣ → A)
    (m : ℕ) (w : Equiv.Perm (Fin m)) (u : Fin m → Fˣ)
    (w_ext : Equiv.Perm (Fin (m + 1)))
    (hw_cast : ∀ i : Fin m, w_ext i.castSucc = (w i).castSucc)
    (hw_last : w_ext (Fin.last m) = Fin.last m) :
    weylTorusCocycle s (m + 1) w_ext (Fin.snoc u (1 : Fˣ)) = weylTorusCocycle s m w u := by
  let u' : Fin (m + 1) → Fˣ := Fin.snoc u (1 : Fˣ)
  have hsymm_cast : ∀ i : Fin m, w_ext.symm i.castSucc = (w.symm i).castSucc := fun i ↦
    w_ext.injective (by rw [Equiv.apply_symm_apply, hw_cast, Equiv.apply_symm_apply])
  have hsymm_last : w_ext.symm (Fin.last m) = Fin.last m :=
    w_ext.injective (by rw [Equiv.apply_symm_apply, hw_last])
  let S_big := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
    (fun p ↦ p.1 < p.2 ∧ w_ext.symm p.2 < w_ext.symm p.1)
  let S_small := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p ↦ p.1 < p.2 ∧ w.symm p.2 < w.symm p.1)
  change ∏ p ∈ S_big, s (u' p.2) (-u' p.1) = ∏ p ∈ S_small, s (u p.2) (-u p.1)
  symm
  refine Finset.prod_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1)
        (Fin.castSucc_injective m (Prod.mk.inj h).2))
    ?_ (fun ⟨_, _⟩ _ ↦ by simp [u', Fin.snoc_castSucc])
  · rintro ⟨a, b⟩ hp
    simp only [S_small, S_big, Finset.mem_filter, Finset.mem_univ, true_and, hsymm_cast] at hp ⊢
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hp.1, Fin.castSucc_lt_castSucc_iff.mpr hp.2⟩
  · rintro ⟨a, b⟩ hp
    simp only [S_big, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · refine ⟨(a', b'), ?_, rfl⟩
        simp only [S_small, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsymm_cast, hsymm_cast] at hp
        exact ⟨Fin.castSucc_lt_castSucc_iff.mp hp.1, Fin.castSucc_lt_castSucc_iff.mp hp.2⟩
      · exact absurd hp.1 (Fin.castSucc_lt_last b').not_gt
    · rw [hsymm_last] at hp
      exact absurd hp.2 (Fin.le_last (w_ext.symm a)).not_gt

/-- Concrete non-vacuity witness over `ℝ`: for `TauCeti.hilbertSymbol`, the `2 × 2` torus cocycle
evaluates at `(-1, -1)` to `-1 ≠ 1`. -/
theorem torusCocycle_hilbert_neg_one :
    torusCocycle (F := ℝ) TauCeti.hilbertSymbol 2 (fun _ ↦ -1) (fun _ ↦ -1) = -1 := by
  have hh : TauCeti.hilbertSymbol (-1 : ℝˣ) (-1 : ℝˣ) = -1 :=
    (TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1) (-1)).mpr ⟨by norm_num, by norm_num⟩
  have hcard : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p ↦ p.1 ≤ p.2).card = 3 := by
    decide
  rw [torusCocycle]
  simp only [hh, Finset.prod_const, hcard]
  decide

end MonomialCocycles

end PaperLib.Algebra.KTheory
