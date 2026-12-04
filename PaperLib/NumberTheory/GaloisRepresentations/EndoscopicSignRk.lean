module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarized Conjugate-Self-Dual Galois Representations, Sign Invariants, and Selmer Rank

This module develops polarized conjugate-self-dual Galois representations, the Bellaïche–Chenevier
sign invariant, endoscopic block-upper-triangular extensions, and Bloch–Kato Selmer dimension lower
bounds at odd-order central zeros, with closed rational realizations in ranks `2` and `3` and
hypothesis-sharpness counterexamples.

## Main declarations

* `NumberTheory.GaloisRepresentations.EndoscopicSignRk.IsPolarizedConjSelfDual`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.bellaiche_chenevier_sign_unique`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.even_rank_of_skew_symmetric`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.endoscopic_sign_symmetric_iff_odd`.
* `NumberTheory.GaloisRepresentations.EndoscopicSignRk.cocycleSubspace`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.galoisH1`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.blochKatoSelmer`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.endoscopicExtRep`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.endoscopic_sign_one_selmer_rank`,
  `NumberTheory.GaloisRepresentations.EndoscopicSignRk.selmer_finrank_ge_of_indep_cocycles`.

## Source correspondence

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque 324, Société Mathématique de France, 2009, Chapters 1–2 and 8–9.
* J. Bellaïche and G. Chenevier, *The sign of Galois representations attached to automorphic forms
  for unitary groups*, Compositio Mathematica 147 (2011), 1337–1352.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.EndoscopicSignRk

open Matrix (GeneralLinearGroup)

/-! ### 1. Polarized Conjugate-Self-Dual Representations and the Bellaïche–Chenevier Sign -/

section BellaicheChenevierSign
variable {G L : Type*} [Group G] [Field L] {m : ℕ}
private theorem conjDual_mul (ρ : G →* GeneralLinearGroup (Fin m) L) (μ : G →* Lˣ) (g h : G) :
    ((μ (g * h) : Lˣ) : L) • (ρ (g * h)⁻¹).val.transpose =
      (((μ g : Lˣ) : L) • (ρ g⁻¹).val.transpose) * (((μ h : Lˣ) : L) • (ρ h⁻¹).val.transpose) := by
  simp only [mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  rw [mul_comm ((μ h : Lˣ) : L) ((μ g : Lˣ) : L)]
/-- The `μ`-twisted contragredient representation `g ↦ μ(g) • ρ(g⁻¹)ᵀ` in `GL (Fin m) L`. -/
def conjDualRep (ρ : G →* GeneralLinearGroup (Fin m) L) (μ : G →* Lˣ) :
    G →* GeneralLinearGroup (Fin m) L where
  toFun g :=
    { val := ((μ g : Lˣ) : L) • (ρ g⁻¹).val.transpose
      inv := ((μ g⁻¹ : Lˣ) : L) • (ρ g⁻¹⁻¹).val.transpose
      val_inv := by rw [← conjDual_mul, mul_inv_cancel, map_one, Units.val_one, one_smul,
        inv_one, map_one, Units.val_one, Matrix.transpose_one]
      inv_val := by rw [← conjDual_mul, inv_mul_cancel, map_one, Units.val_one, one_smul,
        inv_one, map_one, Units.val_one, Matrix.transpose_one] }
  map_one' := Units.ext (by simp)
  map_mul' g h := by exact Units.ext (conjDual_mul ρ μ g h)
private theorem conjDualRep_val (ρ : G →* GeneralLinearGroup (Fin m) L) (μ : G →* Lˣ) (g : G) :
    (conjDualRep ρ μ g).val = ((μ g : Lˣ) : L) • (ρ g⁻¹).val.transpose := rfl
/-- Polarized conjugate-self-duality of `ρ` with pairing `J : GL (Fin m) L` and sign `ε`. -/
def IsPolarizedConjSelfDual (c : G ≃* G) (ρ : G →* GeneralLinearGroup (Fin m) L) (μ : G →* Lˣ)
    (J : GeneralLinearGroup (Fin m) L) (ε : L) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ J.val.transpose = ε • J.val ∧
    ∀ g : G, J.val * (ρ (c g)).val * (↑J⁻¹ : Matrix (Fin m) (Fin m) L) =
      ((μ g : Lˣ) : L) • (ρ g⁻¹).val.transpose
/-- Congruence transformation `Pᵀ J P` of an invertible pairing matrix `J : GL (Fin m) L`. -/
def congruenceGL (P J : GeneralLinearGroup (Fin m) L) : GeneralLinearGroup (Fin m) L :=
  ({ val := P.val.transpose, inv := (↑P⁻¹ : Matrix (Fin m) (Fin m) L).transpose
     val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
     inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one] } :
      GeneralLinearGroup (Fin m) L) * J * P
private theorem congruenceGL_val (P J : GeneralLinearGroup (Fin m) L) :
    (congruenceGL P J).val = P.val.transpose * J.val * P.val := rfl
private theorem congruenceGL_mul (P Q J : GeneralLinearGroup (Fin m) L) :
    congruenceGL (P * Q) J = congruenceGL Q (congruenceGL P J) :=
  Units.ext (by simp only [congruenceGL_val, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])
/-- Basis-conjugated representation `g ↦ P⁻¹ ρ(g) P`. -/
def conjugateRep (P : GeneralLinearGroup (Fin m) L) (ρ : G →* GeneralLinearGroup (Fin m) L) :
    G →* GeneralLinearGroup (Fin m) L := (MulAut.conj P⁻¹).toMonoidHom.comp ρ
private theorem conjugateRep_val (P : GeneralLinearGroup (Fin m) L)
    (ρ : G →* GeneralLinearGroup (Fin m) L) (g : G) :
    (conjugateRep P ρ g).val = (↑P⁻¹ : Matrix (Fin m) (Fin m) L) * (ρ g).val * P.val := by
  simp [conjugateRep, Matrix.mul_assoc]
/-- Homomorphism-level characterization of `IsPolarizedConjSelfDual` via `conjDualRep`. -/
theorem isPolarized_iff_conj_eq_conjDualRep (c : G ≃* G) (ρ : G →* GeneralLinearGroup (Fin m) L)
    (μ : G →* Lˣ) (J : GeneralLinearGroup (Fin m) L) (ε : L) :
    IsPolarizedConjSelfDual c ρ μ J ε ↔ (ε = 1 ∨ ε = -1) ∧ J.val.transpose = ε • J.val ∧
      conjugateRep J⁻¹ (ρ.comp c.toMonoidHom) = conjDualRep ρ μ := by
  refine ⟨fun ⟨hε, hJ, hpol⟩ ↦ ⟨hε, hJ, ?_⟩, fun ⟨hε, hJ, hhom⟩ ↦ ⟨hε, hJ, fun g ↦ ?_⟩⟩
  · exact MonoidHom.ext fun g ↦ Units.ext (by
      simpa [conjugateRep_val, conjDualRep_val, Matrix.mul_assoc] using hpol g)
  · simpa [conjugateRep_val, conjDualRep_val, Matrix.mul_assoc] using
      congrArg (fun (f : G →* GeneralLinearGroup (Fin m) L) ↦ (f g).val) hhom
private theorem inv_transpose_smul {J : GeneralLinearGroup (Fin m) L} {ε : L}
    (hε : ε = 1 ∨ ε = -1) (hJ : J.val.transpose = ε • J.val) :
    (↑J⁻¹ : Matrix (Fin m) (Fin m) L).transpose = ε • (↑J⁻¹ : Matrix (Fin m) (Fin m) L) := by
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl
    exacts [by ring, by ring]
  have h1 : J.val.transpose * (↑J⁻¹ : Matrix (Fin m) (Fin m) L).transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : (ε • (↑J⁻¹ : Matrix (Fin m) (Fin m) L)) * J.val.transpose = 1 := by
    rw [hJ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε_sq, one_smul, Units.inv_mul]
  calc
    (↑J⁻¹ : Matrix (Fin m) (Fin m) L).transpose =
        ((ε • (↑J⁻¹ : Matrix _ _ L)) * J.val.transpose) * (↑J⁻¹ : Matrix _ _ L).transpose := by
      rw [h2, one_mul]
    _ = ε • (↑J⁻¹ : Matrix (Fin m) (Fin m) L) := by rw [Matrix.mul_assoc, h1, mul_one]
/-- In any field `L` of prime characteristic `p` with `3 ≤ p`, `(2 : L) ≠ 0`. -/
theorem two_ne_zero_of_odd_prime_char {p : ℕ} [CharP L p] [Fact p.Prime] (hp : 3 ≤ p) :
    (2 : L) ≠ 0 := fun h2 ↦ by
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
  exacts [(Fact.out : Nat.Prime 1).ne_one rfl, by omega]
private theorem gl_entry_exists_ne_zero (hm : 1 ≤ m) (J : GeneralLinearGroup (Fin m) L) :
    ∃ i j : Fin m, J.val i j ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmul := congrFun (congrFun (Units.mul_inv J) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [show J.val = 0 from Matrix.ext hall, Matrix.zero_mul, Matrix.zero_apply,
    Matrix.one_apply_eq] at hmul
  exact zero_ne_one hmul
/-- Any scalar `ε` with `Jᵀ = ε • J` for `J : GL (Fin m) L` (`1 ≤ m`) satisfies `ε ^ 2 = 1`. -/
theorem transpose_smul_forces_sq_one (hm : 1 ≤ m) (J : GeneralLinearGroup (Fin m) L) {ε : L}
    (hJ : J.val.transpose = ε • J.val) : ε ^ 2 = 1 := by
  obtain ⟨i, j, hij⟩ := gl_entry_exists_ne_zero hm J
  have htt : J.val = (ε ^ 2) • J.val :=
    calc
      J.val = J.val.transpose.transpose := (Matrix.transpose_transpose J.val).symm
      _ = (ε ^ 2) • J.val := by rw [hJ, Matrix.transpose_smul, hJ, smul_smul, sq]
  have hentry : J.val i j = ε ^ 2 * J.val i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun htt i) j
  rcases mul_eq_zero.mp (by linear_combination -hentry : (ε ^ 2 - 1) * J.val i j = 0) with h | hz
  exacts [by linear_combination h, False.elim (hij hz)]
/-- Any scalar `ε` with `Jᵀ = ε • J` for `J : GL (Fin m) L` (`1 ≤ m`) lies in `{1, -1}`. -/
theorem transpose_smul_mem_pm_one (hm : 1 ≤ m) (J : GeneralLinearGroup (Fin m) L) {ε : L}
    (hJ : J.val.transpose = ε • J.val) : ε = 1 ∨ ε = -1 :=
  sq_eq_one_iff.mp (transpose_smul_forces_sq_one hm J hJ)
/-- Uniqueness of the Bellaïche–Chenevier sign: `Jᵀ = ε₁ • J` and `Jᵀ = ε₂ • J` imply `ε₁ = ε₂`. -/
theorem bellaiche_chenevier_sign_unique (hm : 1 ≤ m) (J : GeneralLinearGroup (Fin m) L)
    {ε₁ ε₂ : L} (h₁ : J.val.transpose = ε₁ • J.val) (h₂ : J.val.transpose = ε₂ • J.val) :
    ε₁ = ε₂ := by
  obtain ⟨i, j, hij⟩ := gl_entry_exists_ne_zero hm J
  have heq : ε₁ * J.val i j = ε₂ * J.val i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (h₁.symm.trans h₂) i) j
  rcases mul_eq_zero.mp (by linear_combination heq : (ε₁ - ε₂) * J.val i j = 0) with hd | hz
  exacts [sub_eq_zero.mp hd, False.elim (hij hz)]
/-- When `1 ≤ m` and `(2 : L) ≠ 0`, no `J : GL (Fin m) L` is both symmetric and skew-symmetric. -/
theorem symm_ne_skew_of_two_ne_zero (hm : 1 ≤ m) (h2 : (2 : L) ≠ 0)
    (J : GeneralLinearGroup (Fin m) L) :
    ¬ (J.val.transpose = J.val ∧ J.val.transpose = -J.val) := by
  rintro ⟨hsym, hskew⟩
  have h1 : J.val.transpose = (1 : L) • J.val := by rwa [one_smul]
  have hneg : J.val.transpose = (-1 : L) • J.val := by rwa [neg_one_smul]
  exact h2 (by linear_combination bellaiche_chenevier_sign_unique hm J h1 hneg)
private theorem congruenceGL_transpose_smul_iff (P J : GeneralLinearGroup (Fin m) L) (ε : L) :
    (congruenceGL P J).val.transpose = ε • (congruenceGL P J).val ↔
      J.val.transpose = ε • J.val := by
  have step : ∀ Q K : GeneralLinearGroup (Fin m) L, K.val.transpose = ε • K.val →
      (congruenceGL Q K).val.transpose = ε • (congruenceGL Q K).val := fun Q K hK ↦ by
    simp only [congruenceGL_val, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  refine ⟨fun h ↦ ?_, step P J⟩
  have hback := step P⁻¹ (congruenceGL P J) h
  rwa [← congruenceGL_mul, mul_inv_cancel, show congruenceGL 1 J = J from
    Units.ext (by simp [congruenceGL])] at hback
/-- Polarized conjugate-self-duality is preserved under `GL (Fin m) L` change of basis. -/
theorem isPolarized_congruenceGL {c : G ≃* G} {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ}
    {J : GeneralLinearGroup (Fin m) L} {ε : L} (P : GeneralLinearGroup (Fin m) L)
    (hpol : IsPolarizedConjSelfDual c ρ μ J ε) :
    IsPolarizedConjSelfDual c (conjugateRep P ρ) μ (congruenceGL P J) ε := by
  rcases hpol with ⟨hε, hJ, hinter⟩
  refine ⟨hε, (congruenceGL_transpose_smul_iff P J ε).mpr hJ, fun g ↦ ?_⟩
  have hinv : (↑(congruenceGL P J)⁻¹ : Matrix (Fin m) (Fin m) L) =
      (↑P⁻¹ : Matrix (Fin m) (Fin m) L) * (↑J⁻¹ : Matrix (Fin m) (Fin m) L) *
        (↑P⁻¹ : Matrix (Fin m) (Fin m) L).transpose := by
    simp [congruenceGL, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [congruenceGL_val, conjugateRep_val, conjugateRep_val, hinv]
  have hassoc : P.val.transpose * J.val * P.val *
      ((↑P⁻¹ : Matrix (Fin m) (Fin m) L) * (ρ (c g)).val * P.val) *
      ((↑P⁻¹ : Matrix (Fin m) (Fin m) L) * (↑J⁻¹ : Matrix (Fin m) (Fin m) L) *
        (↑P⁻¹ : Matrix (Fin m) (Fin m) L).transpose) =
      P.val.transpose * (J.val * (P.val * (↑P⁻¹ : Matrix (Fin m) (Fin m) L)) * (ρ (c g)).val *
        (P.val * (↑P⁻¹ : Matrix (Fin m) (Fin m) L)) * (↑J⁻¹ : Matrix (Fin m) (Fin m) L)) *
        (↑P⁻¹ : Matrix (Fin m) (Fin m) L).transpose := by simp only [Matrix.mul_assoc]
  rw [hassoc, Units.mul_inv, mul_one, mul_one, hinter g]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
/-- Basis-change invariance of the Bellaïche–Chenevier sign `ε` when `1 ≤ m`. -/
theorem sign_invariant_congruenceGL (hm : 1 ≤ m) {c : G ≃* G}
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J P : GeneralLinearGroup (Fin m) L}
    {ε₁ ε₂ : L} (h₁ : IsPolarizedConjSelfDual c ρ μ J ε₁)
    (h₂ : IsPolarizedConjSelfDual c (conjugateRep P ρ) μ (congruenceGL P J) ε₂) : ε₁ = ε₂ :=
  bellaiche_chenevier_sign_unique hm (congruenceGL P J) (isPolarized_congruenceGL P h₁).2.1 h₂.2.1
/-- When `1 ≤ m` and `c` is involutive, any polarized representation has `μ(c(g)) = μ(g)`. -/
theorem multiplier_conj_invariant (hm : 1 ≤ m) {c : G ≃* G} (hc : Function.Involutive c)
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J : GeneralLinearGroup (Fin m) L} {ε : L}
    (hpol : IsPolarizedConjSelfDual c ρ μ J ε) (g : G) : μ (c g) = μ g := by
  have hJinv_t := inv_transpose_smul hpol.1 hpol.2.1
  rcases hpol with ⟨hε, hJ, hinter⟩
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl
    exacts [by ring, by ring]
  have ht := congrArg Matrix.transpose (hinter g)
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose, hJ,
    hJinv_t] at ht
  have htrans : (↑J⁻¹ : Matrix _ _ L) * (ρ (c g)).val.transpose * J.val =
      ((μ g : Lˣ) : L) • (ρ g⁻¹).val := by
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε_sq, Matrix.mul_assoc] using ht
  have hcg : (ρ (c g)).val.transpose =
      ((μ g : Lˣ) : L) • (J.val * (ρ g⁻¹).val * (↑J⁻¹ : Matrix _ _ L)) := by
    calc
      (ρ (c g)).val.transpose =
          J.val * ((↑J⁻¹ : Matrix _ _ L) * (ρ (c g)).val.transpose * J.val) * ↑J⁻¹ := by
        simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
        rw [← Matrix.mul_assoc, Units.mul_inv, one_mul]
      _ = ((μ g : Lˣ) : L) • (J.val * (ρ g⁻¹).val * (↑J⁻¹ : Matrix _ _ L)) := by
        rw [htrans]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hstep := hinter (c g)⁻¹
  rw [show c (c g)⁻¹ = g⁻¹ by rw [c.map_inv, hc g], inv_inv, hcg, smul_smul, μ.map_inv] at hstep
  let M : GeneralLinearGroup (Fin m) L := conjugateRep J⁻¹ ρ g⁻¹
  rw [show J.val * (ρ g⁻¹).val * ↑J⁻¹ = M.val by rw [conjugateRep_val, inv_inv, Matrix.mul_assoc]]
    at hstep
  obtain ⟨i, j, hij⟩ := gl_entry_exists_ne_zero hm M
  have hentry : M.val i j = (((μ (c g))⁻¹ : Lˣ) : L) * ((μ g : Lˣ) : L) * M.val i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hstep i) j
  rcases mul_eq_zero.mp (by linear_combination -hentry :
      ((((μ (c g))⁻¹ : Lˣ) : L) * ((μ g : Lˣ) : L) - 1) * M.val i j = 0) with hu | hz
  exacts [inv_mul_eq_one.mp (Units.ext (by simpa [Units.val_mul] using sub_eq_zero.mp hu)),
    False.elim (hij hz)]
/-- Determinant parity: when `(2 : L) ≠ 0`, any skew-symmetric `J : GL (Fin m) L` has `Even m`. -/
theorem even_rank_of_skew_symmetric (h2 : (2 : L) ≠ 0) (J : GeneralLinearGroup (Fin m) L)
    (hskew : J.val.transpose = (-1 : L) • J.val) : Even m := by
  have hdet : J.val.det = (-1 : L) ^ m * J.val.det :=
    calc
      J.val.det = J.val.transpose.det := (Matrix.det_transpose J.val).symm
      _ = (-1 : L) ^ m * J.val.det := by rw [hskew, Matrix.det_smul, Fintype.card_fin]
  have hpow : (-1 : L) ^ m = 1 := by
    rcases mul_eq_zero.mp (by linear_combination -hdet : ((-1 : L) ^ m - 1) * J.val.det = 0) with
      hp | hz
    exacts [sub_eq_zero.mp hp, False.elim (GeneralLinearGroup.det_ne_zero J hz)]
  by_contra hnot_even
  rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hnot_even)] at hpow
  exact h2 (by linear_combination -hpow)
/-- Central functional-equation root-number sign `(-1 : ℤ) ^ ordHalf` attached to `ordHalf : ℕ`. -/
def analyticRootSign (ordHalf : ℕ) : ℤ := (-1 : ℤ) ^ ordHalf
/-- `Odd ordHalf` holds if and only if `(-1 : ℤ) ^ ordHalf = -1`. -/
theorem odd_iff_neg_one_pow_eq_neg_one (ordHalf : ℕ) : Odd ordHalf ↔ (-1 : ℤ) ^ ordHalf = -1 := by
  refine ⟨Odd.neg_one_pow, fun h ↦ ?_⟩
  by_contra hnot
  rw [Even.neg_one_pow (Nat.not_odd_iff_even.mp hnot)] at h
  omega
/-- `Odd ordHalf` holds if and only if `analyticRootSign ordHalf = -1`. -/
theorem odd_iff_analyticRootSign (ordHalf : ℕ) : Odd ordHalf ↔ analyticRootSign ordHalf = -1 :=
  odd_iff_neg_one_pow_eq_neg_one ordHalf
/-- Endoscopic packet sign `-((-1 : R) ^ ordHalf)` attached to central vanishing order `ordHalf`. -/
def endoscopicPacketSign (R : Type*) [Ring R] (ordHalf : ℕ) : R := -((-1 : R) ^ ordHalf)
private theorem endoscopicPacketSign_eq_one_of_odd {R : Type*} [Ring R] {ordHalf : ℕ}
    (hodd : Odd ordHalf) : endoscopicPacketSign R ordHalf = 1 := by
  rw [endoscopicPacketSign, Odd.neg_one_pow hodd, neg_neg]
private theorem endoscopicPacketSign_eq_neg_of_even {R : Type*} [Ring R] {ordHalf : ℕ}
    (heven : Even ordHalf) : endoscopicPacketSign R ordHalf = -1 := by
  rw [endoscopicPacketSign, Even.neg_one_pow heven]
/-- Endoscopic packet sign compatibility: under `1 ≤ m` and `(2 : L) ≠ 0`, `Odd ordHalf` holds if
and only if `Jᵀ = J`. -/
theorem endoscopic_sign_symmetric_iff_odd (hm : 1 ≤ m) (h2 : (2 : L) ≠ 0) {c : G ≃* G}
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J : GeneralLinearGroup (Fin m) L}
    {ordHalf : ℕ} (hpol : IsPolarizedConjSelfDual c ρ μ J (endoscopicPacketSign L ordHalf)) :
    Odd ordHalf ↔ J.val.transpose = J.val := by
  refine ⟨fun hodd ↦ ?_, fun hsym ↦ ?_⟩
  · have hsign := hpol.2.1
    rwa [endoscopicPacketSign_eq_one_of_odd hodd, one_smul] at hsign
  · have heq := bellaiche_chenevier_sign_unique hm J hpol.2.1 (by rwa [one_smul])
    by_contra hnot
    rw [endoscopicPacketSign_eq_neg_of_even (Nat.not_odd_iff_even.mp hnot)] at heq
    exact h2 (by linear_combination -heq)
/-- In odd rank `Odd m` with `(2 : L) ≠ 0`, endoscopic sign compatibility forces `Odd ordHalf`. -/
theorem odd_ordHalf_of_odd_rank_polarized (hodd_m : Odd m) (h2 : (2 : L) ≠ 0) {c : G ≃* G}
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J : GeneralLinearGroup (Fin m) L}
    {ordHalf : ℕ} (hpol : IsPolarizedConjSelfDual c ρ μ J (endoscopicPacketSign L ordHalf)) :
    Odd ordHalf := by
  by_contra hnot
  have hJ := hpol.2.1
  rw [endoscopicPacketSign_eq_neg_of_even (Nat.not_odd_iff_even.mp hnot)] at hJ
  exact (Nat.not_even_iff_odd.mpr hodd_m) (even_rank_of_skew_symmetric h2 J hJ)

end BellaicheChenevierSign

/-! ### 2. Concrete Galois 1-Cocycles, Coboundaries, and Bloch–Kato Selmer Subspaces -/

section GaloisCocyclesAndSelmer
variable {G L V : Type*} [Group G] [Field L] {m : ℕ}
/-- The `G`-invariant subspace `H⁰(G, ρ) = {v : Fin m → L | ∀ g, ρ(g) v = v}`. -/
def fixedSubspace (ρ : G →* GeneralLinearGroup (Fin m) L) : Submodule L (Fin m → L) where
  carrier := {v | ∀ g : G, (ρ g).val.mulVec v = v}
  zero_mem' _ := by simp
  add_mem' {v w} hv hw g := by rw [Matrix.mulVec_add, hv g, hw g]
  smul_mem' a {v} hv g := by rw [Matrix.mulVec_smul, hv g]
/-- Concrete `L`-subspace `Z¹(G, ρ)` of 1-cocycles `u(g h) = u(g) + ρ(g) u(h)`. -/
def cocycleSubspace (ρ : G →* GeneralLinearGroup (Fin m) L) : Submodule L (G → (Fin m → L)) where
  carrier := {u | ∀ g h : G, u (g * h) = u g + (ρ g).val.mulVec (u h)}
  zero_mem' _ _ := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ g h := by
    simp only [Pi.add_apply, hu₁ g h, hu₂ g h, Matrix.mulVec_add]
    abel
  smul_mem' a {u} hu g h := by simp only [Pi.smul_apply, hu g h, Matrix.mulVec_smul, smul_add]
private theorem cocycle_apply_one {ρ : G →* GeneralLinearGroup (Fin m) L} {u : G → (Fin m → L)}
    (hu : u ∈ cocycleSubspace ρ) : u 1 = 0 := by
  have h1 := hu 1 1
  simp only [mul_one, map_one, Units.val_one, Matrix.one_mulVec] at h1
  exact left_eq_add.mp h1
private theorem cocycle_apply_inv {ρ : G →* GeneralLinearGroup (Fin m) L} {u : G → (Fin m → L)}
    (hu : u ∈ cocycleSubspace ρ) (g : G) : u g⁻¹ = -((ρ g⁻¹).val.mulVec (u g)) := by
  have hinv := hu g⁻¹ g
  rw [inv_mul_cancel, cocycle_apply_one hu] at hinv
  exact eq_neg_of_add_eq_zero_left hinv.symm
/-- Subgroup `{g : G | u(g) = 0}` where a 1-cocycle `u` vanishes. -/
def cocycleZeroSubgroup (ρ : G →* GeneralLinearGroup (Fin m) L) (u : cocycleSubspace ρ) :
    Subgroup G where
  carrier := {g | u.1 g = 0}
  one_mem' := by exact cocycle_apply_one u.2
  mul_mem' {g h} hg hh := by
    change u.1 (g * h) = 0
    rw [u.2 g h, hg, hh, Matrix.mulVec_zero, add_zero]
  inv_mem' {g} hg := by
    change u.1 g⁻¹ = 0
    rw [cocycle_apply_inv u.2 g, hg, Matrix.mulVec_zero, neg_zero]
/-- Vanishing of a 1-cocycle at `g` implies `Subgroup.zpowers g ≤ cocycleZeroSubgroup ρ u`. -/
theorem zpowers_le_cocycleZeroSubgroup (ρ : G →* GeneralLinearGroup (Fin m) L)
    (u : cocycleSubspace ρ) {g : G} (hg : u.1 g = 0) :
    Subgroup.zpowers g ≤ cocycleZeroSubgroup ρ u := Subgroup.zpowers_le.mpr hg
private theorem cocycle_ext_of_closure_eq_top {ρ : G →* GeneralLinearGroup (Fin m) L} {S : Set G}
    (hS : Subgroup.closure S = ⊤) {u₁ u₂ : cocycleSubspace ρ} (heq : ∀ g ∈ S, u₁.1 g = u₂.1 g) :
    u₁ = u₂ := by
  have htop : Subgroup.closure S ≤ cocycleZeroSubgroup ρ (u₁ - u₂) :=
    (Subgroup.closure_le (cocycleZeroSubgroup ρ (u₁ - u₂))).mpr
      fun g hg ↦ sub_eq_zero.mpr (heq g hg)
  rw [hS] at htop
  ext g i
  have hg : u₁.1 g - u₂.1 g = 0 := htop (Subgroup.mem_top g)
  exact congrFun (sub_eq_zero.mp hg) i
/-- Finite generation of `G` implies `Module.Finite L (cocycleSubspace ρ)`. -/
theorem moduleFinite_cocycle_of_fg {ι : Type*} [Finite ι] (ρ : G →* GeneralLinearGroup (Fin m) L)
    (gen : ι → G) (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Module.Finite L (cocycleSubspace ρ) := by
  let evalMap : cocycleSubspace ρ →ₗ[L] (ι → (Fin m → L)) :=
    { toFun := fun u i ↦ u.1 (gen i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective evalMap fun u₁ u₂ h ↦ cocycle_ext_of_closure_eq_top hgen ?_
  rintro g ⟨i, rfl⟩
  exact congrFun h i
/-- Coboundary linear operator `v ↦ (g ↦ ρ(g) v - v)`. -/
def coboundaryLinear (ρ : G →* GeneralLinearGroup (Fin m) L) :
    (Fin m → L) →ₗ[L] (G → (Fin m → L)) where
  toFun v g := (ρ g).val.mulVec v - v
  map_add' v w := funext fun g ↦ funext fun i ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add]
    ring
  map_smul' a v := funext fun g ↦ funext fun i ↦ by
    simp only [Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_smul, RingHom.id_apply, smul_eq_mul]
    ring
/-- Pointwise evaluation of `coboundaryLinear ρ v`. -/
@[scoped simp]
theorem coboundaryLinear_apply (ρ : G →* GeneralLinearGroup (Fin m) L) (v : Fin m → L)
    (g : G) : coboundaryLinear ρ v g = (ρ g).val.mulVec v - v := rfl
private theorem coboundary_eq_zero_of_mem_ker {ρ : G →* GeneralLinearGroup (Fin m) L}
    (v : Fin m → L) {g : G} (hg : g ∈ ρ.ker) : coboundaryLinear ρ v g = 0 := by
  rw [coboundaryLinear_apply, MonoidHom.mem_ker.mp hg, Units.val_one, Matrix.one_mulVec, sub_self]
/-- Non-splitting criterion: if `g ∈ ker ρ` and `u g ≠ 0`, then `u ∉ range (coboundaryLinear ρ)`. -/
theorem not_coboundary_of_ker_ne_zero {ρ : G →* GeneralLinearGroup (Fin m) L} {u : G → (Fin m → L)}
    {g : G} (hg : g ∈ ρ.ker) (hu : u g ≠ 0) : u ∉ LinearMap.range (coboundaryLinear ρ) := by
  rintro ⟨v, hv⟩
  rw [← hv, coboundary_eq_zero_of_mem_ker v hg] at hu
  exact hu rfl
/-- Inclusion `range (coboundaryLinear ρ) ≤ cocycleSubspace ρ`. -/
theorem range_coboundary_le_cocycle (ρ : G →* GeneralLinearGroup (Fin m) L) :
    LinearMap.range (coboundaryLinear ρ) ≤ cocycleSubspace ρ := by
  rintro u ⟨v, rfl⟩ g h
  simp only [coboundaryLinear_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, map_mul,
    Units.val_mul]
  abel
/-- Exact kernel identification `ker (coboundaryLinear ρ) = fixedSubspace ρ`. -/
theorem ker_coboundary_eq_fixedSubspace (ρ : G →* GeneralLinearGroup (Fin m) L) :
    LinearMap.ker (coboundaryLinear ρ) = fixedSubspace ρ := by
  ext v
  exact ⟨fun h g ↦ sub_eq_zero.mp (congrFun h g), fun h ↦ funext fun g ↦ sub_eq_zero.mpr (h g)⟩
/-- `coboundaryLinear ρ` is injective if and only if `fixedSubspace ρ = ⊥`. -/
theorem injective_coboundary_iff_bot (ρ : G →* GeneralLinearGroup (Fin m) L) :
    Function.Injective (coboundaryLinear ρ) ↔ fixedSubspace ρ = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ker_coboundary_eq_fixedSubspace]
/-- Rank-nullity: `finrank L (fixedSubspace ρ) + finrank L (range (coboundaryLinear ρ)) = m`. -/
theorem finrank_fixed_add_range_coboundary (ρ : G →* GeneralLinearGroup (Fin m) L) :
    Module.finrank L (fixedSubspace ρ) +
      Module.finrank L (LinearMap.range (coboundaryLinear ρ)) = m := by
  rw [← ker_coboundary_eq_fixedSubspace, add_comm]
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker (coboundaryLinear ρ)
/-- Coboundary subspace `B¹(G, ρ) ≤ cocycleSubspace ρ`. -/
def coboundarySubspace (ρ : G →* GeneralLinearGroup (Fin m) L) : Submodule L (cocycleSubspace ρ) :=
  (LinearMap.range (coboundaryLinear ρ)).comap (cocycleSubspace ρ).subtype
/-- When `fixedSubspace ρ = ⊥`, `finrank L (coboundarySubspace ρ) = m`. -/
theorem finrank_coboundarySubspace_of_bot {ρ : G →* GeneralLinearGroup (Fin m) L}
    (hbot : fixedSubspace ρ = ⊥) : Module.finrank L (coboundarySubspace ρ) = m := by
  have hmap : Submodule.map (cocycleSubspace ρ).subtype (coboundarySubspace ρ) =
      LinearMap.range (coboundaryLinear ρ) := by
    rw [coboundarySubspace, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]
    exact range_coboundary_le_cocycle ρ
  have hr := finrank_fixed_add_range_coboundary ρ
  rw [hbot, finrank_bot, zero_add, ← hmap] at hr
  exact (Submodule.equivMapOfInjective (cocycleSubspace ρ).subtype Subtype.val_injective
    (coboundarySubspace ρ)).finrank_eq.trans hr
/-- Concrete first Galois cohomology `H¹(G, ρ) := cocycleSubspace ρ ⧸ coboundarySubspace ρ`. -/
def galoisH1 (ρ : G →* GeneralLinearGroup (Fin m) L) : Type _ :=
  cocycleSubspace ρ ⧸ coboundarySubspace ρ
/-- Scoped additive group instance on `galoisH1 ρ`. -/
scoped instance instAddCommGroupGaloisH1 (ρ : G →* GeneralLinearGroup (Fin m) L) :
    AddCommGroup (galoisH1 ρ) :=
  inferInstanceAs (AddCommGroup (cocycleSubspace ρ ⧸ coboundarySubspace ρ))
/-- Scoped `L`-module instance on `galoisH1 ρ`. -/
scoped instance instModuleGaloisH1 (ρ : G →* GeneralLinearGroup (Fin m) L) :
    Module L (galoisH1 ρ) := inferInstanceAs (Module L (cocycleSubspace ρ ⧸ coboundarySubspace ρ))
/-- Canonical quotient projection `cocycleSubspace ρ →ₗ[L] galoisH1 ρ`. -/
def cohomologyMk (ρ : G →* GeneralLinearGroup (Fin m) L) : cocycleSubspace ρ →ₗ[L] galoisH1 ρ :=
  Submodule.mkQ (coboundarySubspace ρ)
private theorem cohomologyMk_surjective (ρ : G →* GeneralLinearGroup (Fin m) L) :
    Function.Surjective (cohomologyMk ρ) := Submodule.mkQ_surjective (coboundarySubspace ρ)
private theorem ker_cohomologyMk (ρ : G →* GeneralLinearGroup (Fin m) L) :
    LinearMap.ker (cohomologyMk ρ) = coboundarySubspace ρ :=
  Submodule.ker_mkQ (coboundarySubspace ρ)
/-- `cohomologyMk ρ u = 0` if and only if `u.1` lies in `range (coboundaryLinear ρ)`. -/
theorem cohomologyMk_eq_zero_iff (ρ : G →* GeneralLinearGroup (Fin m) L) (u : cocycleSubspace ρ) :
    cohomologyMk ρ u = 0 ↔ u.1 ∈ LinearMap.range (coboundaryLinear ρ) := by
  rw [← LinearMap.mem_ker, ker_cohomologyMk]
  rfl
/-- Finite-dimensionality passes from `cocycleSubspace ρ` to `galoisH1 ρ`. -/
theorem moduleFinite_galoisH1 (ρ : G →* GeneralLinearGroup (Fin m) L)
    [Module.Finite L (cocycleSubspace ρ)] : Module.Finite L (galoisH1 ρ) :=
  Module.Finite.of_surjective (cohomologyMk ρ) (cohomologyMk_surjective ρ)
/-- Dimension formula `finrank (galoisH1 ρ) + finrank (coboundarySubspace ρ) = finrank Z¹(G, ρ)`. -/
theorem finrank_galoisH1_add_coboundary (ρ : G →* GeneralLinearGroup (Fin m) L)
    [Module.Finite L (cocycleSubspace ρ)] :
    Module.finrank L (galoisH1 ρ) + Module.finrank L (coboundarySubspace ρ) =
      Module.finrank L (cocycleSubspace ρ) :=
  Submodule.finrank_quotient_add_finrank (coboundarySubspace ρ)
/-- Restriction of 1-cocycles to a subgroup `H : Subgroup G`. -/
def restrictCocycle (ρ : G →* GeneralLinearGroup (Fin m) L) (H : Subgroup G) :
    cocycleSubspace ρ →ₗ[L] cocycleSubspace (ρ.comp H.subtype) where
  toFun u := ⟨fun h ↦ u.1 h.1, fun h₁ h₂ ↦ u.2 h₁.1 h₂.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Canonical cohomology restriction map `galoisH1 ρ →ₗ[L] galoisH1 (ρ.comp H.subtype)`. -/
def resH1 (ρ : G →* GeneralLinearGroup (Fin m) L) (H : Subgroup G) :
    galoisH1 ρ →ₗ[L] galoisH1 (ρ.comp H.subtype) :=
  Submodule.liftQ (coboundarySubspace ρ)
    ((cohomologyMk (ρ.comp H.subtype)).comp (restrictCocycle ρ H)) fun u ⟨v, hv⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, cohomologyMk_eq_zero_iff]
      exact ⟨v, funext fun h ↦ funext fun i ↦ congrFun (congrFun hv h.1) i⟩
/-- Compatibility of `resH1` with `cohomologyMk`. -/
@[scoped simp]
theorem resH1_cohomologyMk (ρ : G →* GeneralLinearGroup (Fin m) L) (H : Subgroup G)
    (u : cocycleSubspace ρ) :
    resH1 ρ H (cohomologyMk ρ u) = cohomologyMk (ρ.comp H.subtype) (restrictCocycle ρ H u) :=
  Submodule.liftQ_apply (coboundarySubspace ρ) _ u
/-- Concrete Bloch–Kato unramified Selmer subspace `H¹_f(G, ρ) ≤ galoisH1 ρ` cut out by `I_v`. -/
def blochKatoSelmer (ρ : G →* GeneralLinearGroup (Fin m) L) (I_v : V → Subgroup G) :
    Submodule L (galoisH1 ρ) := LinearMap.ker (LinearMap.pi fun v : V ↦ resH1 ρ (I_v v))
/-- General Selmer subspace attached to local subspaces `locSub v`. -/
def localSelmer (ρ : G →* GeneralLinearGroup (Fin m) L) (I_v : V → Subgroup G)
    (locSub : ∀ v : V, Submodule L (galoisH1 (ρ.comp (I_v v).subtype))) :
    Submodule L (galoisH1 ρ) where
  carrier := {x | ∀ v : V, resH1 ρ (I_v v) x ∈ locSub v}
  zero_mem' v := by simp [(locSub v).zero_mem]
  add_mem' {x y} hx hy v := by simpa only [map_add] using (locSub v).add_mem (hx v) (hy v)
  smul_mem' a {x} hx v := by simpa only [map_smul] using (locSub v).smul_mem a (hx v)
/-- `blochKatoSelmer ρ I_v` coincides with `localSelmer ρ I_v (fun _ ↦ ⊥)`. -/
theorem blochKatoSelmer_eq_localSelmer_bot (ρ : G →* GeneralLinearGroup (Fin m) L)
    (I_v : V → Subgroup G) : blochKatoSelmer ρ I_v = localSelmer ρ I_v (fun _ ↦ ⊥) := by
  ext x
  simp [blochKatoSelmer, localSelmer, funext_iff]
/-- Explicit cocycle criterion for membership in `blochKatoSelmer ρ I_v`. -/
theorem mem_blochKatoSelmer_cohomologyMk (ρ : G →* GeneralLinearGroup (Fin m) L)
    (I_v : V → Subgroup G) (u : cocycleSubspace ρ) :
    cohomologyMk ρ u ∈ blochKatoSelmer ρ I_v ↔
      ∀ v : V, ∃ w : Fin m → L, ∀ h : I_v v, u.1 h.1 = (ρ h.1).val.mulVec w - w := by
  rw [blochKatoSelmer, LinearMap.mem_ker]
  refine ⟨fun h v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
  · obtain ⟨w, hw⟩ :=
      (cohomologyMk_eq_zero_iff _ _).mp ((resH1_cohomologyMk ρ (I_v v) u).symm.trans (congrFun h v))
    exact ⟨w, fun x ↦ (congrFun hw x).symm⟩
  · obtain ⟨w, hw⟩ := h v
    rw [LinearMap.pi_apply, Pi.zero_apply, resH1_cohomologyMk, cohomologyMk_eq_zero_iff]
    exact ⟨w, funext fun x ↦ (hw x).symm⟩
/-- Every 1-cocycle vanishing on all `I_v v` defines a class in `blochKatoSelmer ρ I_v`. -/
theorem mem_blochKatoSelmer_of_vanish (ρ : G →* GeneralLinearGroup (Fin m) L)
    (I_v : V → Subgroup G) {u : cocycleSubspace ρ} (hvan : ∀ v : V, ∀ h ∈ I_v v, u.1 h = 0) :
    cohomologyMk ρ u ∈ blochKatoSelmer ρ I_v := by
  rw [mem_blochKatoSelmer_cohomologyMk]
  exact fun v ↦ ⟨0, fun h ↦ by rw [hvan v h.1 h.2, Matrix.mulVec_zero, sub_zero]⟩
/-- Finite-dimensionality passes from `cocycleSubspace ρ` to `blochKatoSelmer ρ I_v`. -/
theorem moduleFinite_blochKatoSelmer (ρ : G →* GeneralLinearGroup (Fin m) L) (I_v : V → Subgroup G)
    [Module.Finite L (cocycleSubspace ρ)] : Module.Finite L (blochKatoSelmer ρ I_v) := by
  have : Module.Finite L (galoisH1 ρ) := moduleFinite_galoisH1 ρ
  infer_instance

end GaloisCocyclesAndSelmer

/-! ### 3. Endoscopic Block-Upper-Triangular Extensions and Selmer Rank Bounds -/

section EndoscopicBlockExtensions
variable {G L V : Type*} [Group G] [Field L] {m : ℕ}
/-- Upper-triangular `(m + 1) × (m + 1)` block matrix `[[A, v], [0, 1]]`. -/
def upperExtMatrix {R : Type*} [Ring R] (A : Matrix (Fin m) (Fin m) R) (v : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0))
    (fun i ↦ Fin.lastCases (v i) (fun j ↦ A i j)))
/-- `upperExtMatrix 1 0 = 1`. -/
theorem upperExtMatrix_one {R : Type*} [Ring R] :
    upperExtMatrix (1 : Matrix (Fin m) (Fin m) R) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · exact Fin.lastCases (by simp [upperExtMatrix])
      (fun j' ↦ by simp [upperExtMatrix, Matrix.one_apply, (Fin.castSucc_ne_last j').symm]) j
  · exact Fin.lastCases (by simp [upperExtMatrix, Matrix.one_apply, Fin.castSucc_ne_last])
      (fun _ ↦ by simp [upperExtMatrix, Matrix.one_apply]) j
/-- Block multiplication law for `upperExtMatrix`. -/
theorem upperExtMatrix_mul {R : Type*} [CommRing R] (A B : Matrix (Fin m) (Fin m) R)
    (v w : Fin m → R) :
    upperExtMatrix A v * upperExtMatrix B w = upperExtMatrix (A * B) (v + A.mulVec w) := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · exact Fin.lastCases (by simp [Matrix.mul_apply, Fin.sum_univ_castSucc, upperExtMatrix])
      (fun _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_castSucc, upperExtMatrix]) j
  · refine Fin.lastCases ?_
      (fun _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_castSucc, upperExtMatrix]) j
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, upperExtMatrix, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, mul_one, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [add_comm]
/-- Invertible `(m + 1) × (m + 1)` upper-triangular block matrix in `GL (Fin (m + 1)) R`. -/
def upperExtGL {R : Type*} [CommRing R] (A : GeneralLinearGroup (Fin m) R) (v : Fin m → R) :
    GeneralLinearGroup (Fin (m + 1)) R where
  val := upperExtMatrix A.val v
  inv := upperExtMatrix (↑A⁻¹ : Matrix _ _ R) (-((↑A⁻¹ : Matrix _ _ R).mulVec v))
  val_inv := by
    rw [upperExtMatrix_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec, add_neg_cancel, upperExtMatrix_one]
  inv_val := by rw [upperExtMatrix_mul, Units.inv_mul, neg_add_cancel, upperExtMatrix_one]
/-- `upperExtGL 1 0 = 1`. -/
@[scoped simp]
theorem upperExtGL_one {R : Type*} [CommRing R] :
    upperExtGL (1 : GeneralLinearGroup (Fin m) R) 0 = 1 := Units.ext upperExtMatrix_one
/-- Group multiplication law `upperExtGL A v * upperExtGL B w = upperExtGL (A * B) (v + A *ᵥ w)`. -/
theorem upperExtGL_mul {R : Type*} [CommRing R] (A B : GeneralLinearGroup (Fin m) R)
    (v w : Fin m → R) : upperExtGL A v * upperExtGL B w = upperExtGL (A * B) (v + A.val.mulVec w) :=
  Units.ext (upperExtMatrix_mul A.val B.val v w)
/-- Multiplicativity of `g ↦ upperExtGL (ρ g) (u g)` is equivalent to `u ∈ cocycleSubspace ρ`. -/
theorem upperExtGL_hom_iff_cocycle (ρ : G →* GeneralLinearGroup (Fin m) L) (u : G → (Fin m → L)) :
    (∀ g h : G, upperExtGL (ρ (g * h)) (u (g * h)) =
      upperExtGL (ρ g) (u g) * upperExtGL (ρ h) (u h)) ↔ u ∈ cocycleSubspace ρ := by
  refine ⟨fun hmul g h ↦ ?_, fun hu g h ↦ by rw [upperExtGL_mul, map_mul, hu g h]⟩
  have hgh := hmul g h
  rw [upperExtGL_mul] at hgh
  ext i
  simpa [upperExtGL, upperExtMatrix] using
    congrArg (fun M : GeneralLinearGroup (Fin (m + 1)) L ↦ M.val i.castSucc (Fin.last m)) hgh
/-- The `(m + 1)`-dimensional endoscopic block-upper-triangular extension representation. -/
def endoscopicExtRep (ρ : G →* GeneralLinearGroup (Fin m) L) (u : cocycleSubspace ρ) :
    G →* GeneralLinearGroup (Fin (m + 1)) L where
  toFun g := upperExtGL (ρ g) (u.1 g)
  map_one' := by rw [map_one, cocycle_apply_one u.2, upperExtGL_one]
  map_mul' g h := (upperExtGL_hom_iff_cocycle ρ u.1).mpr u.2 g h
/-- Unipotent conjugation shifts the `(1, 2)`-cocycle block by `coboundaryLinear ρ w`. -/
theorem unipotent_conj_endoscopicExtRep (ρ : G →* GeneralLinearGroup (Fin m) L)
    (u : cocycleSubspace ρ) (w : Fin m → L) (g : G) :
    upperExtGL 1 (-w) * endoscopicExtRep ρ u g * upperExtGL 1 w =
      upperExtGL (ρ g) (u.1 g + coboundaryLinear ρ w g) := by
  change upperExtGL 1 (-w) * upperExtGL (ρ g) (u.1 g) * upperExtGL 1 w = _
  rw [upperExtGL_mul, one_mul, Units.val_one, Matrix.one_mulVec, upperExtGL_mul, mul_one]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, coboundaryLinear_apply, Pi.sub_apply]
  ring
/-- `endoscopicExtRep ρ u` splits by unipotent conjugation iff `cohomologyMk ρ u = 0`. -/
theorem endoscopicExtRep_split_iff (ρ : G →* GeneralLinearGroup (Fin m) L)
    (u : cocycleSubspace ρ) :
    (∃ w : Fin m → L, ∀ g : G,
      upperExtGL 1 (-w) * endoscopicExtRep ρ u g * upperExtGL 1 w = upperExtGL (ρ g) 0) ↔
      cohomologyMk ρ u = 0 := by
  rw [cohomologyMk_eq_zero_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨-w, funext fun g ↦ funext fun i ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨-v, fun g ↦ ?_⟩⟩
  · have hg := hw g
    rw [unipotent_conj_endoscopicExtRep] at hg
    have hentry :=
      congrArg (fun M : GeneralLinearGroup (Fin (m + 1)) L ↦ M.val i.castSucc (Fin.last m)) hg
    simp only [upperExtGL, upperExtMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Pi.add_apply, Pi.zero_apply, coboundaryLinear_apply, Pi.sub_apply,
      Pi.neg_apply, Matrix.mulVec_neg] at hentry ⊢
    linear_combination -hentry
  · rw [unipotent_conj_endoscopicExtRep]
    congr 1
    ext i
    have hgi := congrFun (congrFun hv g) i
    simp only [map_neg, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    linear_combination -hgi
/-- Bellaïche–Chenevier sign `+1` Selmer class construction at odd central vanishing order. -/
theorem endoscopic_sign_one_selmer_class (hm : 1 ≤ m) (h2 : (2 : L) ≠ 0) {c : G ≃* G}
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J : GeneralLinearGroup (Fin m) L}
    {ordHalf : ℕ} (hodd : Odd ordHalf)
    (hpol : IsPolarizedConjSelfDual c ρ μ J (endoscopicPacketSign L ordHalf))
    (I_v : V → Subgroup G) (u : cocycleSubspace ρ) (hunram : ∀ v : V, ∀ h ∈ I_v v, u.1 h = 0)
    (hnonsplit : u.1 ∉ LinearMap.range (coboundaryLinear ρ)) :
    J.val.transpose = J.val ∧ cohomologyMk ρ u ∈ blochKatoSelmer ρ I_v ∧ cohomologyMk ρ u ≠ 0 :=
  ⟨(endoscopic_sign_symmetric_iff_odd hm h2 hpol).mp hodd,
    mem_blochKatoSelmer_of_vanish ρ I_v hunram,
    fun hz ↦ hnonsplit ((cohomologyMk_eq_zero_iff ρ u).mp hz)⟩
/-- Bellaïche–Chenevier Bloch–Kato Selmer dimension lower bound `1 ≤ finrank` at odd order. -/
theorem endoscopic_sign_one_selmer_rank (hm : 1 ≤ m) (h2 : (2 : L) ≠ 0) {c : G ≃* G}
    {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ} {J : GeneralLinearGroup (Fin m) L}
    {ordHalf : ℕ} (hodd : Odd ordHalf)
    (hpol : IsPolarizedConjSelfDual c ρ μ J (endoscopicPacketSign L ordHalf))
    (I_v : V → Subgroup G) [Module.Finite L (blochKatoSelmer ρ I_v)] (u : cocycleSubspace ρ)
    (hunram : ∀ v : V, ∀ h ∈ I_v v, u.1 h = 0)
    (hnonsplit : u.1 ∉ LinearMap.range (coboundaryLinear ρ)) :
    Module.finrank L (L ∙ cohomologyMk ρ u) = 1 ∧ 1 ≤ Module.finrank L (blochKatoSelmer ρ I_v) := by
  obtain ⟨_, hmem, hne⟩ := endoscopic_sign_one_selmer_class hm h2 hodd hpol I_v u hunram hnonsplit
  let s : blochKatoSelmer ρ I_v := ⟨cohomologyMk ρ u, hmem⟩
  have hle : Module.finrank L (L ∙ s) ≤ Module.finrank L (blochKatoSelmer ρ I_v) :=
    Submodule.finrank_le (L ∙ s)
  rw [finrank_span_singleton (fun hs0 ↦ hne (congrArg Subtype.val hs0))] at hle
  exact ⟨finrank_span_singleton hne, hle⟩
/-- Odd-prime characteristic (`3 ≤ p`) specialization of the Bloch–Kato Selmer dimension bound. -/
theorem endoscopic_selmer_rank_odd_char {p : ℕ} (hm : 1 ≤ m) [CharP L p] [Fact p.Prime] (hp : 3 ≤ p)
    {c : G ≃* G} {ρ : G →* GeneralLinearGroup (Fin m) L} {μ : G →* Lˣ}
    {J : GeneralLinearGroup (Fin m) L} {ordHalf : ℕ} (hodd : Odd ordHalf)
    (hpol : IsPolarizedConjSelfDual c ρ μ J (endoscopicPacketSign L ordHalf))
    (I_v : V → Subgroup G) [Module.Finite L (blochKatoSelmer ρ I_v)] (u : cocycleSubspace ρ)
    (hunram : ∀ v : V, ∀ h ∈ I_v v, u.1 h = 0)
    (hnonsplit : u.1 ∉ LinearMap.range (coboundaryLinear ρ)) :
    J.val.transpose = J.val ∧ 1 ≤ Module.finrank L (blochKatoSelmer ρ I_v) :=
  ⟨(endoscopic_sign_one_selmer_class hm (two_ne_zero_of_odd_prime_char hp) hodd hpol I_v u hunram
      hnonsplit).1,
    (endoscopic_sign_one_selmer_rank hm (two_ne_zero_of_odd_prime_char hp) hodd hpol I_v u hunram
      hnonsplit).2⟩
/-- Multi-cocycle Bloch–Kato Selmer dimension bound from modulo-coboundary linear independence. -/
theorem selmer_finrank_ge_of_indep_cocycles {ι : Type*} [Fintype ι]
    (ρ : G →* GeneralLinearGroup (Fin m) L) (I_v : V → Subgroup G)
    [Module.Finite L (blochKatoSelmer ρ I_v)] (u : ι → cocycleSubspace ρ)
    (hunram : ∀ i : ι, cohomologyMk ρ (u i) ∈ blochKatoSelmer ρ I_v)
    (hindep : ∀ a : ι → L,
      (∑ i : ι, a i • (u i).1) ∈ LinearMap.range (coboundaryLinear ρ) → a = 0) :
    Fintype.card ι ≤ Module.finrank L (blochKatoSelmer ρ I_v) := by
  let fam : ι → blochKatoSelmer ρ I_v := fun i ↦ ⟨cohomologyMk ρ (u i), hunram i⟩
  have hli : LinearIndependent L fam := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
    have hval : cohomologyMk ρ (∑ i : ι, a i • u i) = 0 := by
      rw [map_sum]
      simpa [fam, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val ha
    have hcob : (∑ i : ι, a i • (u i).1) ∈ LinearMap.range (coboundaryLinear ρ) := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using
        (cohomologyMk_eq_zero_iff ρ (∑ i : ι, a i • u i)).mp hval
    exact congrFun (hindep a hcob)
  exact LinearIndependent.fintype_card_le_finrank hli

end EndoscopicBlockExtensions

/-! ### 4. Closed Non-Scalar Ground Realizations in Ranks 2 and 3 over ℚ -/

section ClosedGroundRealizations
private theorem mat2_eq {R : Type*} (M N : Matrix (Fin 2) (Fin 2) R)
    (h : M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h.1, h.2.1]
  · fin_cases j
    exacts [h.2.2.1, h.2.2.2]
private theorem vec2_eq {R : Type*} (v w : Fin 2 → R) (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by
  ext i
  fin_cases i
  exacts [h0, h1]
private theorem vec2_eq_zero {R : Type*} [Zero R] (v : Fin 2 → R) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    v = 0 := vec2_eq v 0 h0 h1
private theorem mat3_symm {R : Type*} (M : Matrix (Fin 3) (Fin 3) R)
    (h01 : M 1 0 = M 0 1) (h02 : M 2 0 = M 0 2) (h12 : M 2 1 = M 1 2) : M.transpose = M := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [rfl, h01, h02]
  · fin_cases j
    exacts [h01.symm, rfl, h12]
  · fin_cases j
    exacts [h02.symm, h12.symm, rfl]
private theorem conj_eq_smul_inv_transpose {L : Type*} [Field L] {m : ℕ}
    (J A B : GeneralLinearGroup (Fin m) L) (s : L)
    (h : A.val.transpose * J.val * B.val = s • J.val) :
    J.val * B.val * (↑J⁻¹ : Matrix (Fin m) (Fin m) L) =
      s • (↑A⁻¹ : Matrix (Fin m) (Fin m) L).transpose := by
  have hAt : (↑A⁻¹ : Matrix (Fin m) (Fin m) L).transpose * A.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc
    J.val * B.val * (↑J⁻¹ : Matrix (Fin m) (Fin m) L) =
        ((↑A⁻¹ : Matrix (Fin m) (Fin m) L).transpose * A.val.transpose) * J.val * B.val *
          (↑J⁻¹ : Matrix (Fin m) (Fin m) L) := by rw [hAt, one_mul]
    _ = (↑A⁻¹ : Matrix (Fin m) (Fin m) L).transpose * (A.val.transpose * J.val * B.val) *
          (↑J⁻¹ : Matrix (Fin m) (Fin m) L) := by simp only [Matrix.mul_assoc]
    _ = s • (↑A⁻¹ : Matrix (Fin m) (Fin m) L).transpose := by
        rw [h]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, mul_one]
private theorem zpow_ofAdd_one (x : Multiplicative ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
  change Multiplicative.ofAdd (Multiplicative.toAdd x • (1 : ℤ)) = x
  simp
private theorem multInt_hom_ext {M : Type*} [Group M] {f₁ f₂ : Multiplicative ℤ →* M}
    (h1 : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) : f₁ = f₂ :=
  MonoidHom.ext fun x ↦ by rw [← zpow_ofAdd_one x, map_zpow, map_zpow, h1]
/-- Split-CM involution on `FreeGroup (Fin 2)` swapping generators `0` and `1`. -/
def splitCMInvolution : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  FreeGroup.freeGroupCongr (Equiv.swap 0 1)
/-- `splitCMInvolution` is an involutive automorphism of `FreeGroup (Fin 2)`. -/
theorem splitCMInvolution_involutive : Function.Involutive splitCMInvolution := fun g ↦ by
  change (splitCMInvolution.trans splitCMInvolution) g = g
  have hswap : (Equiv.swap (0 : Fin 2) 1).trans (Equiv.swap 0 1) = Equiv.refl (Fin 2) :=
    Equiv.ext fun i ↦ by
      fin_cases i
      exacts [by decide, by decide]
  simp [splitCMInvolution, FreeGroup.freeGroupCongr_trans, hswap]
/-- Universal split-CM polarized representation on `FreeGroup (Fin 2)` built from `(J, A)`. -/
def polarizedFreeRep {L : Type*} [Field L] {m : ℕ} (J A : GeneralLinearGroup (Fin m) L) :
    FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L :=
  FreeGroup.lift fun i ↦
    if i = 0 then A else J⁻¹ * conjDualRep (MonoidHom.id (GeneralLinearGroup (Fin m) L)) 1 A * J
/-- For any `A` and `ε`-symmetric `J` (`ε ∈ {1, -1}`), `polarizedFreeRep J A` is polarized. -/
theorem isPolarized_polarizedFreeRep {L : Type*} [Field L] {m : ℕ}
    (J A : GeneralLinearGroup (Fin m) L) {ε : L} (hε : ε = 1 ∨ ε = -1)
    (hJ : J.val.transpose = ε • J.val) :
    IsPolarizedConjSelfDual splitCMInvolution (polarizedFreeRep J A) 1 J ε := by
  rw [isPolarized_iff_conj_eq_conjDualRep]
  refine ⟨hε, hJ, ?_⟩
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl
    exacts [by ring, by ring]
  have hJinv_t := inv_transpose_smul hε hJ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hval0 : polarizedFreeRep J A (FreeGroup.of 0) = A := by simp [polarizedFreeRep]
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · apply Units.ext
    have hval1 : (polarizedFreeRep J A (FreeGroup.of 1)).val =
        (↑J⁻¹ : Matrix _ _ L) * (↑A⁻¹ : Matrix _ _ L).transpose * J.val := by
      simp [polarizedFreeRep, h10, Units.val_mul, conjDualRep_val]
    change (conjugateRep J⁻¹ ((polarizedFreeRep J A).comp splitCMInvolution.toMonoidHom)
      (FreeGroup.of 0)).val = (conjDualRep (polarizedFreeRep J A) 1 (FreeGroup.of 0)).val
    rw [conjugateRep_val, inv_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      show splitCMInvolution (FreeGroup.of 0) = FreeGroup.of 1 by simp [splitCMInvolution], hval1,
      conjDualRep_val, MonoidHom.one_apply, Units.val_one, one_smul, map_inv, hval0]
    simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, one_mul]
  · apply Units.ext
    have hinv_val : ((polarizedFreeRep J A (FreeGroup.of 1))⁻¹).val =
        (↑J⁻¹ : Matrix _ _ L) * A.val.transpose * J.val := by
      have hinv1 : (polarizedFreeRep J A (FreeGroup.of 1))⁻¹ =
          J⁻¹ * (conjDualRep (MonoidHom.id _) 1 A)⁻¹ * J := by
        simp [polarizedFreeRep, h10, mul_inv_rev, mul_assoc]
      rw [hinv1, ← map_inv (conjDualRep (MonoidHom.id _) 1) A, Units.val_mul, Units.val_mul,
        conjDualRep_val]
      simp only [MonoidHom.one_apply, Units.val_one, one_smul, MonoidHom.id_apply, inv_inv]
    change (conjugateRep J⁻¹ ((polarizedFreeRep J A).comp splitCMInvolution.toMonoidHom)
      (FreeGroup.of 1)).val = (conjDualRep (polarizedFreeRep J A) 1 (FreeGroup.of 1)).val
    rw [conjugateRep_val, inv_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      show splitCMInvolution (FreeGroup.of 1) = FreeGroup.of 0 by simp [splitCMInvolution], hval0,
      conjDualRep_val, MonoidHom.one_apply, Units.val_one, one_smul, map_inv, hinv_val]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ, hJinv_t, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hε_sq, one_smul, Matrix.mul_assoc]
/-- Exact 1-cocycle on `FreeGroup (Fin 2)` with prescribed generator values `v₀` and `v₁`. -/
def freeExtCocycle {L : Type*} [Field L] {m : ℕ}
    (ρ : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L) (v₀ v₁ : Fin m → L) :
    cocycleSubspace ρ :=
  { val := fun g i ↦ ((FreeGroup.lift fun r ↦
      if r = 0 then upperExtGL (ρ (FreeGroup.of 0)) v₀
      else upperExtGL (ρ (FreeGroup.of 1)) v₁) g).val i.castSucc (Fin.last m)
    property := fun g h ↦ by
      let extHom : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin (m + 1)) L := FreeGroup.lift fun r ↦
        if r = 0 then upperExtGL (ρ (FreeGroup.of 0)) v₀ else upperExtGL (ρ (FreeGroup.of 1)) v₁
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hex : ∀ z : FreeGroup (Fin 2), ∃ v : Fin m → L, extHom z = upperExtGL (ρ z) v :=
        fun z ↦ @FreeGroup.induction_on _ (fun z ↦ ∃ v, extHom z = upperExtGL (ρ z) v) z
          ⟨0, by rw [map_one, map_one, upperExtGL_one]⟩
          (fun i ↦ by
            fin_cases i
            exacts [⟨v₀, by simp [extHom]⟩, ⟨v₁, by simp [extHom, h10]⟩])
          (fun i ⟨v, hv⟩ ↦ ⟨-((ρ (FreeGroup.of i)⁻¹).val.mulVec v), mul_right_cancel (by
            rw [← map_mul, inv_mul_cancel, map_one, hv, upperExtGL_mul, ← map_mul,
              inv_mul_cancel, map_one, neg_add_cancel, upperExtGL_one])⟩)
          (fun x y ⟨vx, hx⟩ ⟨vy, hy⟩ ↦ ⟨vx + (ρ x).val.mulVec vy, by
            rw [map_mul, hx, hy, upperExtGL_mul, map_mul]⟩)
      obtain ⟨vg, hg⟩ := hex g
      obtain ⟨vh, hh⟩ := hex h
      have hgh : extHom (g * h) = upperExtGL (ρ (g * h)) (vg + (ρ g).val.mulVec vh) := by
        rw [map_mul, hg, hh, upperExtGL_mul, map_mul]
      ext i
      have e1 := congrArg (fun M : GeneralLinearGroup _ L ↦ M.val i.castSucc (Fin.last m)) hg
      have e2 := congrArg (fun M : GeneralLinearGroup _ L ↦ M.val i.castSucc (Fin.last m)) hgh
      have eh : (fun k : Fin m ↦ (extHom h).val k.castSucc (Fin.last m)) = vh := funext fun k ↦ by
        simpa [upperExtGL, upperExtMatrix] using
          congrArg (fun M : GeneralLinearGroup _ L ↦ M.val k.castSucc (Fin.last m)) hh
      simp only [upperExtGL, upperExtMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, Pi.add_apply] at e1 e2
      simpa [extHom, eh, e1] using e2 }
/-- Evaluation of `freeExtCocycle ρ v₀ v₁` at generator `0`. -/
theorem freeExtCocycle_of_zero {L : Type*} [Field L] {m : ℕ}
    (ρ : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L) (v₀ v₁ : Fin m → L) :
    (freeExtCocycle ρ v₀ v₁).1 (FreeGroup.of 0) = v₀ :=
  funext fun _ ↦ by simp [freeExtCocycle, upperExtGL, upperExtMatrix]
/-- Evaluation of `freeExtCocycle ρ v₀ v₁` at generator `1`. -/
theorem freeExtCocycle_of_one {L : Type*} [Field L] {m : ℕ}
    (ρ : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L) (v₀ v₁ : Fin m → L) :
    (freeExtCocycle ρ v₀ v₁).1 (FreeGroup.of 1) = v₁ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact funext fun _ ↦ by simp [freeExtCocycle, h10, upperExtGL, upperExtMatrix]
/-- Local inertia subgroup family on `FreeGroup (Fin 2)` generated by `of 0` and `of 0 ^ 2`. -/
def splitCMPlaces : Fin 2 → Subgroup (FreeGroup (Fin 2)) :=
  Fin.cases (Subgroup.zpowers (FreeGroup.of 0))
    (fun _ ↦ Subgroup.zpowers (FreeGroup.of 0 ^ (2 : ℤ)))
private theorem closure_freeGroup_eq_top :
    Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) = ⊤ := by
  rw [eq_top_iff]
  exact fun x _ ↦ @FreeGroup.induction_on _
    (fun g ↦ g ∈ Subgroup.closure (Set.range FreeGroup.of)) x (Subgroup.one_mem _)
    (fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩)
    (fun i _ ↦ Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩))
    (fun _ _ hx hy ↦ Subgroup.mul_mem _ hx hy)
private theorem moduleFinite_freeGroup_selmer {L : Type*} [Field L] {m : ℕ}
    (ρ : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L)
    (I_v : Fin 2 → Subgroup (FreeGroup (Fin 2))) : Module.Finite L (blochKatoSelmer ρ I_v) := by
  have : Module.Finite L (cocycleSubspace ρ) :=
    moduleFinite_cocycle_of_fg ρ FreeGroup.of closure_freeGroup_eq_top
  exact moduleFinite_blochKatoSelmer ρ I_v
private theorem vanish_on_splitCMPlaces {L : Type*} [Field L] {m : ℕ}
    (ρ : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin m) L) (v₁ : Fin m → L) :
    ∀ v : Fin 2, ∀ h ∈ splitCMPlaces v, (freeExtCocycle ρ 0 v₁).1 h = 0 := by
  have hz0 := zpowers_le_cocycleZeroSubgroup ρ (freeExtCocycle ρ 0 v₁)
    (freeExtCocycle_of_zero ρ 0 v₁)
  have hz2 := zpowers_le_cocycleZeroSubgroup ρ (freeExtCocycle ρ 0 v₁) (hz0 ⟨2, rfl⟩)
  intro v h hh
  fin_cases v
  exacts [hz0 hh, hz2 hh]
/-- Ground Realization 1 (`m = 2`, `p = 3`, `ordHalf = 1`): Cartan pairing `[[2, -1], [-1, 2]]`. -/
noncomputable def cartanRankTwoJ : GeneralLinearGroup (Fin 2) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(2 : ℚ), -1], ![-1, 2]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two]))
/-- Non-scalar order-`3` cyclotomic companion matrix `[[0, -1], [1, -1]] ∈ GL (Fin 2) ℚ`. -/
noncomputable def companionThreeGL : GeneralLinearGroup (Fin 2) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(0 : ℚ), -1], ![1, -1]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two]))
/-- `companionThreeGL` satisfies `companionThreeGL ^ 3 = 1`. -/
theorem companionThreeGL_pow_three : companionThreeGL ^ 3 = 1 :=
  Units.ext (mat2_eq (companionThreeGL ^ 3).val 1 (by norm_num [pow_succ, pow_zero,
    companionThreeGL, GeneralLinearGroup.val_mk'', Matrix.mul_apply, Fin.sum_univ_two]))
/-- Closed rank-`2` polarized Galois representation at `p = 3` and `ordHalf = 1`. -/
noncomputable def groundRepRankTwoP3 : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin 2) ℚ :=
  polarizedFreeRep cartanRankTwoJ companionThreeGL
/-- Closed unramified non-coboundary 1-cocycle for `groundRepRankTwoP3`. -/
noncomputable def groundCocycleRankTwoP3 : cocycleSubspace groundRepRankTwoP3 :=
  freeExtCocycle groundRepRankTwoP3 0 ![(1 : ℚ), 0]
/-- Evaluation of `groundCocycleRankTwoP3` at generator `1`. -/
theorem groundCocycleRankTwoP3_of_one :
    groundCocycleRankTwoP3.1 (FreeGroup.of 1) = ![(1 : ℚ), 0] :=
  freeExtCocycle_of_one groundRepRankTwoP3 0 ![(1 : ℚ), 0]
private theorem companionThreeGL_fixed_zero {w : Fin 2 → ℚ}
    (hw : companionThreeGL.val.mulVec w = w) : w = 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  simp only [companionThreeGL, GeneralLinearGroup.val_mk'', Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  exact vec2_eq_zero w (by linear_combination (-(2 : ℚ) * h0 + h1) / 3)
    (by linear_combination (-h0 - h1) / 3)
/-- Polarization, determinant-`3` symmetry, and trivial `H⁰` for Ground Realization 1. -/
theorem groundRankTwoP3_polarized_fixed_bot :
    IsPolarizedConjSelfDual splitCMInvolution groundRepRankTwoP3 1
        cartanRankTwoJ (endoscopicPacketSign ℚ 1) ∧
      cartanRankTwoJ.val.transpose = cartanRankTwoJ.val ∧ cartanRankTwoJ.val.det = 3 ∧
      fixedSubspace groundRepRankTwoP3 = ⊥ := by
  have hsym : cartanRankTwoJ.val.transpose = cartanRankTwoJ.val :=
    mat2_eq _ _ (by simp [cartanRankTwoJ])
  have hpol : IsPolarizedConjSelfDual splitCMInvolution groundRepRankTwoP3 1
      cartanRankTwoJ (endoscopicPacketSign ℚ 1) := by
    rw [endoscopicPacketSign_eq_one_of_odd (ordHalf := 1) (by decide)]
    exact isPolarized_polarizedFreeRep cartanRankTwoJ companionThreeGL (Or.inl rfl)
      (by rwa [one_smul])
  have hbot : fixedSubspace groundRepRankTwoP3 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv0 := hv (FreeGroup.of 0)
    simp only [groundRepRankTwoP3, polarizedFreeRep, FreeGroup.lift_apply_of, ↓reduceIte] at hv0
    exact companionThreeGL_fixed_zero hv0
  exact ⟨hpol, hsym, by norm_num [cartanRankTwoJ, GeneralLinearGroup.val_mk'', Matrix.det_fin_two],
    hbot⟩
private theorem groundCocycleRankTwoP3_not_coboundary :
    groundCocycleRankTwoP3.1 ∉ LinearMap.range (coboundaryLinear groundRepRankTwoP3) := by
  rintro ⟨w, hw⟩
  have hw0 : coboundaryLinear groundRepRankTwoP3 w (FreeGroup.of 0) = 0 := by
    rw [hw]
    exact freeExtCocycle_of_zero groundRepRankTwoP3 0 ![(1 : ℚ), 0]
  have hv0 : companionThreeGL.val.mulVec w = w := by
    simpa [groundRepRankTwoP3, polarizedFreeRep] using sub_eq_zero.mp hw0
  have hw1 : groundCocycleRankTwoP3.1 (FreeGroup.of 1) = 0 := by
    rw [← hw, companionThreeGL_fixed_zero hv0, map_zero, Pi.zero_apply]
  rw [groundCocycleRankTwoP3_of_one] at hw1
  have h10 := congrFun hw1 0
  norm_num at h10
/-- Closed Selmer membership and dimension lower bound for Ground Realization 1 (`p = 3`). -/
theorem groundRankTwoP3_selmer_rank_pos :
    cohomologyMk groundRepRankTwoP3 groundCocycleRankTwoP3 ∈
        blochKatoSelmer groundRepRankTwoP3 splitCMPlaces ∧
      1 ≤ Module.finrank ℚ (blochKatoSelmer groundRepRankTwoP3 splitCMPlaces) := by
  obtain ⟨hpol, _, _, _⟩ := groundRankTwoP3_polarized_fixed_bot
  have : Module.Finite ℚ (blochKatoSelmer groundRepRankTwoP3 splitCMPlaces) :=
    moduleFinite_freeGroup_selmer groundRepRankTwoP3 splitCMPlaces
  have hunram := vanish_on_splitCMPlaces groundRepRankTwoP3 ![(1 : ℚ), 0]
  exact ⟨mem_blochKatoSelmer_of_vanish _ _ hunram,
    (endoscopic_sign_one_selmer_rank (m := 2) (by omega) (by norm_num : (2 : ℚ) ≠ 0) ⟨0, rfl⟩
      hpol splitCMPlaces groundCocycleRankTwoP3 hunram groundCocycleRankTwoP3_not_coboundary).2⟩
/-- Nonvanishing of the Ground Realization 1 Selmer class in `galoisH1 groundRepRankTwoP3`. -/
theorem groundRankTwoP3_class_ne_zero :
    cohomologyMk groundRepRankTwoP3 groundCocycleRankTwoP3 ≠ 0 := fun hz ↦
  groundCocycleRankTwoP3_not_coboundary
    ((cohomologyMk_eq_zero_iff groundRepRankTwoP3 groundCocycleRankTwoP3).mp hz)
/-- Ground Realization 2 (`m = 2`, `p = 5`, `ordHalf = 3`): hyperbolic form `[[0, 1], [1, 0]]`. -/
noncomputable def hyperbolicTwoJ : GeneralLinearGroup (Fin 2) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(0 : ℚ), 1], ![1, 0]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two]))
/-- Non-scalar `5`-similitude diagonal matrix `[[-1, 0], [0, -5]] ∈ GL (Fin 2) ℚ`. -/
def similitudeFiveGL : GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.diagonal ![(-1 : ℚ), -5]
  inv := Matrix.diagonal ![(-1 : ℚ), -1 / 5]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_eq _ _ ⟨by norm_num, rfl, rfl, by norm_num⟩
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_eq _ _ ⟨by norm_num, rfl, rfl, by norm_num⟩
/-- Similitude identity `hyperbolicTwoJ * similitudeFiveGL * hyperbolicTwoJ⁻¹ = 5 • (A⁻¹)ᵀ`. -/
theorem hyperbolic_conj_similitudeFiveGL :
    hyperbolicTwoJ.val * similitudeFiveGL.val * (↑hyperbolicTwoJ⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) =
      (5 : ℚ) • (↑similitudeFiveGL⁻¹ : Matrix (Fin 2) (Fin 2) ℚ).transpose :=
  conj_eq_smul_inv_transpose hyperbolicTwoJ similitudeFiveGL similitudeFiveGL 5
    (mat2_eq _ _ (by norm_num [hyperbolicTwoJ, similitudeFiveGL, GeneralLinearGroup.val_mk'',
      Matrix.mul_apply, Fin.sum_univ_two]))
/-- Closed rank-`2` Galois representation on `FreeGroup (Fin 2)` at `p = 5` and `ordHalf = 3`. -/
def groundRepFiveP5 : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin 2) ℚ :=
  FreeGroup.lift fun _ ↦ similitudeFiveGL
/-- Cyclotomic `5`-power multiplier character on `FreeGroup (Fin 2)` for `groundRepFiveP5`. -/
def fiveMultiplier : FreeGroup (Fin 2) →* ℚˣ := FreeGroup.lift fun _ ↦ Units.mk0 5 (by norm_num)
/-- `fiveMultiplier` evaluates to `5` on generator `0`. -/
theorem fiveMultiplier_of_zero : ((fiveMultiplier (FreeGroup.of 0) : ℚˣ) : ℚ) = 5 := by
  simp [fiveMultiplier]
/-- Commutator element `of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹` in `ker groundRepFiveP5`. -/
def freeCommGen : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
/-- `freeCommGen` lies in the kernel of `groundRepFiveP5`. -/
theorem freeCommGen_mem_ker_five : freeCommGen ∈ groundRepFiveP5.ker := by
  rw [MonoidHom.mem_ker]
  simp [freeCommGen, groundRepFiveP5]
/-- Closed unramified non-coboundary 1-cocycle for `groundRepFiveP5`. -/
def groundCocycleFiveP5 : cocycleSubspace groundRepFiveP5 :=
  freeExtCocycle groundRepFiveP5 0 ![(1 : ℚ), 0]
private theorem cocycle_five_apply_commGen (u : cocycleSubspace groundRepFiveP5)
    (hu0 : u.1 (FreeGroup.of 0) = 0) :
    u.1 freeCommGen = similitudeFiveGL.val.mulVec (u.1 (FreeGroup.of 1)) - u.1 (FreeGroup.of 1) :=
  by
  let g₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  let g₁ : FreeGroup (Fin 2) := FreeGroup.of 1
  have hu0_inv : u.1 g₀⁻¹ = 0 := by rw [cocycle_apply_inv u.2 g₀, hu0, Matrix.mulVec_zero, neg_zero]
  have h01 : u.1 (g₀ * g₁) = similitudeFiveGL.val.mulVec (u.1 g₁) := by
    rw [u.2 g₀ g₁, hu0, zero_add]
    simp [g₀, groundRepFiveP5]
  have h010 : u.1 (g₀ * g₁ * g₀⁻¹) = similitudeFiveGL.val.mulVec (u.1 g₁) := by
    rw [u.2 (g₀ * g₁) g₀⁻¹, h01, hu0_inv, Matrix.mulVec_zero, add_zero]
  have hrep : groundRepFiveP5 (g₀ * g₁ * g₀⁻¹) = similitudeFiveGL := by
    simp [g₀, g₁, groundRepFiveP5]
  have h1_inv : u.1 g₁⁻¹ = -((↑similitudeFiveGL⁻¹ : Matrix _ _ ℚ).mulVec (u.1 g₁)) := by
    rw [cocycle_apply_inv u.2 g₁]
    simp [g₁, groundRepFiveP5]
  change u.1 (g₀ * g₁ * g₀⁻¹ * g₁⁻¹) = _
  rw [u.2 (g₀ * g₁ * g₀⁻¹) g₁⁻¹, h010, hrep, h1_inv, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Units.mul_inv, Matrix.one_mulVec, sub_eq_add_neg]
/-- Evaluation of `groundCocycleFiveP5` at `freeCommGen` yields `![-2, 0]`. -/
theorem groundCocycleFiveP5_commGen : groundCocycleFiveP5.1 freeCommGen = ![(-2 : ℚ), 0] := by
  have h1 : groundCocycleFiveP5.1 (FreeGroup.of 1) = ![(1 : ℚ), 0] :=
    freeExtCocycle_of_one groundRepFiveP5 0 ![(1 : ℚ), 0]
  rw [cocycle_five_apply_commGen groundCocycleFiveP5
      (freeExtCocycle_of_zero groundRepFiveP5 0 ![(1 : ℚ), 0]), h1]
  exact vec2_eq _ _ (by norm_num [similitudeFiveGL, Matrix.mulVec_diagonal])
    (by norm_num [similitudeFiveGL, Matrix.mulVec_diagonal])
private theorem similitudeFiveGL_fixed_zero {w : Fin 2 → ℚ}
    (hw : similitudeFiveGL.val.mulVec w = w) : w = 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  simp only [similitudeFiveGL, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  exact vec2_eq_zero w (by linear_combination -h0 / 2) (by linear_combination -h1 / 6)
/-- Polarization, hyperbolic symmetry, and trivial `H⁰` for Ground Realization 2 (`p = 5`). -/
theorem groundFiveP5_polarized_fixed_bot :
    IsPolarizedConjSelfDual splitCMInvolution groundRepFiveP5 fiveMultiplier
        hyperbolicTwoJ (endoscopicPacketSign ℚ 3) ∧
      hyperbolicTwoJ.val.transpose = hyperbolicTwoJ.val ∧ fixedSubspace groundRepFiveP5 = ⊥ := by
  have hsym : hyperbolicTwoJ.val.transpose = hyperbolicTwoJ.val :=
    mat2_eq _ _ (by simp [hyperbolicTwoJ])
  have hpol : IsPolarizedConjSelfDual splitCMInvolution groundRepFiveP5 fiveMultiplier
      hyperbolicTwoJ (endoscopicPacketSign ℚ 3) := by
    rw [endoscopicPacketSign_eq_one_of_odd (ordHalf := 3) (by decide),
      isPolarized_iff_conj_eq_conjDualRep]
    refine ⟨Or.inl rfl, by rwa [one_smul], ?_⟩
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    exacts [Units.ext (by
        simpa [groundRepFiveP5, fiveMultiplier, splitCMInvolution, conjugateRep_val,
          conjDualRep_val, Matrix.mul_assoc] using hyperbolic_conj_similitudeFiveGL),
      Units.ext (by
        simpa [groundRepFiveP5, fiveMultiplier, splitCMInvolution, conjugateRep_val,
          conjDualRep_val, Matrix.mul_assoc] using hyperbolic_conj_similitudeFiveGL)]
  have hbot : fixedSubspace groundRepFiveP5 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv0 := hv (FreeGroup.of 0)
    simp only [groundRepFiveP5, FreeGroup.lift_apply_of] at hv0
    exact similitudeFiveGL_fixed_zero hv0
  exact ⟨hpol, hsym, hbot⟩
private theorem groundCocycleFiveP5_not_coboundary :
    groundCocycleFiveP5.1 ∉ LinearMap.range (coboundaryLinear groundRepFiveP5) := by
  refine not_coboundary_of_ker_ne_zero freeCommGen_mem_ker_five ?_
  rw [groundCocycleFiveP5_commGen]
  intro h0
  have h := congrFun h0 0
  norm_num at h
/-- Closed Selmer membership and dimension lower bound for Ground Realization 2 (`p = 5`). -/
theorem groundFiveP5_selmer_rank_pos :
    cohomologyMk groundRepFiveP5 groundCocycleFiveP5 ∈
        blochKatoSelmer groundRepFiveP5 splitCMPlaces ∧
      1 ≤ Module.finrank ℚ (blochKatoSelmer groundRepFiveP5 splitCMPlaces) := by
  obtain ⟨hpol, _, _⟩ := groundFiveP5_polarized_fixed_bot
  have : Module.Finite ℚ (blochKatoSelmer groundRepFiveP5 splitCMPlaces) :=
    moduleFinite_freeGroup_selmer groundRepFiveP5 splitCMPlaces
  have hunram := vanish_on_splitCMPlaces groundRepFiveP5 ![(1 : ℚ), 0]
  exact ⟨mem_blochKatoSelmer_of_vanish _ _ hunram,
    (endoscopic_sign_one_selmer_rank (m := 2) (by omega) (by norm_num : (2 : ℚ) ≠ 0)
      ⟨1, by omega⟩ hpol splitCMPlaces groundCocycleFiveP5 hunram
      groundCocycleFiveP5_not_coboundary).2⟩
/-- Nonvanishing of the Ground Realization 2 Selmer class in `galoisH1 groundRepFiveP5`. -/
theorem groundFiveP5_class_ne_zero :
    cohomologyMk groundRepFiveP5 groundCocycleFiveP5 ≠ 0 := fun hz ↦
  groundCocycleFiveP5_not_coboundary
    ((cohomologyMk_eq_zero_iff groundRepFiveP5 groundCocycleFiveP5).mp hz)
/-- Ground Realization 3 (`m = 3`, `p = 7`, `ordHalf = 1`): anti-diagonal `3 × 3` pairing. -/
noncomputable def antiDiagThreeJ : GeneralLinearGroup (Fin 3) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(0 : ℚ), 0, 1], ![0, 7, 0], ![1, 0, 0]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_three]))
/-- Non-diagonal upper-triangular matrix `[[7, 1, 0], [0, 2, 0], [0, 0, -1]] ∈ GL (Fin 3) ℚ`. -/
noncomputable def upperTriThreeGL : GeneralLinearGroup (Fin 3) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(7 : ℚ), 1, 0], ![0, 2, 0], ![0, 0, -1]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_three]))
/-- Closed odd-rank (`m = 3`) polarized Galois representation at `p = 7` and `ordHalf = 1`. -/
noncomputable def groundRepRankThreeP7 : FreeGroup (Fin 2) →* GeneralLinearGroup (Fin 3) ℚ :=
  polarizedFreeRep antiDiagThreeJ upperTriThreeGL
/-- Generator `0` maps under `groundRepRankThreeP7` to `upperTriThreeGL`. -/
theorem groundRepRankThreeP7_of_zero :
    groundRepRankThreeP7 (FreeGroup.of 0) = upperTriThreeGL := by
  simp [groundRepRankThreeP7, polarizedFreeRep]
/-- Basis of `3` linearly independent unramified 1-cocycles for `groundRepRankThreeP7`. -/
noncomputable def groundCocycleThreeBasis (i : Fin 3) : cocycleSubspace groundRepRankThreeP7 :=
  freeExtCocycle groundRepRankThreeP7 0 (Pi.single i (1 : ℚ))
/-- Every cocycle in `groundCocycleThreeBasis` projects into `blochKatoSelmer`. -/
theorem groundCocycleThreeBasis_mem_selmer (i : Fin 3) :
    cohomologyMk groundRepRankThreeP7 (groundCocycleThreeBasis i) ∈
      blochKatoSelmer groundRepRankThreeP7 splitCMPlaces :=
  mem_blochKatoSelmer_of_vanish groundRepRankThreeP7 splitCMPlaces
    (vanish_on_splitCMPlaces groundRepRankThreeP7 (Pi.single i 1))
private theorem upperTriThreeGL_fixed_zero {w : Fin 3 → ℚ}
    (hw : upperTriThreeGL.val.mulVec w = w) : w = 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  simp only [upperTriThreeGL, GeneralLinearGroup.val_mk'', Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have w0 : w 0 = 0 := by linear_combination (h0 - h1) / 6
  have w1 : w 1 = 0 := by linear_combination h1
  have w2 : w 2 = 0 := by linear_combination -h2 / 2
  ext k
  fin_cases k
  exacts [w0, w1, w2]
/-- Polarization, determinant-`-7` symmetry, and trivial `H⁰` for Ground Realization 3 (`p = 7`). -/
theorem groundRankThreeP7_polarized_fixed :
    IsPolarizedConjSelfDual splitCMInvolution groundRepRankThreeP7 1
        antiDiagThreeJ (endoscopicPacketSign ℚ 1) ∧
      antiDiagThreeJ.val.transpose = antiDiagThreeJ.val ∧ antiDiagThreeJ.val.det = -7 ∧
      fixedSubspace groundRepRankThreeP7 = ⊥ := by
  have hsym : antiDiagThreeJ.val.transpose = antiDiagThreeJ.val :=
    mat3_symm _ (by simp [antiDiagThreeJ]) (by simp [antiDiagThreeJ]) (by simp [antiDiagThreeJ])
  have hpol : IsPolarizedConjSelfDual splitCMInvolution groundRepRankThreeP7 1
      antiDiagThreeJ (endoscopicPacketSign ℚ 1) := by
    rw [endoscopicPacketSign_eq_one_of_odd (ordHalf := 1) (by decide)]
    exact isPolarized_polarizedFreeRep antiDiagThreeJ upperTriThreeGL (Or.inl rfl)
      (by rwa [one_smul])
  have hbot : fixedSubspace groundRepRankThreeP7 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv0 := hv (FreeGroup.of 0)
    rw [groundRepRankThreeP7_of_zero] at hv0
    exact upperTriThreeGL_fixed_zero hv0
  have hdet : antiDiagThreeJ.val.det = -7 := by
    norm_num [antiDiagThreeJ, GeneralLinearGroup.val_mk'', Matrix.det_fin_three]
  exact ⟨hpol, hsym, hdet, hbot⟩
private theorem groundCocycleThreeBasis_indep (a : Fin 3 → ℚ)
    (hcob : (∑ i : Fin 3, a i • (groundCocycleThreeBasis i).1) ∈
      LinearMap.range (coboundaryLinear groundRepRankThreeP7)) : a = 0 := by
  rcases hcob with ⟨w, hw⟩
  have hw0 : coboundaryLinear groundRepRankThreeP7 w (FreeGroup.of 0) = 0 := by
    rw [hw]
    simp [groundCocycleThreeBasis, freeExtCocycle_of_zero]
  have hv0 : upperTriThreeGL.val.mulVec w = w := by
    have hsub := sub_eq_zero.mp hw0
    rwa [groundRepRankThreeP7_of_zero] at hsub
  have hw1 : (∑ i : Fin 3, a i • (groundCocycleThreeBasis i).1) (FreeGroup.of 1) = 0 := by
    rw [← hw, upperTriThreeGL_fixed_zero hv0, map_zero, Pi.zero_apply]
  ext j
  simpa [groundCocycleThreeBasis, freeExtCocycle_of_one, Pi.single_apply] using congrFun hw1 j
/-- Closed rank-`3` Bloch–Kato Selmer lower bound `3 ≤ finrank` for Ground Realization 3. -/
theorem groundRankThreeP7_selmer_rank_three :
    cohomologyMk groundRepRankThreeP7 (groundCocycleThreeBasis 0) ∈
        blochKatoSelmer groundRepRankThreeP7 splitCMPlaces ∧
      3 ≤ Module.finrank ℚ (blochKatoSelmer groundRepRankThreeP7 splitCMPlaces) := by
  have : Module.Finite ℚ (blochKatoSelmer groundRepRankThreeP7 splitCMPlaces) :=
    moduleFinite_freeGroup_selmer groundRepRankThreeP7 splitCMPlaces
  have hrank := selmer_finrank_ge_of_indep_cocycles groundRepRankThreeP7 splitCMPlaces
    groundCocycleThreeBasis groundCocycleThreeBasis_mem_selmer groundCocycleThreeBasis_indep
  simp only [Fintype.card_fin] at hrank
  exact ⟨groundCocycleThreeBasis_mem_selmer 0, hrank⟩
/-- Nonvanishing of the first Ground Realization 3 Selmer basis class. -/
theorem groundRankThreeP7_class_ne_zero :
    cohomologyMk groundRepRankThreeP7 (groundCocycleThreeBasis 0) ≠ 0 := fun h0 ↦ by
  have hcob := (cohomologyMk_eq_zero_iff groundRepRankThreeP7 (groundCocycleThreeBasis 0)).mp h0
  have ha := groundCocycleThreeBasis_indep (Pi.single 0 (1 : ℚ))
    (by simpa [Fin.sum_univ_three, Pi.single_apply] using hcob)
  have h10 := congrFun ha 0
  simp at h10

end ClosedGroundRealizations

/-! ### 5. Sharpness Counterexamples -/

section SharpnessCounterexamples
/-- Standard symplectic skew-symmetric pairing `[[0, 1], [-1, 0]] ∈ GL (Fin 2) ℚ` (sign `-1`). -/
noncomputable def symplecticTwoJ : GeneralLinearGroup (Fin 2) ℚ :=
  GeneralLinearGroup.mk'' (Matrix.of ![![(0 : ℚ), 1], ![-1, 0]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two]))
/-- Non-scalar diagonal symplectic-similitude base `[[2, 0], [0, -2]] ∈ GL (Fin 2) ℚ`. -/
def evenBaseGL : GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.diagonal ![(2 : ℚ), -2]
  inv := Matrix.diagonal ![(1 / 2 : ℚ), -1 / 2]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_eq _ _ ⟨by norm_num, rfl, rfl, by norm_num⟩
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_eq _ _ ⟨by norm_num, rfl, rfl, by norm_num⟩
/-- Sharpness Counterexample (a) (`Even ordHalf` obstruction): non-scalar polarized representation.
-/
def evenOrderRep : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) ℚ where
  toFun n := evenBaseGL ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, zpow_add]
/-- Generator `ofAdd 1` maps under `evenOrderRep` to `evenBaseGL`. -/
theorem evenOrderRep_ofAdd_one : evenOrderRep (Multiplicative.ofAdd 1) = evenBaseGL := by
  simp [evenOrderRep]
/-- Quadratic multiplier character `n ↦ (-1) ^ n` for `evenOrderRep`. -/
def evenMultiplier : Multiplicative ℤ →* ℚˣ where
  toFun n := (Units.mk0 (-1 : ℚ) (by norm_num)) ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, zpow_add]
/-- Everywhere-unramified trivial local inertia family on `Multiplicative ℤ`. -/
def trivialPlacesZ : Fin 2 → Subgroup (Multiplicative ℤ) := fun _ ↦ ⊥
/-- Even-order polarization verification (`ordHalf = 2`, skew-symmetric sign `-1`, trivial `H⁰`). -/
theorem sharpness_even_ordHalf_polarized :
    Even 2 ∧ analyticRootSign 2 = 1 ∧
      IsPolarizedConjSelfDual (MulEquiv.inv (Multiplicative ℤ)) evenOrderRep evenMultiplier
        symplecticTwoJ (endoscopicPacketSign ℚ 2) ∧
      fixedSubspace evenOrderRep = ⊥ := by
  have hskew : symplecticTwoJ.val.transpose = (-1 : ℚ) • symplecticTwoJ.val :=
    mat2_eq _ _ (by norm_num [symplecticTwoJ, GeneralLinearGroup.val_mk''])
  have hpol : IsPolarizedConjSelfDual (MulEquiv.inv (Multiplicative ℤ)) evenOrderRep evenMultiplier
      symplecticTwoJ (endoscopicPacketSign ℚ 2) := by
    rw [endoscopicPacketSign_eq_neg_of_even (ordHalf := 2) (by decide),
      isPolarized_iff_conj_eq_conjDualRep]
    refine ⟨Or.inr rfl, hskew, multInt_hom_ext (Units.ext ?_)⟩
    have hinv_e : (↑evenBaseGL⁻¹ : Matrix _ _ ℚ) = Matrix.diagonal ![(1 / 2 : ℚ), -1 / 2] := rfl
    have hconj := conj_eq_smul_inv_transpose symplecticTwoJ evenBaseGL evenBaseGL⁻¹ (-1)
      (mat2_eq _ _ (by
        rw [hinv_e]
        norm_num [symplecticTwoJ, evenBaseGL, GeneralLinearGroup.val_mk'', Matrix.mul_apply,
          Fin.sum_univ_two]))
    simpa [evenOrderRep, evenMultiplier, conjugateRep_val, conjDualRep_val, Matrix.mul_assoc]
      using hconj
  have hbot : fixedSubspace evenOrderRep = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv1 := hv (Multiplicative.ofAdd 1)
    rw [evenOrderRep_ofAdd_one] at hv1
    have h0 := congrFun hv1 0
    have h1 := congrFun hv1 1
    simp only [evenBaseGL, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    exact vec2_eq_zero v (by linear_combination h0) (by linear_combination -h1 / 3)
  exact ⟨⟨1, rfl⟩, by decide, hpol, hbot⟩
/-- Sharpness Counterexample (a): dropping `Odd ordHalf` allows `blochKatoSelmer = ⊥`. -/
theorem sharpness_even_ordHalf_selmer_zero :
    Module.Finite ℚ (blochKatoSelmer evenOrderRep trivialPlacesZ) ∧
      blochKatoSelmer evenOrderRep trivialPlacesZ = ⊥ ∧
      Module.finrank ℚ (blochKatoSelmer evenOrderRep trivialPlacesZ) = 0 := by
  let genZ : Fin 2 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  have hcl : Subgroup.closure (Set.range genZ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← zpow_ofAdd_one x]
    exact (Subgroup.closure (Set.range genZ)).zpow_mem
      (Subgroup.subset_closure ⟨0, rfl⟩) (Multiplicative.toAdd x)
  have : Module.Finite ℚ (cocycleSubspace evenOrderRep) :=
    moduleFinite_cocycle_of_fg evenOrderRep genZ hcl
  have hfin : Module.Finite ℚ (blochKatoSelmer evenOrderRep trivialPlacesZ) :=
    moduleFinite_blochKatoSelmer evenOrderRep trivialPlacesZ
  have hbot : blochKatoSelmer evenOrderRep trivialPlacesZ = ⊥ := by
    rw [eq_bot_iff]
    intro x _
    obtain ⟨u, rfl⟩ := cohomologyMk_surjective evenOrderRep x
    let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let w : Fin 2 → ℚ := ![u.1 g₁ 0, -u.1 g₁ 1 / 3]
    let cob : cocycleSubspace evenOrderRep :=
      ⟨coboundaryLinear evenOrderRep w, range_coboundary_le_cocycle evenOrderRep ⟨w, rfl⟩⟩
    have heq_u : cob = u := cocycle_ext_of_closure_eq_top hcl fun g hg ↦ by
      rcases hg with ⟨_, rfl⟩
      exact vec2_eq _ _
        (by
          simp only [cob, w, g₁, genZ, coboundaryLinear_apply, evenOrderRep_ofAdd_one, evenBaseGL,
            Matrix.mulVec_diagonal, Matrix.cons_val_zero, Pi.sub_apply]
          ring)
        (by
          simp only [cob, w, g₁, genZ, coboundaryLinear_apply, evenOrderRep_ofAdd_one, evenBaseGL,
            Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.sub_apply]
          ring)
    exact (cohomologyMk_eq_zero_iff evenOrderRep u).mpr ⟨w, congrArg Subtype.val heq_u⟩
  refine ⟨hfin, hbot, ?_⟩
  rw [hbot]
  exact finrank_bot ℚ (galoisH1 evenOrderRep)
/-- Sharpness Counterexample (b) (characteristic `p = 2` sign collapse): `3 × 3` over `ZMod 2`. -/
def charTwoOddRankJ : GeneralLinearGroup (Fin 3) (ZMod 2) where
  val := Matrix.of ![![(0 : ZMod 2), 0, 1], ![0, 1, 0], ![1, 0, 0]]
  inv := Matrix.of ![![(0 : ZMod 2), 0, 1], ![0, 1, 0], ![1, 0, 0]]
  val_inv := by decide
  inv_val := by decide
/-- `charTwoOddRankJ` is an order-`2` involution in `GL (Fin 3) (ZMod 2)`. -/
theorem charTwoOddRankJ_sq_eq_one : charTwoOddRankJ ^ 2 = 1 := by decide
private theorem one_eq_neg_one_zmod_two : (1 : ZMod 2) = -1 := by decide
/-- Over `ZMod 2`, symmetric (`Jᵀ = J`) and skew-symmetric (`Jᵀ = -J`) matrices coincide. -/
theorem charTwo_symm_iff_skew {m : ℕ} (J : Matrix (Fin m) (Fin m) (ZMod 2)) :
    J.transpose = J ↔ J.transpose = -J := by
  rw [show -J = J from Matrix.ext fun _ _ ↦ by
    rw [Matrix.neg_apply, ← neg_one_mul, ← one_eq_neg_one_zmod_two, one_mul]]
/-- Sharpness Counterexample (b): `(1 : ZMod 2) = -1` and odd-rank `3 × 3` sign collapse. -/
theorem sharpness_char_two_sign_collapse :
    (1 : ZMod 2) = -1 ∧ charTwoOddRankJ.val.transpose = charTwoOddRankJ.val ∧
      charTwoOddRankJ.val.transpose = -charTwoOddRankJ.val ∧
      ∃ J : GeneralLinearGroup (Fin 3) (ZMod 2), J.val.transpose = -J.val := by
  have hsym : charTwoOddRankJ.val.transpose = charTwoOddRankJ.val := by decide
  have hskew := (charTwo_symm_iff_skew charTwoOddRankJ.val).mp hsym
  exact ⟨one_eq_neg_one_zmod_two, hsym, hskew, ⟨charTwoOddRankJ, hskew⟩⟩
/-- Over `ℚ` (`(2 : ℚ) ≠ 0`), no invertible `3 × 3` skew-symmetric matrix exists. -/
theorem no_skew_gl_three_rat : ¬ ∃ J : GeneralLinearGroup (Fin 3) ℚ, J.val.transpose = -J.val := by
  rintro ⟨J, hskew⟩
  have hneg : J.val.transpose = (-1 : ℚ) • J.val := by rwa [neg_one_smul]
  rcases even_rank_of_skew_symmetric (by norm_num : (2 : ℚ) ≠ 0) J hneg with ⟨k, hk⟩
  omega
/-- Sharpness Counterexample (c): local subgroups generated by `of 0` and `freeCommGen`. -/
def ramifiedCommPlaces : Fin 2 → Subgroup (FreeGroup (Fin 2)) :=
  Fin.cases (Subgroup.zpowers (FreeGroup.of 0)) (fun _ ↦ Subgroup.zpowers freeCommGen)
/-- Sharpness Counterexample (c), Part 1: nonzero `galoisH1` class rejected at ramified place. -/
theorem sharpness_ramified_class_rejected :
    cohomologyMk groundRepFiveP5 groundCocycleFiveP5 ≠ 0 ∧
      cohomologyMk groundRepFiveP5 groundCocycleFiveP5 ∉
        blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces := by
  refine ⟨groundFiveP5_class_ne_zero, fun hmem ↦ ?_⟩
  rw [mem_blochKatoSelmer_cohomologyMk] at hmem
  obtain ⟨w, hw⟩ := hmem 1
  have heval := hw ⟨freeCommGen, Subgroup.mem_zpowers freeCommGen⟩
  rw [MonoidHom.mem_ker.mp freeCommGen_mem_ker_five, Units.val_one, Matrix.one_mulVec, sub_self,
    groundCocycleFiveP5_commGen] at heval
  have h0 := congrFun heval 0
  norm_num at h0
/-- Sharpness Counterexample (c), Part 2: `galoisH1` is nontrivial while `blochKatoSelmer = ⊥`. -/
theorem sharpness_ramified_selmer_bot :
    Nontrivial (galoisH1 groundRepFiveP5) ∧
      Module.Finite ℚ (blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces) ∧
      blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces = ⊥ ∧
      Module.finrank ℚ (blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces) = 0 := by
  have hnontriv : Nontrivial (galoisH1 groundRepFiveP5) :=
    ⟨cohomologyMk groundRepFiveP5 groundCocycleFiveP5, 0, groundFiveP5_class_ne_zero⟩
  have hfin : Module.Finite ℚ (blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces) :=
    moduleFinite_freeGroup_selmer groundRepFiveP5 ramifiedCommPlaces
  have hbot : blochKatoSelmer groundRepFiveP5 ramifiedCommPlaces = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨u, rfl⟩ := cohomologyMk_surjective groundRepFiveP5 x
    rw [mem_blochKatoSelmer_cohomologyMk] at hx
    obtain ⟨w₁, hw₁⟩ := hx 1
    let g₀ : FreeGroup (Fin 2) := FreeGroup.of 0
    let v : Fin 2 → ℚ := ![-u.1 g₀ 0 / 2, -u.1 g₀ 1 / 6]
    let cob : cocycleSubspace groundRepFiveP5 :=
      ⟨coboundaryLinear groundRepFiveP5 v, range_coboundary_le_cocycle groundRepFiveP5 ⟨v, rfl⟩⟩
    have hv_g0 : cob.1 g₀ = u.1 g₀ := vec2_eq _ _
      (by
        simp only [cob, v, g₀, coboundaryLinear_apply, groundRepFiveP5, FreeGroup.lift_apply_of,
          similitudeFiveGL, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Pi.sub_apply]
        ring)
      (by
        simp only [cob, v, g₀, coboundaryLinear_apply, groundRepFiveP5, FreeGroup.lift_apply_of,
          similitudeFiveGL, Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.sub_apply]
        ring)
    have hdiff0 : (u - cob).1 g₀ = 0 := sub_eq_zero.mpr hv_g0.symm
    have hcomm_u : u.1 freeCommGen = 0 := by
      have hev := hw₁ ⟨freeCommGen, Subgroup.mem_zpowers freeCommGen⟩
      rwa [MonoidHom.mem_ker.mp freeCommGen_mem_ker_five, Units.val_one, Matrix.one_mulVec,
        sub_self] at hev
    have hdiff_comm : (u - cob).1 freeCommGen = 0 := by
      change u.1 freeCommGen - coboundaryLinear groundRepFiveP5 v freeCommGen = 0
      rw [hcomm_u, coboundary_eq_zero_of_mem_ker v freeCommGen_mem_ker_five, sub_zero]
    have hdiff1 : (u - cob).1 (FreeGroup.of 1) = 0 := similitudeFiveGL_fixed_zero
      (sub_eq_zero.mp ((cocycle_five_apply_commGen (u - cob) hdiff0).symm.trans hdiff_comm))
    have heq_u : cob = u := cocycle_ext_of_closure_eq_top closure_freeGroup_eq_top fun g hg ↦ by
      rcases hg with ⟨i, rfl⟩
      fin_cases i
      exacts [hv_g0, (sub_eq_zero.mp hdiff1).symm]
    exact (cohomologyMk_eq_zero_iff groundRepFiveP5 u).mpr ⟨v, congrArg Subtype.val heq_u⟩
  refine ⟨hnontriv, hfin, hbot, ?_⟩
  rw [hbot]
  exact finrank_bot ℚ (galoisH1 groundRepFiveP5)

end SharpnessCounterexamples

end NumberTheory.GaloisRepresentations.EndoscopicSignRk
