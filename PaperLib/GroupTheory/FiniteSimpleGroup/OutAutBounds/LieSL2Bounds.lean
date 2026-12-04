module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndexTools
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Frobenius
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.RankOne
import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Root.Basis
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TwistedA.Basic
import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Lie-Type Minimal Proper Subgroup Index Bounds via $\mathrm{SL}_2$-Embeddings

This module applies the master $\mathrm{SL}_2$-minimal-index theorem from
`PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndexTools` to explicit
$\mathrm{SL}_2$-embeddings inside finite simple groups of Lie type, establishing standard-Lean-axiom
lower bounds on `Group.minimalProperIndex`:

1. Untwisted type $A_r(q)$ ($q \ge 4$): $q + 1 \le 2 m(A_r(q))$, and $2^f \le m(A_r(2^f))$ for
   $f \ge 2$.
2. Twisted type ${}^2 A_r(2^f)$ ($r \ge 2$, $f \ge 2$): $2^f \le m({}^2 A_r(2^f))$, via the
   endpoint $\mathrm{SL}_2(\mathbb{F}_{2^f})$-embedding preserving the anti-diagonal Hermitian form
   in characteristic $2$.
3. Untwisted type $D_4(q)$ ($q \ge 4$): $q + 1 \le 2 m(D_4(q))$, via the rank-one spin-carrier
   homomorphism `TauCeti.TypeDSpinCarrier.rankOnePoints` restricted to the fixed subfield.

## Main declarations

- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_groupA_ge`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_groupA_charTwo_ge`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_twistedA_charTwo_ge`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_D4_ge`

## References

- R. W. Carter, *Simple Groups of Lie Type*, Pure and Applied Mathematics **28**, Wiley,
  London, 1972, ISBN `0-471-13735-9`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag, London, 2009, ISBN `978-1-84800-987-5`, `doi:10.1007/978-1-84800-988-2`.
-/

public section

open scoped Matrix

namespace PaperLib.GroupTheory.FiniteSimpleGroup

/-! ### 1. Untwisted Type $A_r(q) \cong \mathrm{PSL}_{r+1}(q)$ -/

section TypeABounds

private def finSplitTwo {n : ℕ} (hn : 2 ≤ n) : Fin n ≃ Fin 2 ⊕ Fin (n - 2) :=
  (finCongr (by omega : n = 2 + (n - 2))).trans finSumFinEquiv.symm

private lemma finSplitTwo_of_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.1 < 2) :
    finSplitTwo hn i = Sum.inl ⟨i.1, hi⟩ := by
  apply (finSplitTwo hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp [finSplitTwo, finCongr, finSumFinEquiv]

private lemma finSplitTwo_of_ge {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : ¬ i.1 < 2) :
    finSplitTwo hn i = Sum.inr ⟨i.1 - 2, by omega⟩ := by
  apply (finSplitTwo hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp only [finSplitTwo, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv_apply_right,
    finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  omega

private lemma reindex_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp).symm

private def sl2ToSL {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    Matrix.SpecialLinearGroup (Fin 2) F →* Matrix.SpecialLinearGroup (Fin n) F where
  toFun A :=
    ⟨Matrix.reindex (finSplitTwo hn).symm (finSplitTwo hn).symm (Matrix.fromBlocks A.1 0 0 1), by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, A.2]⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.reindex (finSplitTwo hn).symm (finSplitTwo hn).symm
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 0 1) = 1
    rw [Matrix.fromBlocks_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  map_mul' A B := by
    apply Subtype.ext
    change Matrix.reindex (finSplitTwo hn).symm (finSplitTwo hn).symm
        (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      Matrix.reindex (finSplitTwo hn).symm (finSplitTwo hn).symm (Matrix.fromBlocks A.1 0 0 1) *
      Matrix.reindex (finSplitTwo hn).symm (finSplitTwo hn).symm (Matrix.fromBlocks B.1 0 0 1)
    rw [← reindex_mul, Matrix.fromBlocks_multiply]
    simp

private lemma sl2ToSL_apply {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) (i j : Fin n) :
    (sl2ToSL hn F A).1 i j =
      if hi : i.1 < 2 then
        if hj : j.1 < 2 then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := by
  change Matrix.fromBlocks A.1 0 0 1 (finSplitTwo hn i) (finSplitTwo hn j) = _
  by_cases hi : i.1 < 2
  · rw [finSplitTwo_of_lt hn hi]
    by_cases hj : j.1 < 2
    · rw [finSplitTwo_of_lt hn hj]
      simp [hi, hj]
    · rw [finSplitTwo_of_ge hn hj]
      simp [hi, hj]
  · rw [finSplitTwo_of_ge hn hi]
    by_cases hj : j.1 < 2
    · rw [finSplitTwo_of_lt hn hj]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hi, hne]
    · rw [finSplitTwo_of_ge hn hj]
      simp only [hi, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1 - 2, by omega⟩ : Fin (n - 2)) ≠ ⟨j.1 - 2, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)
        simp [hij, hne]

private lemma sl2ToSL_transvection_not_mem_center {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    sl2ToSL hn F (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ∉
      Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F) := by
  intro hmem
  have hcomm := Subgroup.mem_center_iff.mp hmem
    (sl2ToSL hn F (Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 1))
  have h00 := congrFun (congrFun (congrArg Subtype.val hcomm) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [← map_mul, ← map_mul, sl2ToSL_apply hn, sl2ToSL_apply hn] at h00
  simp [show (0 : ℕ) < 2 by decide, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

private lemma minimalProperIndex_ge_of_psl_equiv {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] [Fintype F] (hF : 4 ≤ Fintype.card F)
    {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (e : Matrix.ProjectiveSpecialLinearGroup (Fin n) F ≃* S) :
    (Fintype.card F + 1 ≤ 2 * Group.minimalProperIndex S) ∧
    (CharP F 2 → Fintype.card F ≤ Group.minimalProperIndex S) := by
  let φ : Matrix.SpecialLinearGroup (Fin 2) F →* S :=
    e.toMonoidHom.comp ((QuotientGroup.mk' _).comp (sl2ToSL hn F))
  have h1 : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ≠ 1 := by
    intro h
    have hq1 := e.injective (h.trans (map_one e).symm)
    exact sl2ToSL_transvection_not_mem_center hn F ((QuotientGroup.eq_one_iff _).mp hq1)
  exact ⟨(minimalProperIndex_ge_of_sl2_hom hF φ h1).1,
    fun _ ↦ minimalProperIndex_ge_of_sl2_hom_charTwo hF φ h1⟩

/-- Minimal proper subgroup index lower bound for untwisted type $A_r(q)$ ($q \ge 4$):
$q + 1 \le 2 m(A_r(q))$. -/
theorem minimalProperIndex_groupA_ge (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid) (hq : 4 ≤ q.card)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩)]
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩)] :
    q.card + 1 ≤ 2 * Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩) := by
  let d := TauCeti.TypeALieIndex.ofA r q hv
  have hchar : d.1.characteristic = q.p := TauCeti.LieTypeIndex.characteristic_A r q
  have hexp : d.1.fieldExponent = q.exponent := TauCeti.LieTypeIndex.fieldExponent_A r q
  have hrank : d.1.rank = r := by
    change (TauCeti.LieTypeIndex.A r q).dynkinType.rank = r
    rfl
  have : Fact d.1.characteristic.Prime := ⟨by rw [hchar]; exact q.prime_p⟩
  let F := GaloisField d.1.characteristic d.1.fieldExponent
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q.card := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ d.1.fieldExponent_pos.ne', hchar, hexp,
      TauCeti.PrimePower.card_def]
  have hr : 2 ≤ d.1.rank + 1 := by
    have hr1 : 1 ≤ r :=
      ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp
        ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1).1
    omega
  have hres := (minimalProperIndex_ge_of_psl_equiv hr (by omega : 4 ≤ Fintype.card F)
    (TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA r q hv)).1
  rwa [hcardF] at hres

/-- Minimal proper subgroup index lower bound for untwisted type $A_r(2^f)$ ($f \ge 2$):
$2^f \le m(A_r(2^f))$. -/
theorem minimalProperIndex_groupA_charTwo_ge (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid) (hp2 : q.p = 2) (hf : 2 ≤ q.exponent)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩)]
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩)] :
    q.card ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A r q, hv⟩) := by
  let d := TauCeti.TypeALieIndex.ofA r q hv
  have hchar : d.1.characteristic = q.p := TauCeti.LieTypeIndex.characteristic_A r q
  have hexp : d.1.fieldExponent = q.exponent := TauCeti.LieTypeIndex.fieldExponent_A r q
  have hrank : d.1.rank = r := by
    change (TauCeti.LieTypeIndex.A r q).dynkinType.rank = r
    rfl
  have : Fact d.1.characteristic.Prime := ⟨by rw [hchar]; exact q.prime_p⟩
  let F := GaloisField d.1.characteristic d.1.fieldExponent
  have : Fintype F := Fintype.ofFinite F
  have : CharP F 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      have h : ((d.1.characteristic : ℕ) : F) = 0 := CharP.cast_eq_zero F d.1.characteristic
      simpa [hchar, hp2] using h)
  have hcardF : Fintype.card F = q.card := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ d.1.fieldExponent_pos.ne', hchar, hexp,
      TauCeti.PrimePower.card_def]
  have hq4 : 4 ≤ q.card := by
    rw [TauCeti.PrimePower.card_def, hp2]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf)
  have hr : 2 ≤ d.1.rank + 1 := by
    have hr1 : 1 ≤ r :=
      ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp
        ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1).1
    omega
  have hres := (minimalProperIndex_ge_of_psl_equiv hr (by omega : 4 ≤ Fintype.card F)
    (TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA r q hv)).2 inferInstance
  rwa [hcardF] at hres

end TypeABounds

/-! ### 2. Twisted Type ${}^2 A_r(2^f)$ ($r \ge 2$, $f \ge 2$) -/

section TwistedABounds

private def sl2ToEndpoints {r : ℕ} (hr : 2 ≤ r) {K : Type*} [Field K] :
    Matrix.SpecialLinearGroup (Fin 2) K →* Matrix.SpecialLinearGroup (Fin (r + 1)) K where
  toFun A :=
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap ⟨1, by omega⟩ ⟨r, by omega⟩
    let M0 := (sl2ToSL (by omega : 2 ≤ r + 1) K A).1
    let M := Matrix.reindex σ σ M0
    have hdet : M.det = 1 := by
      rw [Matrix.det_reindex_self]
      exact (sl2ToSL (by omega : 2 ≤ r + 1) K A).2
    ⟨M, hdet⟩
  map_one' := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  map_mul' A B := by
    ext i j
    change (Matrix.reindex _ _ ((sl2ToSL (by omega : 2 ≤ r + 1) K (A * B)).1)) i j = _
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, reindex_mul]
    rfl

private lemma sl2ToEndpoints_apply {r : ℕ} (hr : 2 ≤ r) {K : Type*} [Field K]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) (i j : Fin (r + 1)) :
    (sl2ToEndpoints hr A).1 i j =
      if i = 0 then
        if j = 0 then A.1 0 0 else if j = ⟨r, by omega⟩ then A.1 0 1 else 0
      else if i = ⟨r, by omega⟩ then
        if j = 0 then A.1 1 0 else if j = ⟨r, by omega⟩ then A.1 1 1 else 0
      else if i = j then 1 else 0 := by
  change (sl2ToSL (by omega : 2 ≤ r + 1) K A).1
    ((Equiv.swap (⟨1, by omega⟩ : Fin (r + 1)) ⟨r, by omega⟩).symm i)
    ((Equiv.swap (⟨1, by omega⟩ : Fin (r + 1)) ⟨r, by omega⟩).symm j) = _
  rw [Equiv.symm_swap, sl2ToSL_apply (by omega : 2 ≤ r + 1)]
  set σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap ⟨1, by omega⟩ ⟨r, by omega⟩
  have h01 : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h0r : (0 : Fin (r + 1)) ≠ ⟨r, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 h0r
  have hσr : σ ⟨r, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
  have hlt0 : (0 : Fin (r + 1)).1 < 2 := by simp
  have hlt1 : (⟨1, by omega⟩ : Fin (r + 1)).1 < 2 := by dsimp; omega
  by_cases hi0 : i = 0
  · subst hi0
    simp only [hσ0, hlt0, ↓reduceDIte, ↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp [hσ0]
    · by_cases hjr : j = ⟨r, by omega⟩
      · subst hjr; simp [hσr, hj0, hlt1]
      · have hσj : ¬ (σ j).1 < 2 := by
          intro hlt
          have hval : (σ j).1 = 0 ∨ (σ j).1 = 1 := by omega
          rcases hval with h0 | h1
          · exact hj0 (σ.injective ((Fin.ext h0).trans hσ0.symm))
          · exact hjr (σ.injective ((Fin.ext h1).trans hσr.symm))
        simp [hj0, hjr, hσj]
  · by_cases hir : i = ⟨r, by omega⟩
    · subst hir
      simp only [hσr, hlt1, hi0, ↓reduceDIte, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; simp [hσ0]
      · by_cases hjr : j = ⟨r, by omega⟩
        · subst hjr; simp [hσr, hj0, hlt1]
        · have hσj : ¬ (σ j).1 < 2 := by
            intro hlt
            have hval : (σ j).1 = 0 ∨ (σ j).1 = 1 := by omega
            rcases hval with h0 | h1
            · exact hj0 (σ.injective ((Fin.ext h0).trans hσ0.symm))
            · exact hjr (σ.injective ((Fin.ext h1).trans hσr.symm))
          simp [hj0, hjr, hσj]
    · have hσi : ¬ (σ i).1 < 2 := by
        intro hlt
        have hval : (σ i).1 = 0 ∨ (σ i).1 = 1 := by omega
        rcases hval with h0 | h1
        · exact hi0 (σ.injective ((Fin.ext h0).trans hσ0.symm))
        · exact hir (σ.injective ((Fin.ext h1).trans hσr.symm))
      simp [hi0, hir, hσi]

private lemma sl2ToEndpoints_mem_fixedSubgroup_twistedFrobenius {r : ℕ} (hr : 2 ≤ r)
    (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.twistedA r q).Valid) (hp2 : q.p = 2)
    (A : Matrix.SpecialLinearGroup (Fin 2)
      (GaloisField
        (TauCeti.ValidLieTypeIndex.characteristic ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩)
        (TauCeti.ValidLieTypeIndex.fieldExponent ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩ * 2)))
    (hfix : ∀ i j : Fin 2, A.1 i j ^
      TauCeti.ValidLieTypeIndex.fieldOrder ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩ = A.1 i j) :
    sl2ToEndpoints hr A ∈ TauCeti.fixedSubgroup
      (TauCeti.ValidLieTypeIndex.galoisFieldTwistedFrobenius
        ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩ r) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩
  have hchar2 : d.characteristic = 2 := by
    change (TauCeti.LieTypeIndex.twistedA r q).characteristic = 2
    exact (TauCeti.LieTypeIndex.characteristic_twistedA r q).trans hp2
  have : Fact d.characteristic.Prime := ⟨by rw [hchar2]; exact Nat.prime_two⟩
  let K := GaloisField d.characteristic (d.fieldExponent * 2)
  have h2K : (2 : K) = 0 := by
    have h : ((d.characteristic : ℕ) : K) = 0 := CharP.cast_eq_zero K d.characteristic
    simpa [hchar2] using h
  have hneg1 : (-1 : K) = 1 := by
    have : (1 : K) + 1 = 0 := by
      calc (1 : K) + 1 = 2 := by ring
        _ = 0 := h2K
    linear_combination -this
  rw [TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff]
  set M : Matrix (Fin (r + 1)) (Fin (r + 1)) K := (sl2ToEndpoints hr A).1
  have hfix' : ∀ i j : Fin 2, A.1 i j ^ d.fieldOrder = A.1 i j := hfix
  have hM_fix : M.map (· ^ d.fieldOrder) = M := by
    ext i j
    simp only [Matrix.map_apply, M, sl2ToEndpoints_apply hr A i j]
    split_ifs <;> simp only [hfix', one_pow, zero_pow d.fieldOrder_pos.ne']
  rw [hM_fix]
  set Q : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    (TauCeti.typeAGraphConjugator r K : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
  have hQ_apply : ∀ a b : Fin (r + 1), Q a b = if a.1 + b.1 = r then 1 else 0 := fun a b ↦ by
    change (TauCeti.typeAGraphConjugator r K : Matrix (Fin (r + 1)) (Fin (r + 1)) K) a b = _
    rw [TauCeti.typeAGraphConjugator_apply]
    have hrev : (b = a.rev) ↔ (a.1 + b.1 = r) := by
      constructor
      · intro h; subst h; simp [Fin.val_rev]; omega
      · intro h; apply Fin.ext; rw [Fin.val_rev]; omega
    rw [if_congr hrev rfl rfl]
    split_ifs
    · rw [hneg1, one_pow]
    · rfl
  ext i j
  rw [Matrix.mul_apply]
  have hMQ : ∀ k : Fin (r + 1), (Mᵀ * Q) i k = M ⟨r - k.1, by omega⟩ i := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨r - k.1, by omega⟩]
    · simp only [Matrix.transpose_apply, hQ_apply]
      have hsum : r - k.1 + k.1 = r := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
      simp [hsum]
    · intro b _ hb
      have hne : b.1 + k.1 ≠ r := fun h ↦ hb (Fin.ext (by dsimp; omega))
      simp [hQ_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hMQ]
  let i0 : Fin (r + 1) := 0
  let ir : Fin (r + 1) := ⟨r, by omega⟩
  have h0r : i0 ≠ ir := by intro h; have := congrArg Fin.val h; dsimp [i0, ir] at this; omega
  have hsum_endpoints : ∀ (f : Fin (r + 1) → K),
      (∀ k : Fin (r + 1), k ≠ i0 → k ≠ ir → f k = 0) →
      ∑ k : Fin (r + 1), f k = f i0 + f ir := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, ir} : Finset (Fin (r + 1))))
      (fun k _ hk ↦ hf k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h]))),
      Finset.sum_pair h0r]
  have hdetA : A.1 0 0 * A.1 1 1 + A.1 0 1 * A.1 1 0 = 1 := by
    have hd := A.2
    rw [Matrix.det_fin_two] at hd
    have hsub : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 =
        A.1 0 0 * A.1 1 1 + A.1 0 1 * A.1 1 0 := by
      have : -(A.1 0 1 * A.1 1 0) = (-1 : K) * (A.1 0 1 * A.1 1 0) := by ring
      rw [sub_eq_add_neg, this, hneg1, one_mul]
    rwa [← hsub]
  have hadd_self : ∀ x : K, x + x = 0 := fun x ↦ by
    have : x + x = 2 * x := by ring
    rw [this, h2K, zero_mul]
  have hr_ne_0 : (⟨r, by omega⟩ : Fin (r + 1)) ≠ 0 := h0r.symm
  by_cases hi0 : i = 0
  · subst hi0
    rw [hsum_endpoints _ (fun k hk0 hkr ↦ by
      have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hkr' : k.1 ≠ r := fun h ↦ hkr (Fin.ext h)
      have hrk0 : (⟨r - k.1, by omega⟩ : Fin (r + 1)) ≠ 0 := fun h ↦
        hkr' (by have := congrArg Fin.val h; dsimp at this; omega)
      have hrkr : (⟨r - k.1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := fun h ↦
        hk0' (by have := congrArg Fin.val h; dsimp at this; omega)
      simp only [M, sl2ToEndpoints_apply hr A, hrk0, hrkr, ↓reduceIte, zero_mul])]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_zero, Nat.sub_self,
        Fin.mk_zero, ↓reduceIte, hQ_apply, Fin.val_zero, add_zero, show (0 : ℕ) ≠ r by omega]
      simpa [mul_comm] using hadd_self (A.1 1 0 * A.1 0 0)
    · by_cases hjr : j = ⟨r, by omega⟩
      · subst hjr
        simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_zero, Nat.sub_self,
          Fin.mk_zero, ↓reduceIte, hQ_apply, Fin.val_zero, zero_add]
        simpa [mul_comm, add_comm] using hdetA
      · have hjr' : j.1 ≠ r := fun h ↦ hjr (Fin.ext h)
        simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_zero, Nat.sub_self,
          Fin.mk_zero, hj0, hjr, ↓reduceIte, mul_zero, add_zero, hQ_apply, Fin.val_zero,
          zero_add, hjr']
  · by_cases hir : i = ⟨r, by omega⟩
    · subst hir
      rw [hsum_endpoints _ (fun k hk0 hkr ↦ by
        have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hkr' : k.1 ≠ r := fun h ↦ hkr (Fin.ext h)
        have hrk0 : (⟨r - k.1, by omega⟩ : Fin (r + 1)) ≠ 0 := fun h ↦
          hkr' (by have := congrArg Fin.val h; dsimp at this; omega)
        have hrkr : (⟨r - k.1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := fun h ↦
          hk0' (by have := congrArg Fin.val h; dsimp at this; omega)
        simp only [M, sl2ToEndpoints_apply hr A, hrk0, hrkr, ↓reduceIte, zero_mul])]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_zero, Nat.sub_self,
          Fin.mk_zero, ↓reduceIte, hQ_apply, Fin.val_zero, add_zero]
        simpa [mul_comm, add_comm] using hdetA
      · by_cases hjr : j = ⟨r, by omega⟩
        · subst hjr
          simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_self, Fin.mk_zero,
            ↓reduceIte, hQ_apply, show r + r ≠ r by omega]
          simpa [mul_comm, show r ≠ 0 by omega] using hadd_self (A.1 1 1 * A.1 0 1)
        · have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp only [M, sl2ToEndpoints_apply hr A, i0, ir, hr_ne_0, Nat.sub_self, Fin.mk_zero,
            hj0, hjr, ↓reduceIte, mul_zero, add_zero, hQ_apply, show r + j.1 ≠ r by omega]
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hir' : i.1 ≠ r := fun h ↦ hir (Fin.ext h)
      rw [Finset.sum_eq_single ⟨r - i.1, by omega⟩]
      · have hri0 : (⟨r - i.1, by omega⟩ : Fin (r + 1)) ≠ 0 := fun h ↦
          hir' (by have := congrArg Fin.val h; dsimp at this; omega)
        have hrir : (⟨r - i.1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, by omega⟩ := fun h ↦
          hi0' (by have := congrArg Fin.val h; dsimp at this; omega)
        have hrr : (⟨r - (r - i.1), by omega⟩ : Fin (r + 1)) = i :=
          Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ i.2))
        rw [hrr]
        simp only [M, sl2ToEndpoints_apply hr A, hi0, hir, hri0, hrir, ↓reduceIte, one_mul,
          hQ_apply]
        by_cases hij : i.1 + j.1 = r
        · have heq : (⟨r - i.1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp; omega)
          simp only [hij, heq, ↓reduceIte]
        · have hne : (⟨r - i.1, by omega⟩ : Fin (r + 1)) ≠ j := fun h ↦ hij (by
            have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hij, hne, ↓reduceIte]
      · intro k _ hk
        have hrk_ne : (⟨r - k.1, by omega⟩ : Fin (r + 1)) ≠ i := by
          intro h
          have hv' : r - k.1 = i.1 := congrArg Fin.val h
          exact hk (Fin.ext (by dsimp; omega))
        by_cases hrk0 : (⟨r - k.1, by omega⟩ : Fin (r + 1)) = 0
        · simp only [M, sl2ToEndpoints_apply hr A, hrk0, hi0, hir, ↓reduceIte, zero_mul]
        · by_cases hrkr : (⟨r - k.1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩
          · simp only [M, sl2ToEndpoints_apply hr A, hrkr, hr_ne_0, hi0, hir, ↓reduceIte, zero_mul]
          · simp only [M, sl2ToEndpoints_apply hr A, hrk0, hrkr, hrk_ne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Minimal proper subgroup index lower bound for twisted type ${}^2 A_r(2^f)$ ($r \ge 2$,
$f \ge 2$): $2^f \le m({}^2 A_r(2^f))$. -/
theorem minimalProperIndex_twistedA_charTwo_ge (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedA r q).Valid) (hp2 : q.p = 2) (hf : 2 ≤ q.exponent)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩)]
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩)] :
    q.card ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩) := by
  classical
  have hr : 2 ≤ r :=
    TauCeti.LieTypeIndex.two_le_of_twistedA_inStandardRange
      ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  let d := TauCeti.TypeALieIndex.ofTwistedA r q hv
  let eF := TauCeti.TypeALieIndex.specialUnitaryEquivFixedPoints r q hv
  let eG : TauCeti.DerivedCentralQuotient
      ↥(TauCeti.fixedSubgroup (d.1.galoisFieldTwistedFrobenius r)) ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.twistedA r q, hv⟩ :=
    (TauCeti.DerivedCentralQuotient.congr eF).trans <|
      TauCeti.FixedPointCandidate.congr (MulEquiv.refl _) <|
        MonoidHom.ext <| DFunLike.congr_fun <|
          (TauCeti.GraphTwistedIndex.steinberg_twistedA hv).symm.trans
            (TauCeti.ValidLieTypeIndex.steinberg_twistedA hv).symm
  have hchar2 : d.1.characteristic = 2 := by
    change (TauCeti.LieTypeIndex.twistedA r q).characteristic = 2
    exact (TauCeti.LieTypeIndex.characteristic_twistedA r q).trans hp2
  have hexp : d.1.fieldExponent = q.exponent :=
    TauCeti.LieTypeIndex.fieldExponent_twistedA r q
  have hford : d.1.fieldOrder = q.card := by
    rw [d.1.fieldOrder_eq_characteristic_pow, hchar2, hexp, TauCeti.PrimePower.card_def, hp2]
  have : Fact d.1.characteristic.Prime := ⟨by rw [hchar2]; exact Nat.prime_two⟩
  have hne2 : d.1.fieldExponent * 2 ≠ 0 := by rw [hexp]; have := q.exponent_pos; omega
  have : NeZero (d.1.fieldExponent * 2) := ⟨hne2⟩
  let K := GaloisField d.1.characteristic (d.1.fieldExponent * 2)
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      have h : ((d.1.characteristic : ℕ) : K) = 0 := CharP.cast_eq_zero K d.1.characteristic
      simpa [hchar2] using h)
  let F₀ : Subfield K := TauCeti.frobeniusFixedSubfield K d.1.characteristic d.1.fieldExponent
  have : Fintype F₀ := Fintype.ofFinite F₀
  have : CharP F₀ 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (Subtype.ext (by
      push_cast
      exact CharP.cast_eq_zero K 2))
  have hmem_F0 : ∀ x : K, x ∈ F₀ ↔ x ^ q.card = x := fun x ↦ by
    rw [show (x ∈ F₀) = (x ∈ TauCeti.frobeniusFixedSubfield K d.1.characteristic d.1.fieldExponent)
      from rfl, TauCeti.mem_frobeniusFixedSubfield, ← d.1.fieldOrder_eq_characteristic_pow, hford]
  have hcard_F0 : Fintype.card F₀ = q.card := by
    have hcardK : Fintype.card K = q.card ^ 2 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hne2, hchar2, hexp, pow_mul,
        TauCeti.PrimePower.card_def, hp2]
    have hq2 : 2 ≤ q.card := by
      rw [TauCeti.PrimePower.card_def, hp2]
      exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord_g : orderOf g = q.card ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        hcardK]
    let f : Fin (q.card - 1) → F₀ˣ := fun k ↦
      have hpow : ((g ^ ((q.card + 1) * k.1) : Kˣ) : K) ^ q.card =
          (g ^ ((q.card + 1) * k.1) : Kˣ) := by
        have h1 : (g ^ ((q.card + 1) * k.1)) ^ (q.card - 1) = 1 := by
          rw [← pow_mul]
          have hmul : (q.card + 1) * k.1 * (q.card - 1) = (q.card ^ 2 - 1) * k.1 := by
            zify [show 1 ≤ q.card by omega, show 1 ≤ q.card ^ 2 by nlinarith]; ring
          rw [hmul, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
        have h1K : ((g ^ ((q.card + 1) * k.1) : Kˣ) : K) ^ (q.card - 1) = 1 := by
          simpa using congrArg Units.val h1
        calc ((g ^ ((q.card + 1) * k.1) : Kˣ) : K) ^ q.card
            = ((g ^ ((q.card + 1) * k.1) : Kˣ) : K) ^ (q.card - 1) *
                ((g ^ ((q.card + 1) * k.1) : Kˣ) : K) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = 1 * _ := by rw [h1K]
          _ = _ := one_mul _
      Units.mk0 ⟨_, (hmem_F0 _).mpr hpow⟩ (fun h0 ↦
        (g ^ ((q.card + 1) * k.1)).ne_zero (congrArg Subtype.val h0))
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
      have hK : g ^ ((q.card + 1) * k₁.1) = g ^ ((q.card + 1) * k₂.1) :=
        Units.ext (congrArg (fun u : F₀ˣ ↦ ((u : F₀) : K)) h)
      have hmod : (q.card + 1) * k₁.1 ≡ (q.card + 1) * k₂.1 [MOD q.card ^ 2 - 1] := by
        rw [← hord_g]; exact pow_eq_pow_iff_modEq.mp hK
      have hlt₁ : (q.card + 1) * k₁.1 < q.card ^ 2 - 1 := by
        have : (q.card + 1) * (q.card - 1) = q.card ^ 2 - 1 := by
          zify [show 1 ≤ q.card by omega, show 1 ≤ q.card ^ 2 by nlinarith]; ring
        rw [← this]; exact Nat.mul_lt_mul_of_pos_left k₁.2 (by omega)
      have hlt₂ : (q.card + 1) * k₂.1 < q.card ^ 2 - 1 := by
        have : (q.card + 1) * (q.card - 1) = q.card ^ 2 - 1 := by
          zify [show 1 ≤ q.card by omega, show 1 ≤ q.card ^ 2 by nlinarith]; ring
        rw [← this]; exact Nat.mul_lt_mul_of_pos_left k₂.2 (by omega)
      have heq : (q.card + 1) * k₁.1 = (q.card + 1) * k₂.1 := by
        rw [← Nat.mod_eq_of_lt hlt₁, ← Nat.mod_eq_of_lt hlt₂]; exact hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q.card + 1) heq)
    have hge : q.card - 1 ≤ Fintype.card F₀ˣ := by
      simpa using Fintype.card_le_of_injective f hf_inj
    have hle : Fintype.card F₀ˣ ≤ q.card - 1 := by
      let p : Polynomial K := Polynomial.X ^ q.card - Polynomial.X
      have hp_ne : p ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff q.card) h0
        simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_zero, ↓reduceIte, show (1 : ℕ) ≠ q.card by omega, sub_zero] at hcoeff
        exact one_ne_zero hcoeff
      have hsub : ∀ x : F₀, (x : K) ∈ p.roots.toFinset := fun x ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (hmem_F0 x.1).mp x.2
      have hcard_le : Fintype.card F₀ ≤ p.roots.toFinset.card := by
        have hinj : Function.Injective (fun x : F₀ ↦ (⟨x.1, hsub x⟩ : p.roots.toFinset)) :=
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : p.roots.toFinset ↦ z.1) h)
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
      have hdeg : p.natDegree ≤ q.card := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_X_pow_le q.card
        · exact Polynomial.natDegree_X_le.trans (by omega)
      have hroots : p.roots.toFinset.card ≤ q.card :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)
      have := Fintype.card_units (α := F₀)
      omega
    have := Fintype.card_units (α := F₀)
    omega
  have hF0_ge4 : 4 ≤ Fintype.card F₀ := by
    rw [hcard_F0, TauCeti.PrimePower.card_def, hp2]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf)
  let φ₀ : Matrix.SpecialLinearGroup (Fin 2) F₀ →*
      ↥(TauCeti.fixedSubgroup (d.1.galoisFieldTwistedFrobenius r)) :=
    (sl2ToEndpoints hr |>.comp (Matrix.SpecialLinearGroup.map F₀.subtype)).codRestrict _ fun A ↦ by
      refine sl2ToEndpoints_mem_fixedSubgroup_twistedFrobenius hr q hv hp2 _ fun i j ↦ ?_
      change ((A.1 i j : F₀) : K) ^ d.1.fieldOrder = ((A.1 i j : F₀) : K)
      rw [hford]
      exact (hmem_F0 _).mp (A.1 i j).2
  have hnt : ∀ t : F₀, t ≠ 0 →
      φ₀ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t) ≠ 1 := by
    intro t ht h1
    have h0r := congrFun (congrFun (congrArg
      (fun x : ↥(TauCeti.fixedSubgroup (d.1.galoisFieldTwistedFrobenius r)) ↦
        (x.1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K)) h1) 0) ⟨r, by omega⟩
    have h0_ne_r : (0 : Fin (r + 1)) ≠ ⟨r, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hL : (sl2ToEndpoints hr (Matrix.SpecialLinearGroup.map F₀.subtype
        (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t))).1
        0 ⟨r, by omega⟩ = (t : K) := by
      rw [sl2ToEndpoints_apply hr]
      simp [h0_ne_r.symm, Matrix.SpecialLinearGroup.map_transvection,
        Matrix.SpecialLinearGroup.transvection_coe]
    have hR : ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 ⟨r, by omega⟩) = 0 := by
      simp [Matrix.one_apply_ne h0_ne_r]
    change (sl2ToEndpoints hr (Matrix.SpecialLinearGroup.map F₀.subtype
      (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t))).1
      0 ⟨r, by omega⟩ = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 ⟨r, by omega⟩ at h0r
    rw [hL, hR] at h0r
    exact ht (Subtype.ext h0r)
  have hres := (minimalProperIndex_ge_of_sl2_hom_derivedCentralQuotient hF0_ge4 eG φ₀ hnt).2
    inferInstance
  rwa [hcard_F0] at hres

end TwistedABounds

/-! ### 3. Untwisted Type $D_4(q)$ ($q \ge 4$) -/

section TypeD4Bounds

private lemma rootSubgroupPoints_D4_ne_one {K : Type*} [Field K] {t : K} (ht : t ≠ 0) :
    TauCeti.TypeDSpinCarrier.rootSubgroupPoints 4 (by decide) (.inl 0) K
      (Multiplicative.ofAdd t) ≠ 1 := by
  intro h1
  let e := (Fintype.equivFin (Finset (Fin 4))).symm
  let s : Finset (Fin 4) := {⟨1, by decide⟩}
  let a : Fin (TauCeti.TypeDSpinCarrier.dimension 4) := e.symm s
  let a' : Fin (TauCeti.TypeDSpinCarrier.dimension 4) :=
    TauCeti.TypeDSpinCarrier.basisReflection 4 0 a
  have hsa : TauCeti.TypeDSpinCarrier.signSet 4 a = s := by
    simp [TauCeti.TypeDSpinCarrier.signSet, a, e]
  have hwa : TauCeti.TypeDSpinCarrier.basisWeight 4 a 0 = -1 := by
    rw [TauCeti.TypeDSpinCarrier.basisWeight, hsa, TauCeti.DynkinType.typeDSpinWeight_apply]
    decide
  have ha' : TauCeti.DynkinType.typeDSpinReflection (0 : Fin 4)
      (TauCeti.TypeDSpinCarrier.signSet 4 a) = TauCeti.TypeDSpinCarrier.signSet 4 a' := by
    simp [a']
  obtain ⟨c, hc⟩ := TauCeti.TypeDSpinCarrier.exists_rootSubgroupPoints_inl_mulVec_single_sub
    4 (by decide) (0 : Fin 4) hwa ha' K
  have hmove := hc (Multiplicative.ofAdd t)
  have hcoord := congrFun hmove.symm a'
  simp [h1, Matrix.one_apply, Pi.single_apply, eq_comm] at hcoord
  have hc_ne : ((c : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp
  exact hcoord.elim ht hc_ne

/-- Minimal proper subgroup index lower bound for untwisted type $D_4(q)$ ($q \ge 4$):
$q + 1 \le 2 m(D_4(q))$. -/
theorem minimalProperIndex_D4_ge (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) (hq : 4 ≤ q.card)
    [Finite (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩)]
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩)] :
    q.card + 1 ≤ 2 * Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) := by
  let d : TauCeti.TypeDLieIndex := ⟨⟨TauCeti.LieTypeIndex.D 4 q, hv⟩, by simp⟩
  let eG : d.Group ≃* TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩ :=
    TauCeti.FixedPointCandidate.congr (MulEquiv.refl _) <|
      MonoidHom.ext <| DFunLike.congr_fun <|
        (TauCeti.GraphTwistedIndex.steinberg_D hv).symm.trans
          (TauCeti.ValidLieTypeIndex.steinberg_D hv).symm
  have : Finite d.1.fixedField :=
    Nat.finite_of_card_ne_zero (by rw [d.1.card_fixedField]; exact d.1.fieldOrder_pos.ne')
  have : Fintype d.1.fixedField := Fintype.ofFinite d.1.fixedField
  let K := d.1.fixedField
  have hcardK : Fintype.card K = q.card := by
    rw [← Nat.card_eq_fintype_card, d.1.card_fixedField]
    exact TauCeti.LieTypeIndex.fieldOrder_D 4 q
  have hK4 : 4 ≤ Fintype.card K := by omega
  have hrank : d.1.rank = 4 := rfl
  let emb : Matrix.SpecialLinearGroup (Fin 2) K →* d.toTypeDDiagramLieIndex.AmbientGroup :=
    (TauCeti.TypeDSpinCarrier.rankOnePoints d.1.rank d.toTypeDDiagramLieIndex.four_le_rank
      d.1.Closure ⟨0, by rw [hrank]; decide⟩).comp (Matrix.SpecialLinearGroup.map K.subtype)
  have hemb_fixed : ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
      emb A ∈ TauCeti.fixedSubgroup d.steinberg := by
    intro A
    induction A using Matrix.SL2.transvection_induction with
    | htransvec a b hab t =>
      rw [TauCeti.mem_fixedSubgroup, d.steinberg_def,
        d.toTypeDDiagramLieIndex.frobenius_def]
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · change TauCeti.TypeDSpinCarrier.frobenius _ _ _ _ _ (emb _) = emb _
        simp only [emb, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_transvection,
          TauCeti.TypeDSpinCarrier.rankOnePoints_upper_transvection,
          TauCeti.TypeDSpinCarrier.frobenius_rootSubgroupPoints, toAdd_ofAdd]
        congr 2
        rw [← d.1.fieldOrder_eq_characteristic_pow]
        exact (d.1.mem_fixedField).mp t.2
      · change TauCeti.TypeDSpinCarrier.frobenius _ _ _ _ _ (emb _) = emb _
        simp only [emb, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_transvection,
          TauCeti.TypeDSpinCarrier.rankOnePoints_lower_transvection,
          TauCeti.TypeDSpinCarrier.frobenius_rootSubgroupPoints, toAdd_ofAdd]
        congr 2
        rw [← d.1.fieldOrder_eq_characteristic_pow]
        exact (d.1.mem_fixedField).mp t.2
      · exact (hab rfl).elim
    | hmul g₁ g₂ hg₁ hg₂ =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hg₁ hg₂
  let φ₀ : Matrix.SpecialLinearGroup (Fin 2) K →* ↥(TauCeti.fixedSubgroup d.steinberg) :=
    emb.codRestrict _ hemb_fixed
  have hnt : ∀ t : K, t ≠ 0 →
      φ₀ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t) ≠ 1 := by
    intro t ht h1
    have hamb : emb (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t) = 1 :=
      congrArg Subtype.val h1
    simp only [emb, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_transvection,
      TauCeti.TypeDSpinCarrier.rankOnePoints_upper_transvection] at hamb
    have hne0 : (K.subtype t : d.1.Closure) ≠ 0 := fun h0 ↦
      ht (K.subtype.injective (h0.trans (map_zero K.subtype).symm))
    exact rootSubgroupPoints_D4_ne_one hne0 hamb
  have hres := (minimalProperIndex_ge_of_sl2_hom_derivedCentralQuotient hK4 eG φ₀ hnt).1
  rwa [hcardK] at hres

end TypeD4Bounds

end PaperLib.GroupTheory.FiniteSimpleGroup
