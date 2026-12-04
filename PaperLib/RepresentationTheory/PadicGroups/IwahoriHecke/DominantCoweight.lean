module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Dominant Coweights, Coxeter Descent, and Invertible Translation Basis Elements

This module establishes the Iwahori–Matsumoto length combinatorics, extended affine Coxeter descent,
and invertibility of Hecke basis elements inside any `R`-algebra `A` equipped with an
`IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A` over an arbitrary commutative ring `R` and unit
`qHalf : Rˣ`:

1. **Length additivity and Coxeter descent**: dominant translations satisfy
   `(iwahoriLength (coweightElem μ) : ℤ) = twoRhoEval μ` and
   `iwahoriLength ⟨μ, σ⟩ = iwahoriLength (coweightElem μ) + iwahoriLength (finiteWeylElem σ)`.
   Length-zero elements of `ExtendedAffineWeyl n` (`n ≥ 1`) are powers of `omegaShift n`, and every
   positive-length element admits a right simple-reflection descent before or after
   `(omegaShift n)⁻¹`.
2. **Invertible Hecke basis elements and dominant coweight units**: every basis element `T_w` is a
   unit in `A` (`PadicGroups.bernsteinIsUnitBasis`), yielding the multiplicative dominant coweight
   units `PadicGroups.dominantCoweightUnit` and length-additive multiplication on dominant
   translations.

## Main declarations

* `PadicGroups.bernsteinIsDominant_add`, `PadicGroups.bernsteinIsDominant_of_adjacent`
* `PadicGroups.bernsteinIwahoriLength_coweight_of_isDominant`,
  `PadicGroups.bernsteinIwahoriLength_coweight_mul_finiteWeyl`
* `PadicGroups.bernsteinIwahoriLength_eq_zero_iff`, `PadicGroups.bernsteinRightCoxeterDescent`,
  `PadicGroups.bernsteinFiniteWeyl_right_descent`
* `PadicGroups.bernsteinIsUnitBasis`, `PadicGroups.dominantCoweightUnit`,
  `PadicGroups.bernsteinDominantBasis_mul_add`, `PadicGroups.bernsteinDominantBasis_comm`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the Hecke
  rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

/-! ### 1. Dominance, Length Additivity, and Extended Affine Coxeter Descent -/

private lemma isDominantCoweight_iff {n : ℕ} {μ : CoweightLattice n} :
    IsDominantCoweight μ ↔ ∀ i j : Fin n, i ≤ j → μ j ≤ μ i :=
  Iff.rfl

private lemma twoRhoEval_eq {n : ℕ} (μ : CoweightLattice n) :
    twoRhoEval μ = ∑ p ∈ upperPairs n, (μ p.1 - μ p.2) :=
  rfl

private lemma iwahoriPairLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n) :
    iwahoriPairLength w a b =
      if w.perm a < w.perm b then
        (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
      else
        (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs :=
  rfl

private lemma iwahoriLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w = ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2 :=
  rfl

private lemma coweightElem_coweight {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).coweight = μ :=
  rfl

private lemma coweightElem_perm {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).perm = 1 :=
  rfl

private lemma finiteWeylElem_coweight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (finiteWeylElem σ).coweight = 0 :=
  rfl

private lemma finiteWeylElem_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (finiteWeylElem σ).perm = σ :=
  rfl

private lemma simpleFiniteRefl_coweight {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 :=
  rfl

private lemma simpleFiniteRefl_perm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
  rfl

private lemma omegaShift_coweight {n : ℕ} [NeZero n] (k : Fin n) :
    (omegaShift n).coweight k = if k.val = n - 1 then 1 else 0 :=
  rfl

private lemma omegaShift_perm {n : ℕ} [NeZero n] :
    (omegaShift n).perm = omegaPerm n :=
  rfl

private lemma omegaPerm_symm_eq {n : ℕ} [NeZero n] (k : Fin n) :
    (omegaPerm n)⁻¹ k =
      if h : k.val + 1 = n then
        ⟨0, NeZero.pos n⟩
      else
        ⟨k.val + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) h⟩ :=
  rfl

theorem bernsteinTwoRhoEval_neg {n : ℕ} (μ : CoweightLattice n) :
    twoRhoEval (-μ) = -twoRhoEval μ := by
  have h0 : twoRhoEval (-μ + μ) = 0 := by
    rw [neg_add_cancel, twoRhoEval_zero]
  rw [twoRhoEval_add] at h0
  omega

theorem bernsteinTwoRhoEval_sub {n : ℕ} (μ ν : CoweightLattice n) :
    twoRhoEval (μ - ν) = twoRhoEval μ - twoRhoEval ν := by
  rw [sub_eq_add_neg, twoRhoEval_add, bernsteinTwoRhoEval_neg, sub_eq_add_neg]

/-- Dominant coweights form an additive subsemigroup of `CoweightLattice n`. -/
theorem bernsteinIsDominant_add {n : ℕ} {μ ν : CoweightLattice n}
    (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν) :
    IsDominantCoweight (μ + ν) := by
  rw [isDominantCoweight_iff] at hμ hν ⊢
  intro i j hij
  exact add_le_add (hμ i j hij) (hν i j hij)

/-- Adjacent dominance implies full dominance on `CoweightLattice n`. -/
theorem bernsteinIsDominant_of_adjacent {n : ℕ} {μ : CoweightLattice n}
    (hadj : ∀ (i : Fin n) (hi : i.val + 1 < n), μ ⟨i.val + 1, hi⟩ ≤ μ i) :
    IsDominantCoweight μ := by
  rw [isDominantCoweight_iff]
  have hstep : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d → μ j ≤ μ i := by
    intro d
    induction d with
    | zero =>
        intro i j hij
        have heq : j = i := Fin.ext (by omega)
        rw [heq]
    | succ d ih =>
        intro i j hij
        have hjlt : j.val < n := j.isLt
        have hi' : i.val + d < n := by omega
        have hi'' : i.val + d + 1 < n := by omega
        have hj : j = ⟨i.val + d + 1, hi''⟩ := Fin.ext (by omega)
        rw [hj]
        exact le_trans (hadj ⟨i.val + d, hi'⟩ hi'') (ih i ⟨i.val + d, hi'⟩ rfl)
  intro i j hij
  have hijv : i.val ≤ j.val := hij
  exact hstep (j.val - i.val) i j (by omega)

/-- For a dominant coweight `μ`, `(iwahoriLength (coweightElem μ) : ℤ) = twoRhoEval μ`. -/
theorem bernsteinIwahoriLength_coweight_of_isDominant {n : ℕ} {μ : CoweightLattice n}
    (hμ : IsDominantCoweight μ) :
    (iwahoriLength (coweightElem μ) : ℤ) = twoRhoEval μ := by
  rw [iwahoriLength_eq, twoRhoEval_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  have hle : μ p.2 ≤ μ p.1 := isDominantCoweight_iff.mp hμ p.1 p.2 (le_of_lt hab)
  rw [iwahoriPairLength_eq, coweightElem_perm, coweightElem_coweight]
  simp only [Equiv.Perm.one_apply, hab, ↓reduceIte]
  omega

theorem bernsteinIwahoriLength_coweight_add_of_isDominant {n : ℕ} {μ ν : CoweightLattice n}
    (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν) :
    iwahoriLength (coweightElem (μ + ν)) =
      iwahoriLength (coweightElem μ) + iwahoriLength (coweightElem ν) := by
  have hsum : IsDominantCoweight (μ + ν) := bernsteinIsDominant_add hμ hν
  have hcast :
      (iwahoriLength (coweightElem (μ + ν)) : ℤ) =
        (iwahoriLength (coweightElem μ) + iwahoriLength (coweightElem ν) : ℕ) := by
    rw [Nat.cast_add, bernsteinIwahoriLength_coweight_of_isDominant hsum,
      bernsteinIwahoriLength_coweight_of_isDominant hμ,
      bernsteinIwahoriLength_coweight_of_isDominant hν, twoRhoEval_add]
  exact Int.ofNat.inj hcast

private def ordPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

private lemma ordPair_mem_upperPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ upperPairs n) :
    ordPair σ p ∈ upperPairs n := by
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt hab)
  unfold ordPair
  split_ifs with hlt
  · exact mem_upperPairs_iff.mpr hlt
  · exact mem_upperPairs_iff.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)

private lemma ordPair_inv_left {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ upperPairs n) :
    ordPair σ⁻¹ (ordPair σ p) = p := by
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  have hnotba : ¬ p.2 < p.1 := not_lt_of_gt hab
  unfold ordPair
  by_cases hlt : σ p.1 < σ p.2
  · simp [hlt, Equiv.Perm.inv_def, hab]
  · simp [hlt, Equiv.Perm.inv_def, hnotba]

private lemma sum_upperPairs_ordPair {n : ℕ} {M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin n)) (f : Fin n × Fin n → M) :
    ∑ p ∈ upperPairs n, f (ordPair σ p) = ∑ q ∈ upperPairs n, f q := by
  refine Finset.sum_nbij (ordPair σ) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp
    exact ordPair_mem_upperPairs σ hp
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := ordPair_inv_left σ hp₁
    have h₂ := ordPair_inv_left σ hp₂
    rw [heq] at h₁
    exact h₁.symm.trans h₂
  · intro q hq
    refine ⟨ordPair σ⁻¹ q, ordPair_mem_upperPairs σ⁻¹ hq, ?_⟩
    simpa using ordPair_inv_left σ⁻¹ hq

/-- For every dominant coweight `μ` and finite Weyl permutation `σ`, `(μ, σ) = (μ, 1)(0, σ)` is
length-additive. -/
theorem bernsteinIwahoriLength_coweight_mul_finiteWeyl {n : ℕ}
    {μ : CoweightLattice n} (hμ : IsDominantCoweight μ) (σ : Equiv.Perm (Fin n)) :
    iwahoriLength ⟨μ, σ⟩ =
      iwahoriLength (coweightElem μ) + iwahoriLength (finiteWeylElem σ) := by
  have hpair :
      ∀ p ∈ upperPairs n,
        iwahoriPairLength ⟨μ, σ⟩ p.1 p.2 =
          (μ (ordPair σ p).1 - μ (ordPair σ p).2).natAbs +
            iwahoriPairLength (finiteWeylElem σ) p.1 p.2 := by
    intro p hp
    have hq : ordPair σ p ∈ upperPairs n := ordPair_mem_upperPairs σ hp
    have hqlt : (ordPair σ p).1 < (ordPair σ p).2 := mem_upperPairs_iff.mp hq
    have hdom : μ (ordPair σ p).2 ≤ μ (ordPair σ p).1 :=
      isDominantCoweight_iff.mp hμ _ _ (le_of_lt hqlt)
    rw [iwahoriPairLength_eq, iwahoriPairLength_eq, finiteWeylElem_coweight,
      finiteWeylElem_perm]
    unfold ordPair at hdom ⊢
    by_cases hlt : σ p.1 < σ p.2
    · simp only [hlt, ↓reduceIte, Pi.zero_apply] at hdom ⊢
      omega
    · simp only [hlt, ↓reduceIte, Pi.zero_apply] at hdom ⊢
      omega
  rw [iwahoriLength_eq, Finset.sum_congr rfl hpair, Finset.sum_add_distrib,
    sum_upperPairs_ordPair σ (fun q ↦ (μ q.1 - μ q.2).natAbs)]
  rw [iwahoriLength_eq (coweightElem μ), iwahoriLength_eq (finiteWeylElem σ)]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqlt : q.1 < q.2 := mem_upperPairs_iff.mp hq
  rw [iwahoriPairLength_eq, coweightElem_perm, coweightElem_coweight]
  simp only [Equiv.Perm.one_apply, hqlt, ↓reduceIte]

private lemma iwahoriLength_inv {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w⁻¹ = iwahoriLength w := by
  rw [iwahoriLength_eq, iwahoriLength_eq,
    ← sum_upperPairs_ordPair w.perm (fun q ↦ iwahoriPairLength w⁻¹ q.1 q.2)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  have hnotba : ¬ p.2 < p.1 := not_lt_of_gt hab
  rw [iwahoriPairLength_eq, iwahoriPairLength_eq]
  unfold ordPair
  by_cases hlt : w.perm p.1 < w.perm p.2
  · simp only [hlt, ↓reduceIte, ExtendedAffineWeyl.inv_perm, ExtendedAffineWeyl.inv_coweight,
      Pi.neg_apply, coweightPermAct_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Equiv.symm_symm, hab]
    omega
  · simp only [hlt, ↓reduceIte, ExtendedAffineWeyl.inv_perm, ExtendedAffineWeyl.inv_coweight,
      Pi.neg_apply, coweightPermAct_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Equiv.symm_symm, hnotba]
    omega

private lemma swap_adj_val {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (x : Fin n) :
    (Equiv.swap i ⟨i.val + 1, hi⟩ x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  by_cases hxi : x = i
  · subst hxi
    rw [Equiv.swap_apply_left]
    simp
  · have hxiv : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h)
    by_cases hxj : x = ⟨i.val + 1, hi⟩
    · subst hxj
      rw [Equiv.swap_apply_right]
      simp
    · have hxjv : x.val ≠ i.val + 1 := fun h ↦ hxj (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      simp [hxiv, hxjv]

/-- An adjacent transposition `(i, i + 1)` preserves order on every strict upper pair except
`(i, i + 1)` itself. -/
theorem bernsteinSwapAdj_lt_of_ne {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {p : Fin n × Fin n} (hp : p ∈ upperPairs n) (hne : p ≠ (i, ⟨i.val + 1, hi⟩)) :
    Equiv.swap i ⟨i.val + 1, hi⟩ p.1 < Equiv.swap i ⟨i.val + 1, hi⟩ p.2 := by
  have hab : p.1.val < p.2.val := mem_upperPairs_iff.mp hp
  have hpair : ¬ (p.1.val = i.val ∧ p.2.val = i.val + 1) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  rw [Fin.lt_def, swap_adj_val, swap_adj_val]
  split_ifs with ha1 ha2 hb1 hb2 hb1' hb2' hb1'' hb2''
  all_goals omega

/-- Reindexing `(upperPairs n).erase (i, i + 1)` under the adjacent swap `Equiv.swap i (i + 1)`. -/
theorem bernsteinSumUpperPairs_erase_adj {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (hi : i.val + 1 < n) (f : Fin n × Fin n → M) :
    ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
        f (Equiv.swap i ⟨i.val + 1, hi⟩ p.1, Equiv.swap i ⟨i.val + 1, hi⟩ p.2) =
      ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩), f p := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦ (s p.1, s p.2)
  have hφ_inv : ∀ p, φ (φ p) = p := fun p ↦
    Prod.ext (Equiv.swap_apply_self i j p.1) (Equiv.swap_apply_self i j p.2)
  have hφ_mem : ∀ p ∈ (upperPairs n).erase (i, j), φ p ∈ (upperPairs n).erase (i, j) := by
    intro p hp
    have hne : p ≠ (i, j) := (Finset.mem_erase.mp hp).1
    have hpup : p ∈ upperPairs n := (Finset.mem_erase.mp hp).2
    have hlt := bernsteinSwapAdj_lt_of_ne i hi hpup hne
    refine Finset.mem_erase.mpr ⟨?_, mem_upperPairs_iff.mpr hlt⟩
    intro hφeq
    have hpji : p = (j, i) := by
      have h := congrArg φ hφeq
      rw [hφ_inv] at h
      simpa [φ, s, Equiv.swap_apply_left, Equiv.swap_apply_right] using h
    have hab : p.1.val < p.2.val := mem_upperPairs_iff.mp hpup
    rw [hpji] at hab
    change i.val + 1 < i.val at hab
    omega
  refine Finset.sum_nbij φ hφ_mem ?_ ?_ fun _ _ ↦ rfl
  · intro p₁ _ p₂ _ heq
    have h := congrArg φ heq
    rwa [hφ_inv, hφ_inv] at h
  · intro q hq
    exact ⟨φ q, hφ_mem q hq, hφ_inv q⟩

theorem bernsteinIwahoriLength_simpleFiniteRefl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriLength (simpleFiniteRefl i hi) = 1 := by
  have hij : (i, (⟨i.val + 1, hi⟩ : Fin n)) ∈ upperPairs n := by
    rw [mem_upperPairs_iff, Fin.lt_def]
    exact Nat.lt_succ_self i.val
  rw [iwahoriLength_eq, ← Finset.add_sum_erase _ _ hij]
  have hhead : iwahoriPairLength (simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ = 1 := by
    rw [iwahoriPairLength_eq, simpleFiniteRefl_perm, simpleFiniteRefl_coweight]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hnot : ¬ (⟨i.val + 1, hi⟩ : Fin n) < i := by
      rw [Fin.lt_def]
      dsimp
      omega
    simp only [hnot, ↓reduceIte, Pi.zero_apply]
    rfl
  have htail :
      ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
          iwahoriPairLength (simpleFiniteRefl i hi) p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : p ≠ (i, ⟨i.val + 1, hi⟩) := (Finset.mem_erase.mp hp).1
    have hpup : p ∈ upperPairs n := (Finset.mem_erase.mp hp).2
    have hlt := bernsteinSwapAdj_lt_of_ne i hi hpup hne
    rw [iwahoriPairLength_eq, simpleFiniteRefl_perm, simpleFiniteRefl_coweight]
    simp [hlt]
  rw [hhead, htail]

private lemma iwahoriLength_mul_simpleFiniteRefl_balance {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriLength (w * simpleFiniteRefl i hi) + iwahoriPairLength w i ⟨i.val + 1, hi⟩ =
      iwahoriLength w + iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ := by
  have hij : (i, (⟨i.val + 1, hi⟩ : Fin n)) ∈ upperPairs n := by
    rw [mem_upperPairs_iff, Fin.lt_def]
    exact Nat.lt_succ_self i.val
  have hs1 := (Finset.add_sum_erase (upperPairs n)
    (fun p ↦ iwahoriPairLength (w * simpleFiniteRefl i hi) p.1 p.2) hij).symm
  have hs2 := (Finset.add_sum_erase (upperPairs n)
    (fun p ↦ iwahoriPairLength w p.1 p.2) hij).symm
  rw [iwahoriLength_eq (w * simpleFiniteRefl i hi), iwahoriLength_eq w, hs1, hs2]
  have hrem :
      ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
          iwahoriPairLength (w * simpleFiniteRefl i hi) p.1 p.2 =
        ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩), iwahoriPairLength w p.1 p.2 := by
    have hcongr :
        ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
            iwahoriPairLength (w * simpleFiniteRefl i hi) p.1 p.2 =
          ∑ p ∈ (upperPairs n).erase (i, ⟨i.val + 1, hi⟩),
            iwahoriPairLength w (Equiv.swap i ⟨i.val + 1, hi⟩ p.1)
              (Equiv.swap i ⟨i.val + 1, hi⟩ p.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [iwahoriPairLength_eq, iwahoriPairLength_eq]
      simp [simpleFiniteRefl_coweight, simpleFiniteRefl_perm]
    rw [hcongr]
    exact bernsteinSumUpperPairs_erase_adj i hi (fun q ↦ iwahoriPairLength w q.1 q.2)
  rw [hrem]
  dsimp only
  omega

private def alcoveOrderWeight {n : ℕ} (w : ExtendedAffineWeyl n) (k : Fin n) : ℤ :=
  (n : ℤ) * w.coweight (w.perm k) - (w.perm k).val

private lemma iwahoriLength_mul_simpleFiniteRefl_cases {n : ℕ} (w : ExtendedAffineWeyl n)
    (i : Fin n) (hi : i.val + 1 < n) :
    (alcoveOrderWeight w ⟨i.val + 1, hi⟩ < alcoveOrderWeight w i ∧
        iwahoriLength (w * simpleFiniteRefl i hi) = iwahoriLength w + 1) ∨
      (alcoveOrderWeight w i < alcoveOrderWeight w ⟨i.val + 1, hi⟩ ∧
        iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1) := by
  have hbal := iwahoriLength_mul_simpleFiniteRefl_balance w i hi
  have hij_ne : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hp_ne : w.perm i ≠ w.perm ⟨i.val + 1, hi⟩ := w.perm.injective.ne hij_ne
  have hui : (w.perm i).val < n := (w.perm i).isLt
  have huj : (w.perm ⟨i.val + 1, hi⟩).val < n := (w.perm ⟨i.val + 1, hi⟩).isLt
  have hpair_w := iwahoriPairLength_eq w i ⟨i.val + 1, hi⟩
  have hpair_ws : iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ =
      if w.perm ⟨i.val + 1, hi⟩ < w.perm i then
        (w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i)).natAbs
      else
        (w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩) + 1).natAbs := by
    rw [iwahoriPairLength_eq]
    simp [simpleFiniteRefl_coweight, simpleFiniteRefl_perm, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  unfold alcoveOrderWeight
  by_cases hlt : w.perm i < w.perm ⟨i.val + 1, hi⟩
  · have hnot : ¬ w.perm ⟨i.val + 1, hi⟩ < w.perm i := not_lt_of_gt hlt
    have hlt_v : (w.perm i).val < (w.perm ⟨i.val + 1, hi⟩).val := hlt
    simp only [hlt, hnot, ↓reduceIte] at hpair_w hpair_ws
    by_cases hd : 0 ≤ w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)
    · left
      have hmul : 0 ≤ (n : ℤ) * (w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)) :=
        Int.mul_nonneg (by omega) hd
      have hp1 : iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ =
          iwahoriPairLength w i ⟨i.val + 1, hi⟩ + 1 := by omega
      refine ⟨?_, by omega⟩
      have hexp :
          (n : ℤ) * w.coweight (w.perm i) - (n : ℤ) * w.coweight (w.perm ⟨i.val + 1, hi⟩) =
            (n : ℤ) * (w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)) := by ring
      omega
    · right
      have hd1 : 1 ≤ w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i) := by omega
      have hmul :
          (n : ℤ) ≤ (n : ℤ) * (w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i)) := by
        have := Int.mul_le_mul_of_nonneg_left hd1 (show (0 : ℤ) ≤ n by omega)
        simpa using this
      have hp1 : iwahoriPairLength w i ⟨i.val + 1, hi⟩ =
          iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ + 1 := by omega
      refine ⟨?_, by omega⟩
      have hexp :
          (n : ℤ) * w.coweight (w.perm ⟨i.val + 1, hi⟩) - (n : ℤ) * w.coweight (w.perm i) =
            (n : ℤ) * (w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i)) := by ring
      omega
  · have hgt : w.perm ⟨i.val + 1, hi⟩ < w.perm i :=
      lt_of_le_of_ne (le_of_not_gt hlt) hp_ne.symm
    have hgt_v : (w.perm ⟨i.val + 1, hi⟩).val < (w.perm i).val := hgt
    simp only [hlt, hgt, ↓reduceIte] at hpair_w hpair_ws
    by_cases hd : 1 ≤ w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)
    · left
      have hmul :
          (n : ℤ) ≤ (n : ℤ) * (w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)) := by
        have := Int.mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ n by omega)
        simpa using this
      have hp1 : iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ =
          iwahoriPairLength w i ⟨i.val + 1, hi⟩ + 1 := by omega
      refine ⟨?_, by omega⟩
      have hexp :
          (n : ℤ) * w.coweight (w.perm i) - (n : ℤ) * w.coweight (w.perm ⟨i.val + 1, hi⟩) =
            (n : ℤ) * (w.coweight (w.perm i) - w.coweight (w.perm ⟨i.val + 1, hi⟩)) := by ring
      omega
    · right
      have hd0 : 0 ≤ w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i) := by omega
      have hmul :
          0 ≤ (n : ℤ) * (w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i)) :=
        Int.mul_nonneg (by omega) hd0
      have hp1 : iwahoriPairLength w i ⟨i.val + 1, hi⟩ =
          iwahoriPairLength (w * simpleFiniteRefl i hi) i ⟨i.val + 1, hi⟩ + 1 := by omega
      refine ⟨?_, by omega⟩
      have hexp :
          (n : ℤ) * w.coweight (w.perm ⟨i.val + 1, hi⟩) - (n : ℤ) * w.coweight (w.perm i) =
            (n : ℤ) * (w.coweight (w.perm ⟨i.val + 1, hi⟩) - w.coweight (w.perm i)) := by ring
      omega

/-- Dichotomy for right multiplication of a finite Weyl permutation by a simple reflection. -/
theorem bernsteinFiniteWeyl_mul_swap_cases {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val + 1 < n) :
    (σ i < σ ⟨i.val + 1, hi⟩ ∧
        iwahoriLength (finiteWeylElem (σ * Equiv.swap i ⟨i.val + 1, hi⟩)) =
          iwahoriLength (finiteWeylElem σ) + 1) ∨
      (σ ⟨i.val + 1, hi⟩ < σ i ∧
        iwahoriLength (finiteWeylElem σ) =
          iwahoriLength (finiteWeylElem (σ * Equiv.swap i ⟨i.val + 1, hi⟩)) + 1) := by
  have hmul : finiteWeylElem σ * simpleFiniteRefl i hi =
      finiteWeylElem (σ * Equiv.swap i ⟨i.val + 1, hi⟩) := by
    apply ExtendedAffineWeyl.ext
    · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
    · simp [finiteWeylElem_perm, simpleFiniteRefl_perm]
  rcases iwahoriLength_mul_simpleFiniteRefl_cases (finiteWeylElem σ) i hi with
    ⟨hlt, hlen⟩ | ⟨hlt, hlen⟩
  · left
    unfold alcoveOrderWeight at hlt
    simp only [finiteWeylElem_coweight, finiteWeylElem_perm, Pi.zero_apply, mul_zero,
      zero_sub, neg_lt_neg_iff, Nat.cast_lt] at hlt
    rw [hmul] at hlen
    exact ⟨hlt, hlen⟩
  · right
    unfold alcoveOrderWeight at hlt
    simp only [finiteWeylElem_coweight, finiteWeylElem_perm, Pi.zero_apply, mul_zero,
      zero_sub, neg_lt_neg_iff, Nat.cast_lt] at hlt
    rw [hmul] at hlen
    exact ⟨hlt, hlen⟩

/-- Every positive-length finite Weyl permutation admits a right simple-reflection descent. -/
theorem bernsteinFiniteWeyl_right_descent {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hpos : 0 < iwahoriLength (finiteWeylElem σ)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n),
      iwahoriLength (finiteWeylElem σ) =
        iwahoriLength (finiteWeylElem (σ * Equiv.swap i ⟨i.val + 1, hi⟩)) + 1 := by
  by_contra hno
  have hall : ∀ (i : Fin n) (hi : i.val + 1 < n), σ i < σ ⟨i.val + 1, hi⟩ := by
    intro i hi
    rcases bernsteinFiniteWeyl_mul_swap_cases σ i hi with ⟨hlt, _⟩ | ⟨_, hdec⟩
    · exact hlt
    · exfalso
      exact hno ⟨i, hi, hdec⟩
  have hmono : ∀ a b : Fin n, a < b → σ a < σ b := by
    have hstep : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 → σ a < σ b := by
      intro d
      induction d with
      | zero =>
          intro a b hba
          have hb_lt : b.val < n := b.isLt
          have ha : a.val + 1 < n := by omega
          have hb : b = ⟨a.val + 1, ha⟩ := Fin.ext (by omega)
          rw [hb]
          exact hall a ha
      | succ d ih =>
          intro a b hba
          have hb_lt : b.val < n := b.isLt
          have hm_lt : a.val + d + 1 < n := by omega
          have hm1 : a.val + d + 1 + 1 < n := by omega
          have hb : b = ⟨a.val + d + 1 + 1, hm1⟩ := Fin.ext (by omega)
          rw [hb]
          exact lt_trans (ih a ⟨a.val + d + 1, hm_lt⟩ rfl) (hall ⟨a.val + d + 1, hm_lt⟩ hm1)
    intro a b hab
    have habv : a.val < b.val := hab
    exact hstep (b.val - a.val - 1) a b (by omega)
  have hzero : iwahoriLength (finiteWeylElem σ) = 0 := by
    rw [iwahoriLength_eq]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hlt := hmono p.1 p.2 (mem_upperPairs_iff.mp hp)
    rw [iwahoriPairLength_eq, finiteWeylElem_coweight, finiteWeylElem_perm]
    simp [hlt]
  omega

private lemma iwahoriLength_omegaShift_mul {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength (omegaShift n * w) = iwahoriLength w := by
  rw [iwahoriLength_eq, iwahoriLength_eq]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
  have hne : w.perm p.1 ≠ w.perm p.2 := w.perm.injective.ne (ne_of_lt hab)
  have hu_lt : (w.perm p.1).val < n := (w.perm p.1).isLt
  have hv_lt : (w.perm p.2).val < n := (w.perm p.2).isLt
  have hcw : ∀ x : Fin n,
      (omegaShift n * w).coweight ((omegaShift n * w).perm x) =
        (if (w.perm x).val = 0 then 1 else 0) + w.coweight (w.perm x) := by
    intro x
    simp only [ExtendedAffineWeyl.mul_coweight, ExtendedAffineWeyl.mul_perm, Pi.add_apply,
      coweightPermAct_apply, omegaShift_perm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, omegaShift_coweight]
    by_cases hx0 : (w.perm x).val = 0
    · have hpv : (omegaPerm n (w.perm x)).val = n - 1 := omegaPerm_apply_val_zero n hx0
      simp only [hx0, hpv, ↓reduceIte]
    · have hpv : (omegaPerm n (w.perm x)).val = (w.perm x).val - 1 :=
        omegaPerm_apply_val_ne_zero n hx0
      have hxlt : (w.perm x).val < n := (w.perm x).isLt
      have hne_n1 : (omegaPerm n (w.perm x)).val ≠ n - 1 := by
        rw [hpv]
        omega
      simp only [hx0, hne_n1, ↓reduceIte]
  rw [iwahoriPairLength_eq, iwahoriPairLength_eq, hcw p.1, hcw p.2]
  simp only [ExtendedAffineWeyl.mul_perm, omegaShift_perm, Equiv.Perm.mul_apply]
  by_cases hu0 : (w.perm p.1).val = 0
  · have hv0 : (w.perm p.2).val ≠ 0 := fun h ↦ hne (Fin.ext (hu0.trans h.symm))
    have hpu : (omegaPerm n (w.perm p.1)).val = n - 1 := omegaPerm_apply_val_zero n hu0
    have hpv : (omegaPerm n (w.perm p.2)).val = (w.perm p.2).val - 1 :=
      omegaPerm_apply_val_ne_zero n hv0
    have hlt_uv : w.perm p.1 < w.perm p.2 := by
      rw [Fin.lt_def]
      omega
    have hnot_om : ¬ omegaPerm n (w.perm p.1) < omegaPerm n (w.perm p.2) := by
      rw [Fin.lt_def, hpu, hpv]
      omega
    simp only [hu0, hv0, hlt_uv, hnot_om, ↓reduceIte]
    omega
  · have hpu : (omegaPerm n (w.perm p.1)).val = (w.perm p.1).val - 1 :=
      omegaPerm_apply_val_ne_zero n hu0
    by_cases hv0 : (w.perm p.2).val = 0
    · have hpv : (omegaPerm n (w.perm p.2)).val = n - 1 := omegaPerm_apply_val_zero n hv0
      have hnot_uv : ¬ w.perm p.1 < w.perm p.2 := by
        rw [Fin.lt_def]
        omega
      have hlt_om : omegaPerm n (w.perm p.1) < omegaPerm n (w.perm p.2) := by
        rw [Fin.lt_def, hpu, hpv]
        omega
      simp only [hu0, hv0, hnot_uv, hlt_om, ↓reduceIte]
      omega
    · have hpv : (omegaPerm n (w.perm p.2)).val = (w.perm p.2).val - 1 :=
        omegaPerm_apply_val_ne_zero n hv0
      have hiff :
          (omegaPerm n (w.perm p.1) < omegaPerm n (w.perm p.2)) ↔ w.perm p.1 < w.perm p.2 := by
        rw [Fin.lt_def, Fin.lt_def, hpu, hpv]
        omega
      by_cases huv : w.perm p.1 < w.perm p.2
      · have hom := hiff.mpr huv
        simp only [hu0, hv0, huv, hom, ↓reduceIte]
        omega
      · have hom : ¬ omegaPerm n (w.perm p.1) < omegaPerm n (w.perm p.2) :=
          fun h ↦ huv (hiff.mp h)
        simp only [hu0, hv0, huv, hom, ↓reduceIte]
        omega

private lemma iwahoriLength_omegaShift_inv_mul {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength ((omegaShift n)⁻¹ * w) = iwahoriLength w := by
  have h := iwahoriLength_omegaShift_mul ((omegaShift n)⁻¹ * w)
  rw [← mul_assoc, mul_inv_cancel, one_mul] at h
  exact h.symm

theorem bernsteinIwahoriLength_mul_omegaShift_inv {n : ℕ} [NeZero n]
    (w : ExtendedAffineWeyl n) :
    iwahoriLength (w * (omegaShift n)⁻¹) = iwahoriLength w := by
  rw [← iwahoriLength_inv (w * (omegaShift n)⁻¹), mul_inv_rev, inv_inv,
    iwahoriLength_omegaShift_mul, iwahoriLength_inv]

theorem bernsteinIwahoriLength_mul_omegaShift {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    iwahoriLength (w * omegaShift n) = iwahoriLength w := by
  have h := bernsteinIwahoriLength_mul_omegaShift_inv (w * omegaShift n)
  rw [mul_assoc, mul_inv_cancel, mul_one] at h
  exact h.symm

theorem bernsteinIwahoriLength_omegaShift_zpow_mul {n : ℕ} [NeZero n] (k : ℤ)
    (w : ExtendedAffineWeyl n) :
    iwahoriLength ((omegaShift n) ^ k * w) = iwahoriLength w := by
  induction k using Int.induction_on with
  | zero =>
      simp
  | succ m ih =>
      have hexp : (omegaShift n) ^ ((m : ℤ) + 1) = omegaShift n * (omegaShift n) ^ (m : ℤ) := by
        rw [add_comm, zpow_add, zpow_one]
      rw [hexp, mul_assoc, iwahoriLength_omegaShift_mul, ih]
  | pred m ih =>
      have hexp :
          (omegaShift n) ^ (-(m : ℤ) - 1) = (omegaShift n)⁻¹ * (omegaShift n) ^ (-(m : ℤ)) := by
        have hsub : -(m : ℤ) - 1 = -1 + -(m : ℤ) := by ring
        rw [hsub, zpow_add, zpow_neg_one]
      rw [hexp, mul_assoc, iwahoriLength_omegaShift_inv_mul, ih]

private lemma sum_coweight_omegaShift_mul {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) :
    ∑ i : Fin n, (omegaShift n * w).coweight i = 1 + ∑ i : Fin n, w.coweight i := by
  simp only [ExtendedAffineWeyl.mul_coweight, Pi.add_apply, coweightPermAct_apply,
    omegaShift_perm]
  rw [Finset.sum_add_distrib]
  congr 1
  · let z : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hz : (omegaShift n).coweight z = 1 := by
      rw [omegaShift_coweight]
      simp [z]
    have hrem : ∑ i ∈ Finset.univ.erase z, (omegaShift n).coweight i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ z := (Finset.mem_erase.mp hi).1
      have hnev : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      rw [omegaShift_coweight]
      simp [hnev]
    omega
  · exact Equiv.sum_comp (omegaPerm n)⁻¹ w.coweight

private lemma sum_coweight_omegaShift_zpow_mul {n : ℕ} [NeZero n] (k : ℤ)
    (w : ExtendedAffineWeyl n) :
    ∑ i : Fin n, ((omegaShift n) ^ k * w).coweight i = k + ∑ i : Fin n, w.coweight i := by
  induction k using Int.induction_on with
  | zero =>
      simp
  | succ m ih =>
      have hexp : (omegaShift n) ^ ((m : ℤ) + 1) = omegaShift n * (omegaShift n) ^ (m : ℤ) := by
        rw [add_comm, zpow_add, zpow_one]
      rw [hexp, mul_assoc, sum_coweight_omegaShift_mul, ih]
      ring
  | pred m ih =>
      have hexp : (omegaShift n) ^ (-(m : ℤ)) =
          omegaShift n * (omegaShift n) ^ (-(m : ℤ) - 1) := by
        have hsub : -(m : ℤ) = 1 + (-(m : ℤ) - 1) := by ring
        conv_lhs => rw [hsub]
        rw [zpow_add, zpow_one]
      have hstep := sum_coweight_omegaShift_mul ((omegaShift n) ^ (-(m : ℤ) - 1) * w)
      rw [← mul_assoc, ← hexp, ih] at hstep
      omega

private lemma eq_one_of_iwahoriLength_eq_zero_of_sum_eq_zero {n : ℕ} [NeZero n]
    {w : ExtendedAffineWeyl n} (hlen : iwahoriLength w = 0)
    (hsum : ∑ i : Fin n, w.coweight i = 0) :
    w = 1 := by
  have hp0 : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    have hperm : w.perm = 1 := Subsingleton.elim _ _
    have hcw0 : w.coweight 0 = 0 := by simpa using hsum
    apply ExtendedAffineWeyl.ext
    · funext i
      fin_cases i
      exact hcw0
    · exact hperm
  · have hn2 : 2 ≤ n := by omega
    rw [iwahoriLength_eq] at hlen
    have hstep : ∀ {a b : Fin n}, a < b →
        (w.perm a < w.perm b ∧ w.coweight (w.perm a) = w.coweight (w.perm b)) ∨
          (w.perm b < w.perm a ∧ w.coweight (w.perm a) = w.coweight (w.perm b) + 1) := by
      intro a b hab
      have hpz := Finset.sum_eq_zero_iff.mp hlen (a, b) (mem_upperPairs_iff.mpr hab)
      rw [iwahoriPairLength_eq] at hpz
      have hne : w.perm a ≠ w.perm b := w.perm.injective.ne (ne_of_lt hab)
      by_cases hlt : w.perm a < w.perm b
      · simp only [hlt, ↓reduceIte] at hpz
        exact Or.inl ⟨hlt, by omega⟩
      · simp only [hlt, ↓reduceIte] at hpz
        exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, by omega⟩
    let z0 : Fin n := ⟨0, by omega⟩
    let zn : Fin n := ⟨n - 1, by omega⟩
    have h0n : z0 < zn := by
      rw [Fin.lt_def]
      change 0 < n - 1
      omega
    have hgap : w.coweight (w.perm z0) ≤ w.coweight (w.perm zn) + 1 := by
      rcases hstep h0n with ⟨_, heq⟩ | ⟨_, heq⟩
      · omega
      · omega
    have hbounds : ∀ k : Fin n,
        w.coweight (w.perm zn) ≤ w.coweight (w.perm k) ∧
          w.coweight (w.perm k) ≤ w.coweight (w.perm zn) + 1 := by
      intro k
      refine ⟨?_, ?_⟩
      · by_cases hkn : k = zn
        · rw [hkn]
        · have hklt : k < zn := by
            rw [Fin.lt_def]
            have hkv : k.val ≠ n - 1 := fun h ↦ hkn (Fin.ext h)
            have hk_lt_n : k.val < n := k.isLt
            change k.val < n - 1
            omega
          rcases hstep hklt with ⟨_, heq⟩ | ⟨_, heq⟩
          · omega
          · omega
      · by_cases hk0 : k = z0
        · rw [hk0]
          exact hgap
        · have hkgt : z0 < k := by
            rw [Fin.lt_def]
            have hkv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            change 0 < k.val
            omega
          rcases hstep hkgt with ⟨_, heq⟩ | ⟨_, heq⟩
          · omega
          · omega
    have hall : ∀ x : Fin n,
        w.coweight (w.perm zn) ≤ w.coweight x ∧ w.coweight x ≤ w.coweight (w.perm zn) + 1 := by
      intro x
      simpa [Equiv.Perm.inv_def] using hbounds (w.perm⁻¹ x)
    have hd_zero : w.coweight (w.perm zn) = 0 := by
      by_cases hd1 : 1 ≤ w.coweight (w.perm zn)
      · exfalso
        have hpos : (n : ℤ) ≤ ∑ x : Fin n, w.coweight x := by
          calc
            (n : ℤ) = ∑ _x : Fin n, (1 : ℤ) := by simp
            _ ≤ ∑ x : Fin n, w.coweight x :=
              Finset.sum_le_sum fun x _ ↦ le_trans hd1 (hall x).1
        omega
      · by_cases hdm1 : w.coweight (w.perm zn) ≤ -1
        · exfalso
          have hsplit := (Finset.add_sum_erase Finset.univ w.coweight
            (Finset.mem_univ (w.perm zn))).symm
          have hrem_nonpos : ∑ x ∈ Finset.univ.erase (w.perm zn), w.coweight x ≤ 0 := by
            calc
              ∑ x ∈ Finset.univ.erase (w.perm zn), w.coweight x
                ≤ ∑ _x ∈ Finset.univ.erase (w.perm zn), (0 : ℤ) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  have hx := (hall x).2
                  omega
              _ = 0 := by simp
          omega
        · omega
    have hcw_nonneg : ∀ x ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w.coweight x := by
      intro x _
      have hx := (hall x).1
      omega
    have hcw_zero : ∀ x : Fin n, w.coweight x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg hcw_nonneg).mp hsum x (Finset.mem_univ x)
    have hmono : ∀ {a b : Fin n}, a < b → w.perm a < w.perm b := by
      intro a b hab
      rcases hstep hab with ⟨hlt, _⟩ | ⟨_, heq⟩
      · exact hlt
      · rw [hcw_zero, hcw_zero] at heq
        omega
    have hval_ge : ∀ m : ℕ, (hm : m < n) → m ≤ (w.perm ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero =>
          intro _
          exact Nat.zero_le _
      | succ m ih =>
          intro hm
          have hm' : m < n := by omega
          have hlt_m : (⟨m, hm'⟩ : Fin n) < ⟨m + 1, hm⟩ := by
            rw [Fin.lt_def]
            exact Nat.lt_succ_self m
          have hplt : (w.perm ⟨m, hm'⟩).val < (w.perm ⟨m + 1, hm⟩).val := hmono hlt_m
          have hih := ih hm'
          omega
    have hsum_val : ∑ k : Fin n, (((w.perm k).val : ℤ) - (k.val : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hcomp := Equiv.sum_comp w.perm (fun x : Fin n ↦ (x.val : ℤ))
      omega
    have hdiff_nonneg :
        ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((w.perm k).val : ℤ) - (k.val : ℤ) := by
      intro k _
      have hkge : k.val ≤ (w.perm k).val := hval_ge k.val k.isLt
      omega
    apply ExtendedAffineWeyl.ext
    · funext k
      exact hcw_zero k
    · ext k
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_val k (Finset.mem_univ k)
      change (w.perm k).val = k.val
      omega

/-- For `n ≥ 1`, an element of `ExtendedAffineWeyl n` has Iwahori–Matsumoto length `0` iff it is an
integer power of `omegaShift n`. -/
theorem bernsteinIwahoriLength_eq_zero_iff {n : ℕ} [NeZero n]
    (w : ExtendedAffineWeyl n) :
    iwahoriLength w = 0 ↔ ∃ k : ℤ, w = (omegaShift n) ^ k := by
  constructor
  · intro hlen
    have hlen₀ : iwahoriLength ((omegaShift n) ^ (-∑ i : Fin n, w.coweight i) * w) = 0 := by
      rw [bernsteinIwahoriLength_omegaShift_zpow_mul, hlen]
    have hsum₀ :
        ∑ i : Fin n, ((omegaShift n) ^ (-∑ j : Fin n, w.coweight j) * w).coweight i = 0 := by
      rw [sum_coweight_omegaShift_zpow_mul]
      omega
    have hw₀ := eq_one_of_iwahoriLength_eq_zero_of_sum_eq_zero hlen₀ hsum₀
    refine ⟨∑ i : Fin n, w.coweight i, ?_⟩
    calc
      w = (omegaShift n) ^ (∑ i : Fin n, w.coweight i) *
            ((omegaShift n) ^ (-∑ i : Fin n, w.coweight i) * w) := by
        rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      _ = (omegaShift n) ^ (∑ i : Fin n, w.coweight i) := by
        rw [hw₀, mul_one]
  · rintro ⟨k, rfl⟩
    simpa using bernsteinIwahoriLength_omegaShift_zpow_mul k (1 : ExtendedAffineWeyl n)

/-- Every finite Weyl permutation of length `0` is the identity permutation. -/
theorem bernsteinFiniteWeyl_eq_one_of_length_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hlen : iwahoriLength (finiteWeylElem σ) = 0) :
    σ = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    ext i
    exact Fin.elim0 i
  · have _hne : NeZero n := ⟨hn0⟩
    have h1 : finiteWeylElem σ = 1 :=
      eq_one_of_iwahoriLength_eq_zero_of_sum_eq_zero hlen (by simp [finiteWeylElem_coweight])
    exact congrArg ExtendedAffineWeyl.perm h1

/-- Right Coxeter descent on `ExtendedAffineWeyl n`: every positive-length element admits a length
drop upon right multiplication by some `simpleFiniteRefl i hi`, either directly or after multiplying
on the right by `(omegaShift n)⁻¹`. -/
theorem bernsteinRightCoxeterDescent {n : ℕ} [NeZero n] {w : ExtendedAffineWeyl n}
    (hpos : 0 < iwahoriLength w) :
    (∃ (i : Fin n) (hi : i.val + 1 < n),
        iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1) ∨
      ∃ (i : Fin n) (hi : i.val + 1 < n),
        iwahoriLength (w * (omegaShift n)⁻¹) =
          iwahoriLength (w * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) + 1 := by
  by_cases hex : ∃ (i : Fin n) (hi : i.val + 1 < n),
      iwahoriLength w = iwahoriLength (w * simpleFiniteRefl i hi) + 1
  · exact Or.inl hex
  · right
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by
        have hp : 0 < n := NeZero.pos n
        omega
      subst hn1
      rw [iwahoriLength_eq] at hpos
      have hemp : upperPairs 1 = ∅ := by
        ext p
        simp only [mem_upperPairs_iff, Finset.notMem_empty, iff_false]
        have hp1 : p.1.val < 1 := p.1.isLt
        have hp2 : p.2.val < 1 := p.2.isLt
        rw [Fin.lt_def]
        omega
      rw [hemp, Finset.sum_empty] at hpos
      omega
    have hall : ∀ (i : Fin n) (hi : i.val + 1 < n),
        alcoveOrderWeight w ⟨i.val + 1, hi⟩ < alcoveOrderWeight w i := by
      intro i hi
      rcases iwahoriLength_mul_simpleFiniteRefl_cases w i hi with ⟨hlt, _⟩ | ⟨_, hdec⟩
      · exact hlt
      · exfalso
        exact hex ⟨i, hi, hdec⟩
    have hanti : ∀ a b : Fin n, a < b → alcoveOrderWeight w b < alcoveOrderWeight w a := by
      have hstep : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 →
          alcoveOrderWeight w b < alcoveOrderWeight w a := by
        intro d
        induction d with
        | zero =>
            intro a b hba
            have hb_lt : b.val < n := b.isLt
            have ha : a.val + 1 < n := by omega
            have hb : b = ⟨a.val + 1, ha⟩ := Fin.ext (by omega)
            rw [hb]
            exact hall a ha
        | succ d ih =>
            intro a b hba
            have hb_lt : b.val < n := b.isLt
            have hm_lt : a.val + d + 1 < n := by omega
            have hm1 : a.val + d + 1 + 1 < n := by omega
            have hb : b = ⟨a.val + d + 1 + 1, hm1⟩ := Fin.ext (by omega)
            rw [hb]
            exact lt_trans (hall ⟨a.val + d + 1, hm_lt⟩ hm1) (ih a ⟨a.val + d + 1, hm_lt⟩ rfl)
      intro a b hab
      have habv : a.val < b.val := hab
      exact hstep (b.val - a.val - 1) a b (by omega)
    let i₀ : Fin n := ⟨n - 2, by omega⟩
    have hi₀ : i₀.val + 1 < n := by
      change n - 2 + 1 < n
      omega
    refine ⟨i₀, hi₀, ?_⟩
    rcases iwahoriLength_mul_simpleFiniteRefl_cases (w * (omegaShift n)⁻¹) i₀ hi₀ with
      ⟨hlt', _⟩ | ⟨_, hdec'⟩
    · exfalso
      let j₀ : Fin n := ⟨i₀.val + 1, hi₀⟩
      let z0 : Fin n := ⟨0, NeZero.pos n⟩
      have hj₀_val : j₀.val = n - 1 := by
        change n - 2 + 1 = n - 1
        omega
      have hperm_i₀ : (omegaPerm n)⁻¹ i₀ = j₀ := by
        rw [omegaPerm_symm_eq]
        have hne : i₀.val + 1 ≠ n := by
          change n - 2 + 1 ≠ n
          omega
        simp only [hne, ↓reduceDIte]
        rfl
      have hperm_j₀ : (omegaPerm n)⁻¹ j₀ = z0 := by
        rw [omegaPerm_symm_eq]
        have heq : j₀.val + 1 = n := by omega
        simp only [heq, ↓reduceDIte]
        rfl
      have hwi₀ : alcoveOrderWeight (w * (omegaShift n)⁻¹) i₀ = alcoveOrderWeight w j₀ := by
        unfold alcoveOrderWeight
        have hwp : (w * (omegaShift n)⁻¹).perm i₀ = w.perm j₀ := by
          change (w.perm * (omegaPerm n)⁻¹) i₀ = w.perm j₀
          rw [Equiv.Perm.mul_apply, hperm_i₀]
        have hwc : (w * (omegaShift n)⁻¹).coweight (w.perm j₀) = w.coweight (w.perm j₀) := by
          change w.coweight (w.perm j₀) +
            (-coweightPermAct (omegaPerm n)⁻¹ (omegaShift n).coweight)
              (w.perm⁻¹ (w.perm j₀)) = w.coweight (w.perm j₀)
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Pi.neg_apply,
            coweightPermAct_apply, omegaShift_coweight]
          have hj_ne0 : j₀.val ≠ 0 := by omega
          have hjp : (omegaPerm n j₀).val = n - 2 := by
            rw [omegaPerm_apply_val_ne_zero n hj_ne0, hj₀_val]
            omega
          have hjne : (omegaPerm n j₀).val ≠ n - 1 := by omega
          have hsymm : (omegaPerm n).symm.symm j₀ = omegaPerm n j₀ := rfl
          rw [hsymm]
          simp [hjne]
        rw [hwp, hwc]
      have hwj₀ :
          alcoveOrderWeight (w * (omegaShift n)⁻¹) j₀ = alcoveOrderWeight w z0 - (n : ℤ) := by
        unfold alcoveOrderWeight
        have hwp : (w * (omegaShift n)⁻¹).perm j₀ = w.perm z0 := by
          change (w.perm * (omegaPerm n)⁻¹) j₀ = w.perm z0
          rw [Equiv.Perm.mul_apply, hperm_j₀]
        have hwc : (w * (omegaShift n)⁻¹).coweight (w.perm z0) = w.coweight (w.perm z0) - 1 := by
          change w.coweight (w.perm z0) +
            (-coweightPermAct (omegaPerm n)⁻¹ (omegaShift n).coweight)
              (w.perm⁻¹ (w.perm z0)) = w.coweight (w.perm z0) - 1
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Pi.neg_apply,
            coweightPermAct_apply, omegaShift_coweight]
          have hzp : (omegaPerm n z0).val = n - 1 :=
            omegaPerm_apply_val_zero n (rfl : z0.val = 0)
          have hsymm : (omegaPerm n).symm.symm z0 = omegaPerm n z0 := rfl
          rw [hsymm]
          simp only [hzp, ↓reduceIte]
          ring
        rw [hwp, hwc]
        ring
      rw [hwi₀, hwj₀] at hlt'
      have hlen_zero : iwahoriLength w = 0 := by
        rw [iwahoriLength_eq]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hab : p.1 < p.2 := mem_upperPairs_iff.mp hp
        have hgt_ab : alcoveOrderWeight w p.2 < alcoveOrderWeight w p.1 := hanti p.1 p.2 hab
        have hle_z0 : alcoveOrderWeight w p.1 ≤ alcoveOrderWeight w z0 := by
          by_cases hp10 : p.1 = z0
          · rw [hp10]
          · refine le_of_lt (hanti z0 p.1 ?_)
            rw [Fin.lt_def]
            have hp1v : p.1.val ≠ 0 := fun h ↦ hp10 (Fin.ext h)
            change 0 < p.1.val
            omega
        have hge_j₀ : alcoveOrderWeight w j₀ ≤ alcoveOrderWeight w p.2 := by
          by_cases hp2j : p.2 = j₀
          · rw [hp2j]
          · refine le_of_lt (hanti p.2 j₀ ?_)
            rw [Fin.lt_def, hj₀_val]
            have hp2v : p.2.val ≠ n - 1 := fun h ↦ hp2j (Fin.ext (h.trans hj₀_val.symm))
            have hp2lt : p.2.val < n := p.2.isLt
            omega
        have hgap_ab : alcoveOrderWeight w p.1 - alcoveOrderWeight w p.2 < (n : ℤ) := by omega
        have hpos_ab : 0 < alcoveOrderWeight w p.1 - alcoveOrderWeight w p.2 := by omega
        unfold alcoveOrderWeight at hgap_ab hpos_ab
        have hu1 : (w.perm p.1).val < n := (w.perm p.1).isLt
        have hu2 : (w.perm p.2).val < n := (w.perm p.2).isLt
        let diff : ℤ := w.coweight (w.perm p.1) - w.coweight (w.perm p.2)
        have hexp :
            ((n : ℤ) * w.coweight (w.perm p.1) - (w.perm p.1).val) -
              ((n : ℤ) * w.coweight (w.perm p.2) - (w.perm p.2).val) =
              (n : ℤ) * diff - ((w.perm p.1).val - (w.perm p.2).val) := by
          dsimp [diff]
          ring
        rw [hexp] at hgap_ab hpos_ab
        have hd_ge : 0 ≤ diff := by
          by_contra hd_neg
          have hd_le : diff ≤ -1 := by omega
          have hmul : (n : ℤ) * diff ≤ -(n : ℤ) := by
            have := Int.mul_le_mul_of_nonneg_left hd_le (show (0 : ℤ) ≤ n by omega)
            simpa using this
          omega
        have hd_le : diff ≤ 1 := by
          by_contra hd_gt
          have hd_ge2 : 2 ≤ diff := by omega
          have hmul : 2 * (n : ℤ) ≤ (n : ℤ) * diff := by
            have := Int.mul_le_mul_of_nonneg_left hd_ge2 (show (0 : ℤ) ≤ n by omega)
            linarith
          omega
        rw [iwahoriPairLength_eq]
        by_cases hplt : w.perm p.1 < w.perm p.2
        · have hpv : (w.perm p.1).val < (w.perm p.2).val := hplt
          have hd0 : diff = 0 := by
            by_contra hne0
            have hd1 : diff = 1 := by omega
            rw [hd1] at hgap_ab
            omega
          simp only [hplt, ↓reduceIte]
          dsimp [diff] at hd0
          omega
        · have hpne : w.perm p.1 ≠ w.perm p.2 := w.perm.injective.ne (ne_of_lt hab)
          have hpgt : (w.perm p.2) < (w.perm p.1) :=
            lt_of_le_of_ne (le_of_not_gt hplt) hpne.symm
          have hpgtv : (w.perm p.2).val < (w.perm p.1).val := hpgt
          have hd1 : diff = 1 := by
            by_contra hne1
            have hd0 : diff = 0 := by omega
            rw [hd0] at hpos_ab
            omega
          simp only [hplt, ↓reduceIte]
          dsimp [diff] at hd1
          omega
      omega
    · exact hdec'

/-! ### 2. Invertible Hecke Basis Elements and Dominant Coweight Semigroup Units -/

section DominantUnits

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- Quadratic expansion `T_{s_i}^2 = (q - 1) T_{s_i} + q` for a simple finite reflection. -/
theorem bernsteinSimpleFiniteRefl_sq_eq (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi) =
      algebraMap R A ((qHalf : R) ^ 2 - 1) * H.basis (simpleFiniteRefl i hi) +
        algebraMap R A ((qHalf : R) ^ 2) := by
  have hq := H.quadratic_finite i hi
  let T : A := H.basis (simpleFiniteRefl i hi)
  let c : A := algebraMap R A ((qHalf : R) ^ 2)
  change (T + 1) * (T - c) = 0 at hq
  rw [map_sub, map_one]
  change T * T = (c - 1) * T + c
  have hcomm : T * c = c * T := (Algebra.commutes ((qHalf : R) ^ 2) T).symm
  have hexp : T * T - ((c - 1) * T + c) = (T + 1) * (T - c) + (T * c - c * T) := by
    noncomm_ring
  have hzero : T * T - ((c - 1) * T + c) = 0 := by
    rw [hexp, hq, sub_eq_zero.mpr hcomm, add_zero]
  exact sub_eq_zero.mp hzero

private lemma isUnit_basis_simpleFiniteRefl (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    IsUnit (H.basis (simpleFiniteRefl i hi)) := by
  let T : A := H.basis (simpleFiniteRefl i hi)
  let qInv : A := algebraMap R A (↑(qHalf ^ (-2 : ℤ)) : R)
  let c : A := algebraMap R A ((qHalf : R) ^ 2)
  have hq_inv : c * qInv = 1 := by
    dsimp [c, qInv]
    rw [← map_mul]
    have hmul : ((qHalf : R) ^ 2) * (↑(qHalf ^ (-2 : ℤ)) : R) = 1 := by
      change (↑(qHalf ^ (2 : ℤ)) : R) * (↑(qHalf ^ (-2 : ℤ)) : R) = 1
      rw [← Units.val_mul, ← zpow_add]
      simp
    rw [hmul, map_one]
  have hinv_q : qInv * c = 1 := by
    dsimp [c, qInv]
    rw [← map_mul, mul_comm, map_mul]
    exact hq_inv
  have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
  rw [map_sub, map_one] at hsq
  change T * T = (c - 1) * T + c at hsq
  let invT : A := qInv * (T - (c - 1))
  have hc1 : T * qInv = qInv * T := (Algebra.commutes _ T).symm
  have hc2 : T * c = c * T := (Algebra.commutes _ T).symm
  refine isUnit_iff_exists.mpr ⟨invT, ?_, ?_⟩
  · dsimp [invT]
    have hc3 : T * (c - 1) = (c - 1) * T := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hc2]
    calc
      T * (qInv * (T - (c - 1))) = (T * qInv) * (T - (c - 1)) := by rw [mul_assoc]
      _ = qInv * (T * T - T * (c - 1)) := by rw [hc1, mul_assoc, mul_sub]
      _ = qInv * (((c - 1) * T + c) - (c - 1) * T) := by rw [hsq, hc3]
      _ = qInv * c := by
          congr 1
          abel
      _ = 1 := hinv_q
  · dsimp [invT]
    calc
      qInv * (T - (c - 1)) * T = qInv * (T * T - (c - 1) * T) := by rw [mul_assoc, sub_mul]
      _ = qInv * c := by
          rw [hsq]
          congr 1
          abel
      _ = 1 := hinv_q

private lemma isUnit_basis_omegaShift_zpow [NeZero n] (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) (k : ℤ) :
    IsUnit (H.basis ((omegaShift n) ^ k)) := by
  have _ := qHalf
  have hu0 : iwahoriLength ((omegaShift n) ^ k) = 0 := by
    simpa using bernsteinIwahoriLength_omegaShift_zpow_mul k (1 : ExtendedAffineWeyl n)
  have hv0 : iwahoriLength ((omegaShift n) ^ (-k)) = 0 := by
    simpa using bernsteinIwahoriLength_omegaShift_zpow_mul (-k) (1 : ExtendedAffineWeyl n)
  refine isUnit_iff_exists.mpr ⟨H.basis ((omegaShift n) ^ (-k)), ?_, ?_⟩
  · have hm : (omegaShift n) ^ k * (omegaShift n) ^ (-k) = 1 := by
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    have hl : iwahoriLength ((omegaShift n) ^ k * (omegaShift n) ^ (-k)) =
        iwahoriLength ((omegaShift n) ^ k) + iwahoriLength ((omegaShift n) ^ (-k)) := by
      rw [hm, iwahoriLength_one, hu0, hv0]
    rw [H.mul_of_length_add _ _ hl, hm, H.basis_one]
  · have hm : (omegaShift n) ^ (-k) * (omegaShift n) ^ k = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    have hl : iwahoriLength ((omegaShift n) ^ (-k) * (omegaShift n) ^ k) =
        iwahoriLength ((omegaShift n) ^ (-k)) + iwahoriLength ((omegaShift n) ^ k) := by
      rw [hm, iwahoriLength_one, hv0, hu0]
    rw [H.mul_of_length_add _ _ hl, hm, H.basis_one]

/-- Every Iwahori–Matsumoto basis element `T_w` is a unit in `A` when `q = (qHalf : R) ^ 2`. -/
theorem bernsteinIsUnitBasis (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (w : ExtendedAffineWeyl n) :
    IsUnit (H.basis w) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hw1 : w = 1 := by
      apply ExtendedAffineWeyl.ext
      · funext i
        exact Fin.elim0 i
      · ext i
        exact Fin.elim0 i
    rw [hw1, H.basis_one]
    exact isUnit_one
  · have _hne : NeZero n := ⟨hn0⟩
    have hind : ∀ m : ℕ, ∀ u : ExtendedAffineWeyl n, iwahoriLength u = m →
        IsUnit (H.basis u) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
          intro u hu
          by_cases hm0 : m = 0
          · subst hm0
            rcases (bernsteinIwahoriLength_eq_zero_iff u).mp hu with ⟨k, rfl⟩
            exact isUnit_basis_omegaShift_zpow qHalf H k
          · have hpos : 0 < iwahoriLength u := by omega
            rcases bernsteinRightCoxeterDescent hpos with ⟨i, hi, hdec⟩ | ⟨i, hi, hdec⟩
            · have hv_eq : (u * simpleFiniteRefl i hi) * simpleFiniteRefl i hi = u := by
                rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
              have hv_lt : iwahoriLength (u * simpleFiniteRefl i hi) < m := by omega
              have hlen_add :
                  iwahoriLength ((u * simpleFiniteRefl i hi) * simpleFiniteRefl i hi) =
                    iwahoriLength (u * simpleFiniteRefl i hi) +
                      iwahoriLength (simpleFiniteRefl i hi) := by
                rw [hv_eq, bernsteinIwahoriLength_simpleFiniteRefl]
                omega
              rw [← hv_eq, ← H.mul_of_length_add _ _ hlen_add]
              exact (ih _ hv_lt _ rfl).mul (isUnit_basis_simpleFiniteRefl qHalf H i hi)
            · have hu'_len : iwahoriLength (u * (omegaShift n)⁻¹) = m := by
                rw [bernsteinIwahoriLength_mul_omegaShift_inv, hu]
              have hv_eq :
                  (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) * simpleFiniteRefl i hi =
                    u * (omegaShift n)⁻¹ := by
                rw [mul_assoc, simpleFiniteRefl_mul_self, mul_one]
              have hv_lt :
                  iwahoriLength (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) < m := by omega
              have hlen_add1 :
                  iwahoriLength
                      ((u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) * simpleFiniteRefl i hi) =
                    iwahoriLength (u * (omegaShift n)⁻¹ * simpleFiniteRefl i hi) +
                      iwahoriLength (simpleFiniteRefl i hi) := by
                rw [hv_eq, bernsteinIwahoriLength_simpleFiniteRefl]
                omega
              have hu_eq : (u * (omegaShift n)⁻¹) * omegaShift n = u := by
                rw [mul_assoc, inv_mul_cancel, mul_one]
              have hlen_add2 :
                  iwahoriLength ((u * (omegaShift n)⁻¹) * omegaShift n) =
                    iwahoriLength (u * (omegaShift n)⁻¹) + iwahoriLength (omegaShift n) := by
                rw [hu_eq, iwahoriLength_omegaShift, add_zero, hu, hu'_len]
              have hu'_unit : IsUnit (H.basis (u * (omegaShift n)⁻¹)) := by
                rw [← hv_eq, ← H.mul_of_length_add _ _ hlen_add1]
                exact (ih _ hv_lt _ rfl).mul (isUnit_basis_simpleFiniteRefl qHalf H i hi)
              have hom_unit : IsUnit (H.basis (omegaShift n)) := by
                simpa using isUnit_basis_omegaShift_zpow qHalf H 1
              rw [← hu_eq, ← H.mul_of_length_add _ _ hlen_add2]
              exact hu'_unit.mul hom_unit
    exact hind (iwahoriLength w) w rfl

/-- Dominant coweight translations multiply length-additively in any `IwahoriMatsumotoBasis`. -/
theorem bernsteinDominantBasis_mul_add (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ ν : CoweightLattice n} (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν) :
    H.basis (coweightElem (μ + ν)) = H.basis (coweightElem μ) * H.basis (coweightElem ν) := by
  have _ := qHalf
  rw [coweightElem_add]
  refine (H.mul_of_length_add (coweightElem μ) (coweightElem ν) ?_).symm
  rw [← coweightElem_add]
  exact bernsteinIwahoriLength_coweight_add_of_isDominant hμ hν

/-- Dominant coweight Hecke basis elements commute pairwise. -/
theorem bernsteinDominantBasis_comm (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ ν : CoweightLattice n} (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν) :
    H.basis (coweightElem μ) * H.basis (coweightElem ν) =
      H.basis (coweightElem ν) * H.basis (coweightElem μ) := by
  rw [← bernsteinDominantBasis_mul_add qHalf H hμ hν, add_comm μ ν,
    bernsteinDominantBasis_mul_add qHalf H hν hμ]

/-- Every dominant coweight `μ` determines a canonical unit `T_{(μ, 1)} ∈ Aˣ` whenever
`q = (qHalf : R) ^ 2` is a unit square in `R`. -/
noncomputable def dominantCoweightUnit (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (μ : CoweightLattice n) (_hμ : IsDominantCoweight μ) : Aˣ :=
  (bernsteinIsUnitBasis qHalf H (coweightElem μ)).unit

@[simp]
theorem dominantCoweightUnit_val (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (μ : CoweightLattice n) (hμ : IsDominantCoweight μ) :
    (dominantCoweightUnit qHalf H μ hμ : A) = H.basis (coweightElem μ) :=
  IsUnit.unit_spec _

@[simp]
theorem dominantCoweightUnit_zero (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    dominantCoweightUnit qHalf H 0 (isDominantCoweight_zero n) = 1 := by
  ext
  simp [H.basis_one]

theorem dominantCoweightUnit_add (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ ν : CoweightLattice n} (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν) :
    dominantCoweightUnit qHalf H (μ + ν) (bernsteinIsDominant_add hμ hν) =
      dominantCoweightUnit qHalf H μ hμ * dominantCoweightUnit qHalf H ν hν := by
  ext
  simp [bernsteinDominantBasis_mul_add qHalf H hμ hν]

/-- For a dominant coweight `μ` with `μ_i = μ_{i+1}`, `T_{s_i}` commutes with `T_{(μ, 1)}`. -/
theorem bernsteinDominantBasis_comm_simpleFiniteRefl_of_eq (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ : CoweightLattice n} (hμ : IsDominantCoweight μ)
    (i : Fin n) (hi : i.val + 1 < n) (heq : μ i = μ ⟨i.val + 1, hi⟩) :
    H.basis (simpleFiniteRefl i hi) * H.basis (coweightElem μ) =
      H.basis (coweightElem μ) * H.basis (simpleFiniteRefl i hi) := by
  have _ := qHalf
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hsμ : coweightPermAct s μ = μ := by
    funext k
    simp only [coweightPermAct_apply]
    dsimp [s]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      exact heq.symm
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        exact heq
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hprod_l : simpleFiniteRefl i hi * coweightElem μ = ⟨μ, s⟩ := by
    apply ExtendedAffineWeyl.ext
    · simp [simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight, s, j, hsμ]
    · simp [simpleFiniteRefl_perm, coweightElem_perm, s, j]
  have hprod_r : coweightElem μ * simpleFiniteRefl i hi = ⟨μ, s⟩ := by
    apply ExtendedAffineWeyl.ext
    · simp [simpleFiniteRefl_coweight, coweightElem_coweight, coweightElem_perm]
    · simp [simpleFiniteRefl_perm, coweightElem_perm, s, j]
  have hs_len : iwahoriLength (finiteWeylElem s) = iwahoriLength (simpleFiniteRefl i hi) := rfl
  have hlen_l :
      iwahoriLength (simpleFiniteRefl i hi * coweightElem μ) =
        iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength (coweightElem μ) := by
    rw [hprod_l, bernsteinIwahoriLength_coweight_mul_finiteWeyl hμ s, hs_len, add_comm]
  have hlen_r :
      iwahoriLength (coweightElem μ * simpleFiniteRefl i hi) =
        iwahoriLength (coweightElem μ) + iwahoriLength (simpleFiniteRefl i hi) := by
    rw [hprod_r, bernsteinIwahoriLength_coweight_mul_finiteWeyl hμ s, hs_len]
  rw [H.mul_of_length_add _ _ hlen_l, H.mul_of_length_add _ _ hlen_r, hprod_l, hprod_r]

end DominantUnits

end PadicGroups
