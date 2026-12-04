module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.Words.LyndonFactorization
public import PaperLib.Combinatorics.Words.Primitivity
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Sort

/-!
# Barred Lyndon Words and the Shareshian–Wachs `dex` Bijection

This module develops (under standard Lean axioms) the pointwise `dex` statistic on
`Equiv.Perm (Fin n)` and the forward Barred-Lyndon map from permutation–word pairs to words
factoring into admissible barred Lyndon words:

1. **Pointwise `dex` key and telescoping (`Equiv.Perm.dexKey`, `Equiv.Perm.dexSet`)**:
   - `dexKey σ i := toLex (!decide (σ.IsExcedanceAt i), σ i)` in `Bool ×ₗ Fin n`, where barred
     entries (`false`) precede unbarred entries (`true`);
   - `dexSet σ` collects indices `j` with `j + 1 < n` and `dexKey σ (j + 1) < dexKey σ j`;
   - `excedanceCount_add_sum_dexSet` and `dexSet_sum_succ_eq_majorIndex_sub_excedanceCount` prove
     $\mathrm{exc}(\sigma) + \sum_{j \in \mathrm{DEX}(\sigma)} (j + 1) = \mathrm{maj}(\sigma)$.
2. **Barred letters, admissible Lyndon words, and permutation–word pairs**:
   - `BarredLetter M` with lexicographic linear order on `(val, unbarred)`;
   - `IsAdmissibleLyndon l` characterizing Lyndon words arising from barred permutation cycles;
   - `IsWeakDexWord σ a` and `PermWordPair n M` paired with `AdmBarredWords n M`.
3. **Orbit decomposition, primitivity, and the forward map (`Equiv.Perm.forwardAdmWord`)**:
   - cyclic orbit words `cycleWord`, their primitivity (`cycleWord_isPrimitive`), unique Lyndon
     rotations (`existsUnique_lyndonStart_of_orbit`), and admissibility
     (`cycleWord_isAdmissibleLyndon`);
   - non-increasing Lyndon factor list `lyndonFactors`, tie-breaking (`lyndonFactors_tieBreak`),
     and permutation invariance (`lyndonFactors_flatten_perm`);
   - the forward map `forwardAdmWord : PermWordPair n M → AdmBarredWords n M`, preserving
     barred-letter count (`forwardAdmWord_countP_barred`) and value multiplicities
     (`forwardAdmWord_map_val_perm`), together with `lyndonFactorization_forwardAdmWord` and the
     periodic-prefix lexicographic order equivalence `lt_iff_periodicPrefix_lex`.
-/

public section

namespace Equiv.Perm

open scoped List

attribute [local instance] instDecidablePredIsExcedanceAt instDecidablePredIsDescentAt

/-! ### 1. Pointwise `dex` key and telescoping -/

section DexTelescoping

/-- Lexicographic key `(!decide (σ.IsExcedanceAt i), σ i)` in `Bool ×ₗ Fin n` ordering barred
excedances (`false`) before unbarred non-excedances (`true`). -/
def dexKey {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Bool ×ₗ Fin n :=
  toLex (!decide (σ.IsExcedanceAt i), σ i)

/-- Defining equation for `dexKey`. -/
theorem dexKey_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    σ.dexKey i = toLex (!decide (σ.IsExcedanceAt i), σ i) := by rfl

/-- First coordinate of `dexKey`: `!decide (σ.IsExcedanceAt i)`. -/
@[simp, grind =] theorem dexKey_fst {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (ofLex (σ.dexKey i)).1 = !decide (σ.IsExcedanceAt i) := by rfl

/-- Second coordinate of `dexKey`: `σ i`. -/
@[simp, grind =] theorem dexKey_snd {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (ofLex (σ.dexKey i)).2 = σ i := by rfl

/-- Characterization of strict order on `dexKey`. -/
theorem dexKey_lt_dexKey_iff {n : ℕ} (σ : Perm (Fin n)) (i₁ i₂ : Fin n) :
    σ.dexKey i₁ < σ.dexKey i₂ ↔
      ((!decide (σ.IsExcedanceAt i₁)) < (!decide (σ.IsExcedanceAt i₂))) ∨
        ((!decide (σ.IsExcedanceAt i₁)) = (!decide (σ.IsExcedanceAt i₂)) ∧
          σ i₁ < σ i₂) := by
  rw [dexKey_def, dexKey_def]
  exact Prod.Lex.toLex_lt_toLex

/-- The `dex` position set
$\mathrm{DEX}(\sigma) = \{j \in \mathrm{Fin}\ n \mid j + 1 < n \text{ and }
\mathrm{dexKey}(\sigma, j + 1) < \mathrm{dexKey}(\sigma, j)\}$. -/
def dexSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∃ h : j.val + 1 < n, dexKey σ ⟨j.val + 1, h⟩ < dexKey σ j

/-- Defining equation for `dexSet`. -/
theorem dexSet_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.dexSet = Finset.univ.filter fun j ↦
      ∃ h : j.val + 1 < n, dexKey σ ⟨j.val + 1, h⟩ < dexKey σ j := by rfl

/-- Membership characterization for `σ.dexSet`. -/
@[simp, grind =] theorem mem_dexSet_iff {n : ℕ} (σ : Perm (Fin n)) (j : Fin n) :
    j ∈ σ.dexSet ↔ ∃ h : j.val + 1 < n, dexKey σ ⟨j.val + 1, h⟩ < dexKey σ j := by
  simp [dexSet_def]

/-- Successor-index membership in `σ.dexSet` for `Fin (n + 1)`. -/
theorem castSucc_mem_dexSet_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ σ.dexSet ↔ dexKey σ j.succ < dexKey σ j.castSucc := by
  rw [mem_dexSet_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_lt_succ j.isLt, h⟩⟩

/-- The final index `Fin.last n` never belongs to `σ.dexSet`. -/
theorem not_mem_dexSet_last {n : ℕ} (σ : Perm (Fin (n + 1))) : Fin.last n ∉ σ.dexSet := by
  simp [Fin.val_last]

/-- On `Fin 0`, `σ.dexSet` is empty. -/
@[simp, grind =] theorem dexSet_zero (σ : Perm (Fin 0)) : σ.dexSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- On `Fin 1`, `σ.dexSet` is empty. -/
@[simp, grind =] theorem dexSet_one (σ : Perm (Fin 1)) : σ.dexSet = ∅ := by
  ext j
  fin_cases j
  simp only [mem_dexSet_iff, zero_add, lt_self_iff_false, IsEmpty.exists_iff,
    Finset.notMem_empty]

variable (n : ℕ) in
/-- The identity permutation on `Fin n` has empty `dexSet`. -/
@[simp, grind =] theorem dexSet_perm_one : (1 : Perm (Fin n)).dexSet = ∅ := by
  ext j
  simp only [mem_dexSet_iff, dexKey_lt_dexKey_iff, isExcedanceAt_iff, Perm.one_apply,
    Finset.notMem_empty, iff_false, not_exists]
  intro h
  have hj : ¬ j < j := lt_irrefl j
  have hj1 : ¬ (⟨j.val + 1, h⟩ : Fin n) < ⟨j.val + 1, h⟩ := lt_irrefl _
  simp only [hj, hj1, decide_false, Bool.not_false]
  rintro (hbad | ⟨_, hlt⟩)
  · exact lt_irrefl true hbad
  · exact absurd hlt (not_lt_of_ge (Fin.le_def.mpr (Nat.le_succ j.val)))

private lemma descent_add_exc_succ_eq_dex_add_exc {m : ℕ} (σ : Perm (Fin (m + 1))) (j : Fin m) :
    (if j.castSucc ∈ σ.descentSet then 1 else 0) +
        (if j.succ ∈ σ.excedanceSet then 1 else 0) =
      (if j.castSucc ∈ σ.dexSet then 1 else 0) +
        (if j.castSucc ∈ σ.excedanceSet then 1 else 0) := by
  have hdes : j.castSucc ∈ σ.descentSet ↔ σ j.succ < σ j.castSucc :=
    castSucc_mem_descentSet_iff σ j
  have hdex : j.castSucc ∈ σ.dexSet ↔ dexKey σ j.succ < dexKey σ j.castSucc :=
    castSucc_mem_dexSet_iff σ j
  have hej : j.castSucc ∈ σ.excedanceSet ↔ j.castSucc < σ j.castSucc :=
    mem_excedanceSet_iff σ j.castSucc
  have hej' : j.succ ∈ σ.excedanceSet ↔ j.succ < σ j.succ :=
    mem_excedanceSet_iff σ j.succ
  simp only [hdes, hdex, hej, hej', dexKey_lt_dexKey_iff, isExcedanceAt_iff]
  by_cases hj : j.castSucc < σ j.castSucc <;> by_cases hj' : j.succ < σ j.succ
  · by_cases hcmp : σ j.succ < σ j.castSucc <;> simp [hj, hj', hcmp]
  · have hlt : σ j.succ < σ j.castSucc := by
      have h1 : (j.succ : ℕ) ≤ (σ j.castSucc : ℕ) := by
        simpa [Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt (Fin.lt_def.mp hj)
      have h2 : (σ j.succ : ℕ) ≤ (j.succ : ℕ) := Fin.le_def.mp (not_lt.mp hj')
      have hne : σ j.succ ≠ σ j.castSucc :=
        fun heq ↦ Fin.castSucc_lt_succ.ne' (σ.injective heq)
      exact lt_of_le_of_ne (Fin.le_def.mpr (h2.trans h1)) hne
    simp [hj, hj', hlt]
  · have hlt : σ j.castSucc < σ j.succ := by
      have h1 : (σ j.castSucc : ℕ) ≤ (j.castSucc : ℕ) := Fin.le_def.mp (not_lt.mp hj)
      have h2 : (j.succ : ℕ) < (σ j.succ : ℕ) := Fin.lt_def.mp hj'
      have h3 : (j.castSucc : ℕ) < (j.succ : ℕ) := Fin.castSucc_lt_succ
      exact Fin.lt_def.mpr (lt_of_le_of_lt (h1.trans h3.le) h2)
    simp [hj, hj', hlt.not_gt]
  · by_cases hcmp : σ j.succ < σ j.castSucc <;> simp [hj, hj', hcmp]

/-- Telescoping identity linking excedances, `dexSet`, and major index:
$\mathrm{exc}(\sigma) + \sum_{j \in \mathrm{DEX}(\sigma)} (j + 1) = \mathrm{maj}(\sigma)$. -/
theorem excedanceCount_add_sum_dexSet {n : ℕ} (σ : Perm (Fin n)) :
    σ.excedanceCount + ∑ j ∈ σ.dexSet, (j.val + 1) = σ.majorIndex := by
  rcases n with _ | m
  · simp
  · let e : Fin (m + 1) → ℕ := fun i ↦ if i ∈ σ.excedanceSet then 1 else 0
    have hsum : (∑ j : Fin m, (j.val + 1) * ((if j.castSucc ∈ σ.descentSet then 1 else 0) +
        (if j.succ ∈ σ.excedanceSet then 1 else 0))) =
      ∑ j : Fin m, (j.val + 1) * ((if j.castSucc ∈ σ.dexSet then 1 else 0) +
        (if j.castSucc ∈ σ.excedanceSet then 1 else 0)) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg (fun x ↦ (j.val + 1) * x) (descent_add_exc_succ_eq_dex_add_exc σ j)
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    have hdes : (∑ j : Fin m, (j.val + 1) * (if j.castSucc ∈ σ.descentSet then 1 else 0)) =
        σ.majorIndex := by
      rw [majorIndex_succ_eq_sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hc : j.castSucc ∈ σ.descentSet
      · have hlt := (castSucc_mem_descentSet_iff σ j).mp hc
        simp [hc, hlt]
      · have hnlt : ¬ σ j.succ < σ j.castSucc := mt (castSucc_mem_descentSet_iff σ j).mpr hc
        simp [hc, hnlt]
    have hdex : (∑ j : Fin m, (j.val + 1) * (if j.castSucc ∈ σ.dexSet then 1 else 0)) =
        ∑ j ∈ σ.dexSet, (j.val + 1) := by
      have hcongr : (∑ j : Fin m, (j.val + 1) * (if j.castSucc ∈ σ.dexSet then 1 else 0)) =
          ∑ j : Fin m, if j.castSucc ∈ σ.dexSet then j.castSucc.val + 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_castSucc]
        split_ifs <;> simp
      have hsum_cast :
          (∑ j : Fin m, if j.castSucc ∈ σ.dexSet then j.castSucc.val + 1 else 0) =
            ∑ i : Fin (m + 1), if i ∈ σ.dexSet then i.val + 1 else 0 := by
        rw [Fin.sum_univ_castSucc
          (f := fun i : Fin (m + 1) ↦ if i ∈ σ.dexSet then i.val + 1 else 0)]
        have hnot : Fin.last m ∉ σ.dexSet := not_mem_dexSet_last σ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
      rw [hcongr, hsum_cast, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (· ∈ σ.dexSet)) = σ.dexSet := by ext i; simp
      rw [hfilt]
    have he1 : (∑ j : Fin m, (j.val + 1) * (if j.succ ∈ σ.excedanceSet then 1 else 0)) =
        ∑ i : Fin (m + 1), i.val * e i := by
      rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ i.val * e i)]
      simp only [Fin.val_zero, zero_mul, Fin.val_succ, zero_add]
      rfl
    have he2 : (∑ j : Fin m, (j.val + 1) * (if j.castSucc ∈ σ.excedanceSet then 1 else 0)) =
        (∑ i : Fin (m + 1), i.val * e i) + σ.excedanceCount := by
      have hlast_e : e (Fin.last m) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_mem_excedanceSet_last σ)
      have hlast : (Fin.last m).val * e (Fin.last m) + e (Fin.last m) = 0 := by
        rw [hlast_e, mul_zero, add_zero]
      have hexc : (∑ i : Fin (m + 1), e i) = σ.excedanceCount := by
        simp [e, excedanceCount_def, excedanceSet_def]
      rw [← hexc, ← Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ i.val * e i + e i), hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc, e]; split_ifs <;> ring
    rw [hdes, hdex, he1, he2] at hsum
    omega

/-- Subtraction form of `excedanceCount_add_sum_dexSet`:
$\sum_{j \in \mathrm{DEX}(\sigma)} (j + 1) = \mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)$. -/
theorem dexSet_sum_succ_eq_majorIndex_sub_excedanceCount {n : ℕ} (σ : Perm (Fin n)) :
    ∑ j ∈ σ.dexSet, (j.val + 1) = σ.majorIndex - σ.excedanceCount := by
  have h := excedanceCount_add_sum_dexSet σ
  omega

end DexTelescoping

/-! ### 2. Barred letters, admissible Lyndon words, and permutation–word pairs -/

section BarredWordsDefs

/-- A barred alphabet symbol over `Fin M`, with `unbarred = false` representing a barred letter
and `unbarred = true` representing an unbarred letter. -/
@[ext]
structure BarredLetter (M : ℕ) where
  /-- The underlying value in `Fin M`. -/
  val : Fin M
  /-- `false` when barred, `true` when unbarred. -/
  unbarred : Bool
  deriving DecidableEq

/-- Projection of `.val` from `BarredLetter.mk`. -/
@[simp] theorem BarredLetter.val_mk {M : ℕ} (v : Fin M) (b : Bool) :
    (BarredLetter.mk v b).val = v := rfl

/-- Projection of `.unbarred` from `BarredLetter.mk`. -/
@[simp] theorem BarredLetter.unbarred_mk {M : ℕ} (v : Fin M) (b : Bool) :
    (BarredLetter.mk v b).unbarred = b := rfl

/-- Fintype instance for `BarredLetter M` via `Fin M × Bool`. -/
instance instFintypeBarredLetter (M : ℕ) : Fintype (BarredLetter M) :=
  Fintype.ofEquiv (Fin M × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun c ↦ (c.val, c.unbarred)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Lexicographic `≤` order on `BarredLetter M`. -/
instance instLEBarredLetter (M : ℕ) : LE (BarredLetter M) where
  le a b := a.val < b.val ∨ (a.val = b.val ∧ a.unbarred ≤ b.unbarred)

/-- Lexicographic `<` order on `BarredLetter M`. -/
instance instLTBarredLetter (M : ℕ) : LT (BarredLetter M) where
  lt a b := a.val < b.val ∨ (a.val = b.val ∧ a.unbarred < b.unbarred)

/-- Decidable `≤` instance on `BarredLetter M`. -/
instance instDecidableLEBarredLetter (M : ℕ) (a b : BarredLetter M) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.unbarred ≤ b.unbarred)))

/-- Decidable `<` instance on `BarredLetter M`. -/
instance instDecidableLTBarredLetter (M : ℕ) (a b : BarredLetter M) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.unbarred < b.unbarred)))

/-- Linear order instance on `BarredLetter M` by `(val, unbarred)` lexicographically. -/
instance instLinearOrderBarredLetter (M : ℕ) : LinearOrder (BarredLetter M) where
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨e1, b1⟩ <;> rcases hbc with h2 | ⟨e2, b2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, b1.trans b2⟩
  le_antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨e1, b1⟩ <;> rcases hba with h2 | ⟨e2, b2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · exact BarredLetter.ext e1 (b1.antisymm b2)
  le_total a b := by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.unbarred b.unbarred with hb | hb
      · exact Or.inl (Or.inr ⟨h, hb⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    change (a.val < b.val ∨ a.val = b.val ∧ a.unbarred < b.unbarred) ↔
      (a.val < b.val ∨ a.val = b.val ∧ a.unbarred ≤ b.unbarred) ∧
        ¬(b.val < a.val ∨ b.val = a.val ∧ b.unbarred ≤ a.unbarred)
    constructor
    · rintro (h | ⟨e, hb⟩)
      · exact ⟨Or.inl h, fun hba ↦ hba.elim (lt_asymm h) fun ⟨e, _⟩ ↦ ne_of_lt h e.symm⟩
      · refine ⟨Or.inr ⟨e, hb.le⟩, fun hba ↦ hba.elim (fun hlt ↦ ne_of_lt hlt e.symm) ?_⟩
        rintro ⟨_, hle⟩; exact not_le_of_gt hb hle
    · rintro ⟨(h | ⟨e, hb⟩), hna⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, lt_of_le_not_ge hb fun hba ↦ hna (Or.inr ⟨e.symm, hba⟩)⟩
  toDecidableLE := instDecidableLEBarredLetter M
  toDecidableLT := instDecidableLTBarredLetter M
  toDecidableEq := inferInstance

/-- Componentwise characterization of strict inequality on `BarredLetter M`. -/
@[simp, grind =] theorem barredLetter_lt_iff {M : ℕ} (a b : BarredLetter M) :
    a < b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.unbarred < b.unbarred) := Iff.rfl

/-- Componentwise characterization of non-strict inequality on `BarredLetter M`. -/
@[simp, grind =] theorem barredLetter_le_iff {M : ℕ} (a b : BarredLetter M) :
    a ≤ b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.unbarred ≤ b.unbarred) := Iff.rfl

/-- Order monotonicity of `BarredLetter.val`. -/
theorem BarredLetter.val_le_of_le {M : ℕ} {a b : BarredLetter M} (h : a ≤ b) :
    a.val ≤ b.val := by
  rcases (barredLetter_le_iff a b).mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- A finite barred word `l : List (BarredLetter M)` is an **admissible Lyndon word** if it is
Lyndon, unbarred when of length `1`, and for length `≥ 2` its barred positions coincide with
lexicographic increases along cyclic rotation shifts. -/
def IsAdmissibleLyndon {M : ℕ} (l : List (BarredLetter M)) : Prop :=
  l.IsLyndon ∧
    (l.length = 1 → ∀ c ∈ l, c.unbarred = true) ∧
    (2 ≤ l.length → ∀ j : Fin l.length,
      let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ (Fin.pos j)⟩
      (l.get j).unbarred = false ↔
        (l.get j).val < (l.get j').val ∨
          ((l.get j).val = (l.get j').val ∧ l.rotate j.val < l.rotate j'.val))

/-- Definitional equation for `IsAdmissibleLyndon`. -/
theorem isAdmissibleLyndon_def {M : ℕ} (l : List (BarredLetter M)) :
    IsAdmissibleLyndon l =
      (l.IsLyndon ∧
        (l.length = 1 → ∀ c ∈ l, c.unbarred = true) ∧
        (2 ≤ l.length → ∀ j : Fin l.length,
          let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ (Fin.pos j)⟩
          (l.get j).unbarred = false ↔
            (l.get j).val < (l.get j').val ∨
              ((l.get j).val = (l.get j').val ∧ l.rotate j.val < l.rotate j'.val))) := by rfl

/-- Characterization of `IsAdmissibleLyndon`. -/
theorem isAdmissibleLyndon_iff {M : ℕ} {l : List (BarredLetter M)} :
    IsAdmissibleLyndon l ↔
      l.IsLyndon ∧
        (l.length = 1 → ∀ c ∈ l, c.unbarred = true) ∧
        (2 ≤ l.length → ∀ j : Fin l.length,
          let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ (Fin.pos j)⟩
          (l.get j).unbarred = false ↔
            (l.get j).val < (l.get j').val ∨
              ((l.get j).val = (l.get j').val ∧ l.rotate j.val < l.rotate j'.val)) := by rfl

/-- Decidability instance for `IsAdmissibleLyndon`. -/
instance instDecidablePredIsAdmissibleLyndon (M : ℕ) :
    DecidablePred (IsAdmissibleLyndon (M := M)) := fun _ ↦
  decidable_of_iff _ isAdmissibleLyndon_iff.symm

/-- A word `a : Fin n → Fin M` is `σ`-weakly `dex`-compatible if it is weakly increasing and
strictly increases at every `j ∈ σ.dexSet`. -/
def IsWeakDexWord {n M : ℕ} (σ : Perm (Fin n)) (a : Fin n → Fin M) : Prop :=
  ∀ j : Fin n, ∀ h : j.val + 1 < n, a j ≤ a ⟨j.val + 1, h⟩ ∧ (j ∈ σ.dexSet → a j < a ⟨j.val + 1, h⟩)

/-- Definitional equation for `IsWeakDexWord`. -/
theorem isWeakDexWord_def {n M : ℕ} (σ : Perm (Fin n)) (a : Fin n → Fin M) :
    IsWeakDexWord σ a =
      (∀ j : Fin n, ∀ h : j.val + 1 < n,
        a j ≤ a ⟨j.val + 1, h⟩ ∧ (j ∈ σ.dexSet → a j < a ⟨j.val + 1, h⟩)) := by rfl

/-- Characterization of `IsWeakDexWord`. -/
theorem isWeakDexWord_iff {n M : ℕ} {σ : Perm (Fin n)} {a : Fin n → Fin M} :
    IsWeakDexWord σ a ↔
      ∀ j : Fin n, ∀ h : j.val + 1 < n,
        a j ≤ a ⟨j.val + 1, h⟩ ∧ (j ∈ σ.dexSet → a j < a ⟨j.val + 1, h⟩) := by rfl

/-- Every `σ`-weakly `dex`-compatible word is monotone. -/
theorem IsWeakDexWord.monotone {n M : ℕ} {σ : Perm (Fin n)} {a : Fin n → Fin M}
    (ha : IsWeakDexWord σ a) : Monotone a := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing i with
  | zero =>
    obtain rfl : i = j := Fin.ext (by omega)
    exact le_rfl
  | succ d ih =>
    have hi1 : i.val + 1 < n := by have := j.isLt; omega
    exact le_trans (ha i hi1).1 (ih (Fin.le_def.mpr (by simp; omega)) (by simp; omega))

/-- Decidability instance for `IsWeakDexWord`. -/
instance instDecidablePredIsWeakDexWord {n M : ℕ} (σ : Perm (Fin n)) :
    DecidablePred (IsWeakDexWord (n := n) (M := M) σ) := fun _ ↦
  decidable_of_iff _ isWeakDexWord_iff.symm

/-- Pairs `(σ, word)` consisting of a permutation `σ : Perm (Fin n)` and a `σ`-weakly
`dex`-compatible word `word : Fin n → Fin M`. -/
@[ext]
structure PermWordPair (n M : ℕ) where
  /-- The underlying permutation on `Fin n`. -/
  σ : Perm (Fin n)
  /-- The weakly increasing word in `(Fin M)^n`. -/
  word : Fin n → Fin M
  /-- Compatibility with `σ.dexSet`. -/
  valid : IsWeakDexWord σ word
  deriving DecidableEq

/-- Fintype instance for `PermWordPair n M`. -/
instance instFintypePermWordPair (n M : ℕ) : Fintype (PermWordPair n M) :=
  Fintype.ofEquiv { p : Perm (Fin n) × (Fin n → Fin M) // IsWeakDexWord p.1 p.2 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.σ, p.word), p.valid⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Barred words of length `n` over `Fin M` whose Chen–Fox–Lyndon factors are all admissible
Lyndon words. -/
abbrev AdmBarredWords (n M : ℕ) : Type :=
  { w : List (BarredLetter M) // w.length = n ∧ ∀ l ∈ w.lyndonFactorization, IsAdmissibleLyndon l }

/-- Fintype instance for `AdmBarredWords n M`. -/
noncomputable instance instFintypeAdmBarredWords (n M : ℕ) : Fintype (AdmBarredWords n M) := by
  classical
  let S : Finset (List (BarredLetter M)) :=
    (List.wordsOfLength (BarredLetter M) n).filter
      fun w ↦ ∀ l ∈ w.lyndonFactorization, IsAdmissibleLyndon l
  refine Fintype.ofEquiv S
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by simpa [S, List.mem_wordsOfLength] using hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, by simpa [S, List.mem_wordsOfLength] using hw⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

end BarredWordsDefs

/-! ### 3. Orbit decomposition, primitivity, and the forward map -/

section ForwardMap

/-- The cyclic orbit list of `x` under `σ`, starting at `x`. -/
def orbitList {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  if σ x = x then [x] else σ.toList x

/-- Definitional equation for `orbitList`. -/
theorem orbitList_def {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    orbitList σ x = if σ x = x then [x] else σ.toList x := by rfl

/-- The cyclic orbit list `orbitList σ x` is always nonempty. -/
theorem orbitList_ne_nil {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) : orbitList σ x ≠ [] := by
  unfold orbitList
  split_ifs with hx
  · exact List.cons_ne_nil _ _
  · exact List.length_pos_iff.mp (length_toList_pos_of_mem_support σ x (mem_support.mpr hx))

/-- The length of `orbitList σ x` is strictly positive. -/
theorem orbitList_length_pos {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    0 < (orbitList σ x).length :=
  List.length_pos_of_ne_nil (orbitList_ne_nil σ x)

/-- Every `orbitList σ x` has no duplicate vertices. -/
theorem nodup_orbitList {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    (orbitList σ x).Nodup := by
  unfold orbitList
  split_ifs
  · exact List.nodup_singleton x
  · exact nodup_toList σ x

/-- The `k`-th entry of `orbitList σ x` equals `(σ ^ k) x`. -/
theorem getElem_orbitList {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) {k : ℕ}
    (hk : k < (orbitList σ x).length) : (orbitList σ x)[k] = (σ ^ k) x := by
  unfold orbitList
  split_ifs with hx
  · have hlen : k < ([x] : List (Fin n)).length := by simpa [orbitList, hx] using hk
    simp only [List.length_singleton] at hlen
    obtain rfl : k = 0 := by omega
    simp
  · have hlen : k < (σ.toList x).length := by simpa [orbitList, hx] using hk
    exact getElem_toList σ x k hlen

/-- Membership in `orbitList σ x` characterizes the cycle `σ.SameCycle x y`. -/
theorem mem_orbitList_iff {n : ℕ} (σ : Perm (Fin n)) {x y : Fin n} :
    y ∈ orbitList σ x ↔ σ.SameCycle x y := by
  unfold orbitList
  split_ifs with hx
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact SameCycle.rfl
    · intro h
      obtain ⟨k, rfl⟩ := h
      exact zpow_apply_eq_self_of_apply_eq_self hx k
  · rw [mem_toList_iff, and_iff_left (mem_support.mpr hx)]

private lemma pow_length_orbitList {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    (σ ^ (orbitList σ x).length) x = x := by
  unfold orbitList
  split_ifs with hx
  · simpa using hx
  · rw [length_toList, ← pow_mod_card_support_cycleOf_self_apply σ, Nat.mod_self, pow_zero,
      Perm.coe_one, id_eq]

/-- Periodicity of `(σ ^ k) x` modulo `(orbitList σ x).length`. -/
theorem pow_mod_length_orbitList {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (σ ^ (k % (orbitList σ x).length)) x = (σ ^ k) x := by
  have hm := pow_length_orbitList σ x
  have hpow : ∀ t : ℕ, (σ ^ (t * (orbitList σ x).length)) x = x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, pow_add, mul_apply, hm, ih]
  have hdiv : k = k % (orbitList σ x).length + (k / (orbitList σ x).length) *
      (orbitList σ x).length := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  conv_rhs => rw [hdiv, pow_add, mul_apply, hpow]

/-- Advancing `x` by `σ ^ k` rotates `orbitList σ x` by `k` steps. -/
theorem orbitList_pow_apply_eq_rotate {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) (k : ℕ) :
    orbitList σ ((σ ^ k) x) = (orbitList σ x).rotate k := by
  unfold orbitList
  by_cases hx : σ x = x
  · have hkx : (σ ^ k) x = x := pow_apply_eq_self_of_apply_eq_self hx k
    have hskx : σ ((σ ^ k) x) = (σ ^ k) x := by rw [hkx, hx]
    simp [hx, hkx]
  · have hskx : σ ((σ ^ k) x) ≠ (σ ^ k) x := by
      have hs : SameCycle σ x ((σ ^ k) x) := ⟨k, rfl⟩
      exact mem_support.mp (hs.mem_support_iff.mp (mem_support.mpr hx))
    simp [hx, hskx, toList_pow_apply_eq_rotate]

/-- The barred letter attached to position `i` of a `PermWordPair`. -/
def barredLetter {n M : ℕ} (p : PermWordPair n M) (i : Fin n) : BarredLetter M :=
  ⟨p.word i, !decide (p.σ.IsExcedanceAt i)⟩

/-- Definitional equation for `barredLetter`. -/
theorem barredLetter_def {n M : ℕ} (p : PermWordPair n M) (i : Fin n) :
    barredLetter p i = ⟨p.word i, !decide (p.σ.IsExcedanceAt i)⟩ := by rfl

/-- Underlying `Fin M` value of `barredLetter p i`. -/
@[simp, grind =] theorem barredLetter_val {n M : ℕ} (p : PermWordPair n M) (i : Fin n) :
    (barredLetter p i).val = p.word i := by rfl

/-- Unbarred Boolean flag of `barredLetter p i`. -/
@[simp, grind =] theorem barredLetter_unbarred {n M : ℕ} (p : PermWordPair n M) (i : Fin n) :
    (barredLetter p i).unbarred = !decide (p.σ.IsExcedanceAt i) := by rfl

/-- The barred word read around the cycle of `x` under `p.σ`, starting at `x`. -/
def cycleWord {n M : ℕ} (p : PermWordPair n M) (x : Fin n) : List (BarredLetter M) :=
  (orbitList p.σ x).map (barredLetter p)

/-- Definitional equation for `cycleWord`. -/
theorem cycleWord_def {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    cycleWord p x = (orbitList p.σ x).map (barredLetter p) := by rfl

/-- Length of `cycleWord p x` equals length of `orbitList p.σ x`. -/
theorem cycleWord_length_eq {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    (cycleWord p x).length = (orbitList p.σ x).length :=
  List.length_map _

/-- Every cycle word `cycleWord p x` is nonempty. -/
theorem cycleWord_ne_nil {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    cycleWord p x ≠ [] :=
  List.ne_nil_of_length_pos (by rw [cycleWord_length_eq]; exact orbitList_length_pos p.σ x)

/-- Advancing `x` by `p.σ ^ k` rotates `cycleWord p x` by `k` steps. -/
theorem cycleWord_pow_apply_eq_rotate {n M : ℕ} (p : PermWordPair n M) (x : Fin n)
    (k : ℕ) : cycleWord p ((p.σ ^ k) x) = (cycleWord p x).rotate k := by
  simp [cycleWord, orbitList_pow_apply_eq_rotate, List.map_rotate]

/-- The `k`-th letter of `cycleWord p x` is `barredLetter p ((p.σ ^ k) x)`. -/
theorem getElem_cycleWord {n M : ℕ} (p : PermWordPair n M) (x : Fin n) {k : ℕ}
    (hk : k < (cycleWord p x).length) :
    (cycleWord p x)[k] = barredLetter p ((p.σ ^ k) x) := by
  simp only [cycleWord, List.getElem_map]
  rw [getElem_orbitList p.σ x (by simpa [cycleWord_length_eq] using hk)]

/-- The infinite periodic extension of `cycleWord p x` evaluates at `k` to `((p.σ ^ k) x)`. -/
theorem periodicWord_cycleWord {n M : ℕ} (p : PermWordPair n M) (x : Fin n) (k : ℕ) :
    List.periodicWord (cycleWord p x) (cycleWord_ne_nil p x) k =
      barredLetter p ((p.σ ^ k) x) := by
  rw [List.periodicWord_def, getElem_cycleWord, cycleWord_length_eq, pow_mod_length_orbitList]

private lemma cycleWord_length_le {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    (cycleWord p x).length ≤ n := by
  rw [cycleWord_length_eq]
  calc (orbitList p.σ x).length
      = (orbitList p.σ x).toFinset.card :=
        (List.toFinset_card_of_nodup (nodup_orbitList p.σ x)).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

private lemma list_lt_of_getElem_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length)
    (heq : ∀ j < i, ∀ (hj₁ : j < l₁.length) (hj₂ : j < l₂.length), l₁[j] = l₂[j])
    (hlt : l₁[i] < l₂[i]) : l₁ < l₂ := by
  change List.Lex (· < ·) l₁ l₂
  induction i generalizing l₁ l₂ with
  | zero =>
    rcases l₁ with _ | ⟨a, t₁⟩ <;> rcases l₂ with _ | ⟨b, t₂⟩
    · simp at hi₁
    · simp at hi₁
    · simp at hi₂
    · exact List.Lex.rel hlt
  | succ i ih =>
    rcases l₁ with _ | ⟨a, t₁⟩ <;> rcases l₂ with _ | ⟨b, t₂⟩
    · simp at hi₁
    · simp at hi₁
    · simp at hi₂
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hi₁' : i < t₁.length := by simp only [List.length_cons] at hi₁; omega
      have hi₂' : i < t₂.length := by simp only [List.length_cons] at hi₂; omega
      have hab : a = b := heq 0 (Nat.succ_pos i) (Nat.succ_pos _) (Nat.succ_pos _)
      subst hab
      refine List.Lex.cons (ih hlen hi₁' hi₂' (fun j hj hj₁ hj₂ ↦ ?_) hlt)
      exact heq (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj₁) (Nat.succ_lt_succ hj₂)

private lemma eq_of_isLyndon_isRotated {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (hv : v.IsLyndon) (hrot : u ~r v) : u = v := by
  by_contra hne
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu.ne_nil
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv.ne_nil
  have hmem1 : v ∈ (List.range u.length).map u.rotate := by
    obtain ⟨k, hk⟩ := hrot
    rw [← hk, ← List.rotate_mod]
    exact List.mem_map.mpr ⟨k % u.length, List.mem_range.mpr (Nat.mod_lt _ hu_pos), rfl⟩
  have hmem2 : u ∈ (List.range v.length).map v.rotate := by
    obtain ⟨k, hk⟩ := hrot.symm
    rw [← hk, ← List.rotate_mod]
    exact List.mem_map.mpr ⟨k % v.length, List.mem_range.mpr (Nat.mod_lt _ hv_pos), rfl⟩
  have h1 := (List.isLyndon_iff_unique_min_rotation.mp hu).2.1 v hmem1 (Ne.symm hne)
  have h2 := (List.isLyndon_iff_unique_min_rotation.mp hv).2.1 u hmem2 hne
  exact lt_asymm h1 h2

private lemma rotate_inj_of_isPrimitive {α : Type*} {w : List α} (hw : w.IsPrimitive)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (h : w.rotate i = w.rotate j) :
    i = j := by
  have hidx := (List.nodup_iff_injective_getElem.mp hw.nodup_map_range_rotate)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
    (by simpa [List.getElem_map, List.getElem_range] using h)
  exact congrArg Fin.val hidx

private lemma dexKey_le_of_eq {n M : ℕ} (p : PermWordPair n M) {u v : Fin n} (huv : u ≤ v)
    (heq : p.word u = p.word v) : p.σ.dexKey u ≤ p.σ.dexKey v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp huv)
  induction d generalizing u with
  | zero =>
    obtain rfl : u = v := Fin.ext (by omega)
    exact le_rfl
  | succ d ih =>
    have hu1 : u.val + 1 < n := by have := v.isLt; omega
    let u' : Fin n := ⟨u.val + 1, hu1⟩
    have hu'v : u' ≤ v := Fin.le_def.mpr (by simp [u']; omega)
    have hmono := p.valid.monotone
    have hwu : p.word u' = p.word v :=
      le_antisymm (hmono hu'v) (heq ▸ hmono (Fin.le_def.mpr (by simp [u'])))
    have hnot : u ∉ p.σ.dexSet := by
      intro hmem
      have hlt := (p.valid u hu1).2 hmem
      change p.word u < p.word u' at hlt
      rw [heq, hwu] at hlt
      exact lt_irrefl _ hlt
    have hstep : p.σ.dexKey u ≤ p.σ.dexKey u' := by
      rw [mem_dexSet_iff, not_exists] at hnot
      exact le_of_not_gt (hnot hu1)
    exact le_trans hstep (ih hu'v hwu (by simp [u']; omega))

private lemma dex_chain_of_lt {n M : ℕ} (p : PermWordPair n M) {u v : Fin n} (huv : u < v) :
    barredLetter p u < barredLetter p v ∨
      (barredLetter p u = barredLetter p v ∧ p.σ u < p.σ v) := by
  rcases lt_or_eq_of_le (p.valid.monotone huv.le) with hlt | heq
  · exact Or.inl (Or.inl hlt)
  · have hkd : p.σ.dexKey u < p.σ.dexKey v :=
      lt_of_le_of_ne (dexKey_le_of_eq p huv.le heq) fun heq_k ↦
        huv.ne (p.σ.injective (congrArg (fun k ↦ (ofLex k).2) heq_k))
    rcases (dexKey_lt_dexKey_iff p.σ u v).mp hkd with hb | ⟨hb, hσ⟩
    · exact Or.inl (Or.inr ⟨heq, hb⟩)
    · exact Or.inr ⟨BarredLetter.ext heq hb, hσ⟩

private lemma infWord_mono_step {n M : ℕ} (p : PermWordPair n M) {x y : Fin n} (hxy : x < y) :
    ∀ k : ℕ,
      (∃ s < k, barredLetter p ((p.σ ^ s) x) < barredLetter p ((p.σ ^ s) y)) ∨
        ((∀ s < k, barredLetter p ((p.σ ^ s) x) = barredLetter p ((p.σ ^ s) y)) ∧
          (p.σ ^ k) x < (p.σ ^ k) y) := by
  intro k
  induction k with
  | zero => exact Or.inr ⟨fun _ hs ↦ by omega, by simpa using hxy⟩
  | succ k ih =>
    rcases ih with ⟨s, hs, hlt⟩ | ⟨heq_prev, hk⟩
    · exact Or.inl ⟨s, by omega, hlt⟩
    · rcases dex_chain_of_lt p hk with hlt | ⟨heq, hσ⟩
      · exact Or.inl ⟨k, Nat.lt_succ_self k, hlt⟩
      · refine Or.inr ⟨fun s hs ↦ ?_, ?_⟩
        · by_cases hsk : s < k
          · exact heq_prev s hsk
          · obtain rfl : s = k := by omega
            exact heq
        · simpa only [pow_succ', mul_apply] using hσ

/-- Every cycle word `cycleWord p x` is primitive. -/
theorem cycleWord_isPrimitive {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    (cycleWord p x).IsPrimitive := by
  rw [List.isPrimitive_iff]
  refine ⟨cycleWord_ne_nil p x, fun d hd0 hd hrot ↦ ?_⟩
  let m := (orbitList p.σ x).length
  have hm : 0 < m := orbitList_length_pos p.σ x
  have hd_len : d < m := by simpa [cycleWord_length_eq, m] using hd
  let y := (p.σ ^ d) x
  have hne : x ≠ y := by
    intro hxy
    have h0 : (orbitList p.σ x)[0] = (orbitList p.σ x)[d] := by
      rw [getElem_orbitList p.σ x hm, getElem_orbitList p.σ x hd_len, pow_zero, Perm.coe_one,
        id_eq]
      dsimp only [y] at hxy
      exact hxy
    have hidx := (List.nodup_iff_injective_getElem.mp (nodup_orbitList p.σ x))
      (a₁ := ⟨0, hm⟩) (a₂ := ⟨d, hd_len⟩) h0
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    omega
  have heq_inf : ∀ s : ℕ, barredLetter p ((p.σ ^ s) x) = barredLetter p ((p.σ ^ s) y) := by
    intro s
    rw [← periodicWord_cycleWord p x s, ← periodicWord_cycleWord p y s]
    have hcy : cycleWord p y = cycleWord p x := by
      dsimp only [y]
      rw [cycleWord_pow_apply_eq_rotate, hrot]
    simp only [hcy]
  have hstep : ∀ {a b : Fin n}, a < b →
      (∀ s : ℕ, barredLetter p ((p.σ ^ s) a) = barredLetter p ((p.σ ^ s) b)) →
      ∀ k : ℕ, (p.σ ^ k) a < (p.σ ^ k) b := by
    intro a b hab heq k
    rcases infWord_mono_step p hab k with ⟨s, _, hlt⟩ | ⟨_, hlt⟩
    · exact absurd (heq s) (ne_of_lt hlt)
    · exact hlt
  have hpow_mul : ∀ k : ℕ, (p.σ ^ (k * m)) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, pow_add, mul_apply, pow_length_orbitList, ih]
  have hpow_mul_m : (p.σ ^ (m * d)) x = x := by
    rw [Nat.mul_comm]
    exact hpow_mul d
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hlt_m : ∀ t : ℕ, 1 ≤ t → x < (p.σ ^ (t * d)) x := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp ht) with h0 | ht1
        · obtain rfl : t = 0 := by omega
          simpa using hxy
        · have h1 : x < (p.σ ^ (t * d)) x := ih ht1
          have h2 : (p.σ ^ (t * d)) x < (p.σ ^ (t * d)) y := hstep hxy heq_inf (t * d)
          have h3 : (p.σ ^ (t * d)) y = (p.σ ^ ((t + 1) * d)) x := by
            simp only [y, ← mul_apply, ← pow_add, Nat.succ_mul, Nat.add_comm]
          exact lt_trans h1 (h3 ▸ h2)
    have hcontra := hlt_m m hm
    rw [hpow_mul_m] at hcontra
    exact lt_irrefl x hcontra
  · have heq_sym : ∀ s : ℕ, barredLetter p ((p.σ ^ s) y) = barredLetter p ((p.σ ^ s) x) :=
      fun s ↦ (heq_inf s).symm
    have hlt_m : ∀ t : ℕ, 1 ≤ t → (p.σ ^ (t * d)) x < x := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp ht) with h0 | ht1
        · obtain rfl : t = 0 := by omega
          simpa using hyx
        · have h1 : (p.σ ^ (t * d)) x < x := ih ht1
          have h2 : (p.σ ^ (t * d)) y < (p.σ ^ (t * d)) x := hstep hyx heq_sym (t * d)
          have h3 : (p.σ ^ (t * d)) y = (p.σ ^ ((t + 1) * d)) x := by
            simp only [y, ← mul_apply, ← pow_add, Nat.succ_mul, Nat.add_comm]
          exact lt_trans (h3 ▸ h2) h1
    have hcontra := hlt_m m hm
    rw [hpow_mul_m] at hcontra
    exact lt_irrefl x hcontra

/-- Each cycle of `p.σ` contains a unique element `y` whose cycle word is Lyndon. -/
theorem existsUnique_lyndonStart_of_orbit {n M : ℕ} (p : PermWordPair n M) (x : Fin n) :
    ∃! y : Fin n, p.σ.SameCycle x y ∧ (cycleWord p y).IsLyndon := by
  let w := cycleWord p x
  have hw_prim : w.IsPrimitive := cycleWord_isPrimitive p x
  have hlen : 0 < w.length := List.length_pos_of_ne_nil (cycleWord_ne_nil p x)
  let S : Finset (List (BarredLetter M)) := (Finset.range w.length).image w.rotate
  have hSne : S.Nonempty := ⟨w.rotate 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlen)⟩
  let u₀ := S.min' hSne
  have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hSne
  obtain ⟨k₀, _, hu₀_eq⟩ := Finset.mem_image.mp hu₀_mem
  let y₀ := (p.σ ^ k₀) x
  have hy₀_word : cycleWord p y₀ = u₀ := by
    dsimp only [y₀]; rw [cycleWord_pow_apply_eq_rotate, hu₀_eq]
  have hy₀_prim : (cycleWord p y₀).IsPrimitive := by
    rw [hy₀_word, ← hu₀_eq]; exact hw_prim.rotate k₀
  have hy₀_lyndon : (cycleWord p y₀).IsLyndon := by
    rw [List.isLyndon_iff_isPrimitive_and_lt_rotation]
    refine ⟨hy₀_prim, fun u hu hne ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
    have hu_mem : (cycleWord p y₀).rotate k ∈ S := by
      rw [hy₀_word, ← hu₀_eq, List.rotate_rotate, ← List.rotate_mod, Finset.mem_image]
      exact ⟨(k₀ + k) % w.length, Finset.mem_range.mpr (Nat.mod_lt _ hlen), rfl⟩
    have hle : cycleWord p y₀ ≤ (cycleWord p y₀).rotate k := by
      nth_rw 1 [hy₀_word]
      exact Finset.min'_le S _ hu_mem
    exact lt_of_le_of_ne hle (Ne.symm hne)
  refine ⟨y₀, ⟨⟨k₀, rfl⟩, hy₀_lyndon⟩, ?_⟩
  rintro y ⟨hcy, hly⟩
  have hs : p.σ.SameCycle y₀ y := (SameCycle.symm ⟨k₀, rfl⟩).trans hcy
  have hrot : cycleWord p y ~r cycleWord p y₀ := by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hs)
    rw [getElem_orbitList p.σ y₀ hk] at hget
    rw [← hget, cycleWord_pow_apply_eq_rotate]
    exact List.IsRotated.symm ⟨k, rfl⟩
  have hweq : cycleWord p y = cycleWord p y₀ :=
    eq_of_isLyndon_isRotated hly hy₀_lyndon hrot
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hs)
  rw [getElem_orbitList p.σ y₀ hk] at hget
  have hk_len : k < (cycleWord p y₀).length := by rwa [cycleWord_length_eq]
  have hrot_eq : (cycleWord p y₀).rotate k = cycleWord p y₀ := by
    rw [← cycleWord_pow_apply_eq_rotate, hget, hweq]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using hget.symm
  · exact absurd hrot_eq ((List.isPrimitive_iff.mp hy₀_prim).2 k hk0 hk_len)

/-- Every Lyndon cycle word arising from a `PermWordPair` is an admissible Lyndon word. -/
theorem cycleWord_isAdmissibleLyndon {n M : ℕ} (p : PermWordPair n M) {y : Fin n}
    (hly : (cycleWord p y).IsLyndon) : IsAdmissibleLyndon (cycleWord p y) := by
  rw [isAdmissibleLyndon_iff]
  refine ⟨hly, ?_, ?_⟩
  · intro hlen c hc
    have hmem : ∃ x ∈ orbitList p.σ y, barredLetter p x = c := by simpa [cycleWord] using hc
    obtain ⟨x, hx, rfl⟩ := hmem
    have hσy : p.σ y = y := by
      by_contra hne
      have hlen2 : 2 ≤ (orbitList p.σ y).length := by
        unfold orbitList
        simp [hne]
      rw [cycleWord_length_eq] at hlen
      omega
    have hx_eq : x = y := by
      obtain ⟨k, rfl⟩ := (mem_orbitList_iff p.σ).mp hx
      exact zpow_apply_eq_self_of_apply_eq_self hσy k
    subst hx_eq
    simp [barredLetter, hσy]
  · intro hlen j
    let l := cycleWord p y
    let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ (Fin.pos j)⟩
    let r := (p.σ ^ j.val) y
    let r' := (p.σ ^ j'.val) y
    have hr'_eq : r' = p.σ r := by
      dsimp only [r', r]
      have hmod : j'.val = (j.val + 1) % (orbitList p.σ y).length := by
        dsimp only [j', l]
        exact congrArg ((j.val + 1) % ·) (cycleWord_length_eq p y)
      rw [hmod, pow_mod_length_orbitList, pow_succ', mul_apply]
    have hne : r ≠ r' := by
      intro heq
      have hj_lt : j.val < (orbitList p.σ y).length := by
        rw [← cycleWord_length_eq]; exact j.isLt
      have hj'_lt : j'.val < (orbitList p.σ y).length := by
        rw [← cycleWord_length_eq]; exact j'.isLt
      have hget : (orbitList p.σ y)[j.val]'hj_lt = (orbitList p.σ y)[j'.val]'hj'_lt := by
        rw [getElem_orbitList, getElem_orbitList]; exact heq
      have hidx := (List.nodup_iff_injective_getElem.mp (nodup_orbitList p.σ y))
        (a₁ := ⟨j.val, hj_lt⟩) (a₂ := ⟨j'.val, hj'_lt⟩) hget
      have hval := congrArg Fin.val hidx
      dsimp only [j'] at hval
      have hj_lt_l : j.val < l.length := j.isLt
      have hlen_l : 2 ≤ l.length := hlen
      rcases Nat.lt_or_ge (j.val + 1) l.length with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq_last : j.val + 1 = l.length := by omega
        rw [heq_last, Nat.mod_self] at hval
        omega
    have hfwd : ∀ a b : Fin n, a < b → p.σ.SameCycle y a → p.σ.SameCycle y b →
        p.word a < p.word b ∨ (p.word a = p.word b ∧ cycleWord p a < cycleWord p b) := by
      intro a b hab hya hyb
      rcases lt_or_eq_of_le (p.valid.monotone hab.le) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        let m := (cycleWord p a).length
        have hlen_eq : (cycleWord p a).length = (cycleWord p b).length := by
          have h1 : cycleWord p a ~r cycleWord p y := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hya)
            rw [getElem_orbitList _ _ hk] at hget
            rw [← hget, cycleWord_pow_apply_eq_rotate]
            exact List.IsRotated.symm ⟨k, rfl⟩
          have h2 : cycleWord p y ~r cycleWord p b := by
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hyb)
            rw [getElem_orbitList _ _ hk] at hget
            rw [← hget, cycleWord_pow_apply_eq_rotate]
            exact ⟨k, rfl⟩
          exact (h1.trans h2).perm.length_eq
        rcases infWord_mono_step p hab m with ⟨s, hs, hlt_s⟩ | ⟨heq_m, _⟩
        · have hs_min : ∃ s < m, barredLetter p ((p.σ ^ s) a) ≠ barredLetter p ((p.σ ^ s) b) :=
            ⟨s, hs, ne_of_lt hlt_s⟩
          let s₀ := Nat.find hs_min
          have hs₀_spec := Nat.find_spec hs_min
          have hs₀_lt : s₀ < m := hs₀_spec.1
          have hlt_s₀ : barredLetter p ((p.σ ^ s₀) a) < barredLetter p ((p.σ ^ s₀) b) := by
            rcases infWord_mono_step p hab (s₀ + 1) with ⟨t, ht, hlt_t⟩ | ⟨heq_t, _⟩
            · by_cases hts : t < s₀
              · exact absurd ⟨by omega, ne_of_lt hlt_t⟩ (Nat.find_min hs_min hts)
              · obtain rfl : t = s₀ := by omega
                exact hlt_t
            · exact absurd (heq_t s₀ (Nat.lt_succ_self s₀)) hs₀_spec.2
          refine list_lt_of_getElem_lt hlen_eq hs₀_lt (hlen_eq ▸ hs₀_lt) ?_ ?_
          · intro i hi hi₁ hi₂
            rw [getElem_cycleWord, getElem_cycleWord]
            by_contra hi_ne
            exact Nat.find_min hs_min hi ⟨by omega, hi_ne⟩
          · rw [getElem_cycleWord, getElem_cycleWord]
            exact hlt_s₀
        · have heq_w : cycleWord p a = cycleWord p b := by
            refine List.ext_getElem hlen_eq fun i hi _ ↦ ?_
            rw [getElem_cycleWord, getElem_cycleWord]
            exact heq_m i hi
          have hprim := cycleWord_isPrimitive p a
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
            ((mem_orbitList_iff p.σ).mpr (hya.symm.trans hyb))
          rw [getElem_orbitList p.σ a hk] at hget
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hrot_eq : (cycleWord p a).rotate k = cycleWord p a := by
              rw [← cycleWord_pow_apply_eq_rotate, hget, heq_w]
            exact (List.isPrimitive_iff.mp hprim).2 k (Nat.pos_of_ne_zero hk_ne)
              (by simpa [cycleWord_length_eq] using hk) hrot_eq
          subst hk0
          simp only [pow_zero, Perm.coe_one, id_eq] at hget
          exact absurd hget hab.ne
    have hlget : (l.get j).unbarred = !decide (p.σ.IsExcedanceAt r) := by
      change (cycleWord p y)[j.val].unbarred = _
      rw [getElem_cycleWord]
      rfl
    have hlval_j : (l.get j).val = p.word r := by
      change (cycleWord p y)[j.val].val = _
      rw [getElem_cycleWord]
      rfl
    have hlval_j' : (l.get j').val = p.word r' := by
      change (cycleWord p y)[j'.val].val = _
      rw [getElem_cycleWord]
      rfl
    have hrot_j : l.rotate j.val = cycleWord p r := (cycleWord_pow_apply_eq_rotate p y j.val).symm
    have hrot_j' : l.rotate j'.val = cycleWord p r' :=
      (cycleWord_pow_apply_eq_rotate p y j'.val).symm
    change (l.get j).unbarred = false ↔
      (l.get j).val < (l.get j').val ∨
        ((l.get j).val = (l.get j').val ∧ l.rotate j.val < l.rotate j'.val)
    rw [hlget, hlval_j, hlval_j', hrot_j, hrot_j']
    have hbar : (!decide (p.σ.IsExcedanceAt r)) = false ↔ r < r' := by
      simp [isExcedanceAt_iff, hr'_eq]
    rw [hbar]
    constructor
    · intro hrr'
      exact hfwd r r' hrr' ⟨j.val, rfl⟩ ⟨j'.val, rfl⟩
    · intro hcond
      by_contra hnot
      have hr'r : r' < r := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      rcases hfwd r' r hr'r ⟨j'.val, rfl⟩ ⟨j.val, rfl⟩ with h1 | ⟨h1, h2⟩
      · rcases hcond with h3 | ⟨h3, _⟩
        · exact lt_asymm h1 h3
        · exact ne_of_lt h1 h3.symm
      · rcases hcond with h3 | ⟨_, h4⟩
        · exact ne_of_lt h3 h1.symm
        · exact lt_asymm h2 h4

/-- Starting vertices of Lyndon rotations in each cycle of `p.σ`. -/
def starts {n M : ℕ} (p : PermWordPair n M) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ (cycleWord p y).IsLyndon

/-- Definitional equation for `starts`. -/
theorem starts_def {n M : ℕ} (p : PermWordPair n M) :
    starts p = Finset.univ.filter fun y ↦ (cycleWord p y).IsLyndon := by rfl

/-- Membership characterization for `starts p`. -/
@[simp, grind =] theorem mem_starts_iff {n M : ℕ} (p : PermWordPair n M) (y : Fin n) :
    y ∈ starts p ↔ (cycleWord p y).IsLyndon := by
  simp [starts_def]

private def startKey {n M : ℕ} (p : PermWordPair n M) (y : Fin n) :
    OrderDual (List (BarredLetter M)) ×ₗ Fin n :=
  toLex (OrderDual.toDual (cycleWord p y), y)

/-- The Lyndon cycle starts ordered by decreasing `cycleWord`, breaking ties by increasing
vertex index `y`. -/
def sortedStarts {n M : ℕ} (p : PermWordPair n M) : List (Fin n) :=
  (((starts p).image (startKey p)).sort (· ≤ ·)).map fun k ↦ (ofLex k).2

/-- Membership in `sortedStarts p` coincides with membership in `starts p`. -/
theorem mem_sortedStarts {n M : ℕ} (p : PermWordPair n M) {y : Fin n} :
    y ∈ sortedStarts p ↔ y ∈ starts p := by
  simp only [sortedStarts, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    exact hy'
  · intro hy
    exact ⟨startKey p y, ⟨y, hy, rfl⟩, rfl⟩

/-- The list `sortedStarts p` has no duplicate vertices. -/
theorem nodup_sortedStarts {n M : ℕ} (p : PermWordPair n M) :
    (sortedStarts p).Nodup := by
  refine List.Nodup.map_on ?_ (Finset.sort_nodup _ _)
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_sort, Finset.mem_image] at hk₁ hk₂
  obtain ⟨y₁, _, rfl⟩ := hk₁
  obtain ⟨y₂, _, rfl⟩ := hk₂
  have hy : y₁ = y₂ := heq
  rw [hy]

private lemma sortedStarts_perm {n M : ℕ} (p : PermWordPair n M) :
    sortedStarts p ~ (starts p).toList := by
  refine List.perm_of_nodup_nodup_toFinset_eq (nodup_sortedStarts p) (Finset.nodup_toList _) ?_
  ext y
  simp [mem_sortedStarts]

/-- The non-increasing list of Lyndon cycle words associated with `p`. -/
def lyndonFactors {n M : ℕ} (p : PermWordPair n M) : List (List (BarredLetter M)) :=
  (sortedStarts p).map (cycleWord p)

/-- Definitional equation for `lyndonFactors`. -/
theorem lyndonFactors_def {n M : ℕ} (p : PermWordPair n M) :
    lyndonFactors p = (sortedStarts p).map (cycleWord p) := by rfl

/-- The factors in `lyndonFactors p` form a non-increasing chain. -/
theorem lyndonFactors_isChain {n M : ℕ} (p : PermWordPair n M) :
    (lyndonFactors p).IsChain (· ≥ ·) := by
  rw [List.isChain_iff_pairwise]
  have hsort : (((starts p).image (startKey p)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have hmap : lyndonFactors p = (((starts p).image (startKey p)).sort (· ≤ ·)).map
      fun k ↦ OrderDual.ofDual (ofLex k).1 := by
    simp only [lyndonFactors, sortedStarts, List.map_map]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [Finset.mem_sort, Finset.mem_image] at hk
    obtain ⟨y, _, rfl⟩ := hk
    rfl
  rw [hmap, List.pairwise_map]
  exact hsort.imp fun hle ↦ Prod.Lex.monotone_fst _ _ hle

/-- Equal factors in `lyndonFactors p` have strictly increasing starting vertices. -/
theorem lyndonFactors_tieBreak {n M : ℕ} (p : PermWordPair n M)
    {fi₁ fi₂ : Fin (lyndonFactors p).length} (hfi : fi₁ < fi₂)
    (heq : (lyndonFactors p)[fi₁] = (lyndonFactors p)[fi₂]) :
    (sortedStarts p)[fi₁]'(by simpa [lyndonFactors] using fi₁.isLt) <
      (sortedStarts p)[fi₂]'(by simpa [lyndonFactors] using fi₂.isLt) := by
  let S := (starts p).image (startKey p)
  have hsorted := S.sortedLT_sort
  have hfi1 : fi₁.val < S.sort.length := by simpa [lyndonFactors, sortedStarts, S] using fi₁.isLt
  have hfi2 : fi₂.val < S.sort.length := by simpa [lyndonFactors, sortedStarts, S] using fi₂.isLt
  have hlt : S.sort[fi₁.val]'hfi1 < S.sort[fi₂.val]'hfi2 :=
    (List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hsorted) hfi
  have h1 : (sortedStarts p)[fi₁]'(by simpa [lyndonFactors] using fi₁.isLt) =
      (ofLex (S.sort[fi₁.val]'hfi1)).2 := by simp [sortedStarts, S]
  have h2 : (sortedStarts p)[fi₂]'(by simpa [lyndonFactors] using fi₂.isLt) =
      (ofLex (S.sort[fi₂.val]'hfi2)).2 := by simp [sortedStarts, S]
  have hfst1 : S.sort[fi₁.val]'hfi1 ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hfi1)
  have hfst2 : S.sort[fi₂.val]'hfi2 ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hfi2)
  obtain ⟨y₁, _, hy₁⟩ := Finset.mem_image.mp hfst1
  obtain ⟨y₂, _, hy₂⟩ := Finset.mem_image.mp hfst2
  rw [← hy₁] at hlt h1
  rw [← hy₂] at hlt h2
  have hcw : cycleWord p y₁ = cycleWord p y₂ := by
    have hl1 : (lyndonFactors p)[fi₁] = cycleWord p y₁ := by
      change (List.map (cycleWord p) (sortedStarts p))[fi₁.val] = cycleWord p y₁
      rw [List.getElem_map]
      exact congrArg (cycleWord p) h1
    have hl2 : (lyndonFactors p)[fi₂] = cycleWord p y₂ := by
      change (List.map (cycleWord p) (sortedStarts p))[fi₂.val] = cycleWord p y₂
      rw [List.getElem_map]
      exact congrArg (cycleWord p) h2
    rw [← hl1, ← hl2, heq]
  rw [h1, h2]
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with hbad | ⟨_, hy⟩
  · exact absurd (congrArg OrderDual.toDual hcw) (ne_of_lt hbad)
  · exact hy

/-- Bijection between cycle-offset pairs `(y, j)` from Lyndon starts `y ∈ starts p` and
vertices of `Fin n`. -/
noncomputable def orbitEquiv {n M : ℕ} (p : PermWordPair n M) :
    (Σ y : starts p, Fin (orbitList p.σ y.1).length) ≃ Fin n :=
  Equiv.ofBijective (fun ⟨y, j⟩ ↦ (p.σ ^ j.val) y.1) <| by
    rw [Function.bijective_iff_existsUnique]
    intro x
    obtain ⟨y, ⟨hcy, hly⟩, hy_uniq⟩ := existsUnique_lyndonStart_of_orbit p x
    have hy_mem : y ∈ starts p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hly⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hcy.symm)
    rw [getElem_orbitList p.σ y hj] at hget
    refine ⟨⟨⟨y, hy_mem⟩, ⟨j, hj⟩⟩, hget, ?_⟩
    rintro ⟨⟨y', hy'_mem⟩, ⟨j', hj'⟩⟩ hpow
    dsimp only at hpow
    have hcy' : p.σ.SameCycle x y' := SameCycle.symm ⟨j', hpow⟩
    have hy'_ly : (cycleWord p y').IsLyndon := (Finset.mem_filter.mp hy'_mem).2
    obtain rfl : y' = y := hy_uniq y' ⟨hcy', hy'_ly⟩
    have hidx : (orbitList p.σ y')[j'] = (orbitList p.σ y')[j] := by
      rw [getElem_orbitList, getElem_orbitList, hpow, hget]
    have hjeq := (List.nodup_iff_injective_getElem.mp (nodup_orbitList p.σ y'))
      (a₁ := ⟨j', hj'⟩) (a₂ := ⟨j, hj⟩) hidx
    obtain rfl : j' = j := congrArg Fin.val hjeq
    rfl

/-- Evaluation formula for `orbitEquiv`. -/
@[simp, grind =] theorem orbitEquiv_apply {n M : ℕ} (p : PermWordPair n M)
    (x : Σ y : starts p, Fin (orbitList p.σ y.1).length) :
    orbitEquiv p x = (p.σ ^ x.2.val) x.1.1 := by rfl

/-- The flattened `lyndonFactors p` word has length `n`. -/
theorem lyndonFactors_flatten_length {n M : ℕ} (p : PermWordPair n M) :
    (lyndonFactors p).flatten.length = n := by
  have hcard : Fintype.card (Σ y : starts p, Fin (orbitList p.σ y.1).length) = n := by
    rw [Fintype.card_congr (orbitEquiv p), Fintype.card_fin]
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  have hsum : (∑ y : starts p, (orbitList p.σ y.1).length) =
      ∑ y ∈ starts p, (orbitList p.σ y).length :=
    Finset.sum_coe_sort (starts p) fun y ↦ (orbitList p.σ y).length
  rw [hsum] at hcard
  rw [List.length_flatten, lyndonFactors, List.map_map]
  have hlen : ((sortedStarts p).map (List.length ∘ cycleWord p)).sum =
      ∑ y ∈ starts p, (orbitList p.σ y).length := by
    have hperm := (sortedStarts_perm p).map (fun y ↦ (orbitList p.σ y).length)
    have hcongr : (sortedStarts p).map (List.length ∘ cycleWord p) =
        (sortedStarts p).map fun y ↦ (orbitList p.σ y).length := by
      refine List.map_congr_left fun y _ ↦ cycleWord_length_eq p y
    rw [hcongr, hperm.sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  exact hlen.trans hcard

/-- The flattened `lyndonFactors p` word permutes `(List.finRange n).map (barredLetter p)`. -/
theorem lyndonFactors_flatten_perm {n M : ℕ} (p : PermWordPair n M) :
    (lyndonFactors p).flatten ~ (List.finRange n).map (barredLetter p) := by
  let flatOrbits := ((sortedStarts p).map (orbitList p.σ)).flatten
  have hflat_eq : (lyndonFactors p).flatten = flatOrbits.map (barredLetter p) := by
    simp only [lyndonFactors, flatOrbits, List.map_flatten, List.map_map]
    rfl
  rw [hflat_eq]
  refine List.Perm.map _ ?_
  have hpw : ((sortedStarts p).map (orbitList p.σ)).Pairwise List.Disjoint := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {y₁ y₂} hy₁ hy₂ hne ↦ ?_) (nodup_sortedStarts p)
    rw [List.disjoint_left]
    intro x hx₁ hx₂
    have hly₁ : (cycleWord p y₁).IsLyndon :=
      (mem_starts_iff p y₁).mp ((mem_sortedStarts p).mp hy₁)
    have hly₂ : (cycleWord p y₂).IsLyndon :=
      (mem_starts_iff p y₂).mp ((mem_sortedStarts p).mp hy₂)
    have hcy₁ : p.σ.SameCycle x y₁ := ((mem_orbitList_iff p.σ).mp hx₁).symm
    have hcy₂ : p.σ.SameCycle x y₂ := ((mem_orbitList_iff p.σ).mp hx₂).symm
    obtain ⟨_, _, huniq⟩ := existsUnique_lyndonStart_of_orbit p x
    exact hne ((huniq y₁ ⟨hcy₁, hly₁⟩).trans (huniq y₂ ⟨hcy₂, hly₂⟩).symm)
  have hnodup : flatOrbits.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, hpw⟩
    intro l hl
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hl
    exact nodup_orbitList p.σ y
  refine List.perm_of_nodup_nodup_toFinset_eq hnodup (List.nodup_finRange n) ?_
  ext x
  simp only [List.mem_toFinset, List.mem_finRange, iff_true, flatOrbits, List.mem_flatten,
    List.mem_map]
  obtain ⟨y, ⟨hcy, hly⟩, _⟩ := existsUnique_lyndonStart_of_orbit p x
  have hy_mem : y ∈ sortedStarts p := (mem_sortedStarts p).mpr ((mem_starts_iff p y).mpr hly)
  exact ⟨orbitList p.σ y, ⟨y, hy_mem, rfl⟩, (mem_orbitList_iff p.σ).mpr hcy.symm⟩

private lemma lyndonFactorization_lyndonFactors_flatten {n M : ℕ} (p : PermWordPair n M) :
    (lyndonFactors p).flatten.lyndonFactorization = lyndonFactors p := by
  symm
  rw [List.lyndonFactorization_eq_iff, List.isLyndonFactorization_iff]
  refine ⟨fun l hl ↦ ?_, lyndonFactors_isChain p, rfl⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
  exact (mem_starts_iff p y).mp ((mem_sortedStarts p).mp hy)

/-- Forward Barred-Lyndon map sending a permutation–word pair `p : PermWordPair n M` to the
concatenation `(lyndonFactors p).flatten` in `AdmBarredWords n M`. -/
def forwardAdmWord {n M : ℕ} (p : PermWordPair n M) : AdmBarredWords n M :=
  ⟨(lyndonFactors p).flatten, lyndonFactors_flatten_length p, fun l hl ↦ by
    rw [lyndonFactorization_lyndonFactors_flatten] at hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    exact cycleWord_isAdmissibleLyndon p ((mem_starts_iff p y).mp ((mem_sortedStarts p).mp hy))⟩

/-- Underlying list of `forwardAdmWord p`. -/
@[simp, grind =] theorem forwardAdmWord_val {n M : ℕ} (p : PermWordPair n M) :
    (forwardAdmWord p).1 = (lyndonFactors p).flatten := by rfl

/-- The Chen–Fox–Lyndon factorization of `(forwardAdmWord p).1` is `lyndonFactors p`. -/
theorem lyndonFactorization_forwardAdmWord {n M : ℕ} (p : PermWordPair n M) :
    (forwardAdmWord p).1.lyndonFactorization = lyndonFactors p :=
  lyndonFactorization_lyndonFactors_flatten p

/-- The number of barred letters in `(forwardAdmWord p).1` equals `p.σ.excedanceCount`. -/
theorem forwardAdmWord_countP_barred {n M : ℕ} (p : PermWordPair n M) :
    ((forwardAdmWord p).1.countP fun c ↦ !c.unbarred) = p.σ.excedanceCount := by
  rw [forwardAdmWord_val, (lyndonFactors_flatten_perm p).countP_eq (fun c ↦ !c.unbarred),
    List.countP_map]
  have hcomp : ((fun c : BarredLetter M ↦ !c.unbarred) ∘ barredLetter p) =
      fun i : Fin n ↦ decide (p.σ.IsExcedanceAt i) := by
    ext i
    simp [barredLetter_unbarred]
  rw [hcomp, ← (List.nodup_finRange n).card_eq_countP, excedanceCount_def, excedanceSet_def]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hfin]

/-- The underlying `Fin M`-values of `(forwardAdmWord p).1` form a permutation of
`(List.finRange n).map p.word`. -/
theorem forwardAdmWord_map_val_perm {n M : ℕ} (p : PermWordPair n M) :
    (forwardAdmWord p).1.map BarredLetter.val ~ (List.finRange n).map p.word := by
  rw [forwardAdmWord_val]
  have hperm := (lyndonFactors_flatten_perm p).map BarredLetter.val
  simpa only [List.map_map, Function.comp_def, barredLetter_val] using hperm

private lemma lt_imp_periodicPrefix_lex {n M : ℕ} (p : PermWordPair n M) {a b : Fin n}
    (y_a y_b : starts p) (ha : p.σ.SameCycle y_a.1 a) (hb : p.σ.SameCycle y_b.1 b)
    (hab : a < b) :
    toLex ((cycleWord p a).periodicPrefix (2 * n + 1), (sortedStarts p).idxOf y_a.1) <
      toLex ((cycleWord p b).periodicPrefix (2 * n + 1), (sortedStarts p).idxOf y_b.1) := by
  let m := 2 * n + 1
  have hlen_a : ((cycleWord p a).periodicPrefix m).length = m :=
    List.length_periodicPrefix (cycleWord_ne_nil p a) m
  have hlen_b : ((cycleWord p b).periodicPrefix m).length = m :=
    List.length_periodicPrefix (cycleWord_ne_nil p b) m
  have hlen_eq : ((cycleWord p a).periodicPrefix m).length =
      ((cycleWord p b).periodicPrefix m).length := hlen_a.trans hlen_b.symm
  rw [Prod.Lex.toLex_lt_toLex]
  rcases infWord_mono_step p hab m with ⟨s, hs, hlt_s⟩ | ⟨heq_m, _⟩
  · left
    have hs_min : ∃ s < m, barredLetter p ((p.σ ^ s) a) ≠ barredLetter p ((p.σ ^ s) b) :=
      ⟨s, hs, ne_of_lt hlt_s⟩
    let s₀ := Nat.find hs_min
    have hs₀_spec := Nat.find_spec hs_min
    have hs₀_lt : s₀ < m := hs₀_spec.1
    have hlt_s₀ : barredLetter p ((p.σ ^ s₀) a) < barredLetter p ((p.σ ^ s₀) b) := by
      rcases infWord_mono_step p hab (s₀ + 1) with ⟨t, ht, hlt_t⟩ | ⟨heq_t, _⟩
      · by_cases hts : t < s₀
        · exact absurd ⟨by omega, ne_of_lt hlt_t⟩ (Nat.find_min hs_min hts)
        · obtain rfl : t = s₀ := by omega
          exact hlt_t
      · exact absurd (heq_t s₀ (Nat.lt_succ_self s₀)) hs₀_spec.2
    refine list_lt_of_getElem_lt hlen_eq (hlen_a ▸ hs₀_lt) (hlen_b ▸ hs₀_lt) ?_ ?_
    · intro i hi hi₁ hi₂
      rw [List.getElem_periodicPrefix (cycleWord_ne_nil p a) hi₁,
        List.getElem_periodicPrefix (cycleWord_ne_nil p b) hi₂,
        periodicWord_cycleWord, periodicWord_cycleWord]
      by_contra hi_ne
      exact Nat.find_min hs_min hi ⟨by omega, hi_ne⟩
    · rw [List.getElem_periodicPrefix (cycleWord_ne_nil p a) (hlen_a ▸ hs₀_lt),
        List.getElem_periodicPrefix (cycleWord_ne_nil p b) (hlen_b ▸ hs₀_lt),
        periodicWord_cycleWord, periodicWord_cycleWord]
      exact hlt_s₀
  · right
    have hpref_eq : (cycleWord p a).periodicPrefix m = (cycleWord p b).periodicPrefix m := by
      refine List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_periodicPrefix (cycleWord_ne_nil p a) hi₁,
        List.getElem_periodicPrefix (cycleWord_ne_nil p b) hi₂,
        periodicWord_cycleWord, periodicWord_cycleWord]
      exact heq_m i (by omega)
    refine ⟨hpref_eq, ?_⟩
    have hm_bound : (cycleWord p a).length + (cycleWord p b).length -
        Nat.gcd (cycleWord p a).length (cycleWord p b).length ≤ m := by
      have hla := cycleWord_length_le p a
      have hlb := cycleWord_length_le p b
      omega
    have hcw : cycleWord p a = cycleWord p b :=
      List.eq_of_periodicPrefix_eq (cycleWord_isPrimitive p a) (cycleWord_isPrimitive p b)
        hm_bound hpref_eq
    obtain ⟨ja, hja, hget_a⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr ha)
    rw [getElem_orbitList p.σ y_a.1 hja] at hget_a
    obtain ⟨jb, hjb, hget_b⟩ := List.getElem_of_mem ((mem_orbitList_iff p.σ).mpr hb)
    rw [getElem_orbitList p.σ y_b.1 hjb] at hget_b
    have hly_a : (cycleWord p y_a.1).IsLyndon := (mem_starts_iff p y_a.1).mp y_a.2
    have hly_b : (cycleWord p y_b.1).IsLyndon := (mem_starts_iff p y_b.1).mp y_b.2
    have hrot_a : cycleWord p y_a.1 ~r cycleWord p a :=
      ⟨ja, by rw [← cycleWord_pow_apply_eq_rotate, hget_a]⟩
    have hrot_b : cycleWord p y_b.1 ~r cycleWord p b :=
      ⟨jb, by rw [← cycleWord_pow_apply_eq_rotate, hget_b]⟩
    have hy_cw : cycleWord p y_a.1 = cycleWord p y_b.1 :=
      eq_of_isLyndon_isRotated hly_a hly_b (hrot_a.trans (hcw ▸ hrot_b.symm))
    have hrot_eq : (cycleWord p y_a.1).rotate ja = (cycleWord p y_a.1).rotate jb := by
      calc (cycleWord p y_a.1).rotate ja = cycleWord p a := by
            rw [← cycleWord_pow_apply_eq_rotate, hget_a]
        _ = cycleWord p b := hcw
        _ = (cycleWord p y_b.1).rotate jb := by rw [← cycleWord_pow_apply_eq_rotate, hget_b]
        _ = (cycleWord p y_a.1).rotate jb := by rw [hy_cw]
    have hja_len : ja < (cycleWord p y_a.1).length := by rwa [cycleWord_length_eq]
    have hjb_len : jb < (cycleWord p y_a.1).length := by
      rw [hy_cw, cycleWord_length_eq]; exact hjb
    obtain rfl : ja = jb :=
      rotate_inj_of_isPrimitive (cycleWord_isPrimitive p y_a.1) hja_len hjb_len hrot_eq
    have hy_lt : y_a.1 < y_b.1 := by
      rcases lt_trichotomy y_a.1 y_b.1 with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hab_eq : a = b := by rw [← hget_a, ← hget_b, heq]
        exact hab.ne hab_eq
      · exfalso
        have heq_inf : ∀ s : ℕ,
            barredLetter p ((p.σ ^ s) y_b.1) = barredLetter p ((p.σ ^ s) y_a.1) := by
          intro s
          rw [← periodicWord_cycleWord p y_b.1 s, ← periodicWord_cycleWord p y_a.1 s]
          simp only [hy_cw]
        rcases infWord_mono_step p hgt ja with ⟨s, _, hlt_s⟩ | ⟨_, hba⟩
        · exact absurd (heq_inf s) (ne_of_lt hlt_s)
        · rw [hget_b, hget_a] at hba
          exact lt_asymm hab hba
    have hmem_a : y_a.1 ∈ sortedStarts p := (mem_sortedStarts p).mpr y_a.2
    have hmem_b : y_b.1 ∈ sortedStarts p := (mem_sortedStarts p).mpr y_b.2
    have hia : (sortedStarts p).idxOf y_a.1 < (sortedStarts p).length :=
      List.idxOf_lt_length_iff.mpr hmem_a
    have hib : (sortedStarts p).idxOf y_b.1 < (sortedStarts p).length :=
      List.idxOf_lt_length_iff.mpr hmem_b
    rcases lt_trichotomy ((sortedStarts p).idxOf y_a.1) ((sortedStarts p).idxOf y_b.1) with
        hilt | hieq | higt
    · exact hilt
    · exfalso
      have h1 : (sortedStarts p)[(sortedStarts p).idxOf y_a.1]? = some y_a.1 := by
        rw [List.getElem?_eq_getElem hia, List.getElem_idxOf]
      have h2 : (sortedStarts p)[(sortedStarts p).idxOf y_b.1]? = some y_b.1 := by
        rw [List.getElem?_eq_getElem hib, List.getElem_idxOf]
      rw [hieq, h2] at h1
      exact hy_lt.ne (Option.some.inj h1).symm
    · exfalso
      let fi_b : Fin (lyndonFactors p).length := ⟨(sortedStarts p).idxOf y_b.1, by
        simpa [lyndonFactors] using hib⟩
      let fi_a : Fin (lyndonFactors p).length := ⟨(sortedStarts p).idxOf y_a.1, by
        simpa [lyndonFactors] using hia⟩
      have hfi : fi_b < fi_a := higt
      have hget_b' : (sortedStarts p)[fi_b.val]'(by simpa [lyndonFactors] using fi_b.isLt) =
          y_b.1 := List.getElem_idxOf hib
      have hget_a' : (sortedStarts p)[fi_a.val]'(by simpa [lyndonFactors] using fi_a.isLt) =
          y_a.1 := List.getElem_idxOf hia
      have heq_fac : (lyndonFactors p)[fi_b] = (lyndonFactors p)[fi_a] := by
        change (List.map (cycleWord p) (sortedStarts p))[fi_b.val] =
          (List.map (cycleWord p) (sortedStarts p))[fi_a.val]
        rw [List.getElem_map, List.getElem_map, hget_b', hget_a']
        exact hy_cw.symm
      have htb := lyndonFactors_tieBreak p hfi heq_fac
      change (sortedStarts p)[fi_b.val]'(by simpa [lyndonFactors] using fi_b.isLt) <
        (sortedStarts p)[fi_a.val]'(by simpa [lyndonFactors] using fi_a.isLt) at htb
      rw [hget_b', hget_a'] at htb
      exact lt_asymm hy_lt htb

/-- Lexicographic order on `Fin n` is equivalent to lexicographic order on
`((cycleWord p ·).periodicPrefix (2 * n + 1), (sortedStarts p).idxOf y.1)`. -/
theorem lt_iff_periodicPrefix_lex {n M : ℕ} (p : PermWordPair n M) {a b : Fin n}
    (y_a y_b : starts p) (ha : p.σ.SameCycle y_a.1 a) (hb : p.σ.SameCycle y_b.1 b) :
    a < b ↔
      toLex ((cycleWord p a).periodicPrefix (2 * n + 1), (sortedStarts p).idxOf y_a.1) <
        toLex ((cycleWord p b).periodicPrefix (2 * n + 1), (sortedStarts p).idxOf y_b.1) := by
  constructor
  · exact lt_imp_periodicPrefix_lex p y_a y_b ha hb
  · intro hlex
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exfalso
      obtain ⟨_, _, huniq⟩ := existsUnique_lyndonStart_of_orbit p a
      have hya : y_a.1 = y_b.1 :=
        (huniq y_a.1 ⟨ha.symm, (mem_starts_iff p y_a.1).mp y_a.2⟩).trans
          (huniq y_b.1 ⟨hb.symm, (mem_starts_iff p y_b.1).mp y_b.2⟩).symm
      rw [hya] at hlex
      exact lt_irrefl _ hlex
    · exact absurd (lt_imp_periodicPrefix_lex p y_b y_a hb ha hba) (lt_asymm hlex)

end ForwardMap

end Equiv.Perm
