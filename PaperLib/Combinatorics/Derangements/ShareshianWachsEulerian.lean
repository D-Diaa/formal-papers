module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.Derangements.ShareshianWachsRecurrence
public import PaperLib.Combinatorics.Enumerative.QExponential

import Mathlib.Data.ZMod.Basic

/-!
# Shareshian--Wachs $(q, t)$-Eulerian Polynomials and $q$-Exponential Generating Functions

This module develops the Shareshian--Wachs $(q, t)$-Eulerian polynomials on the symmetric
group `Equiv.Perm (Fin n)` via the joint distribution of the strict excedance count
$\mathrm{exc}(\sigma)$ and the shifted major index $\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)$,
proves the Shareshian--Wachs recurrence under standard Lean axioms (from
`PaperLib.Combinatorics.Derangements.ShareshianWachsRecurrence`), and deduces the associated
$q$-exponential generating function identities together with sharpness counterexamples.

## Main declarations

* `Equiv.Perm.excedanceCount_le_majorIndex`: the sharp inequality
  $\mathrm{exc}(\sigma) \le \mathrm{maj}(\sigma)$ for every $\sigma \in \mathfrak{S}_n$, proved
  under standard Lean axioms.
* `Equiv.Perm.qEulerianPoly`: the Shareshian--Wachs $(q, t)$-Eulerian polynomial
  $A_n(q, t) = \sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}
  t^{\mathrm{exc}(\sigma)}$, with low-degree evaluations (`qEulerianPoly_zero`,
  `qEulerianPoly_one`, `qEulerianPoly_two`, `qEulerianPoly_three`), ring-homomorphism equivariance
  (`map_qEulerianPoly`), specializations at $q = 1$ (`qEulerianPoly_one_left`,
  `qEulerianPoly_one_left_eq_eulerianPoly`, `qEulerianPoly_one_left_eq_sum_eulerianNumber`) and
  $t = 0$ (`qEulerianPoly_zero_right`), and a direct verification of the Shareshian--Wachs
  recurrence for $n \le 3$ (`qEulerianPoly_rec_le_three`).
* `Equiv.Perm.not_qEulerianPoly_rec_without_sub_excedance`: unconditional sharpness witness at
  $n = 2$, $q = 2$, $t = 1$ showing that omitting the shift $-\mathrm{exc}(\sigma)$ violates the
  Shareshian--Wachs recurrence.
* `Equiv.Perm.shareshianWachs_qEulerianPoly_rec`: theorem proving the Shareshian--Wachs recurrence
  for $A_n(q, t)$ under standard Lean axioms via `shareshianWachs_qEulerianPoly_rec_aux`
  (J. Shareshian and M. L. Wachs, *Electron. Res. Announc. Amer. Math. Soc.* 13 (2007), 33--45,
  Theorem 1.2; *Adv. Math.* 225(6) (2010), 2921--2971, Theorem 4.2; *Adv. Math.* 295 (2016),
  497--551).
* `Equiv.Perm.qEgf_qEulerianPoly_mul_eq`, `Equiv.Perm.qEgf_qEulerianPoly_one_rec`,
  `Equiv.Perm.qEgf_qEulerianPoly_one_mul_eq`, `Equiv.Perm.qEgf_qEulerianPoly_one_eq_invOfUnit`:
  $q$-exponential generating function identities for $A_n(q, t)$ and $A_n(q, 1)$ proved under
  standard Lean axioms.
* `Equiv.Perm.not_qEgf_qEulerianPoly_of_not_isUnit`: unconditional sharpness witness over
  $\mathbb{Z}/3\mathbb{Z}$ at $q = 1$, $t = 2$ showing that the generating function identity fails
  when positive $q$-integers fail to be units.
-/

public section

namespace Equiv.Perm

/-! ### 1. Inequality Between Excedance Count and Major Index -/

private lemma apply_le_of_forall_ge_not_mem_descentSet {n : ℕ} (σ : Perm (Fin n)) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - (i : ℕ) ≤ k →
      (∀ j : Fin n, i ≤ j → j ∉ σ.descentSet) → σ i ≤ i := by
  intro k
  induction k with
  | zero =>
    intro i hk _
    have hi : (i : ℕ) + 1 = n := by omega
    exact Fin.le_def.mpr (by have := (σ i).isLt; omega)
  | succ m ih =>
    intro i hk hno
    by_cases hlast : (i : ℕ) + 1 = n
    · exact Fin.le_def.mpr (by have := (σ i).isLt; omega)
    · have hlt : (i : ℕ) + 1 < n := by omega
      let i' : Fin n := ⟨(i : ℕ) + 1, hlt⟩
      have hle' : n - 1 - (i' : ℕ) ≤ m := by simp [i']; omega
      have hno' : ∀ j : Fin n, i' ≤ j → j ∉ σ.descentSet := by
        intro j hij
        exact hno j (le_trans (Fin.le_def.mpr (Nat.le_succ _)) hij)
      have hih : σ i' ≤ i' := ih i' hle' hno'
      have hnotdesc : i ∉ σ.descentSet := hno i le_rfl
      rw [mem_descentSet_iff, isDescentAt_iff] at hnotdesc
      have hle_val : σ i ≤ σ i' := by
        by_contra hgt
        rw [not_le] at hgt
        exact hnotdesc ⟨hlt, hgt⟩
      have hne_val : σ i ≠ σ i' := by
        intro heq
        have hidx : i = i' := σ.injective heq
        have hval := congrArg Fin.val hidx
        simp [i'] at hval
      have hlt_val : σ i < σ i' := lt_of_le_of_ne hle_val hne_val
      have hlt_i' : σ i < i' := lt_of_lt_of_le hlt_val hih
      exact Fin.le_def.mpr (by have : (σ i : ℕ) < (i' : ℕ) := hlt_i'; simp [i'] at this; omega)

/-- For every permutation $\sigma \in \mathfrak{S}_n$, the strict excedance count never exceeds
the major index: $\mathrm{exc}(\sigma) \le \mathrm{maj}(\sigma)$. -/
theorem excedanceCount_le_majorIndex {n : ℕ} (σ : Perm (Fin n)) :
    σ.excedanceCount ≤ σ.majorIndex := by
  have hexists : ∀ i ∈ σ.excedanceSet, ∃ j ∈ σ.descentSet, i ≤ j := by
    intro i hi
    rw [mem_excedanceSet_iff] at hi
    by_contra hnone
    push Not at hnone
    have hle : σ i ≤ i :=
      apply_le_of_forall_ge_not_mem_descentSet σ (n - 1 - (i : ℕ)) i le_rfl
        fun j hij hj ↦ not_le_of_gt (hnone j hj) hij
    exact not_lt_of_ge hle hi
  rcases σ.descentSet.eq_empty_or_nonempty with hemp | hne
  · have hexc : σ.excedanceSet = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨j, hj, _⟩ := hexists i hi
      rw [hemp] at hj
      exact Finset.notMem_empty j hj
    rw [excedanceCount_def, hexc, Finset.card_empty]
    exact Nat.zero_le _
  · let m : Fin n := σ.descentSet.max' hne
    have hm_mem : m ∈ σ.descentSet := Finset.max'_mem σ.descentSet hne
    have hsub : σ.excedanceSet.map Fin.valEmbedding ⊆ Finset.range ((m : ℕ) + 1) := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, hij⟩ := hexists i hi
      have hjm : j ≤ m := Finset.le_max' σ.descentSet j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hij hjm))
    calc
      σ.excedanceCount = σ.excedanceSet.card := excedanceCount_def σ
      _ = (σ.excedanceSet.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ (Finset.range ((m : ℕ) + 1)).card := Finset.card_le_card hsub
      _ = (m : ℕ) + 1 := Finset.card_range _
      _ ≤ ∑ j ∈ σ.descentSet, ((j : ℕ) + 1) :=
        Finset.single_le_sum (fun (j : Fin n) _ ↦ Nat.zero_le ((j : ℕ) + 1)) hm_mem
      _ = σ.majorIndex := (majorIndex_def σ).symm

/-! ### 2. The Shareshian--Wachs $(q, t)$-Eulerian Polynomial and Basic API -/

/-- The Shareshian--Wachs $(q, t)$-Eulerian polynomial
$A_n(q, t) = \sum_{\sigma \in \mathfrak{S}_n}
q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)} t^{\mathrm{exc}(\sigma)}$
over any commutative semiring `R`. -/
def qEulerianPoly {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) : R :=
  ∑ σ : Perm (Fin n), q ^ (σ.majorIndex - σ.excedanceCount) * t ^ σ.excedanceCount

/-- Explicit summation formula for `Equiv.Perm.qEulerianPoly`. -/
@[simp] theorem qEulerianPoly_def {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    qEulerianPoly q t n =
      ∑ σ : Perm (Fin n), q ^ (σ.majorIndex - σ.excedanceCount) * t ^ σ.excedanceCount := by
  unfold qEulerianPoly; rfl

/-- Evaluation at `n = 0`: `qEulerianPoly q t 0 = 1`. -/
theorem qEulerianPoly_zero {R : Type*} [CommSemiring R] (q t : R) :
    qEulerianPoly q t 0 = 1 := by
  simp [Finset.univ_unique]

/-- Evaluation at `n = 1`: `qEulerianPoly q t 1 = 1`. -/
theorem qEulerianPoly_one {R : Type*} [CommSemiring R] (q t : R) :
    qEulerianPoly q t 1 = 1 := by
  simp [Finset.univ_unique]

/-- Evaluation at `n = 2`: `qEulerianPoly q t 2 = 1 + t`. -/
theorem qEulerianPoly_two {R : Type*} [CommSemiring R] (q t : R) :
    qEulerianPoly q t 2 = 1 + t := by
  rw [qEulerianPoly_def, ← decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [Fintype.sum_unique]
  have h01 : (decomposeFin.symm ((0 : Fin 2), (default : Perm (Fin 1)))).majorIndex -
      (decomposeFin.symm ((0 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 0 ∧
      (decomposeFin.symm ((0 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 0 ∧
      (decomposeFin.symm ((1 : Fin 2), (default : Perm (Fin 1)))).majorIndex -
        (decomposeFin.symm ((1 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 0 ∧
      (decomposeFin.symm ((1 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 1 := by
    decide
  rcases h01 with ⟨hm0, he0, hm1, he1⟩
  rw [hm0, he0, hm1, he1]
  ring

/-- Evaluation at `n = 3`: `qEulerianPoly q t 3 = 1 + (2 + q + q ^ 2) * t + t ^ 2`. -/
theorem qEulerianPoly_three {R : Type*} [CommSemiring R] (q t : R) :
    qEulerianPoly q t 3 = 1 + (2 + q + q ^ 2) * t + t ^ 2 := by
  rw [qEulerianPoly_def, ← decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp_rw [← decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_unique]
  have hm :
      ((decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 0) ∧
      ((decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 1) ∧
      ((decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 0) ∧
      ((decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 0) ∧
      ((decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 2) ∧
      ((decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).majorIndex -
        (decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 0) := by
    decide
  have he :
      ((decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 0) ∧
      ((decomposeFin.symm ((0 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 1) ∧
      ((decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 1) ∧
      ((decomposeFin.symm ((1 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 2) ∧
      ((decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((0 : Fin 2), default))).excedanceCount
        = 1) ∧
      ((decomposeFin.symm ((2 : Fin 3), decomposeFin.symm ((1 : Fin 2), default))).excedanceCount
        = 1) := by
    decide
  rcases hm with ⟨hm00, hm01, hm10, hm11, hm20, hm21⟩
  rcases he with ⟨he00, he01, he10, he11, he20, he21⟩
  rw [hm00, he00, hm01, he01, hm10, he10, hm11, he11, hm20, he20, hm21, he21]
  ring

/-- Every semiring homomorphism commutes with `Equiv.Perm.qEulerianPoly`. -/
theorem map_qEulerianPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q t : R) (n : ℕ) :
    f (qEulerianPoly q t n) = qEulerianPoly (f q) (f t) n := by
  simp

/-- Specialization at `q = 1`:
`qEulerianPoly (1 : R) t n = ∑ σ : Perm (Fin n), t ^ σ.excedanceCount`. -/
theorem qEulerianPoly_one_left {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    qEulerianPoly (1 : R) t n = ∑ σ : Perm (Fin n), t ^ σ.excedanceCount := by
  simp

/-- Specialization at `q = 1` expressed via the homogeneous Eulerian polynomial
`eulerianPoly t 1 n`. -/
theorem qEulerianPoly_one_left_eq_eulerianPoly {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    qEulerianPoly (1 : R) t n = eulerianPoly t 1 n := by
  rw [qEulerianPoly_one_left]
  simpa using sum_perm_excedanceCount_eq_eulerianPoly t (1 : R) n

/-- For `1 ≤ n`, `qEulerianPoly (1 : R) t n` expands via the Eulerian numbers
`n.eulerianNumber k`. -/
theorem qEulerianPoly_one_left_eq_sum_eulerianNumber {R : Type*} [CommSemiring R] (t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    qEulerianPoly (1 : R) t n = ∑ k ∈ Finset.range n, (n.eulerianNumber k : R) * t ^ k := by
  rw [qEulerianPoly_one_left_eq_eulerianPoly, eulerianPoly_eq_sum_eulerianNumber t 1 hn]
  simp

private lemma excedanceCount_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.excedanceCount = 0 ↔ σ = 1 := by
  constructor
  · intro hσ
    have hle : ∀ i : Fin n, σ i ≤ i := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      have hmem : i ∈ σ.excedanceSet := (mem_excedanceSet_iff σ i).mpr hlt
      rw [excedanceCount_def, Finset.card_eq_zero] at hσ
      rw [hσ] at hmem
      exact Finset.notMem_empty i hmem
    ext i
    induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
    | ind m hm =>
      rcases eq_or_lt_of_le (hle i) with heq | hlt
      · exact congrArg Fin.val heq
      · have hlt_m : ((σ i : Fin n) : ℕ) < m := hi ▸ hlt
        have hfix : (σ (σ i) : ℕ) = (σ i : ℕ) := hm (σ i : ℕ) hlt_m (σ i) rfl
        have hinj : σ (σ i) = σ i := Fin.ext hfix
        exact absurd (σ.injective hinj) hlt.ne
  · rintro rfl
    exact excedanceCount_one n

/-- Specialization at `t = 0`: `qEulerianPoly q (0 : R) n = 1` for all `n : ℕ`. -/
theorem qEulerianPoly_zero_right {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qEulerianPoly q (0 : R) n = 1 := by
  rw [qEulerianPoly_def, Finset.sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro σ _ hne
    have hpos : σ.excedanceCount ≠ 0 := fun h ↦ hne ((excedanceCount_eq_zero_iff σ).mp h)
    rw [zero_pow hpos, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (1 : Perm (Fin n))) hmem

/-- Direct verification of the Shareshian--Wachs recurrence for `n ≤ 3` under standard Lean
axioms. -/
theorem qEulerianPoly_rec_le_three {R : Type*} [CommSemiring R] (q t : R) {n : ℕ}
    (hn : n ≤ 3) :
    qEulerianPoly q t n =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t ^ r) *
          qEulerianPoly q t j := by
  rcases n with _ | _ | _ | _ | k
  · rw [qEulerianPoly_zero]; simp
  · rw [qEulerianPoly_one]; simp
  · have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [qEulerianPoly_two, Nat.add_sub_cancel, Finset.sum_range_one,
      QAnalogue.qBinom_zero_right, qEulerianPoly_zero, hIcc, Finset.sum_singleton]
    ring
  · have hIcc1 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hIcc2 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    have hq3 : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
      simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    rw [qEulerianPoly_three, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_one,
      QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, qEulerianPoly_zero,
      qEulerianPoly_one, hIcc1, hIcc2, Finset.sum_pair (by decide), Finset.sum_singleton, hq3]
    ring
  · omega

/-! ### 3. Sharpness Witness for the Shift `majorIndex - excedanceCount` -/

/-- Unconditional sharpness counterexample showing that replacing
`q ^ (σ.majorIndex - σ.excedanceCount)` by `q ^ σ.majorIndex` violates the Shareshian--Wachs
recurrence at `n = 2`, `q = 2`, `t = 1`. -/
theorem not_qEulerianPoly_rec_without_sub_excedance :
    (∑ σ : Perm (Fin 2), (2 : ℤ) ^ σ.majorIndex * (1 : ℤ) ^ σ.excedanceCount) ≠
      1 + ∑ j ∈ Finset.range (2 - 1),
        QAnalogue.qBinom (2 : ℤ) 2 j * (∑ r ∈ Finset.Icc 1 (2 - j - 1), (1 : ℤ) ^ r) *
          (∑ σ : Perm (Fin j), (2 : ℤ) ^ σ.majorIndex * (1 : ℤ) ^ σ.excedanceCount) := by
  rw [← decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range_one]
  simp only [Fintype.sum_unique]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [QAnalogue.qBinom_zero_right, hIcc, Finset.sum_singleton]
  have hvals :
      (decomposeFin.symm ((0 : Fin 2), (default : Perm (Fin 1)))).majorIndex = 0 ∧
      (decomposeFin.symm ((0 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 0 ∧
      (decomposeFin.symm ((1 : Fin 2), (default : Perm (Fin 1)))).majorIndex = 1 ∧
      (decomposeFin.symm ((1 : Fin 2), (default : Perm (Fin 1)))).excedanceCount = 1 ∧
      (default : Perm (Fin 0)).majorIndex = 0 ∧
      (default : Perm (Fin 0)).excedanceCount = 0 := by
    decide
  rcases hvals with ⟨hm0, he0, hm1, he1, hmz, hez⟩
  rw [hm0, he0, hm1, he1, hmz, hez]
  decide

/-! ### 4. Shareshian--Wachs Recurrence and $q$-EGF Corollaries -/

universe u

/-- **Shareshian--Wachs $(q, t)$-Eulerian Polynomial Recurrence**: for every commutative semiring
`R`, parameters `q t : R`, and `n : ℕ`,
$$A_n(q, t) = 1 + \sum_{j = 0}^{n - 2} \binom{n}{j}_q \Bigl(\sum_{r = 1}^{n - j - 1} t^r\Bigr)
A_j(q, t).$$

Citation: J. Shareshian and M. L. Wachs (2007), "$q$-Eulerian polynomials: excedance number and
major index", Electron. Res. Announc. Amer. Math. Soc. 13, 33--45, Theorem 1.2; J. Shareshian and
M. L. Wachs (2010), "Eulerian quasisymmetric functions", Adv. Math. 225(6), 2921--2971,
Theorem 4.2; J. Shareshian and M. L. Wachs (2016), "Chromatic quasisymmetric functions",
Adv. Math. 295, 497--551. -/
theorem shareshianWachs_qEulerianPoly_rec
    {R : Type u} [CommSemiring R] (q t : R) (n : ℕ) :
    qEulerianPoly q t n =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t ^ r) *
          qEulerianPoly q t j := by
  simpa only [qEulerianPoly_def] using shareshianWachs_qEulerianPoly_rec_aux q t n

private lemma one_sub_mul_sum_Icc_pow {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    (1 - t) * (∑ r ∈ Finset.Icc 1 k, t ^ r) = t - t ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih, pow_succ (t : R) (k + 1)]
    ring

/-- $q$-Exponential generating function identity for the Shareshian--Wachs $(q, t)$-Eulerian
polynomials when all positive $q$-integers are units:
$$(e_q(t X) - t e_q(X)) \cdot \mathrm{qEgf}_q(n \mapsto A_n(q, t)) = (1 - t) e_q(X).$$ -/
theorem qEgf_qEulerianPoly_mul_eq {R : Type u} [CommRing R] (q t : R)
    (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (QAnalogue.qInt q m)) :
    (PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q) *
        QAnalogue.qEgf q (qEulerianPoly q t) =
      PowerSeries.C (1 - t) * QAnalogue.qExp q := by
  have hL : PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q =
      QAnalogue.qEgf q (fun k ↦ t ^ k - t) := by
    ext k
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, QAnalogue.coeff_qExp,
      QAnalogue.coeff_qEgf, sub_mul]
  have hR : PowerSeries.C (1 - t) * QAnalogue.qExp q = QAnalogue.qEgf q (fun _ ↦ 1 - t) := by
    rw [QAnalogue.qExp_def, QAnalogue.C_mul_qEgf]
    simp only [mul_one]
  rw [hL, hR, mul_comm, QAnalogue.qEgf_mul_qEgf hq]
  congr 1
  funext n
  rw [Finset.sum_range_succ, QAnalogue.qBinom_self, one_mul, Nat.sub_self, pow_zero]
  have hrec := congrArg (fun x ↦ (1 - t) * x) (shareshianWachs_qEulerianPoly_rec q t n)
  rw [mul_add, mul_one, Finset.mul_sum] at hrec
  have hsum_eq :
      ∑ j ∈ Finset.range n, QAnalogue.qBinom q n j * qEulerianPoly q t j * (t ^ (n - j) - t) =
        -(∑ j ∈ Finset.range (n - 1),
          (1 - t) * (QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t ^ r) *
            qEulerianPoly q t j)) := by
    have hsplit :
        ∑ j ∈ Finset.range n, QAnalogue.qBinom q n j * qEulerianPoly q t j * (t ^ (n - j) - t) =
          ∑ j ∈ Finset.range (n - 1),
            QAnalogue.qBinom q n j * qEulerianPoly q t j * (t ^ (n - j) - t) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.add_sub_self_left, pow_one, sub_self,
          mul_zero, add_zero]
    rw [hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j + 1 < n := by
      rw [Finset.mem_range] at hj
      omega
    let d := n - j - 1
    have hsub : n - j = d + 1 := by omega
    have hterm :
        (1 - t) * (QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 d, t ^ r) *
          qEulerianPoly q t j) =
        QAnalogue.qBinom q n j * qEulerianPoly q t j *
          ((1 - t) * ∑ r ∈ Finset.Icc 1 d, t ^ r) := by ring
    change QAnalogue.qBinom q n j * qEulerianPoly q t j * (t ^ (n - j) - t) =
      -((1 - t) * (QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 d, t ^ r) *
        qEulerianPoly q t j))
    rw [hterm, one_sub_mul_sum_Icc_pow t d, hsub]
    ring
  rw [hsum_eq, mul_comm (qEulerianPoly q t n) (1 - t), hrec]
  ring

/-- Specialization of the Shareshian--Wachs recurrence at `t = 1`:
$$A_n(q, 1) = 1 + \sum_{j = 0}^{n - 2} \binom{n}{j}_q (n - j - 1) A_j(q, 1).$$ -/
theorem qEgf_qEulerianPoly_one_rec {R : Type u} [CommSemiring R]
    (q : R) (n : ℕ) :
    qEulerianPoly q (1 : R) n =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom q n j * ((n - j - 1 : ℕ) : R) * qEulerianPoly q (1 : R) j := by
  have h := shareshianWachs_qEulerianPoly_rec q (1 : R) n
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- $q$-Exponential generating function identity for $A_n(q, 1)$ when all positive $q$-integers
are units: $(e_q(X) - X e_q'(X)) \cdot \mathrm{qEgf}_q(n \mapsto A_n(q, 1)) = e_q(X)$. -/
theorem qEgf_qEulerianPoly_one_mul_eq {R : Type u} [CommRing R]
    (q : R) (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (QAnalogue.qInt q m)) :
    (QAnalogue.qExp q - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) *
        QAnalogue.qEgf q (qEulerianPoly q 1) =
      QAnalogue.qExp q := by
  have hL :
      QAnalogue.qExp q - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) =
        QAnalogue.qEgf q (fun k ↦ (1 - (k : R))) := by
    ext k
    rw [map_sub, QAnalogue.coeff_qExp, QAnalogue.coeff_qEgf, sub_mul, one_mul]
    cases k with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, QAnalogue.coeff_qExp,
        Nat.cast_succ]
      ring
  rw [hL, mul_comm, QAnalogue.qExp_def, QAnalogue.qEgf_mul_qEgf hq]
  congr 1
  funext n
  rw [Finset.sum_range_succ, QAnalogue.qBinom_self, one_mul, Nat.sub_self, Nat.cast_zero,
    sub_zero, mul_one]
  have hsum :
      ∑ j ∈ Finset.range n,
          QAnalogue.qBinom q n j * qEulerianPoly q 1 j * (1 - ((n - j : ℕ) : R)) =
        -(∑ j ∈ Finset.range (n - 1),
          QAnalogue.qBinom q n j * ((n - j - 1 : ℕ) : R) * qEulerianPoly q 1 j) := by
    have hsplit :
        ∑ j ∈ Finset.range n,
            QAnalogue.qBinom q n j * qEulerianPoly q 1 j * (1 - ((n - j : ℕ) : R)) =
          ∑ j ∈ Finset.range (n - 1),
            QAnalogue.qBinom q n j * qEulerianPoly q 1 j * (1 - ((n - j : ℕ) : R)) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.add_sub_self_left, Nat.cast_one,
          sub_self, mul_zero, add_zero]
    rw [hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j + 1 < n := by
      rw [Finset.mem_range] at hj
      omega
    let d := n - j - 1
    have hsub : n - j = d + 1 := by omega
    change QAnalogue.qBinom q n j * qEulerianPoly q 1 j * (1 - ((n - j : ℕ) : R)) =
      -(QAnalogue.qBinom q n j * (d : R) * qEulerianPoly q 1 j)
    rw [hsub, Nat.cast_succ]
    ring
  rw [hsum, qEgf_qEulerianPoly_one_rec q n]
  ring

/-- Multiplicative-inverse form of the $q$-EGF identity at `t = 1`:
$$\mathrm{qEgf}_q(n \mapsto A_n(q, 1)) = \bigl(1 - X e_q'(X) e_q(X)^{-1}\bigr)^{-1}.$$ -/
theorem qEgf_qEulerianPoly_one_eq_invOfUnit {R : Type u} [CommRing R]
    (q : R) (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (QAnalogue.qInt q m)) :
    QAnalogue.qEgf q (qEulerianPoly q 1) =
      PowerSeries.invOfUnit
        (1 - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
          PowerSeries.invOfUnit (QAnalogue.qExp q) 1) 1 := by
  let E : PowerSeries R := QAnalogue.qExp q
  let Einv : PowerSeries R := PowerSeries.invOfUnit E 1
  let D : PowerSeries R := 1 - PowerSeries.X * PowerSeries.derivative E * Einv
  have hE_cc : PowerSeries.constantCoeff E = (1 : Rˣ) := by
    rw [QAnalogue.constantCoeff_qExp]; rfl
  have hEinv : Einv * E = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit E 1 hE_cc
  have hD_cc : PowerSeries.constantCoeff D = (1 : Rˣ) := by
    simp [D]
  have hDinv : PowerSeries.invOfUnit D 1 * D = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit D 1 hD_cc
  have hDE : D * E = E - PowerSeries.X * PowerSeries.derivative E := by
    calc
      D * E = (1 - PowerSeries.X * PowerSeries.derivative E * Einv) * E := rfl
      _ = E - PowerSeries.X * PowerSeries.derivative E * (Einv * E) := by ring
      _ = E - PowerSeries.X * PowerSeries.derivative E := by rw [hEinv, mul_one]
  have hmul := qEgf_qEulerianPoly_one_mul_eq q hq
  change (E - PowerSeries.X * PowerSeries.derivative E) * QAnalogue.qEgf q (qEulerianPoly q 1) = E
    at hmul
  rw [← hDE] at hmul
  have h1 : Einv * (D * E * QAnalogue.qEgf q (qEulerianPoly q 1)) = Einv * E :=
    congrArg (Einv * ·) hmul
  have h2 : D * QAnalogue.qEgf q (qEulerianPoly q 1) = 1 := by
    calc
      D * QAnalogue.qEgf q (qEulerianPoly q 1)
        = D * (Einv * E) * QAnalogue.qEgf q (qEulerianPoly q 1) := by rw [hEinv, mul_one]
      _ = Einv * (D * E * QAnalogue.qEgf q (qEulerianPoly q 1)) := by ring
      _ = Einv * E := h1
      _ = 1 := hEinv
  calc
    QAnalogue.qEgf q (qEulerianPoly q 1)
      = (PowerSeries.invOfUnit D 1 * D) * QAnalogue.qEgf q (qEulerianPoly q 1) := by
        rw [hDinv, one_mul]
    _ = PowerSeries.invOfUnit D 1 * (D * QAnalogue.qEgf q (qEulerianPoly q 1)) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit D 1 := by rw [h2, mul_one]

/-! ### 5. Sharpness Witness for the Invertibility Hypothesis -/

/-- Unconditional sharpness counterexample showing that the invertibility hypothesis
`∀ m ≥ 1, IsUnit (QAnalogue.qInt q m)` in `qEgf_qEulerianPoly_mul_eq` cannot be omitted: over
`ZMod 3` at `q = 1`, `t = 2`, `[3]_1 = 0` is not a unit and the degree-3 coefficients differ
(`1 ≠ 0`). -/
theorem not_qEgf_qEulerianPoly_of_not_isUnit :
    ¬ ((PowerSeries.rescale (2 : ZMod 3) (QAnalogue.qExp (1 : ZMod 3)) -
          PowerSeries.C (2 : ZMod 3) * QAnalogue.qExp 1) *
          QAnalogue.qEgf (1 : ZMod 3) (qEulerianPoly 1 2) =
        PowerSeries.C (1 - (2 : ZMod 3)) * QAnalogue.qExp 1) := by
  intro heq
  have h3 := congrArg (PowerSeries.coeff 3) heq
  have hfac0 : QAnalogue.qFactorial (1 : ZMod 3) 0 = 1 := by decide
  have hfac1 : QAnalogue.qFactorial (1 : ZMod 3) 1 = 1 := by decide
  have hfac2 : QAnalogue.qFactorial (1 : ZMod 3) 2 = 2 := by decide
  have hfac3 : QAnalogue.qFactorial (1 : ZMod 3) 3 = 0 := by decide
  have hinv2 : Ring.inverse (2 : ZMod 3) = 2 := by
    have hu : IsUnit (2 : ZMod 3) := IsUnit.of_mul_eq_one 2 (by decide)
    exact hu.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ hu]; decide)
  have hp0 : qEulerianPoly (1 : ZMod 3) 2 0 = 1 := qEulerianPoly_zero 1 2
  have hp1 : qEulerianPoly (1 : ZMod 3) 2 1 = 1 := qEulerianPoly_one 1 2
  have hp2 : qEulerianPoly (1 : ZMod 3) 2 2 = 0 := by
    rw [qEulerianPoly_two]; decide
  have hp3 : qEulerianPoly (1 : ZMod 3) 2 3 = 1 := by
    rw [qEulerianPoly_three]; decide
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i
        (PowerSeries.rescale (2 : ZMod 3) (QAnalogue.qExp 1) -
          PowerSeries.C 2 * QAnalogue.qExp 1) *
        PowerSeries.coeff j (QAnalogue.qEgf (1 : ZMod 3) (qEulerianPoly 1 2))) 3,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    PowerSeries.coeff_C_mul] at h3
  simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, QAnalogue.coeff_qExp,
    QAnalogue.coeff_qEgf, hfac0, hfac1, hfac2, hfac3, Ring.inverse_one, Ring.inverse_zero, hinv2,
    hp0, hp1, hp2, hp3] at h3
  revert h3
  decide

end Equiv.Perm
