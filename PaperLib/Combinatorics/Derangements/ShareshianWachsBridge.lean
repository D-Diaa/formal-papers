module

public import PaperLib.Combinatorics.Derangements.BarredLyndonBijection
public import PaperLib.Combinatorics.Derangements.ShareshianWachsMatrix
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Shareshian--Wachs Generating-Function Bridge

Bridges `BarredLyndonBijection` and `ShareshianWachsMatrix` under standard Lean axioms.

## Main declarations

* `Equiv.Perm.barredLetterWeight`, `Equiv.Perm.barredWordWeight`, `Equiv.Perm.permWordPairSeries`
* `Equiv.Perm.admLyndonUpTo`, `Equiv.Perm.truncEulerProd`, `Equiv.Perm.lyndonLogDerivSeries`,
  `Equiv.Perm.X_mul_derivative_permWordPairSeries`
* `Equiv.Perm.IsCyclicAdmissible`, `Equiv.Perm.ValidCyclicWord`,
  `Equiv.Perm.admLyndonRotateEquivValidCyclicWord`
* `Equiv.Perm.det_one_sub_smul_swTransferMatrix_mul_permWordPairSeries`,
  `Equiv.Perm.one_sub_sum_Icc_mul_permWordPairSeries`
-/

public section

namespace Equiv.Perm

open scoped List

/-! ### 1. Barred Word Weights and the Permutation--Word Generating Series -/

section GeneratingSeries

/-- Bivariate weight of a barred letter `c`: `x c.val` if unbarred, `x c.val * t` if barred. -/
def barredLetterWeight {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R)
    (c : BarredLetter M) : R := x c.val * if c.unbarred then 1 else t

/-- Function-level defining identity for `barredLetterWeight`. -/
theorem barredLetterWeight_def {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R) :
    barredLetterWeight x t = fun c ↦ x c.val * if c.unbarred then 1 else t := by
  unfold barredLetterWeight; rfl

/-- Pointwise evaluation formula for `barredLetterWeight`. -/
@[simp] theorem barredLetterWeight_apply {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (c : BarredLetter M) : barredLetterWeight x t c =
      x c.val * if c.unbarred then 1 else t := by rw [barredLetterWeight_def]

/-- Multiplicative weight of a finite barred word `l : List (BarredLetter M)`. -/
def barredWordWeight {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R)
    (l : List (BarredLetter M)) : R := (l.map (barredLetterWeight x t)).prod

/-- Function-level defining identity for `barredWordWeight`. -/
theorem barredWordWeight_def {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R) :
    barredWordWeight x t = fun l ↦ (l.map (barredLetterWeight x t)).prod := by
  unfold barredWordWeight; rfl

/-- Pointwise evaluation formula for `barredWordWeight`. -/
theorem barredWordWeight_apply {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R)
    (l : List (BarredLetter M)) :
    barredWordWeight x t l = (l.map (barredLetterWeight x t)).prod := by rw [barredWordWeight_def]

@[simp] theorem barredWordWeight_nil {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) : barredWordWeight x t [] = 1 := by simp [barredWordWeight_apply]

@[simp] theorem barredWordWeight_cons {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (c : BarredLetter M) (l : List (BarredLetter M)) :
    barredWordWeight x t (c :: l) = barredLetterWeight x t c * barredWordWeight x t l := by
  simp [barredWordWeight_apply]

@[simp] theorem barredWordWeight_append {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (l₁ l₂ : List (BarredLetter M)) :
    barredWordWeight x t (l₁ ++ l₂) = barredWordWeight x t l₁ * barredWordWeight x t l₂ := by
  simp [barredWordWeight_apply]

@[simp] theorem barredWordWeight_rotate {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (l : List (BarredLetter M)) (r : ℕ) :
    barredWordWeight x t (l.rotate r) = barredWordWeight x t l := by
  rw [barredWordWeight_apply, barredWordWeight_apply]
  exact ((List.rotate_perm l r).map (barredLetterWeight x t)).prod_eq

@[simp] theorem barredWordWeight_wordPow {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (l : List (BarredLetter M)) (k : ℕ) :
    barredWordWeight x t (l.wordPow k) = barredWordWeight x t l ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.wordPow_succ, barredWordWeight_append, ih, pow_succ']

/-- Formal power series enumerating `(σ, word) : PermWordPair n M` weighted by
`t ^ σ.excedanceCount * ∏ i, x (word i)`. -/
noncomputable def permWordPairSeries {M : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin M → R) (t : R) : PowerSeries R := PowerSeries.mk fun n ↦
  ∑ p : PermWordPair n M, t ^ p.σ.excedanceCount * ∏ i : Fin n, x (p.word i)

/-- Defining formula for `permWordPairSeries`. -/
theorem permWordPairSeries_def {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R) :
    permWordPairSeries x t = PowerSeries.mk fun n ↦
      ∑ p : PermWordPair n M, t ^ p.σ.excedanceCount * ∏ i : Fin n, x (p.word i) := by
  unfold permWordPairSeries; rfl

/-- Coefficient formula for `permWordPairSeries`. -/
@[simp] theorem coeff_permWordPairSeries {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (n : ℕ) : PowerSeries.coeff n (permWordPairSeries x t) =
      ∑ p : PermWordPair n M, t ^ p.σ.excedanceCount * ∏ i : Fin n, x (p.word i) := by
  rw [permWordPairSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `permWordPairSeries x t` is `1`. -/
@[simp] theorem constantCoeff_permWordPairSeries {M : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin M → R) (t : R) : PowerSeries.constantCoeff (permWordPairSeries x t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permWordPairSeries]
  let p₀ : PermWordPair 0 M := ⟨1, Fin.elim0, isWeakDexWord_iff.mpr fun j ↦ j.elim0⟩
  rw [Fintype.sum_eq_single p₀ fun p hp ↦
    absurd (PermWordPair.ext (Subsingleton.elim _ _) (funext fun j ↦ Fin.elim0 j)) hp]; simp [p₀]

/-- `Fintype` instance on multisets of admissible barred Lyndon words of length `n`. -/
noncomputable instance instFintypeAdmLyndonMultiset (n M : ℕ) :
    Fintype { μ : Multiset (AdmLyndon M) // (μ.map (fun l ↦ l.1.length)).sum = n } :=
  Fintype.ofEquiv (AdmBarredWords n M) (admBarredWordsEquivMultiset n M)

/-- Multiset-factorization expansion of the `n`-th coefficient of `permWordPairSeries x t`. -/
theorem coeff_permWordPairSeries_eq_sum_multiset {M : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin M → R) (t : R) (n : ℕ) : PowerSeries.coeff n (permWordPairSeries x t) =
      ∑ μ : { μ : Multiset (AdmLyndon M) // (μ.map (fun l ↦ l.1.length)).sum = n },
        (μ.1.map fun l ↦ barredWordWeight x t l.1).prod := by
  rw [coeff_permWordPairSeries, sum_permWordPair_eq_sum_admBarredWords]
  refine (Fintype.sum_equiv (admBarredWordsEquivMultiset n M).symm _ _ fun μ ↦ ?_).symm
  simpa only [barredWordWeight_apply, barredLetterWeight_def] using
    (admBarredWordsEquivMultiset_symm_prod (barredLetterWeight x t) μ).symm

end GeneratingSeries

/-! ### 2. Finite-Truncation Euler Product and Logarithmic Derivative -/

section EulerProduct

private lemma admLyndon_length_pos {M : ℕ} (l : AdmLyndon M) : 0 < l.1.length :=
  List.length_pos_of_ne_nil ((isAdmissibleLyndon_iff.mp l.2).1).ne_nil

/-- The finite set of all admissible barred Lyndon words over `Fin M` of length at most `N`. -/
def admLyndonUpTo (M N : ℕ) : Finset (AdmLyndon M) :=
  ((Finset.range (N + 1)).biUnion (List.wordsOfLength (BarredLetter M))).subtype
    IsAdmissibleLyndon

/-- Defining formula for `admLyndonUpTo`. -/
theorem admLyndonUpTo_def (M N : ℕ) : admLyndonUpTo M N =
      ((Finset.range (N + 1)).biUnion (List.wordsOfLength (BarredLetter M))).subtype
        IsAdmissibleLyndon := by unfold admLyndonUpTo; rfl

/-- Membership characterization for `admLyndonUpTo`. -/
@[simp] theorem mem_admLyndonUpTo_iff {M N : ℕ} {l : AdmLyndon M} :
    l ∈ admLyndonUpTo M N ↔ l.1.length ≤ N := by
  rw [admLyndonUpTo_def, Finset.mem_subtype, Finset.mem_biUnion]
  exact ⟨fun ⟨_, hd, hl⟩ ↦ by
    rw [Finset.mem_range] at hd; rw [List.mem_wordsOfLength] at hl; omega,
    fun hle ↦ ⟨l.1.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      List.mem_wordsOfLength.mpr rfl⟩⟩

/-- Finite-truncation Euler product over admissible barred Lyndon words of length at most `N`. -/
noncomputable def truncEulerProd {M : ℕ} {R : Type*} [CommRing R] (x : Fin M → R) (t : R)
    (N : ℕ) : PowerSeries R := ∏ l ∈ admLyndonUpTo M N, PowerSeries.invOfUnit
  (1 - PowerSeries.C (barredWordWeight x t l.1) * PowerSeries.X ^ l.1.length) 1

/-- Defining product formula for `truncEulerProd`. -/
theorem truncEulerProd_def {M : ℕ} {R : Type*} [CommRing R] (x : Fin M → R) (t : R) (N : ℕ) :
    truncEulerProd x t N = ∏ l ∈ admLyndonUpTo M N, PowerSeries.invOfUnit
      (1 - PowerSeries.C (barredWordWeight x t l.1) * PowerSeries.X ^ l.1.length) 1 := by
  unfold truncEulerProd; rfl

private lemma coeff_X_pow_mul_geom_succ {R : Type*} [CommSemiring R] (r : R) {L : ℕ}
    (hL : 0 < L) (m : ℕ) : r * PowerSeries.coeff (m + 1)
      (PowerSeries.X ^ L * PowerSeries.mk fun d ↦ if L ∣ d then r ^ (d / L) else 0) =
      if L ∣ (m + 1) then r ^ ((m + 1) / L) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hLm : L ≤ m + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hLm h), PowerSeries.coeff_mk]
    by_cases hdiv : L ∣ (m + 1)
    · obtain ⟨c, hc⟩ := hdiv; rcases c with _ | c
      · simp only [Nat.mul_zero] at hc; omega
      · have hsub : m + 1 - L = L * c := by rw [hc, Nat.mul_succ, Nat.add_sub_cancel]
        have hq : (m + 1) / L = (m + 1 - L) / L + 1 := by
          conv_lhs => rw [hc, Nat.mul_div_cancel_left _ hL]
          conv_rhs => rw [hsub, Nat.mul_div_cancel_left _ hL]
        simp [show L ∣ m + 1 - L from ⟨c, hsub⟩, show L ∣ m + 1 from ⟨c + 1, hc⟩, hq, pow_succ']
    · simp [show ¬ L ∣ (m + 1 - L) from fun ⟨c, hc⟩ ↦
        hdiv ⟨c + 1, by rw [Nat.mul_succ, ← hc, Nat.sub_add_cancel hLm]⟩, hdiv]
  · simp [hLm, show ¬ L ∣ m + 1 from fun hdvd ↦ hLm (Nat.le_of_dvd (Nat.succ_pos m) hdvd)]

private lemma invOfUnit_one_sub_C_mul_X_pow_eq_mk {R : Type*} [CommRing R] (r : R) {L : ℕ}
    (hL : 0 < L) : PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X ^ L) 1 =
      PowerSeries.mk fun d ↦ if L ∣ d then r ^ (d / L) else 0 := by
  set p : PowerSeries R := 1 - PowerSeries.C r * PowerSeries.X ^ L
  set q : PowerSeries R := PowerSeries.mk fun d ↦ if L ∣ d then r ^ (d / L) else 0
  have hp1 : PowerSeries.constantCoeff p = ((1 : Rˣ) : R) := by simp [p, zero_pow hL.ne']
  have hpq : p * q = 1 := by
    ext d; cases d with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hp1]; simp [q]
    | succ m => rw [show p * q = q - PowerSeries.C r * (PowerSeries.X ^ L * q) by
          simp only [p]; ring, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        coeff_X_pow_mul_geom_succ r hL m, PowerSeries.coeff_mk, sub_self]
  rw [← mul_one (PowerSeries.invOfUnit p 1), ← hpq, ← mul_assoc,
    PowerSeries.invOfUnit_mul p 1 hp1, one_mul]

private lemma count_sum_nsmul_singleton {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → ℕ) (a : ι) :
    (∑ l ∈ S, g l • ({l} : Multiset ι)).count a = if a ∈ S then g a else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
      ih]; by_cases hax : a = x <;> simp [hax, hx]

private lemma sum_count_mul_of_mem_subset {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℕ) : ∀ s : Multiset ι, (∀ l ∈ s, l ∈ S) →
      (∑ l ∈ S, s.count l * f l) = (s.map f).sum := by
  intro s hs; induction s using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    rw [show (∑ l ∈ S, (a ::ₘ s).count l * f l) =
          (∑ l ∈ S, if l = a then f l else 0) + ∑ l ∈ S, s.count l * f l by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Multiset.count_cons, add_mul]; by_cases hla : l = a <;> simp [hla, add_comm],
      Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (hs a (Multiset.mem_cons_self a s))
        h), ih (fun l hl ↦ hs l (Multiset.mem_cons_of_mem hl)), Multiset.map_cons,
          Multiset.sum_cons]

private lemma prod_pow_count_of_mem_subset {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (S : Finset ι) (f : ι → R) : ∀ s : Multiset ι, (∀ l ∈ s, l ∈ S) →
      (∏ l ∈ S, f l ^ s.count l) = (s.map f).prod := by
  intro s hs; induction s using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    rw [show (∏ l ∈ S, f l ^ (a ::ₘ s).count l) =
          (∏ l ∈ S, if l = a then f l else 1) * ∏ l ∈ S, f l ^ s.count l by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [Multiset.count_cons, pow_add]; by_cases hla : l = a <;> simp [hla, mul_comm],
      Finset.prod_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (hs a (Multiset.mem_cons_self a s))
        h), ih (fun l hl ↦ hs l (Multiset.mem_cons_of_mem hl)), Multiset.map_cons,
      Multiset.prod_cons]

private lemma sum_finsuppAntidiag_eq_sum_multiset_of_subset
    {ι R : Type*} [DecidableEq ι] [CommSemiring R] (S : Finset ι) (len : ι → ℕ)
    (hlen : ∀ l ∈ S, 0 < len l) (w : ι → R) (n : ℕ)
    [Fintype { μ : Multiset ι // (μ.map len).sum = n }]
    (hsub : ∀ μ : { μ : Multiset ι // (μ.map len).sum = n }, ∀ l ∈ μ.1, l ∈ S) :
    (∑ k ∈ S.finsuppAntidiag n, ∏ l ∈ S, (if len l ∣ k l then w l ^ (k l / len l) else 0)) =
      ∑ μ : { μ : Multiset ι // (μ.map len).sum = n }, (μ.1.map w).prod := by
  have hfilt : (∑ k ∈ S.finsuppAntidiag n,
        ∏ l ∈ S, (if len l ∣ k l then w l ^ (k l / len l) else 0)) =
      ∑ k ∈ (S.finsuppAntidiag n).filter (fun k ↦ ∀ l ∈ S, len l ∣ k l),
        ∏ l ∈ S, w l ^ (k l / len l) := by
    rw [(Finset.sum_filter_of_ne (p := fun k ↦ ∀ l ∈ S, len l ∣ k l) fun k _ hne l hl ↦ by
      by_contra hndvd; exact hne (Finset.prod_eq_zero hl (by simp [hndvd]))).symm]
    exact Finset.sum_congr rfl fun k hk ↦ Finset.prod_congr rfl fun l hl ↦ by
      simp [(Finset.mem_filter.mp hk).2 l hl]
  rw [hfilt]
  let μOf : (ι →₀ ℕ) → Multiset ι := fun k ↦ ∑ l ∈ S, (k l / len l) • ({l} : Multiset ι)
  have hμOf_mem : ∀ k, ∀ l ∈ μOf k, l ∈ S := fun k l hl ↦ by
    rw [← Multiset.count_pos, count_sum_nsmul_singleton] at hl; by_contra hnot; simp [hnot] at hl
  refine Finset.sum_bij (fun k hk ↦ ⟨μOf k, by
      obtain ⟨hk_mem, hk_dvd⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_finsuppAntidiag] at hk_mem
      rw [← sum_count_mul_of_mem_subset S len (μOf k) (hμOf_mem k)]
      exact (Finset.sum_congr rfl fun l hl ↦ by
        rw [count_sum_nsmul_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hl h),
          Nat.div_mul_cancel (hk_dvd l hl)]).trans hk_mem.1⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨hk₁m, hk₁d⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨hk₂m, hk₂d⟩ := Finset.mem_filter.mp hk₂
    rw [Finset.mem_finsuppAntidiag] at hk₁m hk₂m; ext l; by_cases hl : l ∈ S
    · have hc := congrArg (· * len l) (congrArg (Multiset.count l) (congrArg Subtype.val heq))
      simpa [μOf, count_sum_nsmul_singleton, hl, Nat.div_mul_cancel (hk₁d l hl),
        Nat.div_mul_cancel (hk₂d l hl)] using hc
    · rw [Finsupp.notMem_support_iff.mp fun hs ↦ hl (hk₁m.2 hs),
        Finsupp.notMem_support_iff.mp fun hs ↦ hl (hk₂m.2 hs)]
  · intro μ _
    let k : ι →₀ ℕ := Finsupp.onFinset S (fun l ↦ μ.1.count l * len l) fun l hl ↦ by
      by_contra h
      exact hl (by rw [Multiset.count_eq_zero.mpr fun hm ↦ h (hsub μ l hm), zero_mul])
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr
        ⟨by simpa [k] using (sum_count_mul_of_mem_subset S _ μ.1 (hsub μ)).trans μ.2,
          Finsupp.support_onFinset_subset⟩,
      fun l _ ↦ ⟨μ.1.count l, mul_comm _ _⟩⟩, Subtype.ext <| Multiset.ext.mpr fun l ↦ ?_⟩
    change (μOf k).count l = μ.1.count l; rw [count_sum_nsmul_singleton]; split_ifs with hl
    · simp [k, Nat.mul_div_cancel _ (hlen l hl)]
    · exact (Multiset.count_eq_zero.mpr fun hm ↦ hl (hsub μ l hm)).symm
  · intro k _; dsimp only; rw [← prod_pow_count_of_mem_subset S w (μOf k) (hμOf_mem k)]
    exact Finset.prod_congr rfl fun l hl ↦ by
      rw [count_sum_nsmul_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hl h)]

/-- Up to degree `N`, the coefficients of `truncEulerProd x t N` coincide with those of
`permWordPairSeries x t`. -/
theorem coeff_truncEulerProd_eq_coeff_permWordPairSeries {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) {n N : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (truncEulerProd x t N) =
      PowerSeries.coeff n (permWordPairSeries x t) := by
  rw [coeff_permWordPairSeries_eq_sum_multiset, truncEulerProd_def,
    Finset.prod_congr rfl (fun l _ ↦
      invOfUnit_one_sub_C_mul_X_pow_eq_mk (barredWordWeight x t l.1) (admLyndon_length_pos l)),
    PowerSeries.coeff_prod]
  simp_rw [PowerSeries.coeff_mk]
  exact sum_finsuppAntidiag_eq_sum_multiset_of_subset (admLyndonUpTo M N) (fun l ↦ l.1.length)
    (fun l _ ↦ admLyndon_length_pos l) (fun l ↦ barredWordWeight x t l.1) n fun μ l hl ↦ by
      rw [mem_admLyndonUpTo_iff]
      have hle : l.1.length ≤ (μ.1.map fun l ↦ l.1.length).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun l : AdmLyndon M ↦ l.1.length) hl)
      omega

private lemma X_mul_derivative_prod_eq_mul_sum {ι R : Type*} [CommRing R]
    (s : Finset ι) (f g : ι → PowerSeries R)
    (hf : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_add, mul_left_comm PowerSeries.X (f a), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      mul_left_comm PowerSeries.X (∏ i ∈ s, f i), hf a (Finset.mem_insert_self a s)]; ring

private lemma X_mul_derivative_invOfUnit_one_sub_pow {R : Type*} [CommRing R] (r : R) {L : ℕ}
    (hL : 0 < L) : PowerSeries.X * PowerSeries.derivative
      (PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X ^ L) 1) =
      PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X ^ L) 1 *
        (PowerSeries.C ((L : R) * r) * PowerSeries.X ^ L *
          PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X ^ L) 1) := by
  let p : PowerSeries R := 1 - PowerSeries.C r * PowerSeries.X ^ L
  let q : PowerSeries R := PowerSeries.invOfUnit p 1
  have hpq : p * q = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p, zero_pow hL.ne'])
  have hp_d : PowerSeries.X * PowerSeries.derivative p =
      - (PowerSeries.C ((L : R) * r) * PowerSeries.X ^ L) := by
    rw [show PowerSeries.derivative p =
        - (PowerSeries.C r * (PowerSeries.C (L : R) * PowerSeries.X ^ (L - 1))) by
      simp only [p, map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz, smul_eq_mul,
        PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_X_pow], map_mul,
      show PowerSeries.X * - (PowerSeries.C r * (PowerSeries.C (L : R) * PowerSeries.X ^ (L - 1))) =
        - (PowerSeries.C (L : R) * PowerSeries.C r * (PowerSeries.X ^ (L - 1) * PowerSeries.X)) by
        ring, ← pow_succ, Nat.sub_add_cancel hL]
  have h0 : p * PowerSeries.derivative q + q * PowerSeries.derivative p = 0 := by
    simpa [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_one] using
      congrArg PowerSeries.derivative hpq
  rw [show PowerSeries.X * PowerSeries.derivative q =
        q * (PowerSeries.X * (p * PowerSeries.derivative q)) by
      rw [← one_mul (PowerSeries.X * PowerSeries.derivative q), ← hpq]; ring,
    eq_neg_of_add_eq_zero_left h0,
    show q * (PowerSeries.X * - (q * PowerSeries.derivative p)) =
      - (q * q * (PowerSeries.X * PowerSeries.derivative p)) by ring, hp_d]; ring

/-- Logarithmic-derivative identity for the finite-truncation Euler product `truncEulerProd`. -/
theorem X_mul_derivative_truncEulerProd {M : ℕ} {R : Type*} [CommRing R] (x : Fin M → R) (t : R)
    (N : ℕ) : PowerSeries.X * PowerSeries.derivative (truncEulerProd x t N) =
      truncEulerProd x t N * ∑ l ∈ admLyndonUpTo M N,
        PowerSeries.C ((l.1.length : R) * barredWordWeight x t l.1) * PowerSeries.X ^ l.1.length *
          PowerSeries.invOfUnit
            (1 - PowerSeries.C (barredWordWeight x t l.1) * PowerSeries.X ^ l.1.length) 1 := by
  rw [truncEulerProd_def]
  exact X_mul_derivative_prod_eq_mul_sum (admLyndonUpTo M N) _ _ fun l _ ↦
    X_mul_derivative_invOfUnit_one_sub_pow (barredWordWeight x t l.1) (admLyndon_length_pos l)

/-- Formal logarithmic-derivative power series
$\sum_{m \ge 1} \Bigl(\sum_{\ell \in \mathrm{AdmLyn},\, \lvert\ell\rvert \mid m}
\lvert\ell\rvert\, w(\ell)^{m / \lvert\ell\rvert}\Bigr) X^m$. -/
noncomputable def lyndonLogDerivSeries {M : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin M → R) (t : R) : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else
  ∑ l ∈ admLyndonUpTo M m with l.1.length ∣ m,
    (l.1.length : R) * barredWordWeight x t l.1 ^ (m / l.1.length)

/-- Defining formula for `lyndonLogDerivSeries`. -/
theorem lyndonLogDerivSeries_def {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R) (t : R) :
    lyndonLogDerivSeries x t = PowerSeries.mk fun m ↦ if m = 0 then 0 else
      ∑ l ∈ admLyndonUpTo M m with l.1.length ∣ m,
        (l.1.length : R) * barredWordWeight x t l.1 ^ (m / l.1.length) := by
  unfold lyndonLogDerivSeries; rfl

/-- Coefficient formula for `lyndonLogDerivSeries`. -/
@[simp] theorem coeff_lyndonLogDerivSeries {M : ℕ} {R : Type*} [CommSemiring R] (x : Fin M → R)
    (t : R) (m : ℕ) : PowerSeries.coeff m (lyndonLogDerivSeries x t) =
      if m = 0 then 0 else ∑ l ∈ admLyndonUpTo M m with l.1.length ∣ m,
        (l.1.length : R) * barredWordWeight x t l.1 ^ (m / l.1.length) := by
  rw [lyndonLogDerivSeries_def, PowerSeries.coeff_mk]

private lemma coeff_term_logDeriv_eq {R : Type*} [CommRing R] (r : R) {L : ℕ} (hL : 0 < L)
    (m : ℕ) : PowerSeries.coeff m (PowerSeries.C ((L : R) * r) * PowerSeries.X ^ L *
        PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X ^ L) 1) =
      if m = 0 then 0 else if L ∣ m then (L : R) * r ^ (m / L) else 0 := by
  rw [invOfUnit_one_sub_C_mul_X_pow_eq_mk r hL, mul_assoc, map_mul PowerSeries.C, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases m with
  | zero => simp [PowerSeries.coeff_X_pow_mul', Nat.not_le_of_gt hL]
  | succ m' =>
    rw [coeff_X_pow_mul_geom_succ r hL m',
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m'))]
    by_cases hdiv : L ∣ (m' + 1) <;> simp [hdiv]

/-- Coefficientwise logarithmic-derivative identity for `permWordPairSeries` at `k ≥ 1`. -/
theorem coeff_X_mul_derivative_permWordPairSeries {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative (permWordPairSeries x t)) =
      PowerSeries.coeff k (permWordPairSeries x t * PowerSeries.mk fun m ↦ if m = 0 then 0
        else ∑ l ∈ admLyndonUpTo M m with l.1.length ∣ m,
          (l.1.length : R) * barredWordWeight x t l.1 ^ (m / l.1.length)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hLHS : PowerSeries.coeff (k' + 1)
        (PowerSeries.X * PowerSeries.derivative (permWordPairSeries x t)) =
      PowerSeries.coeff (k' + 1)
        (PowerSeries.X * PowerSeries.derivative (truncEulerProd x t (k' + 1))) := by
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_truncEulerProd_eq_coeff_permWordPairSeries x t le_rfl]
  rw [hLHS, X_mul_derivative_truncEulerProd x t (k' + 1), PowerSeries.coeff_mul,
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpadd : p.1 + p.2 = k' + 1 := Finset.mem_antidiagonal.mp hp
  rw [coeff_truncEulerProd_eq_coeff_permWordPairSeries x t (by omega : p.1 ≤ k' + 1)]
  congr 1; rw [map_sum, PowerSeries.coeff_mk, Finset.sum_congr rfl fun l _ ↦
    coeff_term_logDeriv_eq (barredWordWeight x t l.1) (admLyndon_length_pos l) p.2]
  cases hp2z : p.2 with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_filter, mem_admLyndonUpTo_iff]
    exact ⟨fun ⟨_, hdvd⟩ ↦ ⟨Nat.le_of_dvd (Nat.succ_pos m') hdvd, hdvd⟩,
      fun ⟨hle, hdvd⟩ ↦ ⟨hle.trans (by omega : m' + 1 ≤ k' + 1), hdvd⟩⟩

/-- Full power-series logarithmic-derivative equation for `permWordPairSeries`:
$X F'(X) = F(X) \cdot \mathrm{lyndonLogDerivSeries}(x, t)$. -/
theorem X_mul_derivative_permWordPairSeries {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) : PowerSeries.X * PowerSeries.derivative (permWordPairSeries x t) =
      permWordPairSeries x t * lyndonLogDerivSeries x t := by
  ext k; cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul,
      show PowerSeries.constantCoeff (lyndonLogDerivSeries x t) = 0 by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp, mul_zero]
  | succ m => exact coeff_X_mul_derivative_permWordPairSeries x t (Nat.succ_pos m)

end EulerProduct

/-! ### 3. Necklace and Cyclic-Walk Bijection -/

section NecklaceBijection

/-- Edge-validity predicate on barred words of length `k`: strictly increasing value steps are
barred (`false`), strictly decreasing are unbarred (`true`), and at least one letter unbarred. -/
structure IsCyclicAdmissible {M : ℕ} (k : ℕ) (u : List (BarredLetter M)) : Prop where
  /-- Length equals `k`. -/
  length_eq : u.length = k
  /-- Cyclic ascent/descent barring condition. -/
  edge_valid : ∀ j : Fin u.length,
    let j' : Fin u.length := ⟨(j.val + 1) % u.length, Nat.mod_lt _ j.pos⟩
    ((u[j.val]).val < (u[j'.val]).val → (u[j.val]).unbarred = false) ∧
    ((u[j'.val]).val < (u[j.val]).val → (u[j.val]).unbarred = true)
  /-- At least one unbarred letter appears. -/
  exists_unbarred : ∃ j : Fin u.length, (u[j.val]).unbarred = true

/-- Equivalence characterization for `IsCyclicAdmissible`. -/
theorem isCyclicAdmissible_iff {M : ℕ} {k : ℕ} {u : List (BarredLetter M)} :
    IsCyclicAdmissible k u ↔ u.length = k ∧ (∀ j : Fin u.length,
      let j' : Fin u.length := ⟨(j.val + 1) % u.length, Nat.mod_lt _ j.pos⟩
      ((u[j.val]).val < (u[j'.val]).val → (u[j.val]).unbarred = false) ∧
      ((u[j'.val]).val < (u[j.val]).val → (u[j.val]).unbarred = true)) ∧
      ∃ j : Fin u.length, (u[j.val]).unbarred = true :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Defining formula for `IsCyclicAdmissible`. -/
theorem isCyclicAdmissible_def {M : ℕ} (k : ℕ) (u : List (BarredLetter M)) :
    IsCyclicAdmissible k u = (u.length = k ∧ (∀ j : Fin u.length,
      let j' : Fin u.length := ⟨(j.val + 1) % u.length, Nat.mod_lt _ j.pos⟩
      ((u[j.val]).val < (u[j'.val]).val → (u[j.val]).unbarred = false) ∧
      ((u[j'.val]).val < (u[j.val]).val → (u[j.val]).unbarred = true)) ∧
      ∃ j : Fin u.length, (u[j.val]).unbarred = true) := propext isCyclicAdmissible_iff

/-- Type of edge-valid cyclic barred words of length `k` over `Fin M`. -/
abbrev ValidCyclicWord (k M : ℕ) : Type := { u : List (BarredLetter M) // IsCyclicAdmissible k u }

noncomputable instance instFintypeValidCyclicWord (k M : ℕ) : Fintype (ValidCyclicWord k M) := by
  classical
  refine Fintype.ofEquiv ((List.wordsOfLength (BarredLetter M) k).filter (IsCyclicAdmissible k))
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr
        ⟨List.mem_wordsOfLength.mpr (isCyclicAdmissible_iff.mp hu).1, hu⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private def pathProd {α R : Type*} [CommSemiring R] (A : Matrix α α R) (m : ℕ)
    (a b : α) (g : Fin m → α) : R :=
  ∏ j : Fin (m + 1), A (if h : j.val = 0 then a else g ⟨j.val - 1, by omega⟩)
    (if h' : j.val = m then b else g ⟨j.val, by omega⟩)

private lemma pow_succ_apply_eq_sum_pathProd {α R : Type*} [CommSemiring R] [Fintype α]
    [DecidableEq α] (A : Matrix α α R) :
    ∀ (m : ℕ) (a b : α), (A ^ (m + 1)) a b = ∑ g : Fin m → α, pathProd A m a b g
  | 0, a, b => by
    have _ : Unique (Fin 0 → α) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique, pow_one, pathProd, Fin.prod_univ_one]; simp
  | m + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]; simp_rw [pow_succ_apply_eq_sum_pathProd A m a, Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
      { toFun := fun ⟨g, c⟩ j ↦ if h : j.val < m then g ⟨j.val, h⟩ else c
        invFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last m))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
        right_inv := fun f ↦ funext fun j ↦ by
          dsimp only; split_ifs with h
          · exact rfl
          · obtain rfl : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega); rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨g, c⟩ ↦ ?_
    dsimp only [pathProd]; conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [show A (if h : (Fin.last (m + 1)).val = 0 then a
          else e (g, c) ⟨(Fin.last (m + 1)).val - 1, by omega⟩)
        (if h' : (Fin.last (m + 1)).val = m + 1 then b
          else e (g, c) ⟨(Fin.last (m + 1)).val, by omega⟩) = A c b by simp [e]]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_ne : j.val ≠ m + 1 := Nat.ne_of_lt j.isLt
    simp only [Fin.val_castSucc]; congr 1
    · by_cases hj0 : j.val = 0 <;> [simp [hj0]; simp [hj0, e, show j.val - 1 < m by omega]]
    · by_cases hjm : j.val = m <;>
        [simp [hjm, e]; simp [hjm, hj_ne, e, show j.val < m by omega]]

private lemma trace_pow_succ_eq_sum_cyclic {α R : Type*} [CommSemiring R] [Fintype α]
    [DecidableEq α] (A : Matrix α α R) (m : ℕ) : Matrix.trace (A ^ (m + 1)) =
      ∑ f : Fin (m + 1) → α, ∏ j : Fin (m + 1),
        A (f j) (f ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩) := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, pow_succ_apply_eq_sum_pathProd A m]
  rw [← Fintype.sum_prod_type']
  let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
    { toFun := fun ⟨a, g⟩ j ↦ if h : j.val = 0 then a else g ⟨j.val - 1, by omega⟩
      invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)
      right_inv := fun f ↦ funext fun j ↦ by
        by_cases h : j.val = 0
        · obtain rfl : j = 0 := Fin.ext h; simp
        · simp [h, (Fin.ext (by simp; omega) : (⟨j.val - 1, by omega⟩ : Fin m).succ = j)] }
  refine Fintype.sum_equiv e _ _ fun ⟨a, g⟩ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [pathProd]
  rw [show e (a, g) j = if h : j.val = 0 then a else g ⟨j.val - 1, by omega⟩ from rfl]
  congr 1; by_cases hjm : j.val = m <;>
    [simp [hjm, e]; simp [e, hjm, Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 1)]]

private lemma swEdge_eq_sum_bool {M : ℕ} {R : Type*} [CommRing R] (a b : Fin M) (t : R) :
    (if a < b then t else if a = b then 1 + t else 1) = ∑ u : Bool,
      if (a < b ∧ u = true) ∨ (b < a ∧ u = false) then 0 else if u then 1 else t := by
  rw [Fintype.sum_bool]; rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt, lt_asymm hlt]
  · simp
  · simp [lt_asymm hgt, ne_of_gt hgt, hgt, add_comm]

private lemma const_of_cyclic_le {k M : ℕ} (hk : 0 < k) (f : Fin k → Fin M)
    (hle : ∀ j : Fin k, f j ≤ f ⟨(j.val + 1) % k, Nat.mod_lt _ j.pos⟩) :
    ∀ j : Fin k, f j = f ⟨0, hk⟩ := by
  have hstep : ∀ (s : ℕ) (i : Fin k), f i ≤ f ⟨(i.val + s) % k, Nat.mod_lt _ hk⟩ := fun s ↦ by
    induction s with
    | zero => intro i; simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta, le_rfl]
    | succ s ih =>
      intro i; let j : Fin k := ⟨(i.val + s) % k, Nat.mod_lt _ hk⟩
      have hj' : (⟨(j.val + 1) % k, Nat.mod_lt _ j.pos⟩ : Fin k) =
          ⟨(i.val + (s + 1)) % k, Nat.mod_lt _ hk⟩ := Fin.ext <| by
        change ((i.val + s) % k + 1) % k =
          (i.val + (s + 1)) % k; rw [Nat.mod_add_mod, Nat.add_assoc]
      exact (ih i).trans (hj' ▸ hle j)
  intro j; exact le_antisymm
    (by simpa [Nat.add_sub_cancel' j.isLt.le] using hstep (k - j.val) j)
    (by simpa [Nat.mod_eq_of_lt j.isLt] using hstep j.val ⟨0, hk⟩)

private def EdgeValidPair (m M : ℕ) : (Fin (m + 1) → Fin M) × (Fin (m + 1) → Bool) → Prop :=
  fun ⟨f, b⟩ ↦ ∀ j : Fin (m + 1), let j' : Fin (m + 1) :=
    ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩
    (f j < f j' → b j = false) ∧ (f j' < f j → b j = true)

private instance (m M : ℕ) : DecidablePred (EdgeValidPair m M) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

private lemma edgeValid_const_of_no_unb {m M : ℕ}
    {p : (Fin (m + 1) → Fin M) × (Fin (m + 1) → Bool)} (hed : EdgeValidPair m M p)
    (hno : ¬ ∃ j : Fin (m + 1), p.2 j = true) :
    (∀ j, p.2 j = false) ∧ (∀ j, p.1 j = p.1 ⟨0, Nat.succ_pos m⟩) := by
  have hb : ∀ j, p.2 j = false := fun j ↦ Bool.eq_false_of_not_eq_true fun h ↦ hno ⟨j, h⟩
  refine ⟨hb, const_of_cyclic_le (Nat.succ_pos m) p.1 fun j ↦
    not_lt.mp fun hgt ↦ Bool.noConfusion ((hb j).symm.trans ((hed j).2 hgt))⟩

private lemma sum_edgeValid_not_hasUnb {m M : ℕ} {R : Type*} [CommRing R] (x : Fin M → R)
    (t : R) :
    (∑ p ∈ (Finset.univ.filter (EdgeValidPair m M)).filter
          (fun p ↦ ¬ ∃ j : Fin (m + 1), p.2 j = true),
        ∏ j : Fin (m + 1), x (p.1 j) * if p.2 j then 1 else t) =
      t ^ (m + 1) * ∑ a : Fin M, x a ^ (m + 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p _ ↦ p.1 ⟨0, Nat.succ_pos m⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ ha
    have h₁ := edgeValid_const_of_no_unb
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2 (Finset.mem_filter.mp hp₁).2
    have h₂ := edgeValid_const_of_no_unb
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2 (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (funext fun j ↦ by rw [h₁.2 j, h₂.2 j, ha])
      (funext fun j ↦ by rw [h₁.1 j, h₂.1 j])
  · intro a _
    exact ⟨(fun _ ↦ a, fun _ ↦ false), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ ↦ ⟨fun h ↦ absurd h (lt_irrefl a),
        fun h ↦ absurd h (lt_irrefl a)⟩⟩, fun ⟨_, h⟩ ↦ Bool.noConfusion h⟩, rfl⟩
  · intro p hp
    have h := edgeValid_const_of_no_unb
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
    rw [show (∏ j : Fin (m + 1), x (p.1 j) * if p.2 j then 1 else t) =
          ∏ _j : Fin (m + 1), x (p.1 ⟨0, Nat.succ_pos m⟩) * t from
        Finset.prod_congr rfl fun j _ ↦ by rw [h.2 j, h.1 j]; simp,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]

private lemma sum_edgeValid_hasUnb {m M : ℕ} {R : Type*} [CommRing R] (x : Fin M → R) (t : R) :
    (∑ p ∈ (Finset.univ.filter (EdgeValidPair m M)).filter
          (fun p ↦ ∃ j : Fin (m + 1), p.2 j = true),
        ∏ j : Fin (m + 1), x (p.1 j) * if p.2 j then 1 else t) =
      ∑ u : ValidCyclicWord (m + 1) M, barredWordWeight x t u.1 := by
  let mkWord : (Fin (m + 1) → Fin M) × (Fin (m + 1) → Bool) → List (BarredLetter M) :=
    fun p ↦ List.ofFn fun j : Fin (m + 1) ↦ ⟨p.1 j, p.2 j⟩
  refine Finset.sum_bij (fun p hp ↦ ⟨mkWord p, by
      have hp' := Finset.mem_filter.mp hp; obtain ⟨j₀, hj₀⟩ := hp'.2
      have hlen : (mkWord p).length = m + 1 := List.length_ofFn
      refine isCyclicAdmissible_iff.mpr
        ⟨hlen, fun j ↦ ?_, ⟨⟨j₀.val, Nat.lt_of_lt_of_eq j₀.isLt hlen.symm⟩, by
          dsimp only [mkWord]; rw [List.getElem_ofFn]; simpa using hj₀⟩⟩
      have hj_lt : j.val < m + 1 := Nat.lt_of_lt_of_eq j.isLt hlen
      have hidx : (⟨(j.val + 1) % (mkWord p).length,
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ j.pos) hlen⟩ : Fin (m + 1)) =
          ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :=
        Fin.ext (congrArg ((j.val + 1) % ·) hlen)
      dsimp only; simp only [mkWord, List.getElem_ofFn]; rw [hidx]
      exact (Finset.mem_filter.mp hp'.1).2 ⟨j.val, hj_lt⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ ?_
  · intro p₁ _ p₂ _ heq; have hfn := List.ofFn_injective (congrArg Subtype.val heq)
    exact Prod.ext (funext fun j ↦ congrArg BarredLetter.val (congrFun hfn j))
      (funext fun j ↦ congrArg BarredLetter.unbarred (congrFun hfn j))
  · intro u _; obtain ⟨hu_len, hu_edge, ⟨j₀, hj₀⟩⟩ := isCyclicAdmissible_iff.mp u.2
    let f : Fin (m + 1) → Fin M :=
      fun j ↦ (u.1[j.val]'(Nat.lt_of_lt_of_eq j.isLt hu_len.symm)).val
    let b : Fin (m + 1) → Bool :=
      fun j ↦ (u.1[j.val]'(Nat.lt_of_lt_of_eq j.isLt hu_len.symm)).unbarred
    refine ⟨(f, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩,
        ⟨⟨j₀.val, Nat.lt_of_lt_of_eq j₀.isLt hu_len⟩, hj₀⟩⟩, Subtype.ext ?_⟩
    · have hj_u : j.val < u.1.length := Nat.lt_of_lt_of_eq j.isLt hu_len.symm
      have hedge := hu_edge ⟨j.val, hj_u⟩; dsimp only at hedge
      simpa [f, b, congrArg ((j.val + 1) % ·) hu_len] using hedge
    · exact List.ext_getElem (by simp [mkWord, hu_len]) fun i hi _ ↦ by
        dsimp only [mkWord]; rw [List.getElem_ofFn]
  · intro p _; simp only [barredWordWeight_apply, mkWord, List.map_ofFn, Function.comp_def,
      barredLetterWeight_apply, List.prod_ofFn]

/-- Trace expansion of `Matrix.swTransferMatrix x t ^ k` minus the constant all-barred cycles
as the sum of `barredWordWeight` over `ValidCyclicWord k M`. -/
theorem trace_swTransferMatrix_pow_sub_eq_sum_validCyclicWord {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (Matrix.swTransferMatrix x t ^ k) - t ^ k * ∑ a : Fin M, x a ^ k =
      ∑ u : ValidCyclicWord k M, barredWordWeight x t u.1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [trace_pow_succ_eq_sum_cyclic]
  let edgeTerm : (Fin (m + 1) → Fin M) → Fin (m + 1) → Bool → R := fun f j u ↦
    let j' : Fin (m + 1) := ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩
    x (f j) * if (f j < f j' ∧ u = true) ∨ (f j' < f j ∧ u = false) then 0 else if u then 1 else t
  have hprod : ∀ f : Fin (m + 1) → Fin M,
      (∏ j : Fin (m + 1), Matrix.swTransferMatrix x t (f j)
          (f ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩)) =
        ∑ b : Fin (m + 1) → Bool, ∏ j : Fin (m + 1), edgeTerm f j (b j) := fun f ↦ by
    rw [← Fintype.prod_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.swTransferMatrix_apply, swEdge_eq_sum_bool, Finset.mul_sum]
  have hedge_eq : (∑ p : (Fin (m + 1) → Fin M) × (Fin (m + 1) → Bool),
        ∏ j : Fin (m + 1), edgeTerm p.1 j (p.2 j)) =
      ∑ p ∈ Finset.univ.filter (EdgeValidPair m M),
        ∏ j : Fin (m + 1), x (p.1 j) * if p.2 j then 1 else t := by
    rw [(Finset.sum_filter_of_ne (p := EdgeValidPair m M) fun p _ hne j ↦ by
      by_contra hnot; rw [not_and_or] at hnot
      have hbad : (p.1 j < p.1 ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩ ∧ p.2 j = true) ∨
          (p.1 ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩ < p.1 j ∧ p.2 j = false) := by
        rcases hnot with h1 | h2
        · left; rw [Classical.not_imp] at h1; exact ⟨h1.1, Bool.eq_true_of_not_eq_false h1.2⟩
        · right; rw [Classical.not_imp] at h2; exact ⟨h2.1, Bool.eq_false_of_not_eq_true h2.2⟩
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [edgeTerm, hbad]))).symm]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hp_ok := (Finset.mem_filter.mp hp).2 j
    have hn : ¬ ((p.1 j < p.1 ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩ ∧ p.2 j = true) ∨
        (p.1 ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ j.pos⟩ < p.1 j ∧ p.2 j = false)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Bool.noConfusion (h2.symm.trans (hp_ok.1 h1));
        exact Bool.noConfusion (h2.symm.trans (hp_ok.2 h1))]
    simp [edgeTerm, hn]
  simp_rw [hprod]; rw [← Fintype.sum_prod_type', hedge_eq,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (EdgeValidPair m M))
      (fun p ↦ ∃ j : Fin (m + 1), p.2 j = true)
      (fun p ↦ ∏ j : Fin (m + 1), x (p.1 j) * if p.2 j then 1 else t),
    sum_edgeValid_hasUnb x t, sum_edgeValid_not_hasUnb x t, add_sub_cancel_right]

private lemma rotate_inj_of_isPrimitive {α : Type*} {w : List α} (hw : w.IsPrimitive)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (h : w.rotate i = w.rotate j) : i = j :=
  congrArg Fin.val <| (List.nodup_iff_injective_getElem.mp hw.nodup_map_range_rotate)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
    (by simpa [List.getElem_map, List.getElem_range] using h)

private lemma rotate_wordPow_eq_wordPow_rotate {α : Type*} (u : List α) (q r : ℕ) :
    (u.wordPow q).rotate r = (u.rotate r).wordPow q := by
  rcases eq_or_ne u [] with rfl | _
  · simp
  · cases q with
    | zero => simp
    | succ q' =>
      refine List.ext_getElem (by rw [List.length_rotate, List.length_wordPow,
          List.length_wordPow, List.length_rotate]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_rotate, List.getElem_wordPow, List.getElem_wordPow, List.getElem_rotate]
      congr 1; simp only [List.length_wordPow, List.length_rotate]
      rw [Nat.mod_mod_of_dvd _ ⟨q' + 1, Nat.mul_comm _ _⟩, Nat.mod_add_mod]

private lemma getElem_wordPow_succ_mod {α : Type*} {l : List α} {q : ℕ}
    (hl : 0 < l.length) {i : ℕ} (hi : i < (l.wordPow q).length) :
    (l.wordPow q)[(i + 1) % (l.wordPow q).length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _)
        hi)) = l[(i % l.length + 1) % l.length]'(Nat.mod_lt _ hl) := by
  rw [List.getElem_wordPow]; congr 1; simp only [List.length_wordPow]
  rw [Nat.mod_mod_of_dvd _ ⟨q, Nat.mul_comm _ _⟩, Nat.mod_add_mod]

private lemma eq_of_isLyndon_isRotated {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u.IsLyndon) (hv : v.IsLyndon) (hrot : u ~r v) : u = v := by
  by_contra hne
  have hmem : ∀ {x y : List α}, x.IsLyndon → x ~r y → y ∈ (List.range x.length).map x.rotate :=
    fun {x _} hx ⟨k, hk⟩ ↦ List.mem_map.mpr ⟨k % x.length,
      List.mem_range.mpr (Nat.mod_lt _ hx.isPrimitive.length_pos), by rw [List.rotate_mod, hk]⟩
  exact lt_asymm ((List.isLyndon_iff_unique_min_rotation.mp hu).2.1 v (hmem hu hrot) (Ne.symm hne))
    ((List.isLyndon_iff_unique_min_rotation.mp hv).2.1 u (hmem hv hrot.symm) hne)

private lemma isCyclicAdmissible_rotate {M k : ℕ} {u : List (BarredLetter M)}
    (hu : IsCyclicAdmissible k u) (s : ℕ) : IsCyclicAdmissible k (u.rotate s) := by
  obtain ⟨hu_len, hu_edge, ⟨j₀, hj₀⟩⟩ := isCyclicAdmissible_iff.mp hu
  have hu_pos : 0 < u.length := j₀.pos
  refine isCyclicAdmissible_iff.mpr ⟨by rw [List.length_rotate, hu_len], fun j ↦ ?_, ?_⟩
  · let i : Fin u.length := ⟨(j.val + s) % u.length, Nat.mod_lt _ hu_pos⟩
    let i' : Fin u.length := ⟨(i.val + 1) % u.length, Nat.mod_lt _ i.pos⟩
    have hidx_eq : ((j.val + 1) % (u.rotate s).length + s) % u.length = i'.val := by
      dsimp only [i', i]; rw [congrArg ((j.val + 1) % ·) (List.length_rotate u s),
        Nat.mod_add_mod, Nat.add_right_comm, Nat.mod_add_mod]
    dsimp only; simp only [List.getElem_rotate, hidx_eq]; exact hu_edge i
  · let j₁val := (j₀.val + u.length - s % u.length) % u.length
    refine ⟨⟨j₁val, by rw [List.length_rotate]; exact Nat.mod_lt _ hu_pos⟩, ?_⟩
    rw [List.getElem_rotate]
    have hs_lt : s % u.length < u.length := Nat.mod_lt _ hu_pos
    simpa [show (j₁val + s) % u.length = j₀.val by
      rw [Nat.add_mod, show j₁val % u.length = j₁val from Nat.mod_eq_of_lt (Nat.mod_lt _ hu_pos),
        Nat.mod_add_mod, show j₀.val + u.length - s % u.length + s % u.length = j₀.val + u.length
          by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]] using hj₀

private lemma exists_first_diff_of_ne {α : Type*} :
    ∀ {u v : List α}, u.length = v.length → u ≠ v →
      ∃ s : ℕ, ∃ hs₁ : s < u.length, ∃ hs₂ : s < v.length,
        (∀ t, ∀ ht₁ : t < u.length, ∀ ht₂ : t < v.length, t < s → u[t] = v[t]) ∧
          u[s]'hs₁ ≠ v[s]'hs₂
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨s, hs₁, hs₂, hpref, hdiff⟩ :=
        exists_first_diff_of_ne hlen (fun h ↦ hne (congrArg (x :: ·) h))
      refine ⟨s + 1, Nat.succ_lt_succ hs₁, Nat.succ_lt_succ hs₂, fun t ht₁ ht₂ hts ↦ ?_, hdiff⟩
      cases t with
      | zero => rfl
      | succ t' =>
        have hp := hpref t' (Nat.lt_of_succ_lt_succ ht₁) (Nat.lt_of_succ_lt_succ ht₂)
          (Nat.lt_of_succ_lt_succ hts)
        simpa only [List.getElem_cons_succ] using hp
    · exact ⟨0, Nat.succ_pos _, Nat.succ_pos _,
        fun _ _ _ ht0 ↦ absurd ht0 (Nat.not_lt_zero _), by simpa using hxy⟩

private lemma list_lt_iff_of_first_diff {α : Type*} [LinearOrder α] :
    ∀ {s : ℕ} {u v : List α}, u.length = v.length → ∀ (hs₁ : s < u.length) (hs₂ : s < v.length),
      (∀ t, ∀ ht₁ : t < u.length, ∀ ht₂ : t < v.length, t < s → u[t] = v[t]) →
      u[s]'hs₁ ≠ v[s]'hs₂ → (u < v ↔ u[s]'hs₁ < v[s]'hs₂)
  | 0, x :: xs, y :: ys, _, _, _, _, hne => by
    change List.Lex (· < ·) (x :: xs) (y :: ys) ↔ x < y
    exact ⟨fun h ↦ by cases h with | rel hxy => exact hxy | cons _ => exact absurd rfl hne,
      List.Lex.rel⟩
  | s + 1, x :: xs, y :: ys, hlen, hs₁, hs₂, hpref, hne => by
    have hxy : x = y := hpref 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    subst hxy; simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    exact List.lex_cons_iff.trans <| list_lt_iff_of_first_diff hlen (Nat.lt_of_succ_lt_succ hs₁)
      (Nat.lt_of_succ_lt_succ hs₂) (fun t ht₁ ht₂ hts ↦ hpref (t + 1)
        (Nat.succ_lt_succ ht₁) (Nat.succ_lt_succ ht₂) (Nat.succ_lt_succ hts)) hne

private lemma admStep_of_powEdge {M : ℕ} {l : List (BarredLetter M)} (hl : l.IsLyndon)
    (hlen2 : 2 ≤ l.length)
    (hPow_edge : ∀ i : Fin l.length,
      let i' : Fin l.length := ⟨(i.val + 1) % l.length, Nat.mod_lt _ i.pos⟩
      ((l[i.val]).val < (l[i'.val]).val → (l[i.val]).unbarred = false) ∧
      ((l[i'.val]).val < (l[i.val]).val → (l[i.val]).unbarred = true))
    (j : Fin l.length) :
    let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ j.pos⟩
    (l.get j).unbarred = false ↔ (l.get j).val < (l.get j').val ∨
      ((l.get j).val = (l.get j').val ∧ l.rotate j.val < l.rotate j'.val) := by
  let d := l.length; have hd : 0 < d := Nat.lt_of_lt_of_le (by omega) hlen2
  let j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ j.pos⟩; dsimp only
  rcases lt_trichotomy (l.get j).val (l.get j').val with hlt | heq | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ (hPow_edge j).1 hlt⟩
  · have hne_idx : j.val ≠ j'.val := by
      dsimp only [j']; rcases Nat.lt_or_ge (j.val + 1) l.length with h1 | h2
      · rw [Nat.mod_eq_of_lt h1]; omega
      · rw [show j.val + 1 = l.length by omega, Nat.mod_self]; omega
    let a := l.rotate j.val; let b := l.rotate j'.val
    have hab_ne : a ≠ b :=
      fun heq_ab ↦ hne_idx (rotate_inj_of_isPrimitive hl.isPrimitive j.isLt j'.isLt heq_ab)
    have hab_len : a.length = b.length := by simp [a, b]
    obtain ⟨s₀, hs₀_a, hs₀_b, hpref_eq, hs₀_ne⟩ := exists_first_diff_of_ne hab_len hab_ne
    have ha_len : a.length = d := List.length_rotate l j.val
    have hs₀_d : s₀ < d := ha_len ▸ hs₀_a
    have hchain : ∀ (t : ℕ) (ht : t ≤ s₀),
        a[t]'(ha_len.symm ▸ Nat.lt_of_le_of_lt ht hs₀_d) = a[0]'(ha_len.symm ▸ hd) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have ht1 : t < a.length := ha_len.symm ▸ Nat.lt_of_le_of_lt (Nat.le_of_lt ht) hs₀_d
        have htsuc : t + 1 < a.length := ha_len.symm ▸ Nat.lt_of_le_of_lt ht hs₀_d
        have hb_eq : b[t]'(hab_len ▸ ht1) = a[t + 1]'htsuc := by
          simp only [show b = a.rotate 1 by
            simp only [b, a, j', List.rotate_rotate, List.rotate_mod], List.getElem_rotate]
          congr 1; exact Nat.mod_eq_of_lt htsuc
        rw [← hb_eq, ← hpref_eq t ht1 (hab_len ▸ ht1) ht]; exact ih (Nat.le_of_lt ht)
    let i₀ : Fin l.length := ⟨(j.val + s₀) % l.length, Nat.mod_lt _ hd⟩
    let k' : Fin l.length := ⟨(i₀.val + 1) % l.length, Nat.mod_lt _ hd⟩
    have ha_s₀ : a[s₀]'hs₀_a = l[i₀.val] := by
      dsimp only [a, i₀]; rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
    have hb_s₀ : b[s₀]'hs₀_b = l[k'.val] := by
      dsimp only [b, j', k', i₀]; rw [List.getElem_rotate]; congr 1
      rw [Nat.add_comm s₀, Nat.mod_add_mod, Nat.add_right_comm, Nat.mod_add_mod]
    have hl_eq_s₀ : l[i₀.val] = l[j.val] := ha_s₀.symm.trans ((hchain s₀ le_rfl).trans (by
      simp [a, List.getElem_rotate, Nat.mod_eq_of_lt j.isLt]))
    have hiff_s₀ : (l.get j).unbarred = false ↔ a < b := by
      rw [list_lt_iff_of_first_diff hab_len hs₀_a hs₀_b hpref_eq hs₀_ne, ha_s₀, hb_s₀,
        show (l.get j).unbarred = l[i₀.val].unbarred from
          (congrArg BarredLetter.unbarred hl_eq_s₀).symm]
      have hstep := hPow_edge i₀; dsimp only at hstep
      change l[i₀.val].unbarred = false ↔ l[i₀.val] < l[k'.val]; rw [barredLetter_lt_iff]
      rcases lt_trichotomy l[i₀.val].val l[k'.val].val with hlt_v | heq_v | hgt_v
      · simp [hstep.1 hlt_v, hlt_v]
      · have hne_unb : l[i₀.val].unbarred ≠ l[k'.val].unbarred := fun heq_u ↦
          hs₀_ne (ha_s₀.trans ((BarredLetter.ext heq_v heq_u).trans hb_s₀.symm))
        cases h1 : l[i₀.val].unbarred <;> cases h2 : l[k'.val].unbarred <;> simp_all
      · simp [hstep.2 hgt_v, lt_asymm hgt_v, ne_of_gt hgt_v]
    exact ⟨fun hjf ↦ Or.inr ⟨heq, hiff_s₀.mp hjf⟩,
      fun h ↦ h.elim (fun hbad ↦ absurd hbad (heq ▸ lt_irrefl _)) fun ⟨_, hab⟩ ↦ hiff_s₀.mpr hab⟩
  · have hj_t : (l.get j).unbarred = true := (hPow_edge j).2 hgt
    exact ⟨fun hf ↦ absurd (hf.symm.trans hj_t) Bool.noConfusion,
      fun h ↦ h.elim (fun hbad ↦ absurd hbad (lt_asymm hgt)) fun ⟨hbad, _⟩ ↦
        absurd hbad (ne_of_gt hgt)⟩

private lemma isAdmissibleLyndon_of_isCyclicAdmissible_wordPow {M q : ℕ}
    {l : List (BarredLetter M)} (hl : l.IsLyndon) (hq : 1 ≤ q)
    (hv : IsCyclicAdmissible (q * l.length) (l.wordPow q)) : IsAdmissibleLyndon l := by
  rw [isAdmissibleLyndon_iff]; refine ⟨hl, ?_, ?_⟩
  · intro hlen1 c hc; obtain ⟨_, _, ⟨j₀, hj₀⟩⟩ := isCyclicAdmissible_iff.mp hv
    have hc_eq : c = l[0]'(by omega) := by
      rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩; simp at hc; simpa using hc
    rw [hc_eq, ← show (l.wordPow q)[j₀.val] = l[0]'(by omega) by
      rw [List.getElem_wordPow j₀.isLt]; congr 1; simp [hlen1, Nat.mod_one]]
    exact hj₀
  · intro hlen2 j; obtain ⟨_, hv_edge, _⟩ := isCyclicAdmissible_iff.mp hv
    refine admStep_of_powEdge hl hlen2 (fun i ↦ ?_) j
    have hi_pow : i.val < (l.wordPow q).length := by
      rw [List.length_wordPow]; exact lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ hq)
    simpa only [List.getElem_wordPow hi_pow, getElem_wordPow_succ_mod i.pos hi_pow,
      Nat.mod_eq_of_lt i.isLt] using hv_edge ⟨i.val, hi_pow⟩

private lemma exists_unbarred_of_isAdmissibleLyndon {M : ℕ} {l : List (BarredLetter M)}
    (hl : IsAdmissibleLyndon l) : ∃ i : Fin l.length, l[i.val].unbarred = true := by
  obtain ⟨hl_ly, hl_adm1, hl_adm2⟩ := isAdmissibleLyndon_iff.mp hl
  have hd_pos : 0 < l.length := hl_ly.isPrimitive.length_pos
  rcases Nat.lt_or_ge l.length 2 with h1 | h2
  · exact ⟨⟨0, hd_pos⟩, hl_adm1 (by omega) _ (List.getElem_mem _)⟩
  · have : Nonempty (Fin l.length) := ⟨⟨0, hd_pos⟩⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l.length))
      (fun i : Fin l.length ↦ l.rotate i.val) Finset.univ_nonempty
    let i₀' : Fin l.length := ⟨(i₀.val + 1) % l.length, Nat.mod_lt _ i₀.pos⟩
    have hne_idx : i₀.val ≠ i₀'.val := by
      dsimp only [i₀']; rcases Nat.lt_or_ge (i₀.val + 1) l.length with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show i₀.val + 1 = l.length by omega, Nat.mod_self]; omega
    have hlt_rot : l.rotate i₀'.val < l.rotate i₀.val :=
      lt_of_le_of_ne (hi₀_max i₀' (Finset.mem_univ _)) fun heq ↦
        hne_idx (rotate_inj_of_isPrimitive hl_ly.isPrimitive i₀.isLt i₀'.isLt heq.symm)
    have hval_le : (l.get i₀').val ≤ (l.get i₀).val := by
      rcases List.exists_cons_of_ne_nil (by simp [hl_ly.ne_nil] : l.rotate i₀'.val ≠ []) with
        ⟨a, _, ha⟩
      rcases List.exists_cons_of_ne_nil (by simp [hl_ly.ne_nil] : l.rotate i₀.val ≠ []) with
        ⟨b, _, hb⟩
      have hab : a ≤ b := by
        rw [ha, hb] at hlt_rot; cases hlt_rot with | rel h => exact h.le | cons _ => exact le_rfl
      have hle_head : (l.rotate i₀'.val)[0]'(by rw [List.length_rotate]; exact i₀'.pos) ≤
          (l.rotate i₀.val)[0]'(by rw [List.length_rotate]; exact i₀.pos) := by
        simpa [ha, hb] using hab
      simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt i₀'.isLt,
        Nat.mod_eq_of_lt i₀.isLt] at hle_head
      exact BarredLetter.val_le_of_le hle_head
    refine ⟨i₀, ?_⟩; by_contra hne
    rcases (hl_adm2 h2 i₀).mp (Bool.eq_false_of_not_eq_true hne) with hbad | ⟨_, hbad⟩
    · exact not_lt_of_ge hval_le hbad
    · exact lt_asymm hlt_rot hbad

private lemma validCyclicWord_of_admLyndon_pow {M k : ℕ} (hk : 1 ≤ k)
    (p : Σ l : { l : AdmLyndon M // l.1.length ∣ k }, Fin l.1.1.length) :
    IsCyclicAdmissible k ((p.1.1.1.wordPow (k / p.1.1.1.length)).rotate p.2.val) := by
  rcases p with ⟨⟨l, hl⟩, r⟩; let q := k / l.1.length
  have hq_mul : q * l.1.length = k := Nat.div_mul_cancel hl
  have hlen_pow : (l.1.wordPow q).length = k := by rw [List.length_wordPow, hq_mul]
  refine isCyclicAdmissible_rotate (isCyclicAdmissible_iff.mpr ⟨hlen_pow, fun j ↦ ?_, ?_⟩) r.val
  · obtain ⟨_, _, hl_adm2⟩ := isAdmissibleLyndon_iff.mp l.2
    have hd_pos : 0 < l.1.length := admLyndon_length_pos l
    let i : Fin l.1.length := ⟨j.val % l.1.length, Nat.mod_lt _ hd_pos⟩
    let i' : Fin l.1.length := ⟨(i.val + 1) % l.1.length, Nat.mod_lt _ hd_pos⟩
    have hj'_pow : (j.val + 1) % (l.1.wordPow q).length < (l.1.wordPow q).length :=
      Nat.mod_lt _ j.pos
    dsimp only; rw [List.getElem_wordPow j.isLt, getElem_wordPow_succ_mod hd_pos j.isLt]
    rcases Nat.lt_or_ge l.1.length 2 with h1 | h2
    · have hl1 : l.1.length = 1 := by omega
      simp [hl1]
    · have hadm := hl_adm2 h2 i
      refine ⟨fun hlt ↦ hadm.mpr (Or.inl hlt), fun hgt ↦ ?_⟩
      by_contra hne
      rcases hadm.mp (Bool.eq_false_of_not_eq_true hne) with hbad | ⟨hbad, _⟩
      · exact lt_asymm hgt hbad
      · exact ne_of_gt hgt hbad
  · obtain ⟨i₀, hi₀⟩ := exists_unbarred_of_isAdmissibleLyndon l.2
    have hi₀_pow : i₀.val < (l.1.wordPow q).length := by
      rw [hlen_pow]; exact lt_of_lt_of_le i₀.isLt (Nat.le_of_dvd hk hl)
    refine ⟨⟨i₀.val, hi₀_pow⟩, ?_⟩
    rw [List.getElem_wordPow hi₀_pow]; simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀

private lemma admLyndonRotate_injective {M k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun p : Σ l : { l : AdmLyndon M // l.1.length ∣ k }, Fin l.1.1.length ↦
      (⟨(p.1.1.1.wordPow (k / p.1.1.1.length)).rotate p.2.val,
        validCyclicWord_of_admLyndon_pow hk p⟩ : ValidCyclicWord k M)) := by
  rintro ⟨⟨l₁, hl₁⟩, r₁⟩ ⟨⟨l₂, hl₂⟩, r₂⟩ heq
  have hlist : (l₁.1.wordPow (k / l₁.1.length)).rotate r₁.val =
      (l₂.1.wordPow (k / l₂.1.length)).rotate r₂.val := congrArg Subtype.val heq
  rw [rotate_wordPow_eq_wordPow_rotate, rotate_wordPow_eq_wordPow_rotate] at hlist
  have hly₁ : l₁.1.IsLyndon := (isAdmissibleLyndon_iff.mp l₁.2).1
  have hly₂ : l₂.1.IsLyndon := (isAdmissibleLyndon_iff.mp l₂.2).1
  obtain ⟨hrot_eq, _⟩ := (hly₁.isPrimitive.rotate r₁.val).eq_of_wordPow_eq_wordPow
    (hly₂.isPrimitive.rotate r₂.val)
    (Nat.div_pos (Nat.le_of_dvd hk hl₁) (admLyndon_length_pos l₁))
    (Nat.div_pos (Nat.le_of_dvd hk hl₂) (admLyndon_length_pos l₂)) hlist
  have hl_eq : l₁ = l₂ := Subtype.ext (eq_of_isLyndon_isRotated hly₁ hly₂
    (List.IsRotated.trans ⟨r₁.val, rfl⟩ (hrot_eq ▸ List.IsRotated.symm ⟨r₂.val, rfl⟩)))
  subst hl_eq; exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Fin.ext
    (rotate_inj_of_isPrimitive hly₁.isPrimitive r₁.isLt r₂.isLt hrot_eq)))

private lemma admLyndonRotate_surjective {M k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (fun p : Σ l : { l : AdmLyndon M // l.1.length ∣ k }, Fin l.1.1.length ↦
      (⟨(p.1.1.1.wordPow (k / p.1.1.1.length)).rotate p.2.val,
        validCyclicWord_of_admLyndon_pow hk p⟩ : ValidCyclicWord k M)) := by
  intro u; have hu_ne : u.1 ≠ [] := List.ne_nil_of_length_pos (by rw [u.2.1]; exact hk)
  let p := u.1.primitiveRoot; have hp_prim : p.IsPrimitive := List.primitiveRoot_isPrimitive hu_ne
  obtain ⟨q, hq1, hpow⟩ := List.wordPow_primitiveRoot hu_ne
  have hp_pos : 0 < p.length := hp_prim.length_pos
  let S : Finset (List (BarredLetter M)) := (Finset.range p.length).image p.rotate
  have hSne : S.Nonempty :=
    ⟨p.rotate 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp_pos)⟩
  let l₀ := S.min' hSne
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  have hl₀_eq : p.rotate s₀ = l₀ := hs₀_eq
  have hl₀_ly : l₀.IsLyndon := by
    rw [List.isLyndon_iff_isPrimitive_and_lt_rotation]
    refine ⟨by rw [← hl₀_eq]; exact hp_prim.rotate s₀, fun w hw hne ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact lt_of_le_of_ne (Finset.min'_le S _ (by
      rw [← hl₀_eq, List.rotate_rotate, ← List.rotate_mod]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)))) hne.symm
  have hl₀_len : l₀.length = p.length := by rw [← hl₀_eq, List.length_rotate]
  have hq_mul : q * l₀.length = k := by rw [hl₀_len, ← List.length_wordPow p q, hpow, u.2.1]
  have hl₀_adm : IsAdmissibleLyndon l₀ :=
    isAdmissibleLyndon_of_isCyclicAdmissible_wordPow hl₀_ly hq1
    (by rw [hq_mul, show l₀.wordPow q = u.1.rotate s₀ by
          rw [← hpow, ← hl₀_eq, rotate_wordPow_eq_wordPow_rotate]]
        exact isCyclicAdmissible_rotate u.2 s₀)
  let r : Fin l₀.length :=
    ⟨(l₀.length - s₀) % l₀.length, Nat.mod_lt _ (by rw [hl₀_len]; exact hp_pos)⟩
  have hrot_back : l₀.rotate r.val = p := by
    have hrot_eq := congrArg (fun w : List (BarredLetter M) ↦ w.rotate r.val) hl₀_eq.symm
    rw [List.rotate_rotate, ← List.rotate_mod p (s₀ + r.val), show (s₀ + r.val) % p.length = 0 by
      rcases Nat.eq_zero_or_pos s₀ with rfl | _
      · simp [r]
      · rw [show r.val = l₀.length - s₀ from Nat.mod_eq_of_lt (by omega), hl₀_len,
          Nat.add_sub_cancel' (Finset.mem_range.mp hs₀_mem).le, Nat.mod_self],
      List.rotate_zero] at hrot_eq
    exact hrot_eq
  refine ⟨⟨⟨⟨l₀, hl₀_adm⟩, ⟨q, hq_mul.symm.trans (mul_comm q _)⟩⟩, r⟩, Subtype.ext ?_⟩
  dsimp only; rw [show k / l₀.length = q by
      rw [← hq_mul, Nat.mul_div_cancel q (by rw [hl₀_len]; exact hp_pos)],
    rotate_wordPow_eq_wordPow_rotate, hrot_back, hpow]

/-- Necklace bijection identifying `ValidCyclicWord k M` with cyclic rotations of powers of
admissible barred Lyndon words of length dividing `k`. -/
noncomputable def admLyndonRotateEquivValidCyclicWord {M k : ℕ} (hk : 1 ≤ k) :
    (Σ l : { l : AdmLyndon M // l.1.length ∣ k }, Fin l.1.1.length) ≃ ValidCyclicWord k M :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1.1.1.wordPow (k / p.1.1.1.length)).rotate p.2.val,
      validCyclicWord_of_admLyndon_pow hk p⟩)
    ⟨admLyndonRotate_injective hk, admLyndonRotate_surjective hk⟩

/-- Evaluation lemma for `admLyndonRotateEquivValidCyclicWord`. -/
@[simp] theorem admLyndonRotateEquivValidCyclicWord_apply {M k : ℕ} (hk : 1 ≤ k)
    (p : Σ l : { l : AdmLyndon M // l.1.length ∣ k }, Fin l.1.1.length) :
    (admLyndonRotateEquivValidCyclicWord hk p).1 =
      (p.1.1.1.wordPow (k / p.1.1.1.length)).rotate p.2.val := by
  unfold admLyndonRotateEquivValidCyclicWord; rfl

/-- Necklace identity equating the weighted sum over admissible barred Lyndon words of length
dividing `k` with `Matrix.trace (Matrix.swTransferMatrix x t ^ k) - t ^ k * ∑ a, x a ^ k`. -/
theorem sum_admLyndonUpTo_eq_trace_swTransferMatrix_pow_sub {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) {k : ℕ} (hk : 1 ≤ k) :
    (∑ l ∈ admLyndonUpTo M k with l.1.length ∣ k,
        (l.1.length : R) * barredWordWeight x t l.1 ^ (k / l.1.length)) =
      Matrix.trace (Matrix.swTransferMatrix x t ^ k) - t ^ k * ∑ a : Fin M, x a ^ k := by
  rw [trace_swTransferMatrix_pow_sub_eq_sum_validCyclicWord x t hk]
  let S := (admLyndonUpTo M k).filter fun l ↦ l.1.length ∣ k
  let e : S ≃ { l : AdmLyndon M // l.1.length ∣ k } :=
    { toFun := fun ⟨l, hl⟩ ↦ ⟨l, (Finset.mem_filter.mp hl).2⟩
      invFun := fun ⟨l, hl⟩ ↦ ⟨l, Finset.mem_filter.mpr
        ⟨mem_admLyndonUpTo_iff.mpr (Nat.le_of_dvd hk hl), hl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype { l : AdmLyndon M // l.1.length ∣ k } := Fintype.ofEquiv S e
  rw [(Fintype.sum_equiv (admLyndonRotateEquivValidCyclicWord hk) _ _ fun _ ↦ rfl).symm,
    Fintype.sum_sigma]
  simp_rw [fun l : { l : AdmLyndon M // l.1.length ∣ k } ↦ show
      (∑ r : Fin l.1.1.length,
          barredWordWeight x t (admLyndonRotateEquivValidCyclicWord hk ⟨l, r⟩).1) =
        (l.1.1.length : R) * barredWordWeight x t l.1.1 ^ (k / l.1.1.length) by
    simp only [admLyndonRotateEquivValidCyclicWord_apply, barredWordWeight_rotate,
      barredWordWeight_wordPow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]]
  rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ ↦ rfl

end NecklaceBijection

/-! ### 4. Transfer-Matrix Determinant and Homogeneous-Series Bridge -/

section BridgeTheorems

/-- Trace form of the logarithmic-derivative equation for `permWordPairSeries`. -/
theorem X_mul_derivative_permWordPairSeries_eq_trace_sub {M : ℕ} {R : Type*} [CommRing R]
    (x : Fin M → R) (t : R) :
    PowerSeries.X * PowerSeries.derivative (permWordPairSeries x t) = permWordPairSeries x t *
      PowerSeries.mk fun k ↦ if k = 0 then 0 else
        Matrix.trace (Matrix.swTransferMatrix x t ^ k) - t ^ k * ∑ a : Fin M, x a ^ k := by
  rw [X_mul_derivative_permWordPairSeries]; congr 1; ext k; cases k with
  | zero => simp
  | succ m =>
    rw [coeff_lyndonLogDerivSeries, PowerSeries.coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact sum_admLyndonUpTo_eq_trace_swTransferMatrix_pow_sub x t (Nat.succ_pos m)

/-- **Transfer-matrix determinant bridge**: over any additively torsion-free commutative ring `R`,
$\det(I - X T(x; t)) \cdot \mathrm{permWordPairSeries}(x, t) = E(t x; X)$. -/
theorem det_one_sub_smul_swTransferMatrix_mul_permWordPairSeries {M : ℕ} {R : Type*}
    [CommRing R] [IsAddTorsionFree R] (x : Fin M → R) (t : R) :
    Matrix.det ((1 : Matrix (Fin M) (Fin M) (PowerSeries R)) -
        (PowerSeries.X : PowerSeries R) • Matrix.map (Matrix.swTransferMatrix x t) PowerSeries.C) *
        permWordPairSeries x t = Matrix.swElemPoly (fun a ↦ t * x a) :=
  Matrix.det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly x t
    (constantCoeff_permWordPairSeries x t) (X_mul_derivative_permWordPairSeries_eq_trace_sub x t)

/-- **Shareshian--Wachs generating-function bridge**: over any additively torsion-free commutative
ring `R` in which `1 - t` is a non-zero-divisor,
$\bigl(1 - \sum_{m \ge 2} (\sum_{r = 1}^{m - 1} t^r) h_m(x) X^m\bigr) \cdot F(x, t; X) =
  H(x; X)$. -/
theorem one_sub_sum_Icc_mul_permWordPairSeries {M : ℕ} {R : Type*} [CommRing R]
    [IsAddTorsionFree R] (x : Fin M → R) (t : R) (ht : ∀ u : R, (1 - t) * u = 0 → u = 0) :
    (1 - PowerSeries.mk fun m ↦ if m < 2 then 0
        else (∑ r ∈ Finset.Icc 1 (m - 1), t ^ r) * PowerSeries.coeff m (Matrix.swHomogSeries x)) *
        permWordPairSeries x t = Matrix.swHomogSeries x :=
  Matrix.one_sub_sum_Icc_mul_eq_swHomogSeries x t ht
    (constantCoeff_permWordPairSeries x t) (X_mul_derivative_permWordPairSeries_eq_trace_sub x t)

/-- Non-vacuity witness over `ℤ` for `M = 1`, `x = ![1]`, and `t = 2`. -/
theorem permWordPairSeries_fin_one_witness :
    PowerSeries.constantCoeff (permWordPairSeries ![1] (2 : ℤ)) = 1 ∧
      Matrix.det ((1 : Matrix (Fin 1) (Fin 1) (PowerSeries ℤ)) -
          (PowerSeries.X : PowerSeries ℤ) •
            Matrix.map (Matrix.swTransferMatrix ![1] (2 : ℤ)) PowerSeries.C) *
          permWordPairSeries ![1] (2 : ℤ) = Matrix.swElemPoly (fun a ↦ (2 : ℤ) * ![1] a) ∧
      (1 - PowerSeries.mk fun m ↦ if m < 2 then 0
          else (∑ r ∈ Finset.Icc 1 (m - 1), (2 : ℤ) ^ r) *
            PowerSeries.coeff m (Matrix.swHomogSeries ![1])) *
          permWordPairSeries ![1] (2 : ℤ) = Matrix.swHomogSeries ![1] :=
  ⟨constantCoeff_permWordPairSeries ![1] (2 : ℤ),
    det_one_sub_smul_swTransferMatrix_mul_permWordPairSeries ![1] (2 : ℤ),
    one_sub_sum_Icc_mul_permWordPairSeries ![1] (2 : ℤ) (fun _ hu ↦ by omega)⟩

end BridgeTheorems

end Equiv.Perm
