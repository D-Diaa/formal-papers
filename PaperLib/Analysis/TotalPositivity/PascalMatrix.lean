module

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Data.List.Intervals
public import Mathlib.Data.Matrix.Basis

/-!
# Lower-Triangular Pascal Matrices, Bidiagonal Factorization, and Total Positivity

Bidiagonal factorization of the finite `n × n` lower-triangular Pascal matrix
`Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)` into elementary shear steps `Matrix.bidiagStep`
and sweeps `Matrix.bidiagSweep`, its total nonnegativity `Matrix.IsTotallyNonneg`, and strict
positivity and nonvanishing of every admissible minor (and exact vanishing of every non-admissible
minor) over ordered and characteristic-zero rings under standard Lean axioms.

## Main declarations

* `Matrix.bidiagStep`, `Matrix.bidiagStep_def`, `Matrix.bidiagStep_apply`,
  `Matrix.bidiagStep_mul_apply`, `Matrix.det_submatrix_bidiagStep`,
  `Matrix.isTotallyNonneg_bidiagStep`
* `Matrix.bidiagSweep`, `Matrix.bidiagSweep_def`, `Matrix.bidiagSweep_of_le`,
  `Matrix.bidiagSweep_eq_step_mul`, `Matrix.bidiagSweep_mul_apply`, `Matrix.bidiagSweep_apply`,
  `Matrix.isTotallyNonneg_bidiagSweep`, `Matrix.lowerPascal_eq_prod_bidiagSweep`,
  `Matrix.isTotallyNonneg_lowerPascal`
* `Matrix.det_submatrix_lowerPascal_pos`, `Matrix.det_submatrix_lowerPascal_eq_zero_of_not_le`,
  `Matrix.det_submatrix_lowerPascal_pos_iff`, `Matrix.det_submatrix_lowerPascal_ne_zero`,
  `Matrix.det_submatrix_lowerPascal_ne_zero_iff`
* `Matrix.lowerPascal_totalNonneg_finThree_witness`
-/

public section

namespace Matrix

/-! ### 1. Elementary bidiagonal steps and their minors -/

section BidiagStep

/-- Elementary bidiagonal shear matrix on `Fin n`: `1 + Matrix.single ⟨k + 1, _⟩ ⟨k, _⟩ 1` when
`k + 1 < n`, and `1` otherwise. Left multiplication adds row `k` to row `k + 1`. -/
def bidiagStep (n k : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    Matrix (Fin n) (Fin n) R :=
  if hk : k + 1 < n then
    1 + Matrix.single ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (1 : R)
  else 1

theorem bidiagStep_def (n k : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    bidiagStep n k R =
      if hk : k + 1 < n then
        1 + Matrix.single ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (1 : R)
      else 1 := by rfl

private lemma bidiagStep_of_lt {n k : ℕ} (R : Type*) [Semiring R] [DecidableEq (Fin n)]
    (hk : k + 1 < n) :
    bidiagStep n k R = 1 + Matrix.single ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (1 : R) := by
  rw [bidiagStep_def]; split_ifs; rfl

private lemma bidiagStep_of_not_lt {n k : ℕ} (R : Type*) [Semiring R] [DecidableEq (Fin n)]
    (hk : ¬ k + 1 < n) : bidiagStep n k R = 1 := by
  rw [bidiagStep_def]; exact dite_eq_right_iff.mpr (fun h' ↦ absurd h' hk)

@[simp, grind =] theorem bidiagStep_apply {n k : ℕ} {R : Type*} [Semiring R]
    [DecidableEq (Fin n)] (i j : Fin n) :
    bidiagStep n k R i j =
      if i = j ∨ (k + 1 < n ∧ i.1 = k + 1 ∧ j.1 = k) then 1 else 0 := by
  by_cases hk : k + 1 < n
  · rw [bidiagStep_of_lt R hk]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl rfl) h'),
        Matrix.add_apply, Matrix.one_apply_eq]
      have hne : (⟨k + 1, hk⟩ : Fin n) ≠ i ∨
          (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ i := by
        by_contra hcon; push Not at hcon
        have h1 : k + 1 = i.1 := congrArg Fin.val hcon.1
        have h2 : k = i.1 := congrArg Fin.val hcon.2
        omega
      have hsingle :
          Matrix.single (⟨k + 1, hk⟩ : Fin n) ⟨k, Nat.lt_of_succ_lt hk⟩ (1 : R) i i = 0 := by
        rcases hne with h1 | h2
        · exact Matrix.single_apply_of_row_ne h1 _ _ _
        · exact Matrix.single_apply_of_col_ne _ _ h2 _
      rw [hsingle, add_zero]
    · by_cases hstep : i.1 = k + 1 ∧ j.1 = k
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inr ⟨hk, hstep.1, hstep.2⟩) h'),
          Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
        have hi' : (⟨k + 1, hk⟩ : Fin n) = i := Fin.ext hstep.1.symm
        have hj' : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) = j := Fin.ext hstep.2.symm
        subst hi'; subst hj'
        exact Matrix.single_apply_same _ _ _
      · have hnot_or : ¬ (i = j ∨ k + 1 < n ∧ i.1 = k + 1 ∧ j.1 = k) :=
          fun h ↦ h.elim hij (fun h2 ↦ hstep ⟨h2.2.1, h2.2.2⟩)
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot_or),
          Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
        have hnot : ¬ ((⟨k + 1, hk⟩ : Fin n) = i ∧ (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) = j) := by
          rintro ⟨rfl, rfl⟩; exact hstep ⟨rfl, rfl⟩
        exact Matrix.single_apply_of_ne (i := ⟨k + 1, hk⟩) (j := ⟨k, Nat.lt_of_succ_lt hk⟩)
          (c := (1 : R)) (i' := i) (j' := j) hnot
  · rw [bidiagStep_of_not_lt R hk]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl rfl) h')]
    · rw [Matrix.one_apply_ne hij, ite_eq_right_iff.mpr (fun h' ↦
        absurd h' (fun h ↦ h.elim hij (fun h2 ↦ hk h2.1)))]

/-- Left multiplication by `bidiagStep n k R` adds row `k` to row `k + 1` when `k + 1 < n`,
leaving all other rows unchanged. -/
theorem bidiagStep_mul_apply {n k : ℕ} {R : Type*} [Semiring R] [DecidableEq (Fin n)]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (bidiagStep n k R * A) i j =
      if k + 1 < n ∧ i.1 = k + 1 then
        A i j + A ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j
      else A i j := by
  by_cases hk1 : k + 1 < n
  · rw [bidiagStep_of_lt R hk1, add_mul, one_mul, Matrix.add_apply]
    by_cases hk2 : i.1 = k + 1
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hk1, hk2⟩ h')]
      have hprev : (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin n) =
          ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := Fin.ext (by simp; omega)
      have hi : i = ⟨k + 1, hk1⟩ := Fin.ext hk2
      subst hi; rw [Matrix.single_mul_apply_same, one_mul, hprev]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.2 hk2)]
      have hne : i ≠ ⟨k + 1, hk1⟩ := fun heq ↦ hk2 (congrArg Fin.val heq)
      rw [Matrix.single_mul_apply_of_ne (1 : R) ⟨k + 1, hk1⟩ ⟨k, Nat.lt_of_succ_lt hk1⟩ i j hne A,
        add_zero]
  · rw [bidiagStep_of_not_lt R hk1,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h'.1 hk1), one_mul]

private lemma strictMono_perm_eq_id {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : StrictMono σ) :
    σ = 1 := by
  ext a
  change (σ a).1 = a.1
  have hle : ∀ k : ℕ, ∀ i : Fin m, i.1 = k → k ≤ (σ i).1 := by
    intro k; induction k with
    | zero => intro i _; exact Nat.zero_le _
    | succ k ih =>
      intro i hi
      let j : Fin m := ⟨k, by omega⟩
      have hlt : j < i := by change k < i.1; omega
      have hσ_lt : (σ j).1 < (σ i).1 := hσ hlt
      have hj := ih j rfl
      omega
  have hge : ∀ k : ℕ, ∀ i : Fin m, m - i.1 ≤ k → (σ i).1 ≤ i.1 := by
    intro k; induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_contra hgt; push Not at hgt
      have hlt : i < σ i := hgt
      have hmono : σ i < σ (σ i) := hσ hlt
      have hk : m - (σ i).1 ≤ k := by omega
      have hle' := ih (σ i) hk
      exact absurd hmono (not_lt.mpr hle')
  exact le_antisymm (hge m a (by omega)) (hle a.1 a rfl)

/-- Explicit minor determinant of `bidiagStep n k R`: equals `1` if `rows = cols` or `rows`
differs from `cols` solely by replacing a single entry `k` with `k + 1`, and `0` otherwise. -/
theorem det_submatrix_bidiagStep {R : Type*} [CommRing R] {n k m : ℕ} [DecidableEq (Fin n)]
    {rows cols : Fin m → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((bidiagStep n k R).submatrix rows cols).det =
      if rows = cols ∨
          ∃ b₀ : Fin m, (cols b₀).1 = k ∧ (rows b₀).1 = k + 1 ∧ ∀ b ≠ b₀, rows b = cols b then
        1
      else 0 := by
  classical
  let M := (bidiagStep n k R).submatrix rows cols
  change M.det = _
  split_ifs with hcond
  · have htri : M.IsLowerTriangular := by
      intro a b hab
      have hlt : a < b := hab
      have hval_lt : (rows a).1 < (cols b).1 := by
        rcases hcond with rfl | ⟨b₀, hc₀, hr₀, heq⟩
        · exact hrows hlt
        · by_cases ha : a = b₀
          · subst ha
            have hb : b ≠ a := ne_of_gt hlt
            rw [← heq b hb]
            exact hrows hlt
          · rw [heq a ha]
            exact hcols hlt
      have hne : rows a ≠ cols b := fun h ↦ by rw [h] at hval_lt; exact lt_irrefl _ hval_lt
      have hnot : ¬ (k + 1 < n ∧ (rows a).1 = k + 1 ∧ (cols b).1 = k) := by
        rintro ⟨_, h1, h2⟩; omega
      simp [M, submatrix_apply, bidiagStep_apply, hne, hnot]
    rw [det_of_isLowerTriangular M htri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rcases hcond with rfl | ⟨b₀, hc₀, hr₀, heq⟩
    · simp [M]
    · by_cases ha : a = b₀
      · subst ha
        have hk : k + 1 < n := hr₀ ▸ (rows a).2
        simp [M, submatrix_apply, bidiagStep_apply, hk, hc₀, hr₀]
      · simp [M, submatrix_apply, bidiagStep_apply, heq a ha]
  · rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    suffices hzero : ∃ a : Fin m, M (σ a) a = 0 by
      obtain ⟨a, ha⟩ := hzero
      have hprod : (∏ i : Fin m, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) ha
      rw [hprod, smul_zero]
    by_contra hall; push Not at hall
    have hmem : ∀ a : Fin m,
        rows (σ a) = cols a ∨ (k + 1 < n ∧ (rows (σ a)).1 = k + 1 ∧ (cols a).1 = k) := by
      intro a
      have ha := hall a
      simp only [M, submatrix_apply, bidiagStep_apply] at ha
      by_contra hnot
      exact ha (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    by_cases heq_all : ∀ a, rows (σ a) = cols a
    · have hmono_σ : StrictMono σ := fun a b hab ↦ by
        rw [← hrows.lt_iff_lt, heq_all a, heq_all b]
        exact hcols hab
      have hσ1 : σ = 1 := strictMono_perm_eq_id hmono_σ
      subst hσ1
      exact hcond (Or.inl (funext heq_all))
    · push Not at heq_all
      obtain ⟨b₀, hb₀_ne⟩ := heq_all
      have hb₀ : k + 1 < n ∧ (rows (σ b₀)).1 = k + 1 ∧ (cols b₀).1 = k :=
        (hmem b₀).resolve_left hb₀_ne
      have hother : ∀ b ≠ b₀, rows (σ b) = cols b := by
        intro b hne
        refine (hmem b).resolve_right ?_
        rintro ⟨_, _, hck⟩
        exact hne (hcols.injective (Fin.ext (hck.trans hb₀.2.2.symm)))
      have hmono_comp : StrictMono (rows ∘ σ) := fun a b hab ↦ by
        change (rows (σ a)).1 < (rows (σ b)).1
        by_cases ha : a = b₀
        · subst ha
          have hb : b ≠ a := ne_of_gt hab
          rw [hother b hb, hb₀.2.1]
          have hlt_col : k < (cols b).1 := hb₀.2.2 ▸ hcols hab
          have hne_col : (cols b).1 ≠ k + 1 := by
            intro hcol
            have heq_r : rows (σ b) = rows (σ a) :=
              Fin.ext (by rw [hother b hb, hcol, hb₀.2.1])
            exact hb (σ.injective (hrows.injective heq_r))
          omega
        · by_cases hb : b = b₀
          · subst hb
            rw [hother a ha, hb₀.2.1]
            have hlt_col : (cols a).1 < k := hb₀.2.2 ▸ hcols hab
            omega
          · rw [hother a ha, hother b hb]
            exact hcols hab
      have hmono_σ : StrictMono σ := fun a b hab ↦ hrows.lt_iff_lt.mp (hmono_comp hab)
      have hσ1 : σ = 1 := strictMono_perm_eq_id hmono_σ
      subst hσ1
      exact hcond (Or.inr ⟨b₀, hb₀.2.2, hb₀.2.1, fun b hb ↦ hother b hb⟩)

/-- Every elementary bidiagonal step `bidiagStep n k R` is totally nonnegative. -/
theorem isTotallyNonneg_bidiagStep {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n k : ℕ) [DecidableEq (Fin n)] :
    (bidiagStep n k R).IsTotallyNonneg := by
  intro m rows cols hrows hcols
  rw [det_submatrix_bidiagStep hrows hcols]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

end BidiagStep

/-! ### 2. Bidiagonal sweeps and the Pascal factorization -/

section BidiagSweep

/-- Bidiagonal sweep matrix on `Fin n` starting at `m`: the ordered product
`bidiagStep n m R * bidiagStep n (m + 1) R * ⋯ * bidiagStep n (n - 2) R`. -/
def bidiagSweep (n m : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    Matrix (Fin n) (Fin n) R :=
  ((List.Ico m (n - 1)).map (fun r ↦ bidiagStep n r R)).prod

theorem bidiagSweep_def (n m : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    bidiagSweep n m R = ((List.Ico m (n - 1)).map (fun r ↦ bidiagStep n r R)).prod := by rfl

/-- When `n - 1 ≤ m`, `bidiagSweep n m R` is the identity matrix. -/
theorem bidiagSweep_of_le {n m : ℕ} {R : Type*} [Semiring R] [DecidableEq (Fin n)]
    (h : n - 1 ≤ m) : bidiagSweep n m R = 1 := by
  rw [bidiagSweep_def, List.Ico.eq_nil_of_le h, List.map_nil, List.prod_nil]

/-- Recursive decomposition `bidiagSweep n m R = bidiagStep n m R * bidiagSweep n (m + 1) R`
whenever `m + 1 < n`. -/
theorem bidiagSweep_eq_step_mul {n m : ℕ} {R : Type*} [Semiring R] [DecidableEq (Fin n)]
    (h : m + 1 < n) : bidiagSweep n m R = bidiagStep n m R * bidiagSweep n (m + 1) R := by
  rw [bidiagSweep_def, bidiagSweep_def, List.Ico.eq_cons (by omega), List.map_cons,
    List.prod_cons]

/-- Left multiplication by `bidiagSweep n m R` adds row `i - 1` to row `i` simultaneously for all
`m < i`, leaving rows `i ≤ m` unchanged. -/
theorem bidiagSweep_mul_apply {n m : ℕ} {R : Type*} [Semiring R] [DecidableEq (Fin n)]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (bidiagSweep n m R * A) i j =
      if m < i.1 then A i j + A ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j
      else A i j := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, (n - 1) - m = d →
      ∀ (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
        (bidiagSweep n m R * A) i j =
          if m < i.1 then A i j + A ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j
          else A i j from
    h ((n - 1) - m) m rfl A i j
  intro d
  induction d with
  | zero =>
    intro m hd A i j
    have hm : n - 1 ≤ m := by omega
    rw [bidiagSweep_of_le hm, one_mul]
    exact (ite_eq_right_iff.mpr (fun hgt ↦ absurd hgt (by omega))).symm
  | succ d ih =>
    intro m hd A i j
    have hm_lt : m + 1 < n := by omega
    rw [bidiagSweep_eq_step_mul hm_lt, Matrix.mul_assoc, bidiagStep_mul_apply]
    have hrec := ih (m + 1) (by omega) A
    by_cases hgt : m < i.1
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hgt h')]
      by_cases hi1 : i.1 = m + 1
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hm_lt, hi1⟩ h'),
          hrec i j, hrec ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j]
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega)),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by simp; omega))]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.2 hi1), hrec i j]
        exact ite_eq_left_iff.mpr (fun h' ↦ absurd (by omega : m + 1 < i.1) h')
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hgt),
        ite_eq_right_iff.mpr (fun h' ↦ absurd (by omega : m < i.1) (by omega : ¬ m < i.1)),
        hrec i j]
      exact ite_eq_right_iff.mpr (fun h' ↦ absurd (by omega : m < i.1) hgt)

/-- Entrywise formula for `bidiagSweep n m R`. -/
@[simp, grind =] theorem bidiagSweep_apply {n m : ℕ} {R : Type*} [Semiring R]
    [DecidableEq (Fin n)] (i j : Fin n) :
    bidiagSweep n m R i j = if i = j ∨ (m < i.1 ∧ i.1 = j.1 + 1) then 1 else 0 := by
  have h := bidiagSweep_mul_apply (n := n) (m := m) (1 : Matrix (Fin n) (Fin n) R) i j
  rw [Matrix.mul_one] at h
  rw [h]
  by_cases hm : m < i.1
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hm h')]
    by_cases hij : i = j
    · subst hij
      have hne : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) ≠ i := fun h' ↦ by
        have hval : i.1 - 1 = i.1 := congrArg Fin.val h'
        omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl rfl) h'),
        Matrix.one_apply_eq, Matrix.one_apply_ne hne, add_zero]
    · by_cases hij' : i.1 = j.1 + 1
      · have h1 : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) = j :=
          Fin.ext (by simp; omega)
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inr ⟨hm, hij'⟩) h'),
          Matrix.one_apply_ne hij, zero_add, h1, Matrix.one_apply_eq]
      · have hne2 : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) ≠ j :=
          fun h' ↦ hij' (by have hval : i.1 - 1 = j.1 := congrArg Fin.val h'; omega)
        rw [ite_eq_right_iff.mpr (fun h' ↦
            absurd h' (fun h ↦ h.elim hij (fun h2 ↦ hij' h2.2))),
          Matrix.one_apply_ne hij, Matrix.one_apply_ne hne2, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hm)]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl rfl) h')]
    · rw [Matrix.one_apply_ne hij, ite_eq_right_iff.mpr (fun h' ↦
        absurd h' (fun h ↦ h.elim hij (fun h2 ↦ hm h2.1)))]

/-- Every bidiagonal sweep `bidiagSweep n m R` is totally nonnegative. -/
theorem isTotallyNonneg_bidiagSweep {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n m : ℕ) [DecidableEq (Fin n)] :
    (bidiagSweep n m R).IsTotallyNonneg := by
  rw [bidiagSweep_def]
  induction List.Ico m (n - 1) with
  | nil => simp [IsTotallyNonneg.one]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isTotallyNonneg_bidiagStep n r).mul ih

private def pascalSweepProd (n t : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    Matrix (Fin n) (Fin n) R :=
  ((List.range t).reverse.map (fun m ↦ bidiagSweep n m R)).prod

private lemma pascalSweepProd_zero (n : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    pascalSweepProd n 0 R = 1 := by
  simp [pascalSweepProd]

private lemma pascalSweepProd_succ (n t : ℕ) (R : Type*) [Semiring R] [DecidableEq (Fin n)] :
    pascalSweepProd n (t + 1) R = bidiagSweep n t R * pascalSweepProd n t R := by
  simp [pascalSweepProd, List.range_succ]

private lemma pascalSweepProd_invariant (n t : ℕ) (R : Type*) [Semiring R]
    [DecidableEq (Fin n)] (ht : t ≤ n) (i j : Fin n) :
    pascalSweepProd n t R i j =
      if i.1 < t then (i.1.choose j.1 : R)
      else if j.1 ≤ i.1 ∧ i.1 - j.1 ≤ t then (t.choose (i.1 - j.1) : R) else 0 := by
  induction t generalizing i j with
  | zero =>
    rw [pascalSweepProd_zero]
    split_ifs with h1 h2
    · omega
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · have hij : i ≠ j := fun h' ↦ h2 (by subst h'; omega)
      simp [hij]
  | succ t ih =>
    rw [pascalSweepProd_succ, bidiagSweep_mul_apply]
    have ht' : t ≤ n := Nat.le_of_succ_le ht
    by_cases hgt : t < i.1
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hgt h'), ih ht' i j,
        ih ht' ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j]
      have h1 : ¬ i.1 < t := by omega
      have h2 : ¬ (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n).1 < t := by
        simp; omega
      have h3 : ¬ i.1 < t + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
      change (if j.1 ≤ i.1 ∧ i.1 - j.1 ≤ t then (t.choose (i.1 - j.1) : R) else 0) +
          (if j.1 ≤ i.1 - 1 ∧ i.1 - 1 - j.1 ≤ t then (t.choose (i.1 - 1 - j.1) : R) else 0) =
        if j.1 ≤ i.1 ∧ i.1 - j.1 ≤ t + 1 then ((t + 1).choose (i.1 - j.1) : R) else 0
      by_cases hji : j.1 ≤ i.1
      · by_cases hj0 : j.1 = i.1
        · split_ifs <;> try omega
          simp [hj0]
        · by_cases hle : i.1 - j.1 ≤ t
          · split_ifs <;> try omega
            obtain ⟨d, hd⟩ : ∃ d, i.1 - j.1 = d + 1 := ⟨i.1 - j.1 - 1, by omega⟩
            have hd_prev : i.1 - 1 - j.1 = d := by omega
            rw [hd, hd_prev, add_comm (t.choose (d + 1) : R), ← Nat.cast_add,
              Nat.choose_succ_succ]
          · by_cases heq : i.1 - j.1 = t + 1
            · split_ifs <;> try omega
              have hprev_d : i.1 - 1 - j.1 = t := by omega
              rw [hprev_d, heq, Nat.choose_self, Nat.choose_self, zero_add]
            · split_ifs <;> try omega
              simp
      · split_ifs <;> try omega
        simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hgt), ih ht' i j]
      have hlt_succ : i.1 < t + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt_succ h)]
      by_cases hit : i.1 < t
      · exact ite_eq_left_iff.mpr (fun h ↦ absurd hit h)
      · have hit_eq : i.1 = t := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hit)]
        by_cases hji : j.1 ≤ t
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j.1 ≤ i.1 ∧ i.1 - j.1 ≤ t) h),
            hit_eq, Nat.choose_symm hji]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hit_eq ▸ h.1) hji), hit_eq,
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- **Bidiagonal factorization of the lower-triangular Pascal matrix**: the `n × n`
lower-triangular Pascal matrix `Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)` equals the
ordered product `bidiagSweep n (n - 2) R * ⋯ * bidiagSweep n 0 R`. -/
theorem lowerPascal_eq_prod_bidiagSweep (n : ℕ) (R : Type*) [Semiring R]
    [DecidableEq (Fin n)] :
    (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)) =
      ((List.range (n - 1)).reverse.map (fun m ↦ bidiagSweep n m R)).prod := by
  change (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)) = pascalSweepProd n (n - 1) R
  cases n with
  | zero =>
    ext i; exact Fin.elim0 i
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hprod : pascalSweepProd (k + 1) (k + 1) R = pascalSweepProd (k + 1) k R := by
      rw [pascalSweepProd_succ, bidiagSweep_of_le (by omega), one_mul]
    rw [← hprod]
    ext i j
    rw [Matrix.of_apply, pascalSweepProd_invariant (k + 1) (k + 1) R le_rfl i j]
    exact (ite_eq_left_iff.mpr (fun h ↦ absurd i.2 h)).symm

/-- The `n × n` lower-triangular Pascal matrix is totally nonnegative over any linearly strictly
ordered commutative ring. -/
theorem isTotallyNonneg_lowerPascal (n : ℕ) (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).IsTotallyNonneg := by
  classical
  rw [lowerPascal_eq_prod_bidiagSweep n R]
  induction (List.range (n - 1)).reverse with
  | nil => simp [IsTotallyNonneg.one]
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isTotallyNonneg_bidiagSweep n m).mul ih

end BidiagSweep

/-! ### 3. Positivity and nonvanishing of admissible Pascal minors -/

section AdmissibleMinors

private lemma isTotallyNonneg_pascalSweepProd {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n t : ℕ) [DecidableEq (Fin n)] :
    (pascalSweepProd n t R).IsTotallyNonneg := by
  induction t with
  | zero => rw [pascalSweepProd_zero]; exact IsTotallyNonneg.one
  | succ t ih => rw [pascalSweepProd_succ]; exact (isTotallyNonneg_bidiagSweep n t).mul ih

private lemma det_submatrix_bidiagSweep_eq_one {R : Type*} [CommRing R] {n t m : ℕ}
    [DecidableEq (Fin n)] {rows cols : Fin m → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols)
    (hstep : ∀ s : Fin m, rows s = cols s ∨ (t < (rows s).1 ∧ (rows s).1 = (cols s).1 + 1)) :
    ((bidiagSweep n t R).submatrix rows cols).det = 1 := by
  classical
  let M := (bidiagSweep n t R).submatrix rows cols
  change M.det = 1
  rw [Matrix.det_apply]
  have hdiag : ∀ a : Fin m, M a a = 1 := fun a ↦ by
    simp only [M, submatrix_apply, bidiagSweep_apply]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (hstep a) h)
  have hσ_eq : ∀ σ : Equiv.Perm (Fin m), (∀ a : Fin m, M (σ a) a ≠ 0) → σ = 1 := by
    intro σ hnz
    have hbd_rows : ∀ s : Fin m, (cols s).1 ≤ (rows s).1 ∧ (rows s).1 ≤ (cols s).1 + 1 := by
      intro s
      rcases hstep s with heq | ⟨_, heq⟩
      · rw [heq]; omega
      · omega
    have hbd_perm : ∀ s : Fin m,
        (cols s).1 ≤ (rows (σ s)).1 ∧ (rows (σ s)).1 ≤ (cols s).1 + 1 := by
      intro s
      have hs := hnz s
      simp only [M, submatrix_apply, bidiagSweep_apply] at hs
      have hcond :
          rows (σ s) = cols s ∨ (t < (rows (σ s)).1 ∧ (rows (σ s)).1 = (cols s).1 + 1) := by
        by_contra hnot
        exact hs (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
      rcases hcond with heq | ⟨_, heq⟩
      · rw [heq]; omega
      · omega
    have hno_lt : ∀ k : ℕ, ∀ s : Fin m, m - s.1 ≤ k → ¬ (s < σ s) := by
      intro k; induction k with
      | zero => intro s hs; omega
      | succ k ih =>
        intro s hs hlt
        have hs1 : s.1 + 1 < m := lt_of_le_of_lt hlt (σ s).2
        let s' : Fin m := ⟨s.1 + 1, hs1⟩
        have hs'_le : s' ≤ σ s := hlt
        have hlt_val : (rows s).1 < (rows (σ s)).1 := hrows hlt
        have hcol_s_eq : (rows (σ s)).1 = (cols s).1 + 1 := by
          have := (hbd_rows s).1
          have := (hbd_perm s).2
          omega
        have hs'_eq : s' = σ s := by
          rcases lt_or_eq_of_le hs'_le with hlt' | heq
          · have h1 : (rows s').1 < (rows (σ s)).1 := hrows hlt'
            have h2 : (cols s).1 < (cols s').1 :=
              hcols (show s < s' by change s.1 < s.1 + 1; omega)
            have h3 := (hbd_rows s').1
            omega
          · exact heq
        have hne_fix : σ s' ≠ s' := by
          intro hfix
          exact (show s ≠ s' from Fin.ne_of_lt (by change s.1 < s.1 + 1; omega))
            (σ.injective (hs'_eq.symm.trans hfix.symm))
        have hs'_lt : s' < σ s' := by
          by_contra hnot_lt
          have hle : σ s' ≤ s' := not_lt.mp hnot_lt
          have hle_s : σ s' ≤ s := by
            have := lt_of_le_of_ne hle hne_fix
            change (σ s').1 < s.1 + 1 at this
            change (σ s').1 ≤ s.1
            omega
          have h1 : (rows (σ s')).1 ≤ (rows s).1 := hrows.monotone hle_s
          have h2 : (cols s).1 < (cols s').1 :=
            hcols (show s < s' by change s.1 < s.1 + 1; omega)
          have h3 := (hbd_perm s').1
          omega
        exact ih s' (by change m - (s.1 + 1) ≤ k; omega) hs'_lt
    have hle_all : ∀ s : Fin m, σ s ≤ s := fun s ↦ not_lt.mp (hno_lt m s (by omega))
    ext s
    change (σ s).1 = s.1
    suffices hfix : ∀ k : ℕ, ∀ a : Fin m, a.1 ≤ k → σ a = a from
      congrArg Fin.val (hfix s.1 s le_rfl)
    intro k; induction k with
    | zero =>
      intro a ha
      have hle := hle_all a
      exact Fin.ext (by omega)
    | succ k ih =>
      intro a ha
      rcases lt_or_eq_of_le (hle_all a) with hlt | heq
      · have hbk : (σ a).1 ≤ k := by change (σ a).1 < a.1 at hlt; omega
        have hfix := ih (σ a) hbk
        exact σ.injective hfix
      · exact heq
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp [hdiag]
  · intro σ _ hne
    by_cases hnz : ∀ a : Fin m, M (σ a) a ≠ 0
    · exact absurd (hσ_eq σ hnz) hne
    · push Not at hnz
      obtain ⟨a, ha⟩ := hnz
      have hprod : (∏ i : Fin m, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) ha
      rw [hprod, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

private lemma det_submatrix_pascalSweepProd_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n t : ℕ) [DecidableEq (Fin n)] :
    ∀ {m : ℕ} {rows cols : Fin m → Fin n}, StrictMono rows → StrictMono cols →
      (∀ s : Fin m, (cols s).1 ≤ (rows s).1 ∧ (rows s).1 ≤ (cols s).1 + t) →
      0 < ((pascalSweepProd n t R).submatrix rows cols).det := by
  induction t with
  | zero =>
    intro m rows cols _ hcols hadm
    have heq : rows = cols := funext fun s ↦ Fin.ext (by have := hadm s; omega)
    subst heq
    have hsub : (pascalSweepProd n 0 R).submatrix rows rows = 1 := by
      rw [pascalSweepProd_zero]
      ext a b
      simp [Matrix.one_apply, hcols.injective.eq_iff]
    rw [hsub, det_one]
    exact zero_lt_one
  | succ t ih =>
    intro m rows cols hrows hcols hadm
    rw [pascalSweepProd_succ, det_submatrix_mul_eq_sum_powersetCard]
    let mid : Fin m → Fin n := fun s ↦
      if h : (rows s).1 = (cols s).1 + (t + 1) then ⟨(rows s).1 - 1, by omega⟩ else rows s
    have hmid_bd : ∀ s : Fin m, (cols s).1 ≤ (mid s).1 ∧ (mid s).1 ≤ (cols s).1 + t := by
      intro s
      have hs := hadm s
      dsimp only [mid]
      split_ifs with h
      · simp; omega
      · omega
    have hmid_mono : StrictMono mid := by
      intro s₁ s₂ hs
      change (mid s₁).1 < (mid s₂).1
      dsimp only [mid]
      split_ifs with h1 h2
      · have hc : (cols s₁).1 < (cols s₂).1 := hcols hs
        simp; omega
      · have hc : (cols s₁).1 < (cols s₂).1 := hcols hs
        have hr : (rows s₁).1 < (rows s₂).1 := hrows hs
        simp; omega
      · have hc : (cols s₁).1 < (cols s₂).1 := hcols hs
        have h1' := (hadm s₁).2
        simp; omega
      · exact hrows hs
    have hstep : ∀ s : Fin m,
        rows s = mid s ∨ (t < (rows s).1 ∧ (rows s).1 = (mid s).1 + 1) := by
      intro s
      dsimp only [mid]
      split_ifs with h
      · right; refine ⟨by omega, by simp; omega⟩
      · left; rfl
    let s₀ : Finset (Fin n) := Finset.univ.image mid
    have hs₀ : s₀.card = m := by
      rw [Finset.card_image_of_injective _ hmid_mono.injective, Finset.card_fin]
    let x₀ : {s : Finset (Fin n) // s.card = m} := ⟨s₀, hs₀⟩
    have hemb : (x₀.1.orderEmbOfFin x₀.2 : Fin m → Fin n) = mid := by
      refine (x₀.1.orderEmbOfFin x₀.2).strictMono.eq_of_range_eq hmid_mono ?_
      ext y
      simp [x₀, s₀, Finset.range_orderEmbOfFin]
    let f : {s : Finset (Fin n) // s.card = m} → R := fun s ↦
      ((bidiagSweep n t R).submatrix rows (s.1.orderEmbOfFin s.2)).det *
        ((pascalSweepProd n t R).submatrix (s.1.orderEmbOfFin s.2) cols).det
    change 0 < ∑ s : {s : Finset (Fin n) // s.card = m}, f s
    have hpos_term : 0 < f x₀ := by
      dsimp only [f]
      rw [hemb, det_submatrix_bidiagSweep_eq_one hrows hmid_mono hstep, one_mul]
      exact ih hmid_mono hcols hmid_bd
    have hnonneg : ∀ s : {s : Finset (Fin n) // s.card = m}, 0 ≤ f s := fun s ↦
      mul_nonneg
        (isTotallyNonneg_bidiagSweep n t hrows (s.1.orderEmbOfFin s.2).strictMono)
        (isTotallyNonneg_pascalSweepProd n t (s.1.orderEmbOfFin s.2).strictMono hcols)
    exact lt_of_lt_of_le hpos_term
      (Finset.single_le_sum (fun s _ ↦ hnonneg s) (Finset.mem_univ x₀))

/-- **Positivity of admissible minors of the lower-triangular Pascal matrix**: over any linearly
strictly ordered commutative ring, every `m × m` minor of
`Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)` with `StrictMono` row and column maps
satisfying `(cols s).1 ≤ (rows s).1` for all `s` is strictly positive. -/
theorem det_submatrix_lowerPascal_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n m : ℕ} {rows cols : Fin m → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hadm : ∀ s : Fin m, (cols s).1 ≤ (rows s).1) :
    0 < ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).submatrix rows cols).det := by
  classical
  rw [lowerPascal_eq_prod_bidiagSweep n R]
  refine det_submatrix_pascalSweepProd_pos n (n - 1) hrows hcols fun s ↦ ?_
  exact ⟨hadm s, by have := (rows s).2; omega⟩

/-- Every non-admissible minor of the lower-triangular Pascal matrix (where
`(rows s₀).1 < (cols s₀).1` for some `s₀`) vanishes identically over any commutative ring `R`. -/
theorem det_submatrix_lowerPascal_eq_zero_of_not_le {R : Type*} [CommRing R] {n m : ℕ}
    {rows cols : Fin m → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hnot : ¬ ∀ s : Fin m, (cols s).1 ≤ (rows s).1) :
    ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).submatrix rows cols).det = 0 := by
  push Not at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hzero : ∃ b : Fin m, s₀ ≤ b ∧ σ b ≤ s₀ by
    obtain ⟨b, hb1, hb2⟩ := hzero
    have hlt : (rows (σ b)).1 < (cols b).1 :=
      lt_of_le_of_lt (hrows.monotone hb2) (lt_of_lt_of_le hs₀ (hcols.monotone hb1))
    have hentry :
        ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).submatrix rows cols) (σ b) b =
          0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    have hprod :
        (∏ i : Fin m,
          ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).submatrix rows cols) (σ i) i) =
          0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) hentry
    rw [hprod, smul_zero]
  by_contra hall; push Not at hall
  let S : Finset (Fin m) := Finset.univ.filter (fun b : Fin m ↦ s₀ ≤ b)
  let T : Finset (Fin m) := Finset.univ.filter (fun a : Fin m ↦ s₀ < a)
  have himg : S.image σ ⊆ T := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨b, hbS, rfl⟩ := ha
    rw [Finset.mem_filter] at hbS ⊢
    exact ⟨Finset.mem_univ _, hall b hbS.2⟩
  have hcard : S.card ≤ T.card := by
    simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card himg
  have hS : S.card = m - s₀.1 := by
    have heq : S = Finset.univ.filter (fun b : Fin m ↦ s₀.1 ≤ b.1) := rfl
    rw [heq]
    have hcard_eq : (Finset.univ.filter (fun b : Fin m ↦ s₀.1 ≤ b.1)).card =
        (Finset.Ico s₀.1 m).card := by
      refine Finset.card_bij (fun b _ ↦ b.1) ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_filter] at hb; exact Finset.mem_Ico.mpr ⟨hb.2, b.2⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hcard_eq, Nat.card_Ico]
  have hT : T.card = m - (s₀.1 + 1) := by
    have heq : T = Finset.univ.filter (fun a : Fin m ↦ s₀.1 + 1 ≤ a.1) := by
      ext a
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.succ_le_iff
    rw [heq]
    have hcard_eq : (Finset.univ.filter (fun a : Fin m ↦ s₀.1 + 1 ≤ a.1)).card =
        (Finset.Ico (s₀.1 + 1) m).card := by
      refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_filter] at ha; exact Finset.mem_Ico.mpr ⟨ha.2, a.2⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hcard_eq, Nat.card_Ico]
  have hlt_s0 : s₀.1 < m := s₀.2
  omega

/-- Exact characterization of strictly positive minors of the lower-triangular Pascal matrix over
any linearly strictly ordered commutative ring. -/
theorem det_submatrix_lowerPascal_pos_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n m : ℕ} {rows cols : Fin m → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : R)).submatrix rows cols).det ↔
      ∀ s : Fin m, (cols s).1 ≤ (rows s).1 := by
  refine ⟨fun hpos ↦ ?_, fun hadm ↦ det_submatrix_lowerPascal_pos hrows hcols hadm⟩
  by_contra hnot
  rw [det_submatrix_lowerPascal_eq_zero_of_not_le hrows hcols hnot] at hpos
  exact lt_irrefl 0 hpos

/-- **Nonvanishing of admissible minors of the lower-triangular Pascal matrix in characteristic
zero**: over any characteristic-zero commutative ring (in particular any characteristic-zero field),
every admissible minor of `Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)` is nonzero. -/
theorem det_submatrix_lowerPascal_ne_zero {F : Type*} [CommRing F] [CharZero F] {n m : ℕ}
    {rows cols : Fin m → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hadm : ∀ s : Fin m, (cols s).1 ≤ (rows s).1) :
    ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)).submatrix rows cols).det ≠ 0 := by
  have hmap :
      (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : ℤ)).map (Int.castRingHom F) =
        Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F) := by
    ext i j; simp
  have hdet :
      (((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : ℤ)).submatrix rows cols).det : F) =
        ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)).submatrix rows cols).det := by
    have h := (Int.castRingHom F).map_det_submatrix
      (Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : ℤ)) rows cols
    change (((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : ℤ)).submatrix
        rows cols).det : F) =
      (((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : ℤ)).map
        (Int.castRingHom F)).submatrix rows cols).det at h
    rwa [hmap] at h
  rw [← hdet, ne_eq, Int.cast_eq_zero]
  exact ne_of_gt (det_submatrix_lowerPascal_pos (R := ℤ) hrows hcols hadm)

/-- Exact characterization of nonvanishing minors of the lower-triangular Pascal matrix over any
characteristic-zero commutative ring. -/
theorem det_submatrix_lowerPascal_ne_zero_iff {F : Type*} [CommRing F] [CharZero F] {n m : ℕ}
    {rows cols : Fin m → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((Matrix.of fun (i j : Fin n) ↦ (i.1.choose j.1 : F)).submatrix rows cols).det ≠ 0 ↔
      ∀ s : Fin m, (cols s).1 ≤ (rows s).1 := by
  refine ⟨fun hne ↦ ?_, fun hadm ↦ det_submatrix_lowerPascal_ne_zero hrows hcols hadm⟩
  by_contra hnot
  exact hne (det_submatrix_lowerPascal_eq_zero_of_not_le hrows hcols hnot)

end AdmissibleMinors

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Concrete `Fin 3` witness over `ℝ`: the `3 × 3` lower-triangular Pascal matrix is totally
nonnegative, its admissible `2 × 2` minor on rows `(1, 2)` and columns `(0, 1)` is strictly
positive (`= 1`), its non-admissible minor on rows `(0, 2)` and columns `(1, 2)` vanishes, and
hence it is not totally positive. -/
theorem lowerPascal_totalNonneg_finThree_witness :
    (Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).IsTotallyNonneg ∧
      0 < ((Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).submatrix ![1, 2] ![0, 1]).det ∧
      ((Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).submatrix ![0, 2] ![1, 2]).det = 0 ∧
      ¬ (Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).IsTotallyPositive := by
  have hTN : (Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).IsTotallyNonneg :=
    isTotallyNonneg_lowerPascal 3 ℝ
  have hr1 : StrictMono (![1, 2] : Fin 2 → Fin 3) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc1 : StrictMono (![0, 1] : Fin 2 → Fin 3) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hr2 : StrictMono (![0, 2] : Fin 2 → Fin 3) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc2 : StrictMono (![1, 2] : Fin 2 → Fin 3) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hpos :
      0 < ((Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).submatrix ![1, 2] ![0, 1]).det :=
    det_submatrix_lowerPascal_pos hr1 hc1 (fun s ↦ by fin_cases s <;> decide)
  have hzero :
      ((Matrix.of fun (i j : Fin 3) ↦ (i.1.choose j.1 : ℝ)).submatrix ![0, 2] ![1, 2]).det = 0 :=
    det_submatrix_lowerPascal_eq_zero_of_not_le hr2 hc2 (fun h ↦ absurd (h 0) (by decide))
  refine ⟨hTN, hpos, hzero, fun hTP ↦ ?_⟩
  have h01 := hTP.entry_pos (0 : Fin 3) (1 : Fin 3)
  simp at h01

end Witnesses

end Matrix
