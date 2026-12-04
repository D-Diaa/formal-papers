module

public import PaperLib.Analysis.SignRegularity.TotalNegativity
public import PaperLib.Analysis.SignRegularity.Density

import PaperLib.LinearAlgebra.Determinant.Condensation

/-!
# Karlin–Fekete Contiguous-Minor Criterion, Block Sums, and Order-`r` Density

This module establishes Karlin's contiguous-minor criterion for order-bounded and full total
negativity over ordered rings, positive and nonnegative column block-sum closure, closedness and
order-`r` Gantmacher–Krein density of totally negative matrices in totally non-positive matrices,
and the existence of `r × r` matrices that are totally negative of order `r - 1` with strictly
positive determinant.

## Main declarations

* Contiguous-minor predicates & Karlin–Fekete criterion:
  `Matrix.HasNegContiguousMinorsOfOrder`, `Matrix.hasNegContiguousMinorsOfOrder_def`,
  `Matrix.HasNegContiguousMinors`, `Matrix.hasNegContiguousMinors_def`,
  `Matrix.isTotallyNegativeOfOrder_iff_hasNegContiguousMinorsOfOrder`,
  `Matrix.isTotallyNegative_iff_hasNegContiguousMinors`.
* Positive column block-sum closure:
  `Matrix.IsSignRegularWith.colBlockSum`,
  `Matrix.IsStrictlySignRegularWith.colBlockSum`,
  `Matrix.IsTotallyNegativeOfOrder.colBlockSum`,
  `Matrix.IsTotallyNegative.colBlockSum`,
  `Matrix.IsTotallyNonposOfOrder.colBlockSum`,
  `Matrix.IsTotallyNonposRect.colBlockSum`.
* Closedness & order-`r` Gantmacher–Krein density:
  `Matrix.isClosed_isTotallyNonposOfOrder`,
  `Matrix.isClosed_isTotallyNonposRect`,
  `Matrix.exists_isTotallyNegativeOfOrder_abs_sub_lt`,
  `Matrix.exists_tendsto_isTotallyNegativeOfOrder`,
  `Matrix.exists_isTotallyNegative_abs_sub_lt`,
  `Matrix.exists_tendsto_isTotallyNegative`.
* Existence of `TN_{r-1}` matrices with positive determinant:
  `Matrix.exists_isTotallyNegativeOfOrder_pred_det_pos`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

private lemma card_le_min_of_strictMono'' {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

/-! ### 1. Private order-bounded sign-regularity helpers -/

section PrivateOrderHelpers

private def HasSignOrderWith {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (ε k : R) * (A.submatrix rows cols).det

private def HasStrictSignOrderWith {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (ε k : R) * (A.submatrix rows cols).det

private def HasStrictSignContiguousOrderWith {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 < (ε k : R) * (A.contiguousSubmatrix k hi hj).det

private lemma hasStrictSignOrderWith_neg_one_iff {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] (r : ℕ) (A : Matrix ι κ R) :
    HasStrictSignOrderWith r (fun _ ↦ -1) A ↔ A.IsTotallyNegativeOfOrder r := by
  constructor
  · intro hA k hk1 hkr rows cols hr hc
    simpa [neg_pos] using hA hk1 hkr hr hc
  · intro hA k hk1 hkr rows cols hr hc
    simpa [neg_pos] using hA hk1 hkr hr hc

private lemma hasSignOrderWith_neg_one_iff {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] (r : ℕ) (A : Matrix ι κ R) :
    HasSignOrderWith r (fun _ ↦ -1) A ↔ A.IsTotallyNonposOfOrder r := by
  constructor
  · intro hA k hk1 hkr rows cols hr hc
    simpa [neg_nonneg] using hA hk1 hkr hr hc
  · intro hA k hk1 hkr rows cols hr hc
    simpa [neg_nonneg] using hA hk1 hkr hr hc

private lemma hasStrictSignOrderWith_of_full {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) (r : ℕ) : HasStrictSignOrderWith r ε A :=
  fun _ hk1 _ _ _ hr hc ↦ hA hk1 hr hc

private lemma hasSignOrderWith_of_full {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) (r : ℕ) : HasSignOrderWith r ε A :=
  fun _ hk1 _ _ _ hr hc ↦ hA hk1 hr hc

private lemma isStrictlySignRegularWith_iff_order {m n r : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsStrictlySignRegularWith ε ↔ HasStrictSignOrderWith r ε A :=
  ⟨fun h ↦ hasStrictSignOrderWith_of_full h r, fun h _ hk1 _ _ hr' hc' ↦
    h hk1 ((card_le_min_of_strictMono'' hr' hc').trans hr) hr' hc'⟩

end PrivateOrderHelpers

/-! ### 2. Contiguous-minor predicates and the Karlin–Fekete criterion -/

section ContiguousPredicates

variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

/-- Every contiguous `k × k` minor of `A` with `1 ≤ k ≤ r` has strictly negative determinant. -/
def HasNegContiguousMinorsOfOrder (r : ℕ) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    (A.contiguousSubmatrix k hi hj).det < 0

/-- Characterization of `Matrix.HasNegContiguousMinorsOfOrder` in terms of contiguous `k × k`
minors (`1 ≤ k ≤ r`). -/
theorem hasNegContiguousMinorsOfOrder_def (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    A.HasNegContiguousMinorsOfOrder r ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        (A.contiguousSubmatrix k hi hj).det < 0 :=
  Iff.rfl

/-- Every contiguous `k × k` minor of `A` (`k ≥ 1`) has strictly negative determinant. -/
def HasNegContiguousMinors (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    (A.contiguousSubmatrix k hi hj).det < 0

/-- Characterization of `Matrix.HasNegContiguousMinors` in terms of all nonempty contiguous
square minors. -/
theorem hasNegContiguousMinors_def (A : Matrix (Fin m) (Fin n) R) :
    A.HasNegContiguousMinors ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        (A.contiguousSubmatrix k hi hj).det < 0 :=
  Iff.rfl

private lemma hasStrictSignContiguousOrderWith_neg_one_iff [IsOrderedAddMonoid R] (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    HasStrictSignContiguousOrderWith r (fun _ ↦ -1) A ↔ A.HasNegContiguousMinorsOfOrder r := by
  constructor
  · intro h k hk1 hkr i₀ j₀ hi hj
    simpa [neg_pos] using h hk1 hkr hi hj
  · intro h k hk1 hkr i₀ j₀ hi hj
    simpa [neg_pos] using h hk1 hkr hi hj

end ContiguousPredicates

section KarlinFekete

private lemma det_appendSingleLastCol' {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.1 + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol' {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j; simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private lemma karlin_three_term_identity {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : interiorCore M = B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [interiorCore_apply, M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.1 + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol' B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol' B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol' (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol' B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol' (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.1 + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.1 + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (s + 2) = q.1 + (s + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.1 + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (s + 1) = q.1 + (s + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

private lemma strictMono_fin_step_le' {m k : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) : (f ⟨a, by omega⟩).1 + (b - a) ≤ (f ⟨b, by omega⟩).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hlt := hf (show (⟨a + d, by omega⟩ : Fin (k + 1)) < ⟨a + (d + 1), by omega⟩ by
      change a + d < a + (d + 1); omega)
    exact Nat.le_trans (Nat.succ_le_succ h1) hlt

private lemma exists_insert_strictMono' {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    (hrows : StrictMono rows) (hspan : s + 1 < (rows (Fin.last (s + 1))).1 - (rows 0).1) :
    ∃ (rows' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono rows' ∧ rows' 0 = rows 0 ∧
      rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1)) ∧
      rows' ∘ q.castSucc.succ.succAbove = rows := by
  have hgap : ∃ a : Fin (s + 1), (rows a.castSucc).1 + 1 < (rows a.succ).1 := by
    by_contra hall; push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (rows ⟨t, by omega⟩).1 ≤ (rows 0).1 + t := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by omega⟩; have hprev := ih (by omega)
        change (rows ⟨t + 1, by omega⟩).1 ≤ (rows ⟨t, by omega⟩).1 + 1 at hstep; omega
    have hlast := hle (s + 1) le_rfl
    change (rows (Fin.last (s + 1))).1 ≤ (rows 0).1 + (s + 1) at hlast; omega
  obtain ⟨q, hq⟩ := hgap
  let rows' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.1 < q.1 + 1 then rows ⟨i.1, by omega⟩
    else if heq : i.1 = q.1 + 1 then ⟨(rows q.castSucc).1 + 1, by omega⟩
    else rows ⟨i.1 - 1, by omega⟩
  have hmono : StrictMono rows' := fun i j hij ↦ by
    have hval : i.1 < j.1 := hij
    simp only [rows']
    split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hrows (show (⟨i.1, _⟩ : Fin (s + 2)) < ⟨j.1, _⟩ from hval)
    · have hle : (rows ⟨i.1, by omega⟩).1 ≤ (rows q.castSucc).1 :=
        hrows.monotone (Nat.le_of_lt_succ hi1)
      change (rows ⟨i.1, by omega⟩).1 < (rows q.castSucc).1 + 1; omega
    · exact hrows (show (⟨i.1, _⟩ : Fin (s + 2)) < ⟨j.1 - 1, _⟩ by change i.1 < j.1 - 1; omega)
    · omega
    · omega
    · have hle := hrows.monotone (show q.succ ≤ (⟨j.1 - 1, by omega⟩ : Fin (s + 2)) by
        change q.1 + 1 ≤ j.1 - 1; omega)
      change (rows q.castSucc).1 + 1 < (rows ⟨j.1 - 1, by omega⟩).1; omega
    · omega
    · omega
    · exact hrows (show (⟨i.1 - 1, _⟩ : Fin (s + 2)) < ⟨j.1 - 1, _⟩ by
        change i.1 - 1 < j.1 - 1; omega)
  refine ⟨rows', q, hmono, by simp [rows'], ?_, ?_⟩
  · simp only [rows', Fin.val_last]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  · ext i; simp only [Function.comp_apply, rows']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.1 < q.1 + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.1 + 1 ≤ i.1 := hge
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]; simp

private lemma karlin_rows_step {m n s : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (ε : ℕ → ℤˣ) {A : Matrix (Fin m) (Fin n) R}
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 1) ≤ n),
      StrictMono rows →
      0 < (ε (s + 1) : R) * (A.submatrix rows (fun b : Fin (s + 1) ↦ ⟨j₀ + b.1, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ m) (hj : j₀ + (s + 2) ≤ n),
      0 < (ε (s + 2) : R) * (A.contiguousSubmatrix (s + 2) hi hj).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows →
      0 < (ε (s + 2) : R) *
        (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by omega⟩)).det := by
  have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows → (rows (Fin.last (s + 1))).1 - (rows 0).1 = d →
      0 < (ε (s + 2) : R) *
        (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by omega⟩)).det := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro rows j₀ hj hrows hspan
      have hge : s + 1 ≤ (rows (Fin.last (s + 1))).1 - (rows 0).1 := by
        have hstep := strictMono_fin_step_le' hrows (Nat.zero_le (s + 1)) le_rfl
        change (rows 0).1 + (s + 1 - 0) ≤ (rows (Fin.last (s + 1))).1 at hstep; omega
      by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).1 - (rows 0).1
      · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono' hrows hgt
        let cols : Fin (s + 2) → Fin n := fun b ↦ ⟨j₀ + b.1, by omega⟩
        let B : Matrix (Fin (s + 3)) (Fin (s + 2)) R := A.submatrix rows' cols
        have hid := congrArg (fun x : R ↦ ((ε (s + 1) : R) * (ε (s + 2) : R)) * x)
          (karlin_three_term_identity B q)
        have hLHS2 : B.submatrix q.castSucc.succ.succAbove id = A.submatrix rows cols := by
          ext i j; simp only [B, submatrix_apply, id_eq]
          rw [← Function.comp_apply (f := rows'), hcomp]
        have hsmall_B (f : Fin (s + 1) → Fin (s + 3)) (hf : StrictMono f) :
            0 < (ε (s + 1) : R) * (B.submatrix f Fin.succ).det := by
          have hsub : B.submatrix f Fin.succ =
              A.submatrix (rows' ∘ f) (fun b : Fin (s + 1) ↦ ⟨(j₀ + 1) + b.1, by omega⟩) := by
            ext i j; simp only [B, submatrix_apply, Function.comp_apply, cols]
            congr 1; ext; simp; omega
          rw [hsub]; exact hsmall (by omega) (hrows'.comp hf)
        have hcore_pos := hsmall_B _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        have hBR_pos := hsmall_B _ (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove)
        have hTR_pos := hsmall_B _ (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove)
        have hTL_pos : 0 < (ε (s + 2) : R) * (B.submatrix Fin.castSucc id).det := by
          have hlt_span : ((rows' ∘ Fin.castSucc) (Fin.last (s + 1))).1 -
              ((rows' ∘ Fin.castSucc) 0).1 < d := by
            have hlt_last :
                (rows' (Fin.last (s + 1)).castSucc).1 < (rows (Fin.last (s + 1))).1 := by
              rw [← hlast']; exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
                change s + 1 < s + 2; omega)
            have hle0 : (rows 0).1 ≤ (rows' (Fin.last (s + 1)).castSucc).1 := by
              rw [← h0']; exact hrows'.monotone (Fin.zero_le _)
            change (rows' (Fin.last (s + 1)).castSucc).1 - (rows' 0).1 < d
            rw [h0']; omega
          exact ih _ hlt_span hj (hrows'.comp Fin.strictMono_castSucc) rfl
        have hBL_pos : 0 < (ε (s + 2) : R) * (B.submatrix Fin.succ id).det := by
          have hlt_span : ((rows' ∘ Fin.succ) (Fin.last (s + 1))).1 -
              ((rows' ∘ Fin.succ) 0).1 < d := by
            have hlt_0 : (rows 0).1 < (rows' (0 : Fin (s + 2)).succ).1 := by
              rw [← h0']; exact hrows' (Fin.succ_pos 0)
            have hle_last : (rows' (0 : Fin (s + 2)).succ).1 ≤ (rows (Fin.last (s + 1))).1 := by
              rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
            change (rows' (Fin.last (s + 2))).1 - (rows' (0 : Fin (s + 2)).succ).1 < d
            rw [hlast']; omega
          exact ih _ hlt_span hj (hrows'.comp Fin.strictMono_succ) rfl
        rw [hLHS2] at hid
        have hprod : ((ε (s + 1) : R) * (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ)
              Fin.succ).det) * ((ε (s + 2) : R) * (A.submatrix rows cols).det) =
            ((ε (s + 2) : R) * (B.submatrix Fin.castSucc id).det) *
              ((ε (s + 1) : R) * ((B.submatrix Fin.succ Fin.succ).submatrix
                q.castSucc.succAbove id).det) +
            ((ε (s + 2) : R) * (B.submatrix Fin.succ id).det) *
              ((ε (s + 1) : R) * ((B.submatrix Fin.castSucc Fin.succ).submatrix
                q.succ.succAbove id).det) := by
          calc
            _ = (ε (s + 1) : R) * (ε (s + 2) : R) *
                ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
                  (A.submatrix rows cols).det) := by ring
            _ = (ε (s + 1) : R) * (ε (s + 2) : R) *
                ((B.submatrix Fin.castSucc id).det *
                    ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
                  (B.submatrix Fin.succ id).det *
                    ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) :=
                hid
            _ = _ := by ring
        have hpos : 0 < ((ε (s + 1) : R) * (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ)
              Fin.succ).det) * ((ε (s + 2) : R) * (A.submatrix rows cols).det) := by
          rw [hprod]
          exact add_pos (mul_pos hTL_pos hBR_pos) (mul_pos hBL_pos hTR_pos)
        exact pos_of_mul_pos_right hpos hcore_pos.le
      · have hrows_eq : ∀ a : Fin (s + 2), (rows a).1 = (rows 0).1 + a.1 := fun a ↦ by
          have h1 := strictMono_fin_step_le' hrows (Nat.zero_le a.1) (by omega)
          have h2 := strictMono_fin_step_le' hrows (show a.1 ≤ s + 1 by omega) le_rfl
          change (rows 0).1 + (a.1 - 0) ≤ (rows a).1 at h1
          change (rows a).1 + (s + 1 - a.1) ≤ (rows (Fin.last (s + 1))).1 at h2; omega
        have hi : (rows 0).1 + (s + 2) ≤ m := by
          have hlast := hrows_eq (Fin.last (s + 1)); have hlt := (rows (Fin.last (s + 1))).2
          simp only [Fin.val_last] at hlast; omega
        have hmat : A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by omega⟩) =
            A.contiguousSubmatrix (s + 2) hi hj := by
          ext a b; simp only [submatrix_apply, contiguousSubmatrix_apply]
          congr 1; ext; exact hrows_eq a
        rw [hmat]; exact hcontig hi hj
  exact fun _ _ hj hrows ↦ haux _ hj hrows rfl

private lemma hasStrictSignOrderWith_iff_hasStrictSignContiguous {m n r : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    HasStrictSignOrderWith r ε A ↔ HasStrictSignContiguousOrderWith r ε A := by
  constructor
  · intro hA k hk1 hkr i₀ j₀ hi hj
    rw [contiguousSubmatrix_def]
    exact hA hk1 hkr (fun _ _ hab ↦ by change i₀ + _ < i₀ + _; omega)
      (fun _ _ hab ↦ by change j₀ + _ < j₀ + _; omega)
  · intro hcontig
    induction r with
    | zero =>
      intro k hk1 hk0
      omega
    | succ r ih =>
      have hprev : HasStrictSignOrderWith r ε A :=
        ih fun _ hk1 hkr ↦ hcontig hk1 (hkr.trans (Nat.le_succ r))
      intro k hk1 hkr rows cols hrows hcols
      rcases lt_or_eq_of_le hkr with hlt | rfl
      · exact hprev hk1 (Nat.lt_succ_iff.mp hlt) hrows hcols
      · match r with
        | 0 =>
          have hi : (rows 0).1 + 1 ≤ m := by omega
          have hj : (cols 0).1 + 1 ≤ n := by omega
          have hmat : A.submatrix rows cols = A.contiguousSubmatrix 1 hi hj := by
            ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
          rw [hmat]; exact hcontig le_rfl le_rfl hi hj
        | s + 1 =>
          have hstep1 := karlin_rows_step ε
            (fun _ j₀ _ hr' ↦ hprev (Nat.succ_pos s) le_rfl hr' (fun _ _ hab ↦ by
              change j₀ + _ < j₀ + _; omega))
            (fun _ _ hi hj ↦ hcontig (Nat.succ_pos _) le_rfl hi hj)
          let B : Matrix (Fin n) (Fin (s + 2)) R := (A.submatrix rows id)ᵀ
          have hB_small : ∀ ⦃c' : Fin (s + 1) → Fin n⦄ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ s + 2),
              StrictMono c' →
              0 < (ε (s + 1) : R) *
                (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.1, by omega⟩)).det := by
            intro c' i₀ hi hc'; rw [← det_transpose]
            have hsub : (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.1, by omega⟩))ᵀ =
                A.submatrix (fun b : Fin (s + 1) ↦ rows ⟨i₀ + b.1, by omega⟩) c' := by
              ext a b; simp [B]
            rw [hsub]
            exact hprev (Nat.succ_pos s) le_rfl (hrows.comp fun _ _ hab ↦ by
              change i₀ + _ < i₀ + _; omega) hc'
          have hB_contig : ∀ ⦃j₀ i₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n) (hi : i₀ + (s + 2) ≤ s + 2),
              0 < (ε (s + 2) : R) * (B.contiguousSubmatrix (s + 2) hj hi).det := by
            intro j₀ i₀ hj hi; have hi0 : i₀ = 0 := by omega
            subst hi0; rw [← det_transpose]
            have hsub : (B.contiguousSubmatrix (s + 2) hj hi)ᵀ =
                A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by omega⟩) := by
              ext a b; simp [B, contiguousSubmatrix_apply]
            rw [hsub]; exact hstep1 hj hrows
          have hres := karlin_rows_step ε hB_small hB_contig (rows := cols) (j₀ := 0)
            (by omega) hcols
          rw [← det_transpose] at hres
          have hsub : (B.submatrix cols (fun b : Fin (s + 2) ↦ ⟨0 + b.1, by omega⟩))ᵀ =
              A.submatrix rows cols := by ext a b; simp [B]
          rwa [hsub] at hres

/-- **Karlin–Fekete criterion for total negativity of order `r`**: a matrix over an ordered ring
`R` is totally negative of order `r` if and only if every contiguous `k × k` minor with `1 ≤ k ≤ r`
is strictly negative. -/
theorem isTotallyNegativeOfOrder_iff_hasNegContiguousMinorsOfOrder {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsTotallyNegativeOfOrder r ↔ A.HasNegContiguousMinorsOfOrder r := by
  rw [← hasStrictSignOrderWith_neg_one_iff, ← hasStrictSignContiguousOrderWith_neg_one_iff,
    hasStrictSignOrderWith_iff_hasStrictSignContiguous]

/-- **Karlin–Fekete criterion for total negativity**: a matrix over an ordered ring `R` is totally
negative if and only if every nonempty contiguous minor (`k ≥ 1`) is strictly negative. -/
theorem isTotallyNegative_iff_hasNegContiguousMinors {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsTotallyNegative ↔ A.HasNegContiguousMinors := by
  rw [isTotallyNegative_iff_ofOrder _ le_rfl,
    isTotallyNegativeOfOrder_iff_hasNegContiguousMinorsOfOrder]
  exact ⟨fun h k hk1 _ _ hi hj ↦ h hk1 (by omega) hi hj,
    fun h k hk1 _ _ _ hi hj ↦ h hk1 hi hj⟩

end KarlinFekete

/-! ### 3. Positive column block-sum closure -/

section ColumnBlockSum

variable {m n p : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma perm_eq_one_of_strictMono {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : StrictMono σ) :
    σ = 1 := by
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hba
    rcases le_or_gt (σ.symm b) (σ.symm a) with hle | hgt
    · rcases hle.eq_or_lt with heq | hlt
      · exact hab.ne (σ.symm.injective heq.symm)
      · exact absurd (σ.apply_symm_apply a ▸ σ.apply_symm_apply b ▸ hσ hlt) (not_lt.mpr hab.le)
    · exact absurd hgt hba
  ext a
  have h1 : a ≤ σ a := hσ.id_le a
  have h2 : σ a ≤ a := by simpa using hsymm.id_le (σ a)
  exact le_antisymm h2 h1

omit [IsStrictOrderedRing R] in
private lemma det_submatrix_blockWeight {k : ℕ} (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    {f : Fin k → Fin n} (hf : StrictMono f) {cols : Fin k → Fin p} (hcols : StrictMono cols) :
    ((Matrix.of fun j a ↦ if j ∈ blocks a then w j else 0).submatrix f cols).det =
      ∏ a : Fin k, if f a ∈ blocks (cols a) then w (f a) else 0 := by
  let W : Matrix (Fin k) (Fin k) R :=
    (Matrix.of fun j a ↦ if j ∈ blocks a then w j else 0).submatrix f cols
  change W.det = ∏ a : Fin k, W a a
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [W]
  · intro σ _ hσ1
    by_cases hprod : (∏ a : Fin k, W (σ a) a) = 0
    · simp [hprod]
    · exfalso
      have hmem : ∀ a : Fin k, f (σ a) ∈ blocks (cols a) := fun a ↦ by
        by_contra hnot
        have hWa : W (σ a) a = 0 := by simp [W, hnot]
        exact hprod (Finset.prod_eq_zero (Finset.mem_univ a) hWa)
      have hmono : StrictMono σ := fun a b hab ↦
        hf.lt_iff_lt.mp (hsep (cols a) (cols b) (hcols hab) (f (σ a)) (hmem a) (f (σ b)) (hmem b))
      exact hσ1 (perm_eq_one_of_strictMono σ hmono)
  · intro h1; exact absurd (Finset.mem_univ 1) h1

private lemma hasSignOrderWith_colBlockSum {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R}
    (hA : HasSignOrderWith r ε A) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) :
    HasSignOrderWith r ε (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j) := by
  classical
  let W : Matrix (Fin n) (Fin p) R := Matrix.of fun j a ↦ if j ∈ blocks a then w j else 0
  have hAW : Matrix.of (fun i a ↦ ∑ j ∈ blocks a, w j * A i j) = A * W := by
    ext i a
    rw [of_apply, Matrix.mul_apply]
    simp only [W, of_apply, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm (w j) (A i j)
  rw [hAW]
  intro k hk1 hkr rows cols hrows hcols
  rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [← mul_assoc, det_submatrix_blockWeight blocks w hsep (s.1.orderEmbOfFin s.2).strictMono hcols]
  refine mul_nonneg (hA hk1 hkr hrows (s.1.orderEmbOfFin s.2).strictMono) ?_
  refine Finset.prod_nonneg fun a _ ↦ ?_
  split_ifs with ha
  · exact hw (cols a) _ ha
  · exact le_rfl

private lemma hasStrictSignOrderWith_colBlockSum {r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hA : HasStrictSignOrderWith r ε A)
    (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) (hw_pos : ∀ a, ∃ j ∈ blocks a, 0 < w j) :
    HasStrictSignOrderWith r ε (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j) := by
  classical
  let W : Matrix (Fin n) (Fin p) R := Matrix.of fun j a ↦ if j ∈ blocks a then w j else 0
  have hAW : Matrix.of (fun i a ↦ ∑ j ∈ blocks a, w j * A i j) = A * W := by
    ext i a
    rw [of_apply, Matrix.mul_apply]
    simp only [W, of_apply, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm (w j) (A i j)
  rw [hAW]
  intro k hk1 hkr rows cols hrows hcols
  rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
  have hnn : ∀ s : {s : Finset (Fin n) // s.card = k},
      0 ≤ (ε k : R) * ((A.submatrix rows (s.1.orderEmbOfFin s.2)).det *
        (W.submatrix (s.1.orderEmbOfFin s.2) cols).det) := fun s ↦ by
    rw [← mul_assoc, det_submatrix_blockWeight blocks w hsep
      (s.1.orderEmbOfFin s.2).strictMono hcols]
    refine mul_nonneg (hA hk1 hkr hrows (s.1.orderEmbOfFin s.2).strictMono).le ?_
    refine Finset.prod_nonneg fun a _ ↦ ?_
    split_ifs with ha
    · exact hw_nn (cols a) _ ha
    · exact le_rfl
  choose pick hpick_mem hpick_pos using hw_pos
  let f₀ : Fin k → Fin n := fun a ↦ pick (cols a)
  have hf₀_mono : StrictMono f₀ := fun a b hab ↦
    hsep (cols a) (cols b) (hcols hab) _ (hpick_mem (cols a)) _ (hpick_mem (cols b))
  let s₀ : {s : Finset (Fin n) // s.card = k} :=
    ⟨Finset.univ.image f₀, by rw [Finset.card_image_of_injective _ hf₀_mono.injective]; simp⟩
  have hs₀_emb : ⇑(s₀.1.orderEmbOfFin s₀.2) = f₀ := by
    refine (s₀.1.orderEmbOfFin s₀.2).strictMono.eq_of_range_eq hf₀_mono ?_
    ext x
    simp [s₀, Finset.range_orderEmbOfFin]
  have hs₀_pos : 0 < (ε k : R) * ((A.submatrix rows (s₀.1.orderEmbOfFin s₀.2)).det *
      (W.submatrix (s₀.1.orderEmbOfFin s₀.2) cols).det) := by
    rw [← mul_assoc, det_submatrix_blockWeight blocks w hsep
      (s₀.1.orderEmbOfFin s₀.2).strictMono hcols]
    refine mul_pos (hA hk1 hkr hrows (s₀.1.orderEmbOfFin s₀.2).strictMono) ?_
    refine Finset.prod_pos fun a _ ↦ ?_
    rw [hs₀_emb]
    split_ifs with h
    · exact hpick_pos (cols a)
    · exact absurd (hpick_mem (cols a)) h
  exact Finset.sum_pos' (fun s _ ↦ hnn s) ⟨s₀, Finset.mem_univ _, hs₀_pos⟩

/-- Forming a column block-sum matrix `B i a = ∑ j ∈ blocks a, w j * A i j` across strictly
order-separated blocks with nonnegative weights preserves `Matrix.IsSignRegularWith`. -/
theorem IsSignRegularWith.colBlockSum {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsSignRegularWith ε) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsSignRegularWith ε := by
  intro k hk1 rows cols hrows hcols
  exact hasSignOrderWith_colBlockSum (hasSignOrderWith_of_full hA k) blocks w hsep hw hk1 le_rfl
    hrows hcols

/-- Forming a column block-sum matrix `B i a = ∑ j ∈ blocks a, w j * A i j` across strictly
order-separated blocks with nonnegative weights and at least one positive weight per block
preserves `Matrix.IsStrictlySignRegularWith`. -/
theorem IsStrictlySignRegularWith.colBlockSum {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsStrictlySignRegularWith ε) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) (hw_pos : ∀ a, ∃ j ∈ blocks a, 0 < w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsStrictlySignRegularWith ε := by
  intro k hk1 rows cols hrows hcols
  exact hasStrictSignOrderWith_colBlockSum (hasStrictSignOrderWith_of_full hA k) blocks w hsep
    hw_nn hw_pos hk1 le_rfl hrows hcols

/-- Forming a positive column block-sum matrix preserves `Matrix.IsTotallyNegativeOfOrder`. -/
theorem IsTotallyNegativeOfOrder.colBlockSum {r : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNegativeOfOrder r) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) (hw_pos : ∀ a, ∃ j ∈ blocks a, 0 < w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsTotallyNegativeOfOrder r := by
  rw [← hasStrictSignOrderWith_neg_one_iff] at hA ⊢
  exact hasStrictSignOrderWith_colBlockSum hA blocks w hsep hw_nn hw_pos

/-- Forming a positive column block-sum matrix preserves `Matrix.IsTotallyNegative`. -/
theorem IsTotallyNegative.colBlockSum {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNegative) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) (hw_pos : ∀ a, ∃ j ∈ blocks a, 0 < w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsTotallyNegative := by
  rw [← isStrictlySignRegularWith_neg_one_iff_isTotallyNegative] at hA ⊢
  exact hA.colBlockSum blocks w hsep hw_nn hw_pos

/-- Forming a nonnegative column block-sum matrix preserves `Matrix.IsTotallyNonposOfOrder`. -/
theorem IsTotallyNonposOfOrder.colBlockSum {r : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNonposOfOrder r) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsTotallyNonposOfOrder r := by
  rw [← hasSignOrderWith_neg_one_iff] at hA ⊢
  exact hasSignOrderWith_colBlockSum hA blocks w hsep hw_nn

/-- Forming a nonnegative column block-sum matrix preserves `Matrix.IsTotallyNonposRect`. -/
theorem IsTotallyNonposRect.colBlockSum {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNonposRect) (blocks : Fin p → Finset (Fin n)) (w : Fin n → R)
    (hsep : ∀ a b, a < b → ∀ x ∈ blocks a, ∀ y ∈ blocks b, x < y)
    (hw_nn : ∀ a, ∀ j ∈ blocks a, 0 ≤ w j) :
    (Matrix.of fun i a ↦ ∑ j ∈ blocks a, w j * A i j).IsTotallyNonposRect := by
  rw [← isSignRegularWith_neg_one_iff_isTotallyNonposRect] at hA ⊢
  exact hA.colBlockSum blocks w hsep hw_nn

end ColumnBlockSum

/-! ### 4. Closedness and order-`r` Gantmacher–Krein density for total negativity -/

section OrderDensity

private lemma tendsto_matrix_of_entrywise' {X m n R : Type*} [TopologicalSpace R] {F : Filter X}
    {f : X → Matrix m n R} {A : Matrix m n R}
    (h : ∀ i j, Filter.Tendsto (fun x ↦ f x i j) F (nhds (A i j))) :
    Filter.Tendsto f F (nhds A) :=
  (continuous_matrix fun i j ↦ continuous_apply_apply i j).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

private lemma strictMono_orderEmb_eq' {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    ⇑((Finset.univ.image f).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])) =
      f := by
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ((Finset.univ.image f).orderEmbOfFin hcard).strictMono.eq_of_range_eq hf ?_
  ext x
  simp [Finset.range_orderEmbOfFin]

private lemma det_submatrix_gaussKernel_mul' {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    ((gaussKernel m t * A * gaussKernel n t).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin n) // s.card = k},
        ∑ u : {u : Finset (Fin m) // u.card = k},
          ((gaussKernel m t).submatrix rows (u.1.orderEmbOfFin u.2)).det *
            (A.submatrix (u.1.orderEmbOfFin u.2) (s.1.orderEmbOfFin s.2)).det *
            ((gaussKernel n t).submatrix (s.1.orderEmbOfFin s.2) cols).det := by
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t * A) (gaussKernel n t) rows cols]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t) A rows (s.1.orderEmbOfFin s.2),
    Finset.sum_mul]

private lemma exists_max_minor_order_upto {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ s : ℕ, s ≤ min r (min m n) ∧
      (∀ ⦃k : ℕ⦄, s < k → k ≤ min r (min m n) →
        ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
          StrictMono rows → StrictMono cols → (A.submatrix rows cols).det = 0) ∧
      (1 ≤ s → ∃ (rows : Fin s → Fin m) (cols : Fin s → Fin n),
        StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0) := by
  classical
  let S : Finset ℕ := (Finset.range (min r (min m n) + 1)).filter fun k ↦
    ∃ (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_⟩⟩
    simp [det_isEmpty]
  let s := S.max' hS
  have hs_mem : s ∈ S := Finset.max'_mem S hS
  obtain ⟨hs_range, hs_ex⟩ := Finset.mem_filter.mp hs_mem
  refine ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range), ?_, fun _ ↦ hs_ex⟩
  intro k hsk hkr rows cols hrows hcols
  by_contra hne
  have hk_mem : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkr), rows, cols, hrows, hcols, hne⟩
  exact absurd (Finset.le_max' S k hk_mem) (not_le_of_gt hsk)

private lemma gaussKernel_smoothing_order {m n r s : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignOrderWith r ε A)
    (hs_le : s ≤ r)
    (hs_nz : 1 ≤ s → ∃ (rows : Fin s → Fin m) (cols : Fin s → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    HasStrictSignOrderWith s ε (gaussKernel m t * A * gaussKernel n t) := by
  have hGm := isTotallyPositive_gaussKernel m ht
  have hGn := isTotallyPositive_gaussKernel n ht
  intro k hk1 hks rows cols hrows hcols
  rw [det_submatrix_gaussKernel_mul', Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hnn : ∀ (s' : {s' : Finset (Fin n) // s'.card = k})
      (u' : {u' : Finset (Fin m) // u'.card = k}),
      0 ≤ (ε k : ℝ) * (((gaussKernel m t).submatrix rows (u'.1.orderEmbOfFin u'.2)).det *
        (A.submatrix (u'.1.orderEmbOfFin u'.2) (s'.1.orderEmbOfFin s'.2)).det *
        ((gaussKernel n t).submatrix (s'.1.orderEmbOfFin s'.2) cols).det) := fun s' u' ↦ by
    have hm_pos : 0 < ((gaussKernel m t).submatrix rows (u'.1.orderEmbOfFin u'.2)).det :=
      hGm hrows (u'.1.orderEmbOfFin u'.2).strictMono
    have hn_pos : 0 < ((gaussKernel n t).submatrix (s'.1.orderEmbOfFin s'.2) cols).det :=
      hGn (s'.1.orderEmbOfFin s'.2).strictMono hcols
    have ha_nn : 0 ≤ (ε k : ℝ) *
        (A.submatrix (u'.1.orderEmbOfFin u'.2) (s'.1.orderEmbOfFin s'.2)).det :=
      hA hk1 (hks.trans hs_le) (u'.1.orderEmbOfFin u'.2).strictMono
        (s'.1.orderEmbOfFin s'.2).strictMono
    have hre : (ε k : ℝ) * (((gaussKernel m t).submatrix rows (u'.1.orderEmbOfFin u'.2)).det *
          (A.submatrix (u'.1.orderEmbOfFin u'.2) (s'.1.orderEmbOfFin s'.2)).det *
          ((gaussKernel n t).submatrix (s'.1.orderEmbOfFin s'.2) cols).det) =
        ((gaussKernel m t).submatrix rows (u'.1.orderEmbOfFin u'.2)).det *
          ((ε k : ℝ) * (A.submatrix (u'.1.orderEmbOfFin u'.2) (s'.1.orderEmbOfFin s'.2)).det) *
          ((gaussKernel n t).submatrix (s'.1.orderEmbOfFin s'.2) cols).det := by ring
    rw [hre]
    exact mul_nonneg (mul_nonneg hm_pos.le ha_nn) hn_pos.le
  obtain ⟨u₀, s₀, hu₀, hs₀, hdet₀⟩ := exists_nonzero_minor_of_le hks (hs_nz (hk1.trans hks))
  let u₀' : {u : Finset (Fin m) // u.card = k} :=
    ⟨Finset.univ.image u₀, by rw [Finset.card_image_of_injective _ hu₀.injective]; simp⟩
  let s₀' : {s : Finset (Fin n) // s.card = k} :=
    ⟨Finset.univ.image s₀, by rw [Finset.card_image_of_injective _ hs₀.injective]; simp⟩
  have hpos : 0 < (ε k : ℝ) *
      (((gaussKernel m t).submatrix rows (u₀'.1.orderEmbOfFin u₀'.2)).det *
        (A.submatrix (u₀'.1.orderEmbOfFin u₀'.2) (s₀'.1.orderEmbOfFin s₀'.2)).det *
        ((gaussKernel n t).submatrix (s₀'.1.orderEmbOfFin s₀'.2) cols).det) := by
    have hu_eq : ⇑(u₀'.1.orderEmbOfFin u₀'.2) = u₀ := strictMono_orderEmb_eq' hu₀
    have hs_eq : ⇑(s₀'.1.orderEmbOfFin s₀'.2) = s₀ := strictMono_orderEmb_eq' hs₀
    have hm_pos : 0 < ((gaussKernel m t).submatrix rows (u₀'.1.orderEmbOfFin u₀'.2)).det :=
      hGm hrows (u₀'.1.orderEmbOfFin u₀'.2).strictMono
    have hn_pos : 0 < ((gaussKernel n t).submatrix (s₀'.1.orderEmbOfFin s₀'.2) cols).det :=
      hGn (s₀'.1.orderEmbOfFin s₀'.2).strictMono hcols
    have ha_nn : 0 ≤ (ε k : ℝ) * (A.submatrix u₀ s₀).det :=
      hA hk1 (hks.trans hs_le) hu₀ hs₀
    have ha_ne : (ε k : ℝ) * (A.submatrix u₀ s₀).det ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (ε k).ne_zero) hdet₀
    have ha_pos : 0 < (ε k : ℝ) * (A.submatrix u₀ s₀).det := lt_of_le_of_ne ha_nn ha_ne.symm
    rw [hu_eq] at hm_pos
    rw [hs_eq] at hn_pos
    rw [hu_eq, hs_eq]
    have hre : (ε k : ℝ) * (((gaussKernel m t).submatrix rows u₀).det *
          (A.submatrix u₀ s₀).det * ((gaussKernel n t).submatrix s₀ cols).det) =
        ((gaussKernel m t).submatrix rows u₀).det *
          ((ε k : ℝ) * (A.submatrix u₀ s₀).det) * ((gaussKernel n t).submatrix s₀ cols).det := by
      ring
    rw [hre]
    exact mul_pos (mul_pos hm_pos ha_pos) hn_pos
  exact Finset.sum_pos' (fun s' _ ↦ Finset.sum_nonneg fun u' _ ↦ hnn s' u')
    ⟨s₀', Finset.mem_univ _, Finset.sum_pos' (fun u' _ ↦ hnn s₀' u')
      ⟨u₀', Finset.mem_univ _, hpos⟩⟩

private lemma exists_hasStrictSignOrderWith_abs_sub_lt {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignOrderWith r ε A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      HasStrictSignOrderWith r ε B ∧ ∀ i j, |B i j - A i j| < δ := by
  obtain ⟨s, hs_le, hs_van, hs_nz⟩ := exists_max_minor_order_upto (r := r) A
  rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
  · have hA_full : A.IsSignRegularWith ε := by
      intro k hk1 rows cols hrows hcols
      by_cases hkr : k ≤ r
      · exact hA hk1 hkr hrows hcols
      · have hvan : (A.submatrix rows cols).det = 0 := by
          by_contra hne
          have hk_ge : s + 1 ≤ k := by omega
          obtain ⟨r', c', hr', hc', hne'⟩ := exists_nonzero_minor_of_le hk_ge ⟨rows, cols, hrows,
            hcols, hne⟩
          exact hne' (hs_van (Nat.lt_succ_self s) hs_lt hr' hc')
        rw [hvan, mul_zero]
    obtain ⟨B, hB, hdist⟩ := exists_isStrictlySignRegularWith_abs_sub_lt hA_full hδ
    exact ⟨B, hasStrictSignOrderWith_of_full hB r, hdist⟩
  · let f : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ gaussKernel m t * A * gaussKernel n t
    have hf_tend : Filter.Tendsto f Filter.atTop (nhds A) := by
      have hcont : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
          p.1 * A * p.2 :=
        (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
      have hlim := (hcont.tendsto (1, 1)).comp
        ((tendsto_gaussKernel_atTop m).prodMk_nhds (tendsto_gaussKernel_atTop n))
      have hlim' : Filter.Tendsto f Filter.atTop
          (nhds ((1 : Matrix (Fin m) (Fin m) ℝ) * A * (1 : Matrix (Fin n) (Fin n) ℝ))) := hlim
      simpa using hlim'
    have hev_dist : ∀ p : Fin m × Fin n, ∀ᶠ t in Filter.atTop, |f t p.1 p.2 - A p.1 p.2| < δ := by
      intro ⟨i, j⟩
      have hcont : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ |X i j - A i j| :=
        ((continuous_apply_apply i j).sub continuous_const).abs
      exact (hcont.continuousAt.tendsto.comp hf_tend).eventually
        (eventually_lt_nhds (by simpa using hδ))
    have hev_all : ∀ᶠ t : ℝ in Filter.atTop,
        0 < t ∧ ∀ p : Fin m × Fin n, |f t p.1 p.2 - A p.1 p.2| < δ :=
      (Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr hev_dist)
    obtain ⟨t, ht, hdist⟩ := hev_all.exists
    have hB := gaussKernel_smoothing_order hA (hs_le.trans (min_le_left _ _)) hs_nz ht
    refine ⟨f t, fun k hk1 _ rows cols hrows hcols ↦ ?_, fun i j ↦ hdist (i, j)⟩
    have hks : k ≤ s := by
      rw [hs_eq]
      exact le_min (by omega) (card_le_min_of_strictMono'' hrows hcols)
    exact hB hk1 hks hrows hcols

private lemma exists_tendsto_hasStrictSignOrderWith {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignOrderWith r ε A) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ l, HasStrictSignOrderWith r ε (B l)) ∧
      Filter.Tendsto B Filter.atTop (nhds A) := by
  have hstep : ∀ l : ℕ, ∃ B : Matrix (Fin m) (Fin n) ℝ,
      HasStrictSignOrderWith r ε B ∧ ∀ i j, |B i j - A i j| < 1 / ((l : ℝ) + 1) :=
    fun l ↦ exists_hasStrictSignOrderWith_abs_sub_lt hA (by positivity)
  choose B hB_ssr hB_dist using hstep
  refine ⟨B, hB_ssr, tendsto_matrix_of_entrywise' fun i j ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)
  exact (hB_dist l i j).trans (hle.trans_lt hN)

/-- The set of real `ι × κ` matrices totally non-positive of order `r` is closed. -/
theorem isClosed_isTotallyNonposOfOrder {ι κ : Type*} [PartialOrder ι] [PartialOrder κ] (r : ℕ) :
    IsClosed {A : Matrix ι κ ℝ | A.IsTotallyNonposOfOrder r} := by
  have hset : {A : Matrix ι κ ℝ | A.IsTotallyNonposOfOrder r} =
      ⋂ (k : {k : ℕ // 1 ≤ k ∧ k ≤ r})
        (rc : {rc : (Fin k.1 → ι) × (Fin k.1 → κ) // StrictMono rc.1 ∧ StrictMono rc.2}),
        {A : Matrix ι κ ℝ | (A.submatrix rc.1.1 rc.1.2).det ≤ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, isTotallyNonposOfOrder_def, Set.mem_iInter, Subtype.forall,
      and_imp]
    exact ⟨fun h k hk rc hr hc ↦ h hk.1 hk.2 hr hc,
      fun h k hk1 hkr r' c' hr hc ↦ h k ⟨hk1, hkr⟩ (r', c') hr hc⟩
  rw [hset]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun rc ↦ isClosed_le ?_ continuous_const
  exact Continuous.matrix_det
    (continuous_matrix fun i j ↦ continuous_apply_apply (rc.1.1 i) (rc.1.2 j))

/-- The set of real `ι × κ` totally non-positive matrices is closed. -/
theorem isClosed_isTotallyNonposRect {ι κ : Type*} [PartialOrder ι] [PartialOrder κ] :
    IsClosed {A : Matrix ι κ ℝ | A.IsTotallyNonposRect} := by
  have hset : {A : Matrix ι κ ℝ | A.IsTotallyNonposRect} =
      ⋂ (k : {k : ℕ // 1 ≤ k})
        (rc : {rc : (Fin k.1 → ι) × (Fin k.1 → κ) // StrictMono rc.1 ∧ StrictMono rc.2}),
        {A : Matrix ι κ ℝ | (A.submatrix rc.1.1 rc.1.2).det ≤ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, isTotallyNonposRect_def, Set.mem_iInter, Subtype.forall,
      and_imp]
    exact ⟨fun h k hk rc hr hc ↦ h hk hr hc, fun h k hk r' c' hr hc ↦ h k hk (r', c') hr hc⟩
  rw [hset]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun rc ↦ isClosed_le ?_ continuous_const
  exact Continuous.matrix_det
    (continuous_matrix fun i j ↦ continuous_apply_apply (rc.1.1 i) (rc.1.2 j))

/-- Every real matrix totally non-positive of order `r` can be approximated arbitrarily closely
entrywise by a matrix totally negative of order `r`. -/
theorem exists_isTotallyNegativeOfOrder_abs_sub_lt {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonposOfOrder r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsTotallyNegativeOfOrder r ∧ ∀ i j, |B i j - A i j| < δ := by
  rw [← hasSignOrderWith_neg_one_iff] at hA
  obtain ⟨B, hB, hdist⟩ := exists_hasStrictSignOrderWith_abs_sub_lt hA hδ
  exact ⟨B, (hasStrictSignOrderWith_neg_one_iff r B).mp hB, hdist⟩

/-- Sequential Gantmacher–Krein density theorem for totally negative matrices of order `r`. -/
theorem exists_tendsto_isTotallyNegativeOfOrder {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonposOfOrder r) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ l, (B l).IsTotallyNegativeOfOrder r) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  rw [← hasSignOrderWith_neg_one_iff] at hA
  obtain ⟨B, hB, htend⟩ := exists_tendsto_hasStrictSignOrderWith hA
  exact ⟨B, fun l ↦ (hasStrictSignOrderWith_neg_one_iff r (B l)).mp (hB l), htend⟩

/-- Every real totally non-positive matrix can be approximated arbitrarily closely entrywise by a
totally negative matrix. -/
theorem exists_isTotallyNegative_abs_sub_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonposRect) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ, B.IsTotallyNegative ∧ ∀ i j, |B i j - A i j| < δ := by
  rw [← isSignRegularWith_neg_one_iff_isTotallyNonposRect] at hA
  obtain ⟨B, hB, hdist⟩ := exists_isStrictlySignRegularWith_abs_sub_lt hA hδ
  exact ⟨B, (isStrictlySignRegularWith_neg_one_iff_isTotallyNegative B).mp hB, hdist⟩

/-- Sequential Gantmacher–Krein density theorem for totally negative matrices. -/
theorem exists_tendsto_isTotallyNegative {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonposRect) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ l, (B l).IsTotallyNegative) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  rw [← isSignRegularWith_neg_one_iff_isTotallyNonposRect] at hA
  obtain ⟨B, hB, htend⟩ := exists_tendsto_isStrictlySignRegularWith hA
  exact ⟨B, fun l ↦ (isStrictlySignRegularWith_neg_one_iff_isTotallyNegative (B l)).mp (hB l),
    htend⟩

end OrderDensity

/-! ### 5. Existence of `TN_{r-1}` matrices with positive determinant -/

section Existence

private lemma exists_hasStrictSignOrderWith_det_sign {r : ℕ} (hr : 1 ≤ r)
    (ε : ℕ → ℤˣ) (σ : ℤˣ) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ,
      HasStrictSignOrderWith (r - 1) ε A ∧ 0 < (σ : ℝ) * A.det := by
  rcases r with _ | k
  · omega
  · rcases k with _ | k'
    · refine ⟨Matrix.of (fun _ _ : Fin 1 ↦ (σ : ℝ)), ?_, ?_⟩
      · intro j hj1 hj0
        omega
      · simp
    · let r' := k' + 1
      let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (ε 1 : ℝ)
      have hA₀ : A₀.IsStrictlySignRegularWith ε := by
        intro j hj1 rows cols hrows hcols
        have hj_le : j ≤ 1 := by
          simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
        have hj_eq : j = 1 := by omega
        subst hj_eq
        simp [A₀]
      obtain ⟨B, hB, _⟩ := exists_submatrix_isStrictlySignRegularWith_of_le_rect
        (m₀ := 1) (n₀ := 1) (m := r') (n := r' + 1) (by omega) (by omega) hA₀
        (fun _ _ _ ↦ rfl)
      obtain ⟨v, hv⟩ := exists_snocRow_isStrictlySignRegularWith hB σ
      let A : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ := Matrix.of (Fin.snoc B v)
      refine ⟨A, ?_, ?_⟩
      · intro j hj1 hjr rows cols hrows hcols
        have hne : j ≠ r' + 1 := by omega
        have hj := hv hj1 hrows hcols
        rwa [Function.update_of_ne hne] at hj
      · have hdet := hv (k := r' + 1) (by omega) (rows := id) (cols := id)
          strictMono_id strictMono_id
        simpa [A, submatrix_id_id, Function.update_self] using hdet

/-- For every `r ≥ 1`, there exists a real `r × r` matrix that is totally negative of order
`r - 1` and has strictly positive determinant. -/
theorem exists_isTotallyNegativeOfOrder_pred_det_pos {r : ℕ} (hr : 1 ≤ r) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ, A.IsTotallyNegativeOfOrder (r - 1) ∧ 0 < A.det := by
  obtain ⟨A, hA, hdet⟩ :=
    exists_hasStrictSignOrderWith_det_sign hr (fun _ ↦ -1) 1
  refine ⟨A, ?_, ?_⟩
  · rwa [← hasStrictSignOrderWith_neg_one_iff]
  · simpa using hdet

end Existence

end Matrix
