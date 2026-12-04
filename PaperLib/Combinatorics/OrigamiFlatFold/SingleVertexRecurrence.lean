module

public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertexBounds

import Mathlib.Algebra.BigOperators.Fin

/-!
# Flat-Foldable Single-Vertex Origami: Equal-Angle Run Recurrences

Reduced angle sequences for even- and odd-parameter local-minimum equal-angle runs, equal-angle
run subword mountain--valley difference constraints (`M - V = 0` for even `k`, `M - V = ±1` for
odd `k`), exact recursive counting formulas, and the degree-4 fold-count classification
(`C(α) ∈ {4, 6, 8}`).

## Main declarations

- `reduceEvenRunAnglesAtOne`, `reduceEvenRunAngles`, `reduceOddRunAnglesAtOne`,
  `reduceOddRunAngles` (with `_def`, `_zero`, `_succ`, positivity, and Kawasaki preservation).
- `subwordMVDiff_of_isLocalMinEqualAngleRun_even`,
  `subwordMVDiff_of_isLocalMinEqualAngleRun_odd`.
- `flatVertexFoldCount_of_isLocalMinEqualAngleRun_even`,
  `flatVertexFoldCount_of_isLocalMinEqualAngleRun_odd`, `flatVertexFoldCount_fin_four_mem`.
-/

@[expose] public section

namespace OrigamiFlatFold

/-! ### Section 1: Reduced angle sequences for equal-angle runs -/

section ReduceRunAngles

private lemma cyclicPred_succ_fin {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r + 1 < m) :
    cyclicPred hm ⟨r + 1, hr⟩ = ⟨r, by omega⟩ :=
  Fin.ext <| by simp only [cyclicPred_val]; rw [show r + 1 + m - 1 = r + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicPred_of_pos {m : ℕ} (hm : 0 < m) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < m) :
    cyclicPred hm ⟨r, hr⟩ = ⟨r - 1, by omega⟩ := by
  convert cyclicPred_succ_fin hm (r - 1) (by omega) using 2; exact Fin.ext (by dsimp; omega)

private lemma cyclicSucc_fin {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r + 1 < m) :
    cyclicSucc hm ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
  Fin.ext <| by simp [cyclicSucc_val, Nat.mod_eq_of_lt hr]

/-- Reduced sector angle sequence on `Fin (2 * (n - (k + 2) / 2))` obtained by collapsing an
even-parameter equal-angle run (`k + 1` equal angles starting at sector `1`). -/
def reduceEvenRunAnglesAtOne {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (α : Fin (2 * n) → R)
    (u : Fin (2 * (n - (k + 2) / 2))) : R :=
  if u.1 = 0 then α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨k + 2, by omega⟩
  else α ⟨u.1 + k + 2, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩

/-- Reduced angle sequence obtained by collapsing an even-parameter equal-angle run at `i`. -/
def reduceEvenRunAngles {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (i : Fin (2 * n)) (α : Fin (2 * n) → R) :
    Fin (2 * (n - (k + 2) / 2)) → R :=
  reduceEvenRunAnglesAtOne hk hkn (shiftAngles (by omega) ((i.1 + 2 * n - 1) % (2 * n)) α)

/-- Reduced sector angle sequence on `Fin (2 * (n - (k + 1) / 2))` obtained by absorbing an
odd-parameter equal-angle run (`k + 1` equal angles starting at sector `1`). -/
def reduceOddRunAnglesAtOne {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (α : Fin (2 * n) → R)
    (u : Fin (2 * (n - (k + 1) / 2))) : R :=
  if u.1 = 0 then α ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩
  else α ⟨u.1 + k + 1, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩

/-- Reduced angle sequence obtained by absorbing an odd-parameter equal-angle run at `i`. -/
def reduceOddRunAngles {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (i : Fin (2 * n)) (α : Fin (2 * n) → R) :
    Fin (2 * (n - (k + 1) / 2)) → R :=
  reduceOddRunAnglesAtOne hk hkn
    (shiftAngles (by rcases hk with ⟨m, rfl⟩; omega) ((i.1 + 2 * n - 1) % (2 * n)) α)

lemma reduceEvenRunAnglesAtOne_def {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (α : Fin (2 * n) → R)
    (u : Fin (2 * (n - (k + 2) / 2))) :
    reduceEvenRunAnglesAtOne hk hkn α u =
      if u.1 = 0 then α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨k + 2, by omega⟩
      else α ⟨u.1 + k + 2, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩ := rfl

lemma reduceEvenRunAngles_def {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (i : Fin (2 * n)) (α : Fin (2 * n) → R) :
    reduceEvenRunAngles hk hkn i α =
      reduceEvenRunAnglesAtOne hk hkn (shiftAngles (by omega) ((i.1 + 2 * n - 1) % (2 * n)) α) :=
  rfl

@[simp, grind =] lemma reduceEvenRunAnglesAtOne_zero {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (α : Fin (2 * n) → R) :
    reduceEvenRunAnglesAtOne hk hkn α ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩ =
      α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + α ⟨k + 2, by omega⟩ := rfl

@[simp, grind =] lemma reduceEvenRunAnglesAtOne_succ {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) (α : Fin (2 * n) → R) (m : ℕ)
    (hm : m + 1 < 2 * (n - (k + 2) / 2)) :
    reduceEvenRunAnglesAtOne hk hkn α ⟨m + 1, hm⟩ =
      α ⟨m + 1 + k + 2, by rcases hk with ⟨_, rfl⟩; omega⟩ := by
  simp [reduceEvenRunAnglesAtOne]

lemma reduceOddRunAnglesAtOne_def {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (α : Fin (2 * n) → R)
    (u : Fin (2 * (n - (k + 1) / 2))) :
    reduceOddRunAnglesAtOne hk hkn α u =
      if u.1 = 0 then α ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩
      else α ⟨u.1 + k + 1, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩ := rfl

lemma reduceOddRunAngles_def {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (i : Fin (2 * n)) (α : Fin (2 * n) → R) :
    reduceOddRunAngles hk hkn i α = reduceOddRunAnglesAtOne hk hkn
      (shiftAngles (by rcases hk with ⟨m, rfl⟩; omega) ((i.1 + 2 * n - 1) % (2 * n)) α) := rfl

@[simp, grind =] lemma reduceOddRunAnglesAtOne_zero {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (α : Fin (2 * n) → R) :
    reduceOddRunAnglesAtOne hk hkn α ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩ =
      α ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩ := rfl

@[simp, grind =] lemma reduceOddRunAnglesAtOne_succ {R : Type*} {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (α : Fin (2 * n) → R) (m : ℕ)
    (hm : m + 1 < 2 * (n - (k + 1) / 2)) :
    reduceOddRunAnglesAtOne hk hkn α ⟨m + 1, hm⟩ =
      α ⟨m + 1 + k + 1, by rcases hk with ⟨_, rfl⟩; omega⟩ := by
  simp [reduceOddRunAnglesAtOne]

/-- Absorbing an odd-parameter equal-angle run at index `1` preserves positivity of angles. -/
theorem isPositiveAngleSeq_reduceOddRunAnglesAtOne {R : Type*} [Zero R] [LT R] {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α) :
    IsPositiveAngleSeq (reduceOddRunAnglesAtOne hk hkn α) := fun u ↦ by
  rw [reduceOddRunAnglesAtOne_def]; split_ifs <;> exact hpos _

/-- Absorbing an odd-parameter equal-angle run at index `i` preserves positivity of angles. -/
theorem isPositiveAngleSeq_reduceOddRunAngles {R : Type*} [Zero R] [LT R] {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) (i : Fin (2 * n)) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) :
    IsPositiveAngleSeq (reduceOddRunAngles hk hkn i α) :=
  isPositiveAngleSeq_reduceOddRunAnglesAtOne hk hkn
    (isPositiveAngleSeq_shiftAngles (by rcases hk with ⟨m, rfl⟩; omega) _ hpos)

/-- Collapsing an even-parameter local-minimum equal-angle run at index `1` preserves positivity. -/
theorem isPositiveAngleSeq_reduceEvenRunAnglesAtOne {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {n k : ℕ} (hk : Even k) (hkn : k + 3 ≤ 2 * n)
    {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α)
    (hrun : IsLocalMinEqualAngleRun (by omega) α ⟨1, by omega⟩ k) :
    IsPositiveAngleSeq (reduceEvenRunAnglesAtOne hk hkn α) := fun u ↦ by
  rw [reduceEvenRunAnglesAtOne_def]; split_ifs
  · exact add_pos (sub_pos.mpr
      (by simpa [cyclicPred_succ_fin (by omega : 0 < 2 * n) 0 (by omega)] using hrun.lt_pred))
      (hpos _)
  · exact hpos _

/-- Collapsing an even-parameter local-minimum equal-angle run at index `i` preserves positivity. -/
theorem isPositiveAngleSeq_reduceEvenRunAngles {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {n k : ℕ} (hk : Even k) (hkn : k + 3 ≤ 2 * n) {i : Fin (2 * n)}
    {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α)
    (hrun : IsLocalMinEqualAngleRun (by omega) α i k) :
    IsPositiveAngleSeq (reduceEvenRunAngles hk hkn i α) :=
  isPositiveAngleSeq_reduceEvenRunAnglesAtOne hk hkn
    (isPositiveAngleSeq_shiftAngles (by omega) _ hpos)
    (isLocalMinEqualAngleRun_shiftToOne (by omega) hrun)

private def dropTwoAngles {R : Type*} {n : ℕ} (hn2 : 2 ≤ n) (β : Fin (2 * n) → R)
    (u : Fin (2 * (n - 1))) : R :=
  if u.1 = 0 then β ⟨0, by omega⟩ else β ⟨u.1 + 2, by have := u.isLt; omega⟩

private lemma alternatingAngleSum_cast {R : Type*} [AddCommGroup R] {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (α : Fin m₁ → R) :
    alternatingAngleSum (fun u : Fin m₂ ↦ α (Fin.cast h.symm u)) = alternatingAngleSum α := by
  subst h; rfl

private lemma crimp_dropTwo_eq {R : Type*} [AddCommGroup R] {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 3 ≤ 2 * n) {α : Fin (2 * n) → R}
    (heq : ∀ j : ℕ, j ≤ k →
      α ⟨(1 + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α ⟨1, by omega⟩) :
    crimpAnglesAtOne (by omega) α = dropTwoAngles (by omega) α ∧
    (2 ≤ k → ∀ j : ℕ, j ≤ k - 2 →
      dropTwoAngles (by omega) α ⟨(1 + j) % (2 * (n - 1)), Nat.mod_lt _ (by omega)⟩ =
        dropTwoAngles (by omega) α ⟨1, by omega⟩) := by
  have h12 : α ⟨2, by omega⟩ = α ⟨1, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (show 2 < 2 * n by omega)] using heq 1 (by omega)
  refine ⟨funext fun u ↦ by rw [crimpAnglesAtOne_def, dropTwoAngles]; split_ifs <;> simp [h12],
    fun hk2 j hj ↦ ?_⟩
  have h13 : α ⟨3, by omega⟩ = α ⟨1, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (show 3 < 2 * n by omega)] using heq 2 (by omega)
  have h1j : α ⟨1 + j + 2, by omega⟩ = α ⟨1, by omega⟩ := by
    simpa [show 1 + (j + 2) = 1 + j + 2 by omega,
      Nat.mod_eq_of_lt (show 1 + j + 2 < 2 * n by omega)] using heq (j + 2) (by omega)
  simp only [dropTwoAngles, Nat.mod_eq_of_lt (show 1 + j < 2 * (n - 1) by omega),
    show 1 + j ≠ 0 by omega, Nat.one_ne_zero, ↓reduceIte]
  exact h1j.trans h13.symm

private lemma reduceEvenRunAnglesAtOne_dropTwo {R : Type*} [AddCommGroup R] {n m : ℕ}
    (hk : Even (2 * (m + 1))) (hkn : 2 * (m + 1) + 3 ≤ 2 * n) {α : Fin (2 * n) → R}
    (h13 : α ⟨3, by omega⟩ = α ⟨1, by omega⟩) :
    reduceEvenRunAnglesAtOne hk hkn α =
      fun u ↦ reduceEvenRunAnglesAtOne (even_two_mul m) (by omega)
        (dropTwoAngles (by omega) α) (Fin.cast (by omega) u) := by
  ext u; rw [reduceEvenRunAnglesAtOne_def, reduceEvenRunAnglesAtOne_def]; simp only [Fin.val_cast]
  split_ifs
  · simp only [dropTwoAngles, ↓reduceIte, Nat.one_ne_zero, show 2 * m + 2 ≠ 0 by omega, h13]
    exact congrArg (α ⟨0, by omega⟩ - α ⟨1, by omega⟩ + ·)
      (congrArg α (Fin.ext (by dsimp; omega)))
  · simp only [dropTwoAngles, show u.1 + 2 * m + 2 ≠ 0 by omega, ↓reduceIte]
    exact congrArg α (Fin.ext (by dsimp; omega))

private lemma reduceOddRunAnglesAtOne_dropTwo {R : Type*} {n m : ℕ}
    (hk : Odd (2 * (m + 1) + 1)) (hkn : 2 * (m + 1) + 1 + 2 ≤ 2 * n) (α : Fin (2 * n) → R) :
    reduceOddRunAnglesAtOne hk hkn α =
      fun u ↦ reduceOddRunAnglesAtOne (odd_two_mul_add_one m) (by omega)
        (dropTwoAngles (by omega) α) (Fin.cast (by omega) u) := by
  ext u; rw [reduceOddRunAnglesAtOne_def, reduceOddRunAnglesAtOne_def]; simp only [Fin.val_cast]
  split_ifs
  · simp [dropTwoAngles]
  · simp only [dropTwoAngles, show u.1 + (2 * m + 1) + 1 ≠ 0 by omega, ↓reduceIte]
    exact congrArg α (Fin.ext (by dsimp; omega))

/-- Collapsing an even-parameter equal-angle run at index `1` preserves the alternating angle
sum. -/
theorem alternatingAngleSum_reduceEvenRunAnglesAtOne {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) {α : Fin (2 * n) → R}
    (heq : ∀ j : ℕ, j ≤ k →
      α ⟨(1 + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α ⟨1, by omega⟩) :
    alternatingAngleSum (reduceEvenRunAnglesAtOne hk hkn α) = alternatingAngleSum α := by
  have hm : ∃ m : ℕ, k = 2 * m := by rcases hk with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  rcases hm with ⟨m, rfl⟩; induction m generalizing n with
  | zero =>
    rw [show reduceEvenRunAnglesAtOne hk hkn α = crimpAnglesAtOne (by omega) α from
      funext fun u ↦ by rw [reduceEvenRunAnglesAtOne_def, crimpAnglesAtOne_def],
      alternatingAngleSum_crimpAnglesAtOne]
  | succ m ih =>
    obtain ⟨hc, heq'⟩ := crimp_dropTwo_eq (k := 2 * (m + 1)) (by omega) hkn heq
    have h13 : α ⟨3, by omega⟩ = α ⟨1, by omega⟩ := by
      simpa [Nat.mod_eq_of_lt (show 3 < 2 * n by omega)] using heq 2 (by omega)
    rw [reduceEvenRunAnglesAtOne_dropTwo hk hkn h13, alternatingAngleSum_cast (by omega),
      ih (even_two_mul m) (by omega) (fun j hj ↦ heq' (by omega) j (by omega)), ← hc,
      alternatingAngleSum_crimpAnglesAtOne]

/-- Collapsing an even-parameter equal-angle run at index `1` preserves Kawasaki--Justin. -/
theorem satisfiesKawasaki_reduceEvenRunAnglesAtOne {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) {α : Fin (2 * n) → R}
    (heq : ∀ j : ℕ, j ≤ k →
      α ⟨(1 + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α ⟨1, by omega⟩)
    (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (reduceEvenRunAnglesAtOne hk hkn α) := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_reduceEvenRunAnglesAtOne hk hkn heq]; exact hK

/-- Collapsing an even-parameter local-minimum equal-angle run at index `i` preserves
Kawasaki--Justin. -/
theorem satisfiesKawasaki_reduceEvenRunAngles {R : Type*} [AddCommGroup R] [LT R] {n k : ℕ}
    (hk : Even k) (hkn : k + 3 ≤ 2 * n) {i : Fin (2 * n)} {α : Fin (2 * n) → R}
    (hrun : IsLocalMinEqualAngleRun (by omega) α i k) (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (reduceEvenRunAngles hk hkn i α) :=
  satisfiesKawasaki_reduceEvenRunAnglesAtOne hk hkn
    (fun _ hj ↦ (isLocalMinEqualAngleRun_shiftToOne (by omega) hrun).eq_at hj)
    (satisfiesKawasaki_shiftAngles (by omega) _ hK)

/-- Absorbing an odd-parameter equal-angle run at index `1` preserves the alternating angle sum. -/
theorem alternatingAngleSum_reduceOddRunAnglesAtOne {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) {α : Fin (2 * n) → R}
    (heq : ∀ j : ℕ, j ≤ k →
      α ⟨(1 + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α ⟨1, by omega⟩) :
    alternatingAngleSum (reduceOddRunAnglesAtOne hk hkn α) = alternatingAngleSum α := by
  have hm : ∃ m : ℕ, k = 2 * m + 1 := hk
  rcases hm with ⟨m, rfl⟩; induction m generalizing n with
  | zero =>
    obtain ⟨hc, _⟩ := crimp_dropTwo_eq (k := 2 * 0 + 1) (by omega) (by omega) heq
    rw [show reduceOddRunAnglesAtOne hk hkn α = dropTwoAngles (by omega) α from
      funext fun u ↦ by rw [reduceOddRunAnglesAtOne_def, dropTwoAngles],
      ← hc, alternatingAngleSum_crimpAnglesAtOne]
  | succ m ih =>
    obtain ⟨hc, heq'⟩ := crimp_dropTwo_eq (k := 2 * (m + 1) + 1) (by omega) (by omega) heq
    rw [reduceOddRunAnglesAtOne_dropTwo hk hkn α, alternatingAngleSum_cast (by omega),
      ih (odd_two_mul_add_one m) (by omega) (fun j hj ↦ heq' (by omega) j (by omega)),
      ← hc, alternatingAngleSum_crimpAnglesAtOne]

/-- Absorbing an odd-parameter equal-angle run at index `1` preserves Kawasaki--Justin. -/
theorem satisfiesKawasaki_reduceOddRunAnglesAtOne {R : Type*} [AddCommGroup R] {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) {α : Fin (2 * n) → R}
    (heq : ∀ j : ℕ, j ≤ k →
      α ⟨(1 + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α ⟨1, by omega⟩)
    (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (reduceOddRunAnglesAtOne hk hkn α) := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_reduceOddRunAnglesAtOne hk hkn heq]; exact hK

/-- Absorbing an odd-parameter local-minimum equal-angle run at index `i` preserves
Kawasaki--Justin. -/
theorem satisfiesKawasaki_reduceOddRunAngles {R : Type*} [AddCommGroup R] [LT R] {n k : ℕ}
    (hk : Odd k) (hkn : k + 2 ≤ 2 * n) {i : Fin (2 * n)} {α : Fin (2 * n) → R}
    (hrun : IsLocalMinEqualAngleRun (by rcases hk with ⟨m, rfl⟩; omega) α i k)
    (hK : SatisfiesKawasaki α) :
    SatisfiesKawasaki (reduceOddRunAngles hk hkn i α) :=
  satisfiesKawasaki_reduceOddRunAnglesAtOne hk hkn
    (fun _ hj ↦
      (isLocalMinEqualAngleRun_shiftToOne (by rcases hk with ⟨m, rfl⟩; omega) hrun).eq_at hj)
    (satisfiesKawasaki_shiftAngles (by rcases hk with ⟨m, rfl⟩; omega) _ hK)

end ReduceRunAngles

/-! ### Section 2: Equal-angle run MV constraints and exact recursive counting formulas -/

section RunConstraintsAndRecurrence

private def dropTwoMV {n : ℕ} (hn2 : 2 ≤ n) (j : ℕ) (g : MVAssignment (Fin (2 * n))) :
    MVAssignment (Fin (2 * (n - 1))) :=
  fun u ↦ if u.1 < j then g ⟨u.1, by have := u.isLt; omega⟩
    else g ⟨u.1 + 2, by have := u.isLt; omega⟩

private lemma isFoldableFlatVertex_cast {R : Type*} [AddCommGroup R] [LinearOrder R]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : 0 < n₁)
    (α : Fin (2 * n₁) → R) (f : MVAssignment (Fin (2 * n₁))) :
    IsFoldableFlatVertex (h ▸ hn₁) (fun u ↦ α (Fin.cast (by rw [h]) u))
      (fun u ↦ f (Fin.cast (by rw [h]) u)) ↔ IsFoldableFlatVertex hn₁ α f := by subst h; rfl

private lemma sum_cyclicSubword_eq_sum_fin {m : ℕ} (hm : 0 < m) (g : MVAssignment (Fin m))
    (a len : ℕ) (hlen : len ≤ m) :
    g.subwordMVDiff hm a len = ∑ r : Fin len, (g ⟨(a + r.1) % m, Nat.mod_lt _ hm⟩).toInt := by
  change g.mvDiffOn (cyclicSubwordFinset hm a len) = _
  rw [MVAssignment.mvDiffOn_eq_sum_toInt, cyclicSubwordFinset_def, Finset.sum_image]
  · rw [← Fin.sum_univ_eq_sum_range]
  · intro x hx y hy hxy; have hcard := card_cyclicSubwordFinset hm a len hlen
    rw [cyclicSubwordFinset_def] at hcard
    exact Finset.injOn_of_card_image_eq (by simpa using hcard) hx hy hxy

private lemma subwordMVDiff_eq_sum_range {m : ℕ} (hm : 0 < m) (g : MVAssignment (Fin m))
    (a len : ℕ) (hlen : a + len ≤ m) :
    g.subwordMVDiff hm a len = ∑ r : Fin len, (g ⟨a + r.1, by omega⟩).toInt := by
  rw [sum_cyclicSubword_eq_sum_fin hm g a len (by omega)]
  exact Finset.sum_congr rfl fun r _ ↦
    congrArg CreaseSign.toInt (congrArg g (Fin.ext (Nat.mod_eq_of_lt (by omega))))

private lemma subwordMVDiff_shiftToOne {n : ℕ} (hn : 0 < n) (f : MVAssignment (Fin (2 * n)))
    (i : Fin (2 * n)) (len : ℕ) (hlen : len ≤ 2 * n) :
    (shiftMV hn ((i.1 + 2 * n - 1) % (2 * n)) f).subwordMVDiff (by omega) 1 len =
      f.subwordMVDiff (by omega) i.1 len := by
  rw [sum_cyclicSubword_eq_sum_fin (by omega) _ 1 len hlen,
    sum_cyclicSubword_eq_sum_fin (by omega) _ i.1 len hlen]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg CreaseSign.toInt (congrArg f (Fin.ext ?_))
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  rw [show 1 + r.1 + (i.1 + 2 * n - 1) = (i.1 + r.1) + 2 * n by omega, Nat.add_mod_right]

private lemma deleteTwo_subwordMVDiff {n k j : ℕ} (hk3 : k + 3 ≤ 2 * n)
    (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (g : MVAssignment (Fin (2 * n)))
    (hne : g ⟨j, by omega⟩ ≠ g ⟨j + 1, by omega⟩) :
    (dropTwoMV (by omega) j g).subwordMVDiff (by omega) 1 k =
      g.subwordMVDiff (by omega) 1 (k + 2) := by
  rw [subwordMVDiff_eq_sum_range (by omega) _ 1 k (by omega),
    subwordMVDiff_eq_sum_range (by omega) g 1 (k + 2) (by omega),
    Fin.sum_univ_succAbove _ ⟨j, by omega⟩, Fin.sum_univ_succAbove _ ⟨j - 1, by omega⟩]
  have ha :
      (⟨1 + (⟨j, by omega⟩ : Fin (k + 2)).1, by omega⟩ : Fin (2 * n)) =
        ⟨j + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hb :
      (⟨1 + ((⟨j, by omega⟩ : Fin (k + 2)).succAbove ⟨j - 1, by omega⟩).1,
        by omega⟩ : Fin (2 * n)) = ⟨j, by omega⟩ :=
    Fin.ext <| by simp [Fin.succAbove, Fin.lt_def, show j - 1 < j by omega]; omega
  rw [ha, hb, ← add_assoc, add_comm (g ⟨j + 1, _⟩).toInt,
    CreaseSign.toInt_add_toInt_eq_zero_of_ne hne, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg CreaseSign.toInt ?_
  dsimp only [dropTwoMV]; split_ifs with hr
  · have h1 : (⟨j - 1, by omega⟩ : Fin (k + 1)).succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
    have h2 : (⟨j, by omega⟩ : Fin (k + 2)).succAbove r.castSucc = r.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))
    rw [h1, h2]; rfl
  · have h1 : (⟨j - 1, by omega⟩ : Fin (k + 1)).succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
    have h2 : (⟨j, by omega⟩ : Fin (k + 2)).succAbove r.succ = r.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
    rw [h1, h2]; exact congrArg g (Fin.ext (by dsimp; omega))

private lemma exists_adj_ne_in_subword {m a len : ℕ} (hm : 0 < m) (hlen : a + len ≤ m)
    (h2 : 2 ≤ len) {g : MVAssignment (Fin m)}
    (habs : g.subwordMVDiff hm a len ≠ (len : ℤ) ∧
      g.subwordMVDiff hm a len ≠ -(len : ℤ)) :
    ∃ (j : ℕ) (_ : j + 1 < a + len),
      a ≤ j ∧ g ⟨j, by omega⟩ ≠ g ⟨j + 1, by omega⟩ := by
  by_contra h; push Not at h
  have hconst : ∀ r : ℕ, (hr : r < len) → g ⟨a + r, by omega⟩ = g ⟨a, by omega⟩ :=
    fun r hr ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [show (⟨a + (r + 1), by omega⟩ : Fin m) = ⟨a + r + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), ← h (a + r) (by omega) (by omega), ih (by omega)]
  have hsum : g.subwordMVDiff hm a len = (len : ℤ) * (g ⟨a, by omega⟩).toInt := by
    rw [subwordMVDiff_eq_sum_range hm g a len hlen,
      show ∑ r : Fin len, (g ⟨a + r.1, by omega⟩).toInt =
          ∑ _ : Fin len, (g ⟨a, by omega⟩).toInt
        from Finset.sum_congr rfl fun r _ ↦ by rw [hconst r.1 r.isLt],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases hga : g ⟨a, by omega⟩
  · rw [hga, CreaseSign.toInt_mountain, mul_one] at hsum; exact habs.1 hsum
  · rw [hga, CreaseSign.toInt_valley, mul_neg, mul_one] at hsum; exact habs.2 hsum

private def outsideEvenRunMVAtOne {n k : ℕ} (hk : Even k) (hkn : k + 3 ≤ 2 * n)
    (g : MVAssignment (Fin (2 * n))) : MVAssignment (Fin (2 * (n - (k + 2) / 2))) :=
  fun u ↦ if u.1 = 0 then g ⟨0, by omega⟩
    else g ⟨u.1 + k + 2, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩

private def collapsedOddRunMVAtOne {n k : ℕ} (hk : Odd k) (hkn : k + 2 ≤ 2 * n)
    (g : MVAssignment (Fin (2 * n))) : MVAssignment (Fin (2 * (n - (k + 1) / 2))) :=
  fun u ↦ if u.1 = 0 then g ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩
    else if u.1 = 1 then
      (if g.subwordMVDiff (by rcases hk with ⟨m, rfl⟩; omega) 1 (k + 2) = 1
        then .mountain else .valley)
    else g ⟨u.1 + k + 1, by rcases hk with ⟨m, rfl⟩; have := u.isLt; omega⟩

private def spliceRunMV {n k d : ℕ} (hd_pos : 0 < n - d / 2)
    (w : MVAssignment (Fin (k + 2)))
    (g' : MVAssignment (Fin (2 * (n - d / 2)))) : MVAssignment (Fin (2 * n)) :=
  fun x ↦ if x.1 = 0 then g' ⟨0, by omega⟩
    else if hx : x.1 ≤ k + 2 then w ⟨x.1 - 1, by omega⟩
    else g' ⟨x.1 - d, by have := x.isLt; omega⟩

private lemma spliceRunMV_subword {n k d : ℕ} (hk3 : k + 3 ≤ 2 * n)
    (hd_pos : 0 < n - d / 2)
    (w : MVAssignment (Fin (k + 2))) (g' : MVAssignment (Fin (2 * (n - d / 2)))) :
    (fun r : Fin (k + 2) ↦ spliceRunMV hd_pos w g' ⟨1 + r.1, by omega⟩) = w ∧
    (spliceRunMV hd_pos w g').subwordMVDiff (by omega) 1 (k + 2) = w.mvDiff := by
  have hgw : ∀ r : Fin (k + 2),
      spliceRunMV hd_pos w g' ⟨1 + r.1, by omega⟩ = w r := fun r ↦ by
    simp [spliceRunMV, show 1 + r.1 ≤ k + 2 by omega]
  refine ⟨funext hgw, ?_⟩
  rw [subwordMVDiff_eq_sum_range (by omega) _ 1 (k + 2) (by omega),
    MVAssignment.mvDiff_eq_sum_toInt]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hgw r]

private lemma dropTwo_preserves_run {R : Type*} [AddCommGroup R] [LinearOrder R]
    {n k : ℕ} (hk2 : 2 ≤ k) (hk3 : k + 3 ≤ 2 * n)
    {β : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hrun : IsLocalMinEqualAngleRun (by omega) β ⟨1, by omega⟩ k) :
    IsPositiveAngleSeq (dropTwoAngles (by omega) β) ∧
      SatisfiesKawasaki (dropTwoAngles (by omega) β) ∧
      IsLocalMinEqualAngleRun (by omega) (dropTwoAngles (by omega) β)
        ⟨1, by omega⟩ (k - 2) := by
  obtain ⟨hc, heq'⟩ := crimp_dropTwo_eq (by omega) hk3 (fun _ hj ↦ hrun.eq_at hj)
  have h13 : β ⟨3, by omega⟩ = β ⟨1, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (show 3 < 2 * n by omega)] using hrun.eq_at (j := 2) (by omega)
  refine ⟨fun u ↦ by dsimp [dropTwoAngles]; split_ifs <;> exact hpos _,
    hc ▸ satisfiesKawasaki_crimpAnglesAtOne (by omega) hK, ?_⟩
  rw [isLocalMinEqualAngleRun_iff]
  refine ⟨by omega, heq' hk2, ?_, ?_⟩
  · rw [cyclicPred_succ_fin (by omega) 0 (by omega)]
    simp only [dropTwoAngles, Nat.one_ne_zero, ↓reduceIte, h13]
    simpa [cyclicPred_succ_fin (by omega : 0 < 2 * n) 0 (by omega)] using hrun.lt_pred
  · simp only [dropTwoAngles, Nat.mod_eq_of_lt (show 1 + (k - 2) + 1 < 2 * (n - 1) by omega),
      Nat.one_ne_zero, show 1 + (k - 2) + 1 ≠ 0 by omega, ↓reduceIte, h13]
    exact (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega) :
      (⟨(1 + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
        ⟨1 + (k - 2) + 1 + 2, by omega⟩) ▸ hrun.lt_after

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma isFoldableFlatVertex_iff_crimpRunStep {n k j : ℕ} (hk1 : 1 ≤ k)
    (hk3 : k + 3 ≤ 2 * n) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1)
    {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hrun : IsLocalMinEqualAngleRun (by omega) β ⟨1, by omega⟩ k)
    (hne : g ⟨j, by omega⟩ ≠ g ⟨j + 1, by omega⟩) :
    IsFoldableFlatVertex (by omega) β g ↔
      IsFoldableFlatVertex (by omega) (dropTwoAngles (by omega) β) (dropTwoMV (by omega) j g) := by
  have hn2 : 2 ≤ n := by omega
  let h2n : 0 < 2 * n := by omega
  have hβ_eq :
      ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 1) → β ⟨r, by omega⟩ = β ⟨1, by omega⟩ :=
    fun r hr1 hr2 ↦ by
      simpa [show 1 + (r - 1) = r by omega, Nat.mod_eq_of_lt (show r < 2 * n by omega)]
        using hrun.eq_at (j := r - 1) (by omega)
  have hsuccj := cyclicSucc_fin h2n j (by omega)
  have hmin_j : IsWeakLocalMin (by omega) β ⟨j, by omega⟩ := by
    rw [isWeakLocalMin_def, cyclicPred_of_pos h2n j hj1 (by omega), hsuccj, hβ_eq j hj1 hjk]
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne j 1 with rfl | _
      · exact le_of_lt (by simpa [cyclicPred_succ_fin h2n 0 (by omega)] using hrun.lt_pred)
      · exact le_of_eq (hβ_eq (j - 1) (by omega) (by omega)).symm
    · rcases eq_or_ne j (k + 1) with rfl | _
      · exact le_of_lt (by
          simpa [show (⟨(1 + k + 1) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) =
            ⟨k + 1 + 1, by omega⟩ from
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
            using hrun.lt_after)
      · exact le_of_eq (hβ_eq (j + 1) (by omega) (by omega)).symm
  let t := 2 * (n - 1) - (j - 1)
  have hs_eq : (j + 2 * n - 1) % (2 * n) = j - 1 := by
    rw [show j + 2 * n - 1 = (j - 1) + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hmod : ∀ u : Fin (2 * (n - 1)), u.1 ≠ j - 1 →
      (u.1 + t) % (2 * (n - 1)) ≠ 0 ∧
      ((u.1 + t) % (2 * (n - 1)) + 2 + (j - 1)) % (2 * n) =
        if u.1 < j - 1 then u.1 else u.1 + 2 := fun u hne_j ↦ by
    have := u.isLt
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have hm1 : (u.1 + t) % (2 * (n - 1)) = u.1 + 2 * (n - 1) - (j - 1) := by
        rw [show u.1 + t = u.1 + 2 * (n - 1) - (j - 1) by dsimp [t]; omega,
          Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by rw [hm1, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        show u.1 + 2 * (n - 1) - (j - 1) + 2 + (j - 1) = u.1 + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
    · have hm1 : (u.1 + t) % (2 * (n - 1)) = u.1 - (j - 1) := by
        rw [show u.1 + t = (u.1 - (j - 1)) + 2 * (n - 1) by dsimp [t]; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by
        rw [hm1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
          show u.1 - (j - 1) + 2 + (j - 1) = u.1 + 2 by omega, Nat.mod_eq_of_lt (by omega)]⟩
  have hm0 : ∀ u : Fin (2 * (n - 1)), u.1 = j - 1 → (u.1 + t) % (2 * (n - 1)) = 0 :=
    fun u hu ↦ by rw [show u.1 + t = 2 * (n - 1) by dsimp [t]; omega, Nat.mod_self]
  have hβ_sh : shiftAngles (by omega) t (crimpAngles hn2 ⟨j, by omega⟩ β) =
      dropTwoAngles hn2 β := by
    ext u
    simp only [shiftAngles_apply, crimpAngles_def, crimpAnglesAtOne_def, dropTwoAngles, hs_eq]
    by_cases huj : u.1 = j - 1
    · simp only [hm0 u huj, ↓reduceIte, Nat.mod_eq_of_lt (show 0 + (j - 1) < 2 * n by omega),
        show (1 + (j - 1)) % (2 * n) = j by
          rw [show 1 + (j - 1) = j by omega, Nat.mod_eq_of_lt (by omega)],
        show (2 + (j - 1)) % (2 * n) = j + 1 by
          rw [show 2 + (j - 1) = j + 1 by omega, Nat.mod_eq_of_lt (by omega)]]
      rcases eq_or_ne j 1 with rfl | _
      · simp only [show u.1 = 0 by omega, ↓reduceIte, show (0 : ℕ) + (1 - 1) = 0 by omega]
        rw [hβ_eq 2 (by omega) (by omega), sub_add_cancel]
      · simp only [show u.1 ≠ 0 by omega, ↓reduceIte,
          show (0 : ℕ) + (j - 1) = j - 1 by omega]
        rw [hβ_eq (j - 1) (by omega) (by omega), hβ_eq j hj1 hjk, sub_self, zero_add]
        exact congrArg β (Fin.ext (by dsimp; omega))
    · obtain ⟨hm_ne, hm_idx⟩ := hmod u huj; simp only [hm_ne, ↓reduceIte]; have := u.isLt
      rcases lt_or_gt_of_ne huj with hlt | hgt
      · have hidx_lt : ((u.1 + t) % (2 * (n - 1)) + 2 + (j - 1)) % (2 * n) = u.1 := by
          rw [hm_idx, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        rw [show (⟨((u.1 + t) % (2 * (n - 1)) + 2 + (j - 1)) % (2 * n), _⟩ : Fin (2 * n)) =
          ⟨u.1, by omega⟩ from Fin.ext hidx_lt]
        by_cases hu0 : u.1 = 0
        · simp [hu0]
        · simp only [hu0, ↓reduceIte]
          exact (hβ_eq u.1 (by omega) (by omega)).trans
            (hβ_eq (u.1 + 2) (by omega) (by omega)).symm
      · have hidx_gt : ((u.1 + t) % (2 * (n - 1)) + 2 + (j - 1)) % (2 * n) = u.1 + 2 := by
          rw [hm_idx, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt))]
        simp only [show u.1 ≠ 0 by omega, ↓reduceIte]
        exact congrArg β (Fin.ext hidx_gt)
  have hg_sh : shiftMV (by omega) t (crimpMV hn2 ⟨j, by omega⟩ g) = dropTwoMV hn2 j g := by
    ext u; simp only [shiftMV_apply, crimpMV_def, crimpMVAtOne_apply, crimpKeepIdx_def, dropTwoMV,
      hs_eq]
    by_cases huj : u.1 = j - 1
    · simp only [hm0 u huj, show u.1 < j by omega, ↓reduceIte]
      exact congrArg g (Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega))
    · obtain ⟨hm_ne, hm_idx⟩ := hmod u huj; simp only [hm_ne, ↓reduceIte]
      rcases lt_or_gt_of_ne huj with hlt | hgt
      · simp only [show u.1 < j by omega, ↓reduceIte]
        exact congrArg g (Fin.ext (by dsimp; rw [hm_idx]; simp [hlt]))
      · simp only [show ¬ u.1 < j by omega, ↓reduceIte]
        exact congrArg g (Fin.ext (by dsimp; rw [hm_idx]; simp [not_lt.mpr (le_of_lt hgt)]))
  rw [isFoldableFlatVertex_iff_crimp hn2 (i := ⟨j, by omega⟩) hpos hK hmin_j
      (by simpa [hsuccj] using hne),
    ← isFoldableFlatVertex_shift_iff (by omega) t (satisfiesKawasaki_crimpAngles hn2 _ hK),
    hβ_sh, hg_sh]

private lemma exists_ne_adj_atOne {n k : ℕ} (hk3 : k + 3 ≤ 2 * n)
    {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hfold : IsFoldableFlatVertex (by omega) β g)
    (hrun : IsLocalMinEqualAngleRun (by omega) β ⟨1, by omega⟩ k) :
    ∃ (j : ℕ) (_ : j + 1 < 2 * n),
      1 ≤ j ∧ j ≤ k + 1 ∧ g ⟨j, by omega⟩ ≠ g ⟨j + 1, by omega⟩ := by
  obtain ⟨r, hr, hne_r⟩ := exists_ne_cyclicSucc_in_run (by omega) hpos hK hfold hrun
  have hidx1 : (⟨(1 + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
      ⟨r + 1, by omega⟩ := Fin.ext <| by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hidx1, cyclicSucc_fin (by omega) (r + 1) (by omega)] at hne_r
  exact ⟨r + 1, by omega, by omega, by omega, hne_r⟩

private lemma isFoldableFlatVertex_of_step_atOne {n len : ℕ} (hlen : 1 + len ≤ 2 * n)
    (h2 : 2 ≤ len) {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))} {P : Prop}
    {k : ℕ} (hk3 : k + 3 ≤ 2 * n) (hklen : k + 2 = len)
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hrun : IsLocalMinEqualAngleRun (by omega) β ⟨1, by omega⟩ k)
    (hP_abs : P → g.subwordMVDiff (by omega) 1 len ≠ (len : ℤ) ∧
      g.subwordMVDiff (by omega) 1 len ≠ -(len : ℤ))
    (hstep : ∀ j : ℕ, 1 ≤ j → (hj : j ≤ k + 1) →
      g ⟨j, by omega⟩ ≠ g ⟨j + 1, by omega⟩ →
        (IsFoldableFlatVertex (by omega) β g ↔ P)) :
    IsFoldableFlatVertex (by omega) β g ↔ P :=
  ⟨fun hfold ↦ by
    obtain ⟨j, _, hj1, hjk, hne⟩ := exists_ne_adj_atOne hk3 hpos hK hfold hrun
    exact (hstep j hj1 hjk hne).mp hfold,
   fun hp ↦ by
    obtain ⟨j, _, hj1, hne⟩ :=
      exists_adj_ne_in_subword (show 0 < 2 * n by omega) hlen h2 (hP_abs hp)
    exact (hstep j hj1 (by omega) hne).mpr hp⟩

private lemma isFoldableFlatVertex_evenRun_atOne_iff {n k : ℕ} (hk : Even k)
    (hkn : k + 3 ≤ 2 * n) {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hrun : IsLocalMinEqualAngleRun (by omega) β ⟨1, by omega⟩ k) :
    IsFoldableFlatVertex (by omega) β g ↔
      g.subwordMVDiff (by omega) 1 (k + 2) = 0 ∧
      IsFoldableFlatVertex (by rcases hk with ⟨m, rfl⟩; omega)
        (reduceEvenRunAnglesAtOne hk hkn β) (outsideEvenRunMVAtOne hk hkn g) := by
  have hm : ∃ m : ℕ, k = 2 * m := by rcases hk with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  rcases hm with ⟨m, rfl⟩; induction m generalizing n with
  | zero =>
    have hn2 : 2 ≤ n := by omega
    have hmin := (isLocalMinEqualAngleRun_zero_iff_isStrictLocalMin (by omega) β _).mp hrun
    have hdiff_iff :
        g.subwordMVDiff (by omega) 1 2 = 0 ↔ g ⟨1, by omega⟩ ≠ g ⟨2, by omega⟩ := by
      rw [subwordMVDiff_eq_sum_range (by omega) g 1 2 (by omega), Fin.sum_univ_two]
      cases g ⟨1, by omega⟩ <;> cases g ⟨2, by omega⟩ <;> decide
    have hα_eq : reduceEvenRunAnglesAtOne hk hkn β = crimpAnglesAtOne hn2 β := by
      ext u; rw [reduceEvenRunAnglesAtOne_def, crimpAnglesAtOne_def]
    have hg_eq : outsideEvenRunMVAtOne hk hkn g = crimpMVAtOne hn2 g := by
      ext u; change (if u.1 = 0 then _ else _) = g (if u.1 = 0 then _ else _); split_ifs <;> rfl
    change IsFoldableFlatVertex _ β g ↔ g.subwordMVDiff _ 1 2 = 0 ∧ _
    rw [hdiff_iff, hα_eq, hg_eq]
    refine ⟨fun hf ↦ ?_, fun ⟨hne, hf'⟩ ↦
      (isFoldableFlatVertex_iff_crimpAtOne hn2 hpos hK hmin.isWeakLocalMin hne).mpr hf'⟩
    have hne : g ⟨1, by omega⟩ ≠ g ⟨2, by omega⟩ := by
      simpa [cyclicSucc_fin (by omega : 0 < 2 * n) 1 (by omega)] using
        apply_ne_cyclicSucc_of_isStrictLocalMin (by omega) hpos hK hf hmin
    exact ⟨hne, (isFoldableFlatVertex_iff_crimpAtOne hn2 hpos hK hmin.isWeakLocalMin hne).mp hf⟩
  | succ m ih =>
    obtain ⟨hpos', hK', hrun'⟩ := dropTwo_preserves_run (by omega) hkn hpos hK hrun
    have h13 : β ⟨3, by omega⟩ = β ⟨1, by omega⟩ := by
      simpa [Nat.mod_eq_of_lt (show 3 < 2 * n by omega)] using hrun.eq_at (j := 2) (by omega)
    have hdim : n - 1 - (2 * m + 2) / 2 = n - (2 * (m + 1) + 2) / 2 := by omega
    refine isFoldableFlatVertex_of_step_atOne (by omega) (by omega) hkn rfl hpos hK hrun
      (fun ⟨h0, _⟩ ↦ ⟨by rw [h0]; omega, by rw [h0]; omega⟩) fun j hj1 hjk hne ↦ ?_
    let g' : MVAssignment (Fin (2 * (n - 1))) := dropTwoMV (by omega) j g
    have hdiff_eq : g'.subwordMVDiff (by omega) 1 (2 * m + 2) =
        g.subwordMVDiff (by omega) 1 (2 * (m + 1) + 2) := by
      simpa [show 2 * m + 2 = 2 * (m + 1) by omega] using
        deleteTwo_subwordMVDiff (k := 2 * (m + 1)) hkn hj1 hjk g hne
    have hout_eq : outsideEvenRunMVAtOne hk hkn g =
        fun u ↦ outsideEvenRunMVAtOne (even_two_mul m) (by omega) g'
          (Fin.cast (by rw [hdim]) u) := by
      ext u; simp only [outsideEvenRunMVAtOne, Fin.val_cast]; split_ifs
      · simp [g', dropTwoMV, show (0 : ℕ) < j by omega]
      · simp only [g', dropTwoMV, show ¬ u.1 + 2 * m + 2 < j by omega, ↓reduceIte]
        exact congrArg g (Fin.ext (by dsimp; omega))
    have hih := ih (g := g') hpos' hK' (even_two_mul m) (by omega)
      (by simpa [show 2 * (m + 1) - 2 = 2 * m by omega] using hrun')
    refine (isFoldableFlatVertex_iff_crimpRunStep (by omega) hkn hj1 hjk hpos hK hrun hne).trans
      (hih.trans ?_)
    rw [hdiff_eq, reduceEvenRunAnglesAtOne_dropTwo hk hkn h13, hout_eq]
    exact and_congr_right fun _ ↦ (isFoldableFlatVertex_cast hdim (by omega) _ _).symm

private lemma isFoldableFlatVertex_oddRun_atOne_iff {n k : ℕ} (hk : Odd k) (hkn : k + 2 ≤ 2 * n)
    {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hrun : IsLocalMinEqualAngleRun (by rcases hk with ⟨m, rfl⟩; omega) β
      ⟨1, by rcases hk with ⟨m, rfl⟩; omega⟩ k) :
    IsFoldableFlatVertex (by rcases hk with ⟨m, rfl⟩; omega) β g ↔
      (g.subwordMVDiff (by rcases hk with ⟨m, rfl⟩; omega) 1 (k + 2) = 1 ∨
        g.subwordMVDiff (by rcases hk with ⟨m, rfl⟩; omega) 1 (k + 2) = -1) ∧
      IsFoldableFlatVertex (by rcases hk with ⟨m, rfl⟩; omega)
        (reduceOddRunAnglesAtOne hk hkn β) (collapsedOddRunMVAtOne hk hkn g) := by
  have hm : ∃ m : ℕ, k = 2 * m + 1 := hk
  rcases hm with ⟨m, rfl⟩; induction m generalizing n with
  | zero =>
    have hk3 : 2 * 0 + 1 + 3 ≤ 2 * n := by omega
    have hsum3 : g.subwordMVDiff (by omega) 1 3 =
        (g ⟨1, by omega⟩).toInt + (g ⟨2, by omega⟩).toInt +
          (g ⟨3, by omega⟩).toInt := by
      rw [subwordMVDiff_eq_sum_range (by omega) g 1 3 (by omega), Fin.sum_univ_three]; rfl
    refine isFoldableFlatVertex_of_step_atOne (by omega) (by omega) hk3 rfl hpos hK hrun
      (fun ⟨hd, _⟩ ↦ by rcases hd with h | h <;> rw [h] <;> constructor <;> omega)
      fun j hj1 hj2 hne ↦ ?_
    have hdiff : g.subwordMVDiff (by omega) 1 3 = 1 ∨ g.subwordMVDiff (by omega) 1 3 = -1 := by
      rw [hsum3]; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
        (cases h1 : g ⟨1, by omega⟩ <;> cases h2 : g ⟨2, by omega⟩ <;>
          cases h3 : g ⟨3, by omega⟩ <;> simp_all)
    have hg : dropTwoMV (by omega) j g = collapsedOddRunMVAtOne hk hkn g := by
      ext u; simp only [dropTwoMV, collapsedOddRunMVAtOne]
      by_cases hu0 : u.1 = 0
      · simp [hu0, show (0 : ℕ) < j by omega]
      · by_cases hu1 : u.1 = 1
        · simp only [hu1, ↓reduceIte]
          change (if 1 < j then g ⟨1, by omega⟩ else g ⟨3, by omega⟩) =
            if g.subwordMVDiff (by omega) 1 3 = 1 then .mountain else .valley
          rw [hsum3]; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
            (cases h1 : g ⟨1, by omega⟩ <;> cases h2 : g ⟨2, by omega⟩ <;>
              cases h3 : g ⟨3, by omega⟩ <;> simp_all)
        · simp [hu0, hu1, show ¬ u.1 < j by omega]
    rw [isFoldableFlatVertex_iff_crimpRunStep (by omega) hk3 hj1 hj2 hpos hK hrun hne,
      show dropTwoAngles (by omega) β = reduceOddRunAnglesAtOne hk hkn β from
        funext fun u ↦ by rw [reduceOddRunAnglesAtOne_def, dropTwoAngles], hg]
    exact ⟨fun hf ↦ ⟨hdiff, hf⟩, And.right⟩
  | succ m ih =>
    have hk3 : 2 * (m + 1) + 1 + 3 ≤ 2 * n := hrun.add_three_le_of_satisfiesKawasaki hK
    obtain ⟨hpos', hK', hrun'⟩ := dropTwo_preserves_run (by omega) hk3 hpos hK hrun
    have hdim : n - 1 - (2 * m + 1 + 1) / 2 = n - (2 * (m + 1) + 1 + 1) / 2 := by omega
    refine isFoldableFlatVertex_of_step_atOne (by omega) (by omega) hk3 rfl hpos hK hrun
      (fun ⟨hd, _⟩ ↦ by rcases hd with h | h <;> rw [h] <;> constructor <;> omega)
      fun j hj1 hjk hne ↦ ?_
    let g' : MVAssignment (Fin (2 * (n - 1))) := dropTwoMV (by omega) j g
    have hdiff_eq : g'.subwordMVDiff (by omega) 1 (2 * m + 1 + 2) =
        g.subwordMVDiff (by omega) 1 (2 * (m + 1) + 1 + 2) := by
      simpa [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] using
        deleteTwo_subwordMVDiff (k := 2 * (m + 1) + 1) hk3 hj1 hjk g hne
    have hcol_eq : collapsedOddRunMVAtOne hk hkn g =
        fun u ↦ collapsedOddRunMVAtOne (odd_two_mul_add_one m) (by omega) g'
          (Fin.cast (by rw [hdim]) u) := by
      ext u; simp only [collapsedOddRunMVAtOne, Fin.val_cast]
      by_cases hu0 : u.1 = 0
      · simp [hu0, g', dropTwoMV, show (0 : ℕ) < j by omega]
      · by_cases hu1 : u.1 = 1
        · simp only [hu1, ↓reduceIte, Nat.one_ne_zero]; rw [hdiff_eq]
        · simp only [hu0, hu1, ↓reduceIte, g', dropTwoMV,
            show ¬ u.1 + (2 * m + 1) + 1 < j by omega]
          exact congrArg g (Fin.ext (by dsimp; omega))
    have hih := ih (g := g') hpos' hK' (odd_two_mul_add_one m) (by omega)
      (by simpa [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega] using hrun')
    refine (isFoldableFlatVertex_iff_crimpRunStep (by omega) hk3 hj1 hjk hpos hK hrun hne).trans
      (hih.trans ?_)
    rw [hdiff_eq, reduceOddRunAnglesAtOne_dropTwo hk hkn β, hcol_eq]
    exact and_congr_right fun _ ↦ (isFoldableFlatVertex_cast hdim (by omega) _ _).symm

/-- **Equal-angle run constraint (even parameter)**: on a positive Kawasaki sequence, a
local-minimum equal-angle run of `k + 1` equal angles with `Even k` forces the `k + 2` bounding
creases to have balanced mountain--valley difference `M - V = 0`. -/
theorem subwordMVDiff_of_isLocalMinEqualAngleRun_even {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) (hrun : IsLocalMinEqualAngleRun hn α i k)
    (hk : Even k) : f.subwordMVDiff (by omega) i (k + 2) = 0 := by
  let s := (i.1 + 2 * n - 1) % (2 * n)
  rw [← subwordMVDiff_shiftToOne hn f i (k + 2) hrun.add_two_le]
  exact ((isFoldableFlatVertex_evenRun_atOne_iff hk (hrun.add_three_le_of_satisfiesKawasaki hK)
    (isPositiveAngleSeq_shiftAngles hn s hpos) (satisfiesKawasaki_shiftAngles hn s hK)
    (isLocalMinEqualAngleRun_shiftToOne hn hrun)).mp
    ((isFoldableFlatVertex_shift_iff hn s hK f).mpr hfold)).1

/-- **Equal-angle run constraint (odd parameter)**: on a positive Kawasaki sequence, a
local-minimum equal-angle run of `k + 1` equal angles with `Odd k` forces the `k + 2` bounding
creases to have mountain--valley difference `M - V = ±1`. -/
theorem subwordMVDiff_of_isLocalMinEqualAngleRun_odd {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) (hrun : IsLocalMinEqualAngleRun hn α i k)
    (hk : Odd k) :
    f.subwordMVDiff (by omega) i (k + 2) = 1 ∨ f.subwordMVDiff (by omega) i (k + 2) = -1 := by
  let s := (i.1 + 2 * n - 1) % (2 * n)
  rw [← subwordMVDiff_shiftToOne hn f i (k + 2) hrun.add_two_le]
  exact ((isFoldableFlatVertex_oddRun_atOne_iff hk hrun.add_two_le
    (isPositiveAngleSeq_shiftAngles hn s hpos) (satisfiesKawasaki_shiftAngles hn s hK)
    (isLocalMinEqualAngleRun_shiftToOne hn hrun)).mp
    ((isFoldableFlatVertex_shift_iff hn s hK f).mpr hfold)).1

private lemma eq_of_subword_and_tail {n k : ℕ} (hk3 : k + 3 ≤ 2 * n)
    {g₁ g₂ : MVAssignment (Fin (2 * n))}
    (h0 : g₁ ⟨0, by omega⟩ = g₂ ⟨0, by omega⟩)
    (hw : (fun r : Fin (k + 2) ↦ g₁ ⟨1 + r.1, by omega⟩) =
      fun r : Fin (k + 2) ↦ g₂ ⟨1 + r.1, by omega⟩)
    (htail : ∀ x : Fin (2 * n), ¬ x.1 = 0 → ¬ x.1 ≤ k + 2 → g₁ x = g₂ x) :
    g₁ = g₂ := by
  ext x; by_cases hx0 : x.1 = 0
  · simpa [show x = ⟨0, by omega⟩ from Fin.ext hx0] using h0
  · by_cases hxin : x.1 ≤ k + 2
    · simpa [show (⟨1 + (x.1 - 1), by omega⟩ : Fin (2 * n)) = x from Fin.ext (by dsimp; omega)]
        using congrFun hw ⟨x.1 - 1, by omega⟩
    · exact htail x hx0 hxin

/-- **Exact recursive counting formula (even parameter)**: collapsing a local-minimum equal-angle
run of `k + 1` equal angles (`Even k`) multiplies the flat-foldable MV count by
`(k + 2).choose ((k + 2) / 2)`. -/
theorem flatVertexFoldCount_of_isLocalMinEqualAngleRun_even {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hrun : IsLocalMinEqualAngleRun hn α i k) (hk : Even k) :
    flatVertexFoldCount hn α =
      (k + 2).choose ((k + 2) / 2) *
        flatVertexFoldCount
          (by have := hrun.add_three_le_of_satisfiesKawasaki hK; rcases hk with ⟨m, rfl⟩; omega)
          (reduceEvenRunAngles hk (hrun.add_three_le_of_satisfiesKawasaki hK) i α) := by
  have hk3 := hrun.add_three_le_of_satisfiesKawasaki hK
  have hdp : 0 < n - (k + 2) / 2 := by rcases hk with ⟨m, rfl⟩; omega
  let s := (i.1 + 2 * n - 1) % (2 * n)
  set β := shiftAngles hn s α
  have hposβ := isPositiveAngleSeq_shiftAngles hn s hpos
  have hKβ := satisfiesKawasaki_shiftAngles hn s hK
  have hrunβ := isLocalMinEqualAngleRun_shiftToOne hn hrun
  rw [← flatVertexFoldCount_shift hn s hK, reduceEvenRunAngles_def,
    flatVertexFoldCount_eq_card_filter, flatVertexFoldCount_eq_card_filter,
    ← MVAssignment.card_mvDiff_eq_zero_fin hk.add_one, ← Finset.card_product]
  refine Finset.card_bij
    (fun g _ ↦ ((fun r : Fin (k + 2) ↦ g ⟨1 + r.1, by omega⟩),
      outsideEvenRunMVAtOne hk hk3 g))
    (fun g hg ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hdiff0, hfold'⟩ :=
      (isFoldableFlatVertex_evenRun_atOne_iff hk hk3 hposβ hKβ hrunβ).mp
        (Finset.mem_filter.mp hg).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfold'⟩⟩
    rwa [MVAssignment.mvDiff_eq_sum_toInt,
      ← subwordMVDiff_eq_sum_range (by omega) g 1 (k + 2) (by omega)]
  · obtain ⟨hw, hout⟩ := Prod.ext_iff.mp heq
    exact eq_of_subword_and_tail hk3
      (by simpa [outsideEvenRunMVAtOne] using congrFun hout ⟨0, by omega⟩) hw
      fun x _ hxin ↦ by
        have hx := congrFun hout ⟨x.1 - (k + 2), by have := x.isLt; omega⟩
        simp only [outsideEvenRunMVAtOne, show x.1 - (k + 2) ≠ 0 by omega, ↓reduceIte] at hx
        simpa [show (⟨x.1 - (k + 2) + k + 2, by have := x.isLt; omega⟩ : Fin (2 * n)) = x from
          Fin.ext (by dsimp; omega)] using hx
  · rcases Finset.mem_product.mp hp with ⟨hw, hg'⟩
    let g := spliceRunMV (d := k + 2) hdp p.1 p.2
    obtain ⟨hgw, hg_diff⟩ := spliceRunMV_subword (d := k + 2) hk3 hdp p.1 p.2
    have hgout : outsideEvenRunMVAtOne hk hk3 g = p.2 := by
      ext u; simp only [outsideEvenRunMVAtOne, g, spliceRunMV]
      by_cases hu0 : u.1 = 0
      · simp [show u = ⟨0, by omega⟩ from Fin.ext hu0]
      · simp only [hu0, show u.1 + k + 2 ≠ 0 by omega, show ¬ u.1 + k + 2 ≤ k + 2 by omega,
          ↓reduceIte, dite_false]; exact congrArg p.2 (Fin.ext (by dsimp; omega))
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hgw hgout⟩
    rw [isFoldableFlatVertex_evenRun_atOne_iff hk hk3 hposβ hKβ hrunβ, hg_diff, hgout]
    exact ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hg').2⟩

/-- **Exact recursive counting formula (odd parameter)**: absorbing a local-minimum equal-angle
run of `k + 1` equal angles (`Odd k`) multiplies the flat-foldable MV count by
`(k + 2).choose ((k + 1) / 2)`. -/
theorem flatVertexFoldCount_of_isLocalMinEqualAngleRun_odd {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hrun : IsLocalMinEqualAngleRun hn α i k) (hk : Odd k) :
    flatVertexFoldCount hn α =
      (k + 2).choose ((k + 1) / 2) *
        flatVertexFoldCount (by have := hrun.add_two_le; rcases hk with ⟨m, rfl⟩; omega)
          (reduceOddRunAngles hk hrun.add_two_le i α) := by
  have hk2 : k + 2 ≤ 2 * n := hrun.add_two_le
  have hk3 := hrun.add_three_le_of_satisfiesKawasaki hK
  have hdim_pos : 0 < n - (k + 1) / 2 := by rcases hk with ⟨m, rfl⟩; omega
  let s := (i.1 + 2 * n - 1) % (2 * n)
  set β := shiftAngles hn s α
  have hposβ := isPositiveAngleSeq_shiftAngles hn s hpos
  have hKβ := satisfiesKawasaki_shiftAngles hn s hK
  have hrunβ := isLocalMinEqualAngleRun_shiftToOne hn hrun
  rw [← flatVertexFoldCount_shift hn s hK, reduceOddRunAngles_def,
    flatVertexFoldCount_eq_card_filter, flatVertexFoldCount_eq_card_filter]
  let S := Finset.univ.filter (IsFoldableFlatVertex hn β)
  let G' := Finset.univ.filter (IsFoldableFlatVertex hdim_pos (reduceOddRunAnglesAtOne hk hk2 β))
  have hfiber : ∀ g' ∈ G',
      (S.filter (fun g ↦ collapsedOddRunMVAtOne hk hk2 g = g')).card =
        (k + 2).choose ((k + 1) / 2) := fun g' hg' ↦ by
    have hg'_fold := (Finset.mem_filter.mp hg').2
    rw [← MVAssignment.card_mvDiff_eq_toInt_fin hk.add_one (g' ⟨1, by omega⟩)]
    refine Finset.card_bij (fun g _ ↦ fun r : Fin (k + 2) ↦ g ⟨1 + r.1, by omega⟩)
      (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨hgs, hcol⟩ := Finset.mem_filter.mp hg
      obtain ⟨hdiff, _⟩ := (isFoldableFlatVertex_oddRun_atOne_iff hk hk2 hposβ hKβ hrunβ).mp
        (Finset.mem_filter.mp hgs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [MVAssignment.mvDiff_eq_sum_toInt,
        ← subwordMVDiff_eq_sum_range (by omega) g 1 (k + 2) (by omega)]
      have h1 : (if g.subwordMVDiff (by omega) 1 (k + 2) = 1 then CreaseSign.mountain
          else .valley) = g' ⟨1, by omega⟩ := by
        simpa [collapsedOddRunMVAtOne] using congrFun hcol ⟨1, by omega⟩
      rcases hdiff with h1d | hm1d
      · have hs : g' ⟨1, by omega⟩ = .mountain := h1.symm.trans (by simp [h1d])
        rw [h1d, hs, CreaseSign.toInt_mountain]
      · have hs : g' ⟨1, by omega⟩ = .valley := h1.symm.trans (by simp [hm1d])
        rw [hm1d, hs, CreaseSign.toInt_valley]
    · have hcol := (Finset.mem_filter.mp hg₁).2.trans (Finset.mem_filter.mp hg₂).2.symm
      exact eq_of_subword_and_tail hk3
        (by simpa [collapsedOddRunMVAtOne] using congrFun hcol ⟨0, by omega⟩) heq
        fun x _ hxin ↦ by
          have hx := congrFun hcol ⟨x.1 - (k + 1), by have := x.isLt; omega⟩
          simp only [collapsedOddRunMVAtOne, show x.1 - (k + 1) ≠ 0 by omega,
            show x.1 - (k + 1) ≠ 1 by omega, ↓reduceIte] at hx
          simpa [show (⟨x.1 - (k + 1) + k + 1, by have := x.isLt; omega⟩ : Fin (2 * n)) = x from
            Fin.ext (by dsimp; omega)] using hx
    · have hw_diff : w.mvDiff = (g' ⟨1, by omega⟩).toInt := (Finset.mem_filter.mp hw).2
      let g := spliceRunMV (d := k + 1) hdim_pos w g'
      obtain ⟨hgw, hsub⟩ := spliceRunMV_subword (d := k + 1) hk3 hdim_pos w g'
      have hg_diff : g.subwordMVDiff (by omega) 1 (k + 2) = (g' ⟨1, by omega⟩).toInt :=
        hsub.trans hw_diff
      have hg_col : collapsedOddRunMVAtOne hk hk2 g = g' := by
        ext u; simp only [collapsedOddRunMVAtOne]
        by_cases hu0 : u.1 = 0
        · simp [g, spliceRunMV, show u = ⟨0, by omega⟩ from Fin.ext hu0]
        · by_cases hu1 : u.1 = 1
          · rw [show u = ⟨1, by omega⟩ from Fin.ext hu1]
            change (if (1 : ℕ) = 0 then _ else if g.subwordMVDiff (by omega) 1 (k + 2) = 1
              then CreaseSign.mountain else .valley) = g' ⟨1, by omega⟩
            simp only [Nat.one_ne_zero, ↓reduceIte, hg_diff]; cases g' ⟨1, by omega⟩ <;> simp
          · simp only [hu0, hu1, ↓reduceIte, g, spliceRunMV, show u.1 + k + 1 ≠ 0 by omega,
              show ¬ u.1 + k + 1 ≤ k + 2 by omega, dite_false]
            exact congrArg g' (Fin.ext (by dsimp; omega))
      refine ⟨g, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg_col⟩, hgw⟩
      rw [isFoldableFlatVertex_oddRun_atOne_iff hk hk2 hposβ hKβ hrunβ, hg_diff, hg_col]
      exact ⟨by cases g' ⟨1, by omega⟩ <;> simp, hg'_fold⟩
  have hmaps : ∀ g ∈ S, collapsedOddRunMVAtOne hk hk2 g ∈ G' := fun g hg ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((isFoldableFlatVertex_oddRun_atOne_iff hk hk2 hposβ hKβ hrunβ).mp
        (Finset.mem_filter.mp hg).2).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- For every positive Kawasaki degree-4 vertex, the number of flat-foldable MV assignments lies in
`{4, 6, 8}`. -/
theorem flatVertexFoldCount_fin_four_mem {α : Fin (2 * 2) → R}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) :
    flatVertexFoldCount (by omega : 0 < 2) α ∈ ({4, 6, 8} : Finset ℕ) := by
  by_cases hconst : ∀ j : Fin (2 * 2), α j = α ⟨0, by omega⟩
  · rw [show α = fun _ ↦ α ⟨0, by omega⟩ from funext hconst,
      flatVertexFoldCount_const (by omega) (hpos ⟨0, by omega⟩)]; decide
  · push Not at hconst; obtain ⟨j₀, hj₀⟩ := hconst
    obtain ⟨i, k, hrun, _⟩ :=
      exists_globalMin_run_of_not_const (by omega : 0 < 2) ⟨j₀, ⟨0, by omega⟩, hj₀⟩
    have hk3 : k + 3 ≤ 4 := hrun.add_three_le_of_satisfiesKawasaki hK
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [flatVertexFoldCount_of_isLocalMinEqualAngleRun_even (by omega) hpos hK hrun (by decide),
        flatVertexFoldCount_one (isPositiveAngleSeq_reduceEvenRunAngles (by decide) hk3 hpos hrun)]
      decide
    · rw [flatVertexFoldCount_of_isLocalMinEqualAngleRun_odd (by omega) hpos hK hrun (by decide),
        flatVertexFoldCount_one
          (isPositiveAngleSeq_reduceOddRunAngles (by decide) hrun.add_two_le i hpos)]
      decide

end RunConstraintsAndRecurrence

end OrigamiFlatFold
