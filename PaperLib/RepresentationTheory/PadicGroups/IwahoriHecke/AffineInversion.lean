module

public import Mathlib.Data.Int.Interval
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs

import Mathlib.Tactic.Ring

/-!
# Affine Root Hyperplanes, Finite Inversion Sets, and Metric Laws of Iwahori Length

This module constructs the affine root system $\Phi_{\mathrm{aff}}$ of $\mathrm{GL}_n$, its
Iwahori positivity partition $\Phi_{\mathrm{aff}} = \Phi_{\mathrm{aff}}^+ \sqcup
(-\Phi_{\mathrm{aff}}^+)$, the left action of the extended affine Weyl group $\widetilde{W}_n =
X_*(T_n) \rtimes S_n$, and the explicit finite root inversion set
`PadicGroups.affineInversionSet` whose cardinality equals `PadicGroups.iwahoriLength`. From this
combinatorial realization we deduce inversion symmetry `ℓ(w⁻¹) = ℓ(w)`, triangle subadditivity
`ℓ(w₁ w₂) ≤ ℓ(w₁) + ℓ(w₂)`, and the exact root-inversion criteria for length additivity.

## Main declarations

* `PadicGroups.AffineRoot`, `PadicGroups.IsPositiveAffineRoot`, `PadicGroups.oppAffineRoot`,
  `PadicGroups.simpleFiniteRoot`, `PadicGroups.lowestAffineRoot`
* `PadicGroups.affineRootAct`, `PadicGroups.affineRootAct_one`, `PadicGroups.affineRootAct_mul`,
  `PadicGroups.affineRootAct_oppAffineRoot`
* `PadicGroups.affinePairInversionSet`, `PadicGroups.affineInversionSet`,
  `PadicGroups.mem_affineInversionSet_iff`, `PadicGroups.card_affineInversionSet_eq_iwahoriLength`
* `PadicGroups.iwahoriLength_inv`, `PadicGroups.iwahoriLength_mul_le`,
  `PadicGroups.iwahoriLength_mul_eq_add_iff`,
  `PadicGroups.iwahoriLength_mul_eq_add_iff_forall_inv`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

private lemma iwahoriPairLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n) :
    iwahoriPairLength w a b =
      if w.perm a < w.perm b then
        (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
      else
        (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs :=
  rfl

private lemma iwahoriLength_eq_sum {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w = ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2 :=
  rfl

/-! ### 1. Affine Roots, Positivity Partition, and Left Group Action -/

/-- An affine root `(i, j, k)` (`i ≠ j`) of `GL_n`, representing the affine root functional
`x ↦ x_i - x_j + k` and the affine root subgroup `I + 𝒪_F ϖ^k E_{i,j}`. -/
@[ext]
structure AffineRoot (n : ℕ) where
  /-- Row index `i ∈ Fin n` of the underlying finite root `e_i - e_j`. -/
  row : Fin n
  /-- Column index `j ∈ Fin n` of the underlying finite root `e_i - e_j`. -/
  col : Fin n
  /-- Affine height `k ∈ ℤ`. -/
  height : ℤ
  /-- Distinctness `i ≠ j` of the root indices. -/
  row_ne_col : row ≠ col
  deriving DecidableEq

/-- Positivity of an affine root relative to the standard upper-triangular Iwahori subgroup:
upper-triangular roots `(i < j)` have height `k ≥ 0`, while lower-triangular roots `(j < i)` have
height `k ≥ 1`. -/
def IsPositiveAffineRoot {n : ℕ} (α : AffineRoot n) : Prop :=
  (α.row < α.col ∧ 0 ≤ α.height) ∨ (α.col < α.row ∧ 1 ≤ α.height)

/-- Decidability of positivity for affine roots relative to the standard Iwahori subgroup. -/
scoped instance instDecidablePredIsPositiveAffineRoot (n : ℕ) :
    DecidablePred (@IsPositiveAffineRoot n) :=
  fun α ↦ inferInstanceAs (Decidable ((α.row < α.col ∧ 0 ≤ α.height) ∨
    (α.col < α.row ∧ 1 ≤ α.height)))

theorem isPositiveAffineRoot_iff_of_row_lt_col {n : ℕ} {α : AffineRoot n}
    (h : α.row < α.col) :
    IsPositiveAffineRoot α ↔ 0 ≤ α.height := by
  unfold IsPositiveAffineRoot
  have hnot : ¬ α.col < α.row := not_lt_of_gt h
  simp [h, hnot]

theorem isPositiveAffineRoot_iff_of_col_lt_row {n : ℕ} {α : AffineRoot n}
    (h : α.col < α.row) :
    IsPositiveAffineRoot α ↔ 1 ≤ α.height := by
  unfold IsPositiveAffineRoot
  have hnot : ¬ α.row < α.col := not_lt_of_gt h
  simp [h, hnot]

theorem isPositiveAffineRoot_of_row_lt_col {n : ℕ} {α : AffineRoot n}
    (hrc : α.row < α.col) (hk : 0 ≤ α.height) :
    IsPositiveAffineRoot α :=
  Or.inl ⟨hrc, hk⟩

theorem isPositiveAffineRoot_of_col_lt_row {n : ℕ} {α : AffineRoot n}
    (hcr : α.col < α.row) (hk : 1 ≤ α.height) :
    IsPositiveAffineRoot α :=
  Or.inr ⟨hcr, hk⟩

/-- Opposite affine root `-α = (j, i, -k)` negated across the affine hyperplane
`x_i - x_j + k = 0`. -/
def oppAffineRoot {n : ℕ} (α : AffineRoot n) : AffineRoot n where
  row := α.col
  col := α.row
  height := -α.height
  row_ne_col := α.row_ne_col.symm

@[simp]
theorem oppAffineRoot_row {n : ℕ} (α : AffineRoot n) :
    (oppAffineRoot α).row = α.col :=
  rfl

@[simp]
theorem oppAffineRoot_col {n : ℕ} (α : AffineRoot n) :
    (oppAffineRoot α).col = α.row :=
  rfl

@[simp]
theorem oppAffineRoot_height {n : ℕ} (α : AffineRoot n) :
    (oppAffineRoot α).height = -α.height :=
  rfl

@[simp]
theorem oppAffineRoot_oppAffineRoot {n : ℕ} (α : AffineRoot n) :
    oppAffineRoot (oppAffineRoot α) = α := by
  ext
  · rfl
  · rfl
  · simp [oppAffineRoot]

theorem oppAffineRoot_involutive (n : ℕ) :
    Function.Involutive (@oppAffineRoot n) :=
  oppAffineRoot_oppAffineRoot

/-- Exact positivity partition `Φ_aff = Φ_aff^+ ⊔ (-Φ_aff^+)`: `oppAffineRoot α` is positive if
and only if `α` is not positive. -/
@[simp]
theorem isPositiveAffineRoot_oppAffineRoot_iff {n : ℕ} (α : AffineRoot n) :
    IsPositiveAffineRoot (oppAffineRoot α) ↔ ¬ IsPositiveAffineRoot α := by
  rcases lt_trichotomy α.row α.col with hlt | heq | hgt
  · have hopp : (oppAffineRoot α).col < (oppAffineRoot α).row := hlt
    rw [isPositiveAffineRoot_iff_of_col_lt_row hopp, isPositiveAffineRoot_iff_of_row_lt_col hlt]
    simp only [oppAffineRoot_height]
    omega
  · exact absurd heq α.row_ne_col
  · have hopp : (oppAffineRoot α).row < (oppAffineRoot α).col := hgt
    rw [isPositiveAffineRoot_iff_of_row_lt_col hopp, isPositiveAffineRoot_iff_of_col_lt_row hgt]
    simp only [oppAffineRoot_height]
    omega

theorem not_isPositiveAffineRoot_iff {n : ℕ} (α : AffineRoot n) :
    ¬ IsPositiveAffineRoot α ↔ IsPositiveAffineRoot (oppAffineRoot α) :=
  (isPositiveAffineRoot_oppAffineRoot_iff α).symm

/-- The `i`-th simple finite affine root `α_i = (i, i + 1, 0)` for `i + 1 < n`. -/
def simpleFiniteRoot {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : AffineRoot n where
  row := i
  col := ⟨i.val + 1, hi⟩
  height := 0
  row_ne_col h := by
    have hv : i.val = i.val + 1 := congrArg Fin.val h
    omega

@[simp]
theorem simpleFiniteRoot_row {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRoot i hi).row = i :=
  rfl

@[simp]
theorem simpleFiniteRoot_col {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRoot i hi).col = ⟨i.val + 1, hi⟩ :=
  rfl

@[simp]
theorem simpleFiniteRoot_height {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRoot i hi).height = 0 :=
  rfl

/-- Every simple finite root `α_i = (i, i + 1, 0)` is positive. -/
theorem isPositiveAffineRoot_simpleFiniteRoot {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    IsPositiveAffineRoot (simpleFiniteRoot i hi) := by
  apply isPositiveAffineRoot_of_row_lt_col
  · change i.val < i.val + 1
    omega
  · exact le_rfl

/-- The lowest-alcove simple affine root `α_0 = (n - 1, 0, 1)` for `2 ≤ n`. -/
def lowestAffineRoot (n : ℕ) (hn : 2 ≤ n) : AffineRoot n where
  row := ⟨n - 1, by omega⟩
  col := ⟨0, by omega⟩
  height := 1
  row_ne_col h := by
    have hv : n - 1 = 0 := congrArg Fin.val h
    omega

@[simp]
theorem lowestAffineRoot_row (n : ℕ) (hn : 2 ≤ n) :
    (lowestAffineRoot n hn).row = ⟨n - 1, by omega⟩ :=
  rfl

@[simp]
theorem lowestAffineRoot_col (n : ℕ) (hn : 2 ≤ n) :
    (lowestAffineRoot n hn).col = ⟨0, by omega⟩ :=
  rfl

@[simp]
theorem lowestAffineRoot_height (n : ℕ) (hn : 2 ≤ n) :
    (lowestAffineRoot n hn).height = 1 :=
  rfl

/-- The lowest-alcove simple affine root `α_0 = (n - 1, 0, 1)` is positive. -/
theorem isPositiveAffineRoot_lowestAffineRoot (n : ℕ) (hn : 2 ≤ n) :
    IsPositiveAffineRoot (lowestAffineRoot n hn) := by
  apply isPositiveAffineRoot_of_col_lt_row
  · change 0 < n - 1
    omega
  · exact le_rfl

/-- Left action of `w = (λ, σ) ∈ ExtendedAffineWeyl n` on `AffineRoot n`, sending
`(i, j, k)` to `(σ(i), σ(j), k + λ_{σ(i)} - λ_{σ(j)})`. -/
def affineRootAct {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) : AffineRoot n where
  row := w.perm α.row
  col := w.perm α.col
  height := α.height + w.coweight (w.perm α.row) - w.coweight (w.perm α.col)
  row_ne_col := w.perm.injective.ne α.row_ne_col

@[simp]
theorem affineRootAct_row {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    (affineRootAct w α).row = w.perm α.row :=
  rfl

@[simp]
theorem affineRootAct_col {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    (affineRootAct w α).col = w.perm α.col :=
  rfl

@[simp]
theorem affineRootAct_height {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    (affineRootAct w α).height =
      α.height + w.coweight (w.perm α.row) - w.coweight (w.perm α.col) :=
  rfl

@[simp]
theorem affineRootAct_one {n : ℕ} (α : AffineRoot n) :
    affineRootAct (1 : ExtendedAffineWeyl n) α = α := by
  ext
  · simp [affineRootAct]
  · simp [affineRootAct]
  · simp [affineRootAct]

theorem affineRootAct_mul {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) (α : AffineRoot n) :
    affineRootAct (w₁ * w₂) α = affineRootAct w₁ (affineRootAct w₂ α) := by
  have hcan : ∀ x : Fin n, w₁.perm⁻¹ (w₁.perm x) = x := fun x ↦ by simp
  ext
  · simp [affineRootAct]
  · simp [affineRootAct]
  · simp only [affineRootAct_height, affineRootAct_row, affineRootAct_col,
      ExtendedAffineWeyl.mul_coweight, ExtendedAffineWeyl.mul_perm, Pi.add_apply,
      coweightPermAct_apply, Equiv.Perm.mul_apply, hcan]
    ring

instance instMulActionExtendedAffineWeylAffineRoot (n : ℕ) :
    MulAction (ExtendedAffineWeyl n) (AffineRoot n) where
  smul := affineRootAct
  one_smul := affineRootAct_one
  mul_smul := affineRootAct_mul

@[simp]
theorem affineRootAct_inv_apply_cancel {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    affineRootAct w⁻¹ (affineRootAct w α) = α := by
  rw [← affineRootAct_mul, inv_mul_cancel, affineRootAct_one]

@[simp]
theorem affineRootAct_apply_inv_cancel {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    affineRootAct w (affineRootAct w⁻¹ α) = α := by
  rw [← affineRootAct_mul, mul_inv_cancel, affineRootAct_one]

theorem affineRootAct_injective {n : ℕ} (w : ExtendedAffineWeyl n) :
    Function.Injective (affineRootAct w) := by
  intro α β h
  have h' := congrArg (affineRootAct w⁻¹) h
  simpa using h'

/-- The `ExtendedAffineWeyl` action on affine roots commutes with `oppAffineRoot`. -/
theorem affineRootAct_oppAffineRoot {n : ℕ} (w : ExtendedAffineWeyl n) (α : AffineRoot n) :
    affineRootAct w (oppAffineRoot α) = oppAffineRoot (affineRootAct w α) := by
  ext
  · rfl
  · rfl
  · simp only [affineRootAct_height, oppAffineRoot_height, oppAffineRoot_row, oppAffineRoot_col]
    ring

/-! ### 2. Explicit Finite Inversion Set `affineInversionSet` and Length Formula -/

/-- Height-embedding `k ↦ (a, b, k)` for a fixed distinct pair `a ≠ b` in `Fin n`. -/
def affineRootPairEmb {n : ℕ} (a b : Fin n) (hne : a ≠ b) : ℤ ↪ AffineRoot n where
  toFun k := ⟨a, b, k, hne⟩
  inj' := fun _ _ h ↦ congrArg AffineRoot.height h

/-- Finite slice of positive affine roots on `{a, b}` (`a < b`) inverted by `w ∈ W̃_n`. -/
def affinePairInversionSet {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n)
    (hab : a < b) : Finset (AffineRoot n) :=
  (if w.perm a < w.perm b then
      Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a))
    else
      Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a) + 1)).map
      (affineRootPairEmb a b (ne_of_lt hab)) ∪
    (if w.perm a < w.perm b then
      Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b) + 1)
    else
      Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b))).map
      (affineRootPairEmb b a (ne_of_lt hab).symm)

private lemma mem_upperSlice_iff {n : ℕ} (w : ExtendedAffineWeyl n) {a b : Fin n}
    (hab : a < b) (k : ℤ) :
    k ∈ (if w.perm a < w.perm b then
        Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a))
      else
        Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a) + 1)) ↔
      0 ≤ k ∧ ¬ IsPositiveAffineRoot (affineRootAct w ⟨a, b, k, ne_of_lt hab⟩) := by
  have hne : w.perm a ≠ w.perm b := w.perm.injective.ne (ne_of_lt hab)
  by_cases hlt : w.perm a < w.perm b
  · simp only [hlt, ↓reduceIte, Finset.mem_Ico]
    rw [isPositiveAffineRoot_iff_of_row_lt_col hlt]
    simp only [affineRootAct_height]
    omega
  · simp only [hlt, ↓reduceIte, Finset.mem_Ico]
    have hgt : w.perm b < w.perm a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    rw [isPositiveAffineRoot_iff_of_col_lt_row hgt]
    simp only [affineRootAct_height]
    omega

private lemma mem_lowerSlice_iff {n : ℕ} (w : ExtendedAffineWeyl n) {a b : Fin n}
    (hab : a < b) (k : ℤ) :
    k ∈ (if w.perm a < w.perm b then
        Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b) + 1)
      else
        Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b))) ↔
      1 ≤ k ∧ ¬ IsPositiveAffineRoot (affineRootAct w ⟨b, a, k, (ne_of_lt hab).symm⟩) := by
  have hne : w.perm a ≠ w.perm b := w.perm.injective.ne (ne_of_lt hab)
  by_cases hlt : w.perm a < w.perm b
  · simp only [hlt, ↓reduceIte, Finset.mem_Ico]
    rw [isPositiveAffineRoot_iff_of_col_lt_row hlt]
    simp only [affineRootAct_height]
    omega
  · simp only [hlt, ↓reduceIte, Finset.mem_Ico]
    have hgt : w.perm b < w.perm a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    rw [isPositiveAffineRoot_iff_of_row_lt_col hgt]
    simp only [affineRootAct_height]
    omega

private lemma pair_of_mem_affinePairInversionSet {n : ℕ} {w : ExtendedAffineWeyl n}
    {a b : Fin n} {hab : a < b} {α : AffineRoot n}
    (hα : α ∈ affinePairInversionSet w a b hab) :
    (min α.row α.col, max α.row α.col) = (a, b) := by
  unfold affinePairInversionSet at hα
  rcases Finset.mem_union.mp hα with hu | hl
  · rcases Finset.mem_map.mp hu with ⟨k, _, rfl⟩
    change (min a b, max a b) = (a, b)
    rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
  · rcases Finset.mem_map.mp hl with ⟨k, _, rfl⟩
    change (min b a, max b a) = (a, b)
    rw [min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

private lemma card_affinePairInversionSet_eq {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n)
    (hab : a < b) :
    (affinePairInversionSet w a b hab).card = iwahoriPairLength w a b := by
  unfold affinePairInversionSet
  have hdisj : Disjoint
      ((if w.perm a < w.perm b then
          Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a))
        else
          Finset.Ico 0 (w.coweight (w.perm b) - w.coweight (w.perm a) + 1)).map
        (affineRootPairEmb a b (ne_of_lt hab)))
      ((if w.perm a < w.perm b then
          Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b) + 1)
        else
          Finset.Ico 1 (w.coweight (w.perm a) - w.coweight (w.perm b))).map
        (affineRootPairEmb b a (ne_of_lt hab).symm)) := by
    rw [Finset.disjoint_left]
    intro α hu hl
    rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hl with ⟨_, _, h₂⟩
    have hba : b = a := congrArg AffineRoot.row h₂
    exact (ne_of_lt hab) hba.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    iwahoriPairLength_eq]
  by_cases hlt : w.perm a < w.perm b
  · simp only [hlt, ↓reduceIte, Int.card_Ico]
    omega
  · simp only [hlt, ↓reduceIte, Int.card_Ico]
    omega

/-- Explicit finite set `Inv(w) = {α ∈ Φ_aff^+ | w(α) ∉ Φ_aff^+}` of positive affine roots sent
to negative affine roots by `w ∈ ExtendedAffineWeyl n`. -/
def affineInversionSet {n : ℕ} (w : ExtendedAffineWeyl n) : Finset (AffineRoot n) :=
  (upperPairs n).attach.biUnion
    (fun p ↦ affinePairInversionSet w p.1.1 p.1.2 (mem_upperPairs_iff.mp p.2))

/-- Membership characterization of `affineInversionSet w`: an affine root belongs to
`affineInversionSet w` if and only if it is positive and `affineRootAct w α` is not positive. -/
@[simp]
theorem mem_affineInversionSet_iff {n : ℕ} {w : ExtendedAffineWeyl n} {α : AffineRoot n} :
    α ∈ affineInversionSet w ↔
      IsPositiveAffineRoot α ∧ ¬ IsPositiveAffineRoot (affineRootAct w α) := by
  unfold affineInversionSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hp⟩, _, hmem⟩
    have hab : a < b := mem_upperPairs_iff.mp hp
    unfold affinePairInversionSet at hmem
    rcases Finset.mem_union.mp hmem with hu | hl
    · rcases Finset.mem_map.mp hu with ⟨k, hk, rfl⟩
      rw [mem_upperSlice_iff w hab] at hk
      exact ⟨isPositiveAffineRoot_of_row_lt_col hab hk.1, hk.2⟩
    · rcases Finset.mem_map.mp hl with ⟨k, hk, rfl⟩
      rw [mem_lowerSlice_iff w hab] at hk
      exact ⟨isPositiveAffineRoot_of_col_lt_row hab hk.1, hk.2⟩
  · rintro ⟨hpos, hneg⟩
    rcases hpos with ⟨hrc, hk0⟩ | ⟨hcr, hk1⟩
    · have hp : (α.row, α.col) ∈ upperPairs n := mem_upperPairs_iff.mpr hrc
      refine ⟨⟨(α.row, α.col), hp⟩, Finset.mem_attach _ _, ?_⟩
      unfold affinePairInversionSet
      apply Finset.mem_union_left
      rw [Finset.mem_map]
      exact ⟨α.height, (mem_upperSlice_iff w hrc α.height).mpr ⟨hk0, hneg⟩, rfl⟩
    · have hp : (α.col, α.row) ∈ upperPairs n := mem_upperPairs_iff.mpr hcr
      refine ⟨⟨(α.col, α.row), hp⟩, Finset.mem_attach _ _, ?_⟩
      unfold affinePairInversionSet
      apply Finset.mem_union_right
      rw [Finset.mem_map]
      exact ⟨α.height, (mem_lowerSlice_iff w hcr α.height).mpr ⟨hk1, hneg⟩, rfl⟩

/-- The cardinality of the finite root inversion set `affineInversionSet w` equals the closed-form
Iwahori–Matsumoto length `iwahoriLength w`. -/
theorem card_affineInversionSet_eq_iwahoriLength {n : ℕ} (w : ExtendedAffineWeyl n) :
    (affineInversionSet w).card = iwahoriLength w := by
  unfold affineInversionSet
  have hdisj : Set.PairwiseDisjoint
      ((upperPairs n).attach : Set {p // p ∈ upperPairs n})
      (fun p ↦ affinePairInversionSet w p.1.1 p.1.2 (mem_upperPairs_iff.mp p.2)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    apply hne
    apply Subtype.ext
    have hp₁ := pair_of_mem_affinePairInversionSet h₁
    have hp₂ := pair_of_mem_affinePairInversionSet h₂
    exact hp₁.symm.trans hp₂
  rw [Finset.card_biUnion hdisj]
  have hcongr :
      ∑ p ∈ (upperPairs n).attach,
          (affinePairInversionSet w p.1.1 p.1.2 (mem_upperPairs_iff.mp p.2)).card =
        ∑ p ∈ (upperPairs n).attach, iwahoriPairLength w p.1.1 p.1.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact card_affinePairInversionSet_eq w p.1.1 p.1.2 (mem_upperPairs_iff.mp p.2)
  rw [hcongr, Finset.sum_attach (upperPairs n) (fun p ↦ iwahoriPairLength w p.1 p.2)]
  exact (iwahoriLength_eq_sum w).symm

@[simp]
theorem affineInversionSet_one (n : ℕ) :
    affineInversionSet (1 : ExtendedAffineWeyl n) = ∅ := by
  ext α
  simp

theorem affineInversionSet_eq_empty_iff {n : ℕ} (w : ExtendedAffineWeyl n) :
    affineInversionSet w = ∅ ↔ iwahoriLength w = 0 := by
  rw [← Finset.card_eq_zero, card_affineInversionSet_eq_iwahoriLength]

/-! ### 3. Inversion Symmetry, Subadditivity, and Exact Additivity Criteria -/

/-- Inversion symmetry `ℓ(w⁻¹) = ℓ(w)` of Iwahori–Matsumoto length, proved via the explicit
bijection `α ↦ oppAffineRoot (affineRootAct w α)` between `affineInversionSet w` and
`affineInversionSet w⁻¹`. -/
@[simp]
theorem iwahoriLength_inv {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w⁻¹ = iwahoriLength w := by
  rw [← card_affineInversionSet_eq_iwahoriLength, ← card_affineInversionSet_eq_iwahoriLength]
  symm
  refine Finset.card_bij (fun α _ ↦ oppAffineRoot (affineRootAct w α)) ?_ ?_ ?_
  · intro α hα
    rw [mem_affineInversionSet_iff] at hα ⊢
    refine ⟨(isPositiveAffineRoot_oppAffineRoot_iff _).mpr hα.2, ?_⟩
    rw [affineRootAct_oppAffineRoot, affineRootAct_inv_apply_cancel,
      isPositiveAffineRoot_oppAffineRoot_iff, not_not]
    exact hα.1
  · intro α₁ _ α₂ _ h
    have h' := congrArg oppAffineRoot h
    simp only [oppAffineRoot_oppAffineRoot] at h'
    exact affineRootAct_injective w h'
  · intro β hβ
    rw [mem_affineInversionSet_iff] at hβ
    refine ⟨oppAffineRoot (affineRootAct w⁻¹ β), ?_, ?_⟩
    · rw [mem_affineInversionSet_iff]
      refine ⟨(isPositiveAffineRoot_oppAffineRoot_iff _).mpr hβ.2, ?_⟩
      rw [affineRootAct_oppAffineRoot, affineRootAct_apply_inv_cancel,
        isPositiveAffineRoot_oppAffineRoot_iff, not_not]
      exact hβ.1
    · rw [affineRootAct_oppAffineRoot, affineRootAct_apply_inv_cancel,
        oppAffineRoot_oppAffineRoot]

private def pullInversionSet {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) : Finset (AffineRoot n) :=
  (affineInversionSet w₁).map ⟨affineRootAct w₂⁻¹, affineRootAct_injective w₂⁻¹⟩

private lemma mem_pullInversionSet_iff {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} {α : AffineRoot n} :
    α ∈ pullInversionSet w₁ w₂ ↔
      IsPositiveAffineRoot (affineRootAct w₂ α) ∧
        ¬ IsPositiveAffineRoot (affineRootAct (w₁ * w₂) α) := by
  unfold pullInversionSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [mem_affineInversionSet_iff] at hβ
    simp only [Function.Embedding.coeFn_mk, affineRootAct_apply_inv_cancel, affineRootAct_mul]
    exact hβ
  · rintro ⟨hpos, hneg⟩
    refine ⟨affineRootAct w₂ α, ?_, ?_⟩
    · rw [mem_affineInversionSet_iff, ← affineRootAct_mul]
      exact ⟨hpos, hneg⟩
    · simp

private lemma disjoint_affineInversionSet_pullInversionSet {n : ℕ}
    (w₁ w₂ : ExtendedAffineWeyl n) :
    Disjoint (affineInversionSet w₂) (pullInversionSet w₁ w₂) := by
  rw [Finset.disjoint_left]
  intro α h₂ hp
  exact (mem_affineInversionSet_iff.mp h₂).2 (mem_pullInversionSet_iff.mp hp).1

private lemma affineInversionSet_mul_subset_union {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    affineInversionSet (w₁ * w₂) ⊆ affineInversionSet w₂ ∪ pullInversionSet w₁ w₂ := by
  intro α hα
  rw [mem_affineInversionSet_iff] at hα
  rw [Finset.mem_union, mem_affineInversionSet_iff, mem_pullInversionSet_iff]
  by_cases h₂ : IsPositiveAffineRoot (affineRootAct w₂ α)
  · exact Or.inr ⟨h₂, hα.2⟩
  · exact Or.inl ⟨hα.1, h₂⟩

private lemma card_union_pullInversionSet {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    (affineInversionSet w₂ ∪ pullInversionSet w₁ w₂).card =
      iwahoriLength w₁ + iwahoriLength w₂ := by
  rw [Finset.card_union_of_disjoint (disjoint_affineInversionSet_pullInversionSet w₁ w₂)]
  unfold pullInversionSet
  rw [Finset.card_map, card_affineInversionSet_eq_iwahoriLength,
    card_affineInversionSet_eq_iwahoriLength, add_comm]

/-- Triangle subadditivity `ℓ(w₁ w₂) ≤ ℓ(w₁) + ℓ(w₂)` on `ExtendedAffineWeyl n`. -/
theorem iwahoriLength_mul_le {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    iwahoriLength (w₁ * w₂) ≤ iwahoriLength w₁ + iwahoriLength w₂ := by
  rw [← card_affineInversionSet_eq_iwahoriLength (w₁ * w₂), ← card_union_pullInversionSet w₁ w₂]
  exact Finset.card_le_card (affineInversionSet_mul_subset_union w₁ w₂)

/-- Exact length-additivity criterion in terms of inversion-set inclusion:
`ℓ(w₁ w₂) = ℓ(w₁) + ℓ(w₂)` if and only if `affineInversionSet w₂ ⊆ affineInversionSet (w₁ * w₂)`. -/
theorem iwahoriLength_mul_eq_add_iff {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂ ↔
      affineInversionSet w₂ ⊆ affineInversionSet (w₁ * w₂) := by
  rw [← card_affineInversionSet_eq_iwahoriLength (w₁ * w₂), ← card_union_pullInversionSet w₁ w₂]
  constructor
  · intro hcard
    have heq : affineInversionSet (w₁ * w₂) =
        affineInversionSet w₂ ∪ pullInversionSet w₁ w₂ :=
      Finset.eq_of_subset_of_card_le (affineInversionSet_mul_subset_union w₁ w₂)
        (le_of_eq hcard.symm)
    rw [heq]
    exact Finset.subset_union_left
  · intro hsub
    have hunion_sub :
        affineInversionSet w₂ ∪ pullInversionSet w₁ w₂ ⊆ affineInversionSet (w₁ * w₂) := by
      refine Finset.union_subset hsub ?_
      intro γ hγ
      rw [mem_pullInversionSet_iff] at hγ
      rw [mem_affineInversionSet_iff]
      refine ⟨?_, hγ.2⟩
      by_contra hnotpos
      have hα_mem : oppAffineRoot γ ∈ affineInversionSet w₂ := by
        rw [mem_affineInversionSet_iff]
        refine ⟨(isPositiveAffineRoot_oppAffineRoot_iff γ).mpr hnotpos, ?_⟩
        rw [affineRootAct_oppAffineRoot, isPositiveAffineRoot_oppAffineRoot_iff, not_not]
        exact hγ.1
      have hα_prod := (mem_affineInversionSet_iff.mp (hsub hα_mem)).2
      rw [affineRootAct_oppAffineRoot, isPositiveAffineRoot_oppAffineRoot_iff,
        not_not] at hα_prod
      exact hγ.2 hα_prod
    have heq : affineInversionSet (w₁ * w₂) =
        affineInversionSet w₂ ∪ pullInversionSet w₁ w₂ :=
      Finset.Subset.antisymm (affineInversionSet_mul_subset_union w₁ w₂) hunion_sub
    rw [heq]

/-- Dual length-additivity criterion: `ℓ(w₁ w₂) = ℓ(w₁) + ℓ(w₂)` if and only if `w₂⁻¹` sends every
inverted root of `w₁` to a positive affine root. -/
theorem iwahoriLength_mul_eq_add_iff_forall_inv {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n) :
    iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂ ↔
      ∀ α ∈ affineInversionSet w₁, IsPositiveAffineRoot (affineRootAct w₂⁻¹ α) := by
  rw [iwahoriLength_mul_eq_add_iff]
  constructor
  · intro hsub α hα
    by_contra hnotpos
    have hβ_mem : oppAffineRoot (affineRootAct w₂⁻¹ α) ∈ affineInversionSet w₂ := by
      rw [mem_affineInversionSet_iff]
      refine ⟨(isPositiveAffineRoot_oppAffineRoot_iff _).mpr hnotpos, ?_⟩
      rw [affineRootAct_oppAffineRoot, affineRootAct_apply_inv_cancel,
        isPositiveAffineRoot_oppAffineRoot_iff, not_not]
      exact (mem_affineInversionSet_iff.mp hα).1
    have hβ_prod := (mem_affineInversionSet_iff.mp (hsub hβ_mem)).2
    rw [affineRootAct_mul, affineRootAct_oppAffineRoot, affineRootAct_apply_inv_cancel,
      affineRootAct_oppAffineRoot, isPositiveAffineRoot_oppAffineRoot_iff, not_not] at hβ_prod
    exact (mem_affineInversionSet_iff.mp hα).2 hβ_prod
  · intro hall β hβ
    rw [mem_affineInversionSet_iff] at hβ ⊢
    refine ⟨hβ.1, ?_⟩
    intro hpos_prod
    have hopp_w₁ : oppAffineRoot (affineRootAct w₂ β) ∈ affineInversionSet w₁ := by
      rw [mem_affineInversionSet_iff]
      refine ⟨(isPositiveAffineRoot_oppAffineRoot_iff _).mpr hβ.2, ?_⟩
      rw [affineRootAct_oppAffineRoot, ← affineRootAct_mul,
        isPositiveAffineRoot_oppAffineRoot_iff, not_not]
      exact hpos_prod
    have hpull := hall _ hopp_w₁
    rw [affineRootAct_oppAffineRoot, affineRootAct_inv_apply_cancel,
      isPositiveAffineRoot_oppAffineRoot_iff] at hpull
    exact hpull hβ.1

end PadicGroups
