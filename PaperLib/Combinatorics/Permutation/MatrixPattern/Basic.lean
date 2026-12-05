module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Lattice.Nat

/-!
# Zero-One Matrix Patterns, Saturation, and Witnesses

Foundational definitions and basic API for finite `0`-`1` matrices (`Matrix (Fin m) (Fin n) Bool`),
pattern containment (`Contains`), pattern avoidance (`Avoids`), entry insertion (`insertEntry`),
saturation (`IsSaturated`, `satSet`, `sat`, `squareSat`), empty rows and columns, horizontal and
vertical witnesses (`IsHorizontalWitness`, `IsVerticalWitness`, `IsWitness`,
`IsExplicitWitness`), and computable decidability instances.

## Main definitions

* **Constructors and permutation matrices**: `ofEntries`, `ofPerm`, `IsPermMatrix`.
* **Patterns, empty lines, and weights**: `IsPattern`, `IsEmptyRow`, `IsEmptyCol`, `weight`.
* **Containment, avoidance, insertion, and saturation**: `Contains`, `Avoids`, `insertEntry`,
  `IsSaturated`, `satSet`, `sat`, `squareSat`.
* **Empty rows/columns and witnesses**: `HasEmptyRow`, `HasEmptyCol`, `NoEmptyRowCol`,
  `IsRowExpandable`, `IsColExpandable`, `IsHorizontalWitness`, `IsVerticalWitness`, `IsWitness`,
  `IsExplicitWitness`.

## Main results

* `isPermMatrix_iff_exists_ofPerm`, `isPermMatrix_transpose_iff`: characterization and
  transposition invariance of permutation matrices.
* `weight_le_mul`, `weight_eq_zero_iff`, `weight_pos_iff_isPattern`,
  `exists_empty_row_of_weight_lt`, `exists_empty_col_of_weight_lt`, `weight_transpose`,
  `weight_ofPerm`: weight bounds, pigeonhole empty lines, and invariances.
* `Contains.refl`, `Contains.trans`, `Contains.le_rows`, `Contains.le_cols`,
  `Contains.of_entrywise_le`, `contains_ofPerm_iff`, `contains_ofPerm_ofPerm_iff`,
  `contains_transpose_iff`, `avoids_transpose_iff`, `weight_insertEntry_of_eq_false`,
  `isSaturated_transpose_iff`, `sat_le_of_isSaturated`, `exists_isSaturated_weight_eq_sat`,
  `sat_transpose`, `IsExplicitWitness.isWitness`: fundamental containment, saturation, and witness
  properties.

## References

* Z. Füredi and P. Hajnal, *Davenport-Schinzel theory of matrices*, Discrete Math. 103 (1992),
  233–251, DOI: `10.1016/0012-365x(92)90316-8`.
* A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley-Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004), 153–160, DOI: `10.1016/j.jcta.2004.04.002`.
* G. Tardos, *On 0-1 matrices and small excluded submatrices*, J. Combin. Theory Ser. A 111
  (2005), 266–288, DOI: `10.1016/j.jcta.2004.11.015`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge Univ. Press, 1991,
  DOI: `10.1017/cbo9781107325708`.
* S. Kitaev, *Patterns in Permutations and Words*, Springer, 2011,
  DOI: `10.1007/978-3-642-17333-2`.
-/

public section

namespace PaperLib.MatrixPattern

open scoped Matrix

/-! ### 1. Constructors, Entry Lemmas, and Permutation Matrices -/

section Constructors

/-- Construct an `m × n` Boolean matrix from a list of Boolean rows, padding missing entries
with `false`. -/
@[expose]
def ofEntries {m n : ℕ} (rows : List (List Bool)) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val false

theorem ofEntries_def {m n : ℕ} (rows : List (List Bool)) : ofEntries (m := m) (n := n) rows =
    Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val false := rfl

@[simp, grind =] theorem ofEntries_apply {m n : ℕ} (rows : List (List Bool)) (i : Fin m)
    (j : Fin n) : ofEntries rows i j = (rows.getD i.val []).getD j.val false := rfl

/-- Construct the `k × k` permutation matrix associated with `σ : Equiv.Perm (Fin k)`, having
`true` at `(i, σ i)` and `false` elsewhere. -/
@[expose]
def ofPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) Bool :=
  Matrix.of fun i j ↦ decide (σ i = j)

theorem ofPerm_def {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ofPerm σ = Matrix.of fun i j ↦ decide (σ i = j) := rfl

@[simp, grind =] theorem ofPerm_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    ofPerm σ i j = decide (σ i = j) := rfl

@[simp, grind =] theorem ofPerm_transpose {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (ofPerm σ)ᵀ = ofPerm σ⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, ofPerm_apply, decide_eq_decide]
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]

/-- `ofPerm` is injective on `Equiv.Perm (Fin k)`. -/
theorem ofPerm_injective {k : ℕ} : Function.Injective (ofPerm (k := k)) := by
  intro σ τ h; ext i
  have hi := congrArg (fun M : Matrix (Fin k) (Fin k) Bool ↦ M i (σ i)) h
  simp only [ofPerm_apply, decide_true] at hi
  exact congrArg Fin.val (of_decide_eq_true hi.symm).symm

/-- A `k × k` Boolean matrix `P` is a permutation matrix if every row and every column contains
a unique `true` entry. -/
@[expose]
def IsPermMatrix {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) : Prop :=
  (∀ i, ∃! j, P i j = true) ∧ (∀ j, ∃! i, P i j = true)

theorem isPermMatrix_def {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix P ↔ (∀ i, ∃! j, P i j = true) ∧ (∀ j, ∃! i, P i j = true) := Iff.rfl

theorem isPermMatrix_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix P ↔ (∀ i, ∃! j, P i j = true) ∧ (∀ j, ∃! i, P i j = true) := Iff.rfl

/-- Every permutation matrix `ofPerm σ` satisfies `IsPermMatrix`. -/
theorem isPermMatrix_ofPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : IsPermMatrix (ofPerm σ) := by
  refine ⟨fun i ↦ ⟨σ i, by simp, fun j hj ↦ ?_⟩, fun j ↦ ⟨σ⁻¹ j, by simp, fun i hi ↦ ?_⟩⟩
  · simp only [ofPerm_apply, decide_eq_true_eq] at hj; exact hj.symm
  · simp only [ofPerm_apply, decide_eq_true_eq] at hi; exact σ.eq_symm_apply.mpr hi

/-- Every `k × k` permutation matrix equals `ofPerm σ` for a unique permutation `σ`. -/
theorem exists_ofPerm_eq_of_isPermMatrix {k : ℕ} {P : Matrix (Fin k) (Fin k) Bool}
    (hP : IsPermMatrix P) : ∃ σ : Equiv.Perm (Fin k), ofPerm σ = P := by
  choose f hf _ using hP.1; choose g hg hg_uniq using hP.2
  have hgf : ∀ i, g (f i) = i := fun i ↦ (hg_uniq (f i) i (hf i)).symm
  have hfg : ∀ j, f (g j) = j := fun j ↦ match hP.1 (g j) with
    | ⟨_, _, hi_uniq⟩ => (hi_uniq (f (g j)) (hf (g j))).trans (hi_uniq j (hg j)).symm
  refine ⟨⟨f, g, hgf, hfg⟩, ?_⟩
  ext i j; simp only [ofPerm_apply, Equiv.coe_fn_mk]
  cases hij : P i j with
  | true =>
    obtain ⟨_, _, hj'_uniq⟩ := hP.1 i
    simp [(hj'_uniq (f i) (hf i)).trans (hj'_uniq j hij).symm]
  | false =>
    have hne : f i ≠ j := by rintro rfl; exact Bool.noConfusion ((hf i).symm.trans hij)
    simp [hne]

/-- A `k × k` Boolean matrix is a permutation matrix if and only if it is `ofPerm σ` for some
permutation `σ`. -/
theorem isPermMatrix_iff_exists_ofPerm {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm (Fin k), ofPerm σ = P :=
  ⟨exists_ofPerm_eq_of_isPermMatrix, fun ⟨σ, hσ⟩ ↦ hσ ▸ isPermMatrix_ofPerm σ⟩

@[simp, grind =] theorem isPermMatrix_transpose_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix Pᵀ ↔ IsPermMatrix P := by
  simp only [isPermMatrix_iff, Matrix.transpose_apply]; exact and_comm

end Constructors

/-! ### 2. Patterns, Empty Rows and Columns, and Matrix Weight -/

section PatternsAndWeight

/-- A `p × q` Boolean matrix is a pattern if it contains at least one `true` entry. -/
@[expose]
def IsPattern {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) : Prop := ∃ i j, P i j = true

theorem isPattern_def {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern P ↔ ∃ i j, P i j = true := Iff.rfl

theorem isPattern_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern P ↔ ∃ i j, P i j = true := Iff.rfl

/-- Every pattern has at least one row. -/
theorem IsPattern.pos_rows {p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P) :
    0 < p := match hP with | ⟨i, _, _⟩ => i.pos

/-- Every pattern has at least one column. -/
theorem IsPattern.pos_cols {p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P) :
    0 < q := match hP with | ⟨_, j, _⟩ => j.pos

/-- Every `k × k` permutation matrix with `0 < k` is a pattern. -/
theorem IsPermMatrix.isPattern {k : ℕ} {P : Matrix (Fin k) (Fin k) Bool}
    (hk : 0 < k) (hP : IsPermMatrix P) : IsPattern P :=
  match hP.1 ⟨0, hk⟩ with | ⟨j, hj, _⟩ => ⟨⟨0, hk⟩, j, hj⟩

@[simp, grind =] theorem isPattern_transpose_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern Pᵀ ↔ IsPattern P := by
  simp only [isPattern_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩, fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩⟩

/-- Row `i` of `M` is empty if every entry in row `i` is `false`. -/
@[expose]
def IsEmptyRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : Prop :=
  ∀ j, M i j = false

theorem isEmptyRow_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    IsEmptyRow M i ↔ ∀ j, M i j = false := Iff.rfl

theorem isEmptyRow_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    IsEmptyRow M i ↔ ∀ j, M i j = false := Iff.rfl

/-- Column `j` of `M` is empty if every entry in column `j` is `false`. -/
@[expose]
def IsEmptyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : Prop :=
  ∀ i, M i j = false

theorem isEmptyCol_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    IsEmptyCol M j ↔ ∀ i, M i j = false := Iff.rfl

theorem isEmptyCol_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    IsEmptyCol M j ↔ ∀ i, M i j = false := Iff.rfl

@[simp, grind =] theorem isEmptyRow_transpose_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : IsEmptyRow Mᵀ j ↔ IsEmptyCol M j := Iff.rfl

@[simp, grind =] theorem isEmptyCol_transpose_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : IsEmptyCol Mᵀ i ↔ IsEmptyRow M i := Iff.rfl

/-- The weight of a Boolean matrix `M`, defined as the number of `true` entries in `M`. -/
def weight {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card

theorem weight_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight M = (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card := by rfl

/-- The weight of an `m × n` Boolean matrix is at most `m * n`. -/
theorem weight_le_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : weight M ≤ m * n := by
  rw [weight_def]
  calc (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card
      ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
    _ = m * n := by simp

/-- A Boolean matrix has weight `0` if and only if all of its entries are `false`. -/
theorem weight_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight M = 0 ↔ ∀ i j, M i j = false := by
  rw [weight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h i j ↦ ?_, fun h x _ hx ↦ by rw [h x.1 x.2] at hx; exact Bool.noConfusion hx⟩
  cases hij : M i j with
  | false => rfl
  | true => exact absurd hij (@h (i, j) (Finset.mem_univ (i, j)))

/-- A Boolean matrix has positive weight if and only if it is a pattern. -/
theorem weight_pos_iff_isPattern {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    0 < weight P ↔ IsPattern P := by
  rw [Nat.pos_iff_ne_zero, ne_eq, weight_eq_zero_iff, isPattern_iff]
  push Not; simp only [Bool.not_eq_false]

/-- By the pigeonhole principle, any `m × n` Boolean matrix of weight strictly less than `m`
contains at least one empty row. -/
theorem exists_empty_row_of_weight_lt {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (h : weight M < m) : ∃ i, IsEmptyRow M i := by
  classical
  by_contra hne; simp only [isEmptyRow_iff] at hne; push Not at hne
  choose col hcol using hne
  let s := Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true
  let f : Fin m → s := fun i ↦
    ⟨(i, col i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.ne_false_iff.mp (hcol i)⟩⟩
  have hcard : m ≤ s.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f
      (fun _ _ hi ↦ congrArg (fun z ↦ z.1.1) hi)
  change m ≤ (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card at hcard
  rw [weight_def] at h; omega

/-- By the pigeonhole principle, any `m × n` Boolean matrix of weight strictly less than `n`
contains at least one empty column. -/
theorem exists_empty_col_of_weight_lt {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (h : weight M < n) : ∃ j, IsEmptyCol M j := by
  classical
  by_contra hne; simp only [isEmptyCol_iff] at hne; push Not at hne
  choose row hrow using hne
  let s := Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true
  let f : Fin n → s := fun j ↦
    ⟨(row j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.ne_false_iff.mp (hrow j)⟩⟩
  have hcard : n ≤ s.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f
      (fun _ _ hj ↦ congrArg (fun z ↦ z.1.2) hj)
  change n ≤ (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card at hcard
  rw [weight_def] at h; omega

@[simp, grind =] theorem weight_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight Mᵀ = weight M := by
  rw [weight_def, weight_def]
  exact Finset.card_bij (fun (x : Fin n × Fin m) _ ↦ (x.2, x.1))
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun y hy ↦ ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
      rfl⟩)

/-- Every `k × k` permutation matrix has weight `k`. -/
@[simp, grind =] theorem weight_ofPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    weight (ofPerm σ) = k := by
  rw [weight_def]
  have hcard : (Finset.univ.filter fun x : Fin k × Fin k ↦ ofPerm σ x.1 x.2 = true).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun (x : Fin k × Fin k) _ ↦ x.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun i _ ↦ ⟨(i, σ i), by simp, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, ofPerm_apply, decide_eq_true_eq, true_and]
      at hx₁ hx₂
    exact Prod.ext h (hx₁.symm.trans ((congrArg σ h).trans hx₂))
  simpa using hcard

end PatternsAndWeight

/-! ### 3. Pattern Containment, Avoidance, Entry Insertion, and Saturation -/

section ContainmentAndSaturation

/-- A `0`-`1` matrix `M` contains a pattern `P` if there exist strictly increasing row and column
index maps `r : Fin p ↪o Fin m` and `c : Fin q ↪o Fin n` such that every `true` entry of `P`
maps to a `true` entry of `M`. -/
@[expose]
def Contains {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Prop :=
  ∃ (r : Fin p ↪o Fin m) (c : Fin q ↪o Fin n), ∀ i j, P i j = true → M (r i) (c j) = true

theorem contains_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Contains M P ↔
      ∃ (r : Fin p ↪o Fin m) (c : Fin q ↪o Fin n), ∀ i j, P i j = true → M (r i) (c j) = true :=
  Iff.rfl

theorem contains_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Contains M P ↔
      ∃ (r : Fin p ↪o Fin m) (c : Fin q ↪o Fin n), ∀ i j, P i j = true → M (r i) (c j) = true :=
  Iff.rfl

/-- Pattern containment is reflexive. -/
@[refl] theorem Contains.refl {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Contains M M :=
  ⟨OrderEmbedding.ofStrictMono id fun _ _ h ↦ h,
   OrderEmbedding.ofStrictMono id fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Pattern containment is transitive. -/
@[trans] theorem Contains.trans {m n p q s t : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    {Q : Matrix (Fin s) (Fin t) Bool} (hMP : Contains M P) (hPQ : Contains P Q) : Contains M Q :=
  match hMP, hPQ with
  | ⟨r₁, c₁, h₁⟩, ⟨r₂, c₂, h₂⟩ => ⟨r₂.trans r₁, c₂.trans c₁, fun i j hij ↦ h₁ _ _ (h₂ i j hij)⟩

/-- If `M` (`m × n`) contains `P` (`p × q`), then `p ≤ m`. -/
theorem Contains.le_rows {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : Contains M P) : p ≤ m :=
  match h with | ⟨r, _, _⟩ => by simpa using Fintype.card_le_of_injective r r.injective

/-- If `M` (`m × n`) contains `P` (`p × q`), then `q ≤ n`. -/
theorem Contains.le_cols {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : Contains M P) : q ≤ n :=
  match h with | ⟨_, c, _⟩ => by simpa using Fintype.card_le_of_injective c c.injective

/-- Pattern containment is monotone under entrywise implication of `true` entries. -/
theorem Contains.of_entrywise_le {m n p q : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hle : ∀ i j, M₁ i j = true → M₂ i j = true) (h : Contains M₁ P) : Contains M₂ P :=
  match h with | ⟨r, c, hMP⟩ => ⟨r, c, fun i j hij ↦ hle _ _ (hMP i j hij)⟩

/-- Containment of a permutation matrix `ofPerm σ` in `M`. -/
theorem contains_ofPerm_iff {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (σ : Equiv.Perm (Fin k)) : Contains M (ofPerm σ) ↔
      ∃ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), ∀ i, M (r i) (c (σ i)) = true := by
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, fun i ↦ h i (σ i) (by simp)⟩,
    fun ⟨r, c, h⟩ ↦ ⟨r, c, fun i j hij ↦ ?_⟩⟩
  simp only [ofPerm_apply, decide_eq_true_eq] at hij; subst hij; exact h i

/-- Containment between two permutation matrices `ofPerm τ` and `ofPerm σ` is equivalent to
classical permutation pattern containment. -/
theorem contains_ofPerm_ofPerm_iff {n k : ℕ}
    (τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) : Contains (ofPerm τ) (ofPerm σ) ↔
      ∃ r : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ τ (r i) < τ (r j) := by
  rw [contains_ofPerm_iff]; simp only [ofPerm_apply, decide_eq_true_eq]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, fun i j ↦ by rw [h i, h j]; exact c.lt_iff_lt.symm⟩,
    fun ⟨r, h⟩ ↦ ?_⟩
  have hc : StrictMono (fun j : Fin k ↦ τ (r (σ⁻¹ j))) := fun a b hab ↦ by
    rw [← h (σ⁻¹ a) (σ⁻¹ b)]; simpa using hab
  exact ⟨r, OrderEmbedding.ofStrictMono _ hc, fun i ↦ by simp⟩

@[simp, grind =] theorem contains_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains Mᵀ Pᵀ ↔ Contains M P :=
  ⟨fun ⟨r, c, h⟩ ↦ ⟨c, r, fun i j hij ↦ h j i hij⟩,
   fun ⟨r, c, h⟩ ↦ ⟨c, r, fun i j hij ↦ h j i hij⟩⟩

/-- A `0`-`1` matrix `M` avoids a pattern `P` if `M` does not contain `P`. -/
@[expose]
def Avoids {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Prop := ¬ Contains M P

theorem avoids_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Avoids M P ↔ ¬ Contains M P := Iff.rfl

theorem avoids_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Avoids M P ↔ ¬ Contains M P := Iff.rfl

/-- Pattern avoidance is antitone under entrywise implication of `true` entries. -/
theorem Avoids.of_entrywise_le {m n p q : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hle : ∀ i j, M₁ i j = true → M₂ i j = true) (h : Avoids M₂ P) : Avoids M₁ P :=
  fun h₁ ↦ h (h₁.of_entrywise_le hle)

@[simp, grind =] theorem avoids_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Avoids Mᵀ Pᵀ ↔ Avoids M P := by simp only [avoids_iff, contains_transpose_iff]

/-- Set entry `(i, j)` of `M` to `true`, leaving all other entries unchanged. -/
@[expose]
def insertEntry {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun a b ↦ (a == i && b == j) || M a b

theorem insertEntry_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    insertEntry M i j = Matrix.of fun a b ↦ (a == i && b == j) || M a b := rfl

@[simp, grind =] theorem insertEntry_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (a : Fin m) (b : Fin n) :
    insertEntry M i j a b = ((a == i && b == j) || M a b) := rfl

theorem insertEntry_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (j : Fin n) : insertEntry M i j i j = true := by simp

theorem insertEntry_of_ne {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) {i a : Fin m}
    {j b : Fin n} (h : a ≠ i ∨ b ≠ j) : insertEntry M i j a b = M a b := by
  rcases h with ha | hb
  · simp [beq_false_of_ne ha]
  · simp [beq_false_of_ne hb]

/-- Every `true` entry of `M` remains `true` in `insertEntry M i j`. -/
theorem entrywise_le_insertEntry {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (j : Fin n) (a : Fin m) (b : Fin n) (h : M a b = true) :
    insertEntry M i j a b = true := by simp [h]

/-- Inserting an entry that is already `true` leaves `M` unchanged. -/
theorem insertEntry_eq_self_of_eq_true {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) {i : Fin m}
    {j : Fin n} (h : M i j = true) : insertEntry M i j = M := by
  ext a b; by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha; subst hb; simp [h]
  · simp [hb]
  · simp [ha]
  · simp [ha]

/-- Inserting a `true` entry at a `false` position increases `weight M` by `1`. -/
theorem weight_insertEntry_of_eq_false {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) {i : Fin m} {j : Fin n} (h : M i j = false) :
    weight (insertEntry M i j) = weight M + 1 := by
  classical
  rw [weight_def, weight_def]
  set s := Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true
  have hmem : (i, j) ∉ s := by simp [s, h]
  have hfilter :
      (Finset.univ.filter fun x : Fin m × Fin n ↦ insertEntry M i j x.1 x.2 = true) =
        insert (i, j) s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, insertEntry_apply, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, true_and, Finset.mem_insert, s]
    exact ⟨fun h1 ↦ h1.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext h1 h2)) Or.inr,
      fun h1 ↦ h1.elim (fun h1 ↦ Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩) Or.inr⟩
  rw [hfilter, Finset.card_insert_of_notMem hmem]

@[simp, grind =] theorem insertEntry_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    (insertEntry M i j)ᵀ = insertEntry Mᵀ j i := by
  ext a b; simp only [Matrix.transpose_apply, insertEntry_apply]; rw [Bool.and_comm]

/-- A `0`-`1` matrix `M` is `P`-saturated if `M` avoids `P` and changing any `false` entry of `M`
to `true` creates an occurrence of `P`. -/
@[expose]
def IsSaturated {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  Avoids M P ∧ ∀ i j, M i j = false → Contains (insertEntry M i j) P

theorem isSaturated_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated M P ↔ Avoids M P ∧ ∀ i j, M i j = false → Contains (insertEntry M i j) P :=
  Iff.rfl

theorem isSaturated_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated M P ↔ Avoids M P ∧ ∀ i j, M i j = false → Contains (insertEntry M i j) P :=
  Iff.rfl

@[simp, grind =] theorem isSaturated_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated Mᵀ Pᵀ ↔ IsSaturated M P := by
  simp only [isSaturated_iff, avoids_transpose_iff, Matrix.transpose_apply]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h j i hij ↦ ?_⟩
  · rw [← contains_transpose_iff, insertEntry_transpose]; exact h j i hij
  · have h1 := h i j hij; rwa [← contains_transpose_iff, insertEntry_transpose] at h1

/-- The set of weights of all `m × n` `P`-saturated `0`-`1` matrices. -/
def satSet {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) : Set ℕ :=
  {w | ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ weight M = w}

theorem satSet_def {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    satSet P m n = {w | ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ weight M = w} := by
  rfl

@[grind =] theorem mem_satSet_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n w : ℕ) :
    w ∈ satSet P m n ↔ ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ weight M = w := by
  rfl

/-- The rectangular saturation number `sat(P; m, n)`: the minimum weight of an `m × n`
`P`-saturated `0`-`1` matrix (defaulting to `0` via `Nat.sInf` when `satSet P m n` is empty). -/
noncomputable def sat {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) : ℕ :=
  sInf (satSet P m n)

theorem sat_def {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat P m n = sInf (satSet P m n) := by rfl

/-- The square saturation number `sat(P; n) = sat(P; n, n)`. -/
noncomputable def squareSat {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (n : ℕ) : ℕ := sat P n n

theorem squareSat_def {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (n : ℕ) :
    squareSat P n = sat P n n := by rfl

/-- Any `m × n` `P`-saturated matrix gives an upper bound `sat P m n ≤ weight M`. -/
theorem sat_le_of_isSaturated {m n p q : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {P : Matrix (Fin p) (Fin q) Bool} (hM : IsSaturated M P) : sat P m n ≤ weight M :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- When `satSet P m n` is nonempty, `sat P m n` is attained by some `m × n` `P`-saturated
matrix. -/
theorem exists_isSaturated_weight_eq_sat {p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} {m n : ℕ}
    (hne : (satSet P m n).Nonempty) :
    ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ weight M = sat P m n :=
  Nat.sInf_mem hne

@[simp, grind =] theorem sat_transpose {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat Pᵀ n m = sat P m n := by
  rw [sat_def, sat_def]; congr 1; ext w; simp only [mem_satSet_iff]
  refine ⟨fun ⟨M, hM, hw⟩ ↦ ⟨Mᵀ, ?_, (weight_transpose M).trans hw⟩,
    fun ⟨M, hM, hw⟩ ↦ ⟨Mᵀ, (isSaturated_transpose_iff M P).mpr hM, (weight_transpose M).trans hw⟩⟩
  rw [← isSaturated_transpose_iff]; simpa only [Matrix.transpose_transpose] using hM

end ContainmentAndSaturation

/-! ### 4. Empty Rows and Columns, Expandability, and Witnesses -/

section Witnesses

/-- `M` has an empty row if some row of `M` consists entirely of `false` entries. -/
@[expose]
def HasEmptyRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Prop := ∃ i, IsEmptyRow M i

theorem hasEmptyRow_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyRow M ↔ ∃ i, IsEmptyRow M i := Iff.rfl

theorem hasEmptyRow_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyRow M ↔ ∃ i, IsEmptyRow M i := Iff.rfl

/-- `M` has an empty column if some column of `M` consists entirely of `false` entries. -/
@[expose]
def HasEmptyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Prop := ∃ j, IsEmptyCol M j

theorem hasEmptyCol_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyCol M ↔ ∃ j, IsEmptyCol M j := Iff.rfl

theorem hasEmptyCol_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyCol M ↔ ∃ j, IsEmptyCol M j := Iff.rfl

@[simp, grind =] theorem hasEmptyRow_transpose_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyRow Mᵀ ↔ HasEmptyCol M := Iff.rfl

@[simp, grind =] theorem hasEmptyCol_transpose_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasEmptyCol Mᵀ ↔ HasEmptyRow M := Iff.rfl

/-- `M` has no empty row and no empty column if every row and every column contains at least
one `true` entry. -/
@[expose]
def NoEmptyRowCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Prop :=
  (∀ i, ∃ j, M i j = true) ∧ (∀ j, ∃ i, M i j = true)

theorem noEmptyRowCol_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    NoEmptyRowCol M ↔ (∀ i, ∃ j, M i j = true) ∧ (∀ j, ∃ i, M i j = true) := Iff.rfl

theorem noEmptyRowCol_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    NoEmptyRowCol M ↔ (∀ i, ∃ j, M i j = true) ∧ (∀ j, ∃ i, M i j = true) := Iff.rfl

/-- `M` has no empty row or column if and only if it neither has an empty row nor has an
empty column. -/
theorem noEmptyRowCol_iff_not_hasEmptyRow_and_not_hasEmptyCol {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol M ↔ ¬ HasEmptyRow M ∧ ¬ HasEmptyCol M := by
  simp only [noEmptyRowCol_iff, hasEmptyRow_iff, hasEmptyCol_iff, isEmptyRow_iff, isEmptyCol_iff]
  push Not; simp only [Bool.not_eq_false]

@[simp, grind =] theorem noEmptyRowCol_transpose_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    NoEmptyRowCol Mᵀ ↔ NoEmptyRowCol M := by
  simp only [noEmptyRowCol_iff, Matrix.transpose_apply]; exact and_comm

/-- Every permutation matrix has no empty row and no empty column. -/
theorem IsPermMatrix.noEmptyRowCol {k : ℕ} {P : Matrix (Fin k) (Fin k) Bool}
    (hP : IsPermMatrix P) : NoEmptyRowCol P :=
  ⟨fun i ↦ match hP.1 i with | ⟨j, hj, _⟩ => ⟨j, hj⟩,
   fun j ↦ match hP.2 j with | ⟨i, hi, _⟩ => ⟨i, hi⟩⟩

/-- Row `i` of `M` is `P`-expandable if row `i` is empty and inserting a `true` entry at any
position `(i, j)` in row `i` produces an occurrence of `P`. -/
@[expose]
def IsRowExpandable {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (i : Fin m) : Prop :=
  IsEmptyRow M i ∧ ∀ j, Contains (insertEntry M i j) P

theorem isRowExpandable_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (i : Fin m) :
    IsRowExpandable M P i ↔ IsEmptyRow M i ∧ ∀ j, Contains (insertEntry M i j) P := Iff.rfl

theorem isRowExpandable_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (i : Fin m) :
    IsRowExpandable M P i ↔ IsEmptyRow M i ∧ ∀ j, Contains (insertEntry M i j) P := Iff.rfl

/-- Column `j` of `M` is `P`-expandable if column `j` is empty and inserting a `true` entry at any
position `(i, j)` in column `j` produces an occurrence of `P`. -/
@[expose]
def IsColExpandable {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (j : Fin n) : Prop :=
  IsEmptyCol M j ∧ ∀ i, Contains (insertEntry M i j) P

theorem isColExpandable_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (j : Fin n) :
    IsColExpandable M P j ↔ IsEmptyCol M j ∧ ∀ i, Contains (insertEntry M i j) P := Iff.rfl

theorem isColExpandable_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (j : Fin n) :
    IsColExpandable M P j ↔ IsEmptyCol M j ∧ ∀ i, Contains (insertEntry M i j) P := Iff.rfl

@[simp, grind =] theorem isRowExpandable_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (j : Fin n) :
    IsRowExpandable Mᵀ Pᵀ j ↔ IsColExpandable M P j := by
  simp only [isRowExpandable_iff, isColExpandable_iff, isEmptyRow_transpose_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← contains_transpose_iff, insertEntry_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

@[simp, grind =] theorem isColExpandable_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) (i : Fin m) :
    IsColExpandable Mᵀ Pᵀ i ↔ IsRowExpandable M P i := by
  simp only [isColExpandable_iff, isRowExpandable_iff, isEmptyCol_transpose_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [← contains_transpose_iff, insertEntry_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- `M` is a horizontal witness for `P` if `M` avoids `P` and possesses a `P`-expandable
empty column. -/
@[expose]
def IsHorizontalWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  Avoids M P ∧ ∃ j, IsColExpandable M P j

theorem isHorizontalWitness_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness M P ↔ Avoids M P ∧ ∃ j, IsColExpandable M P j := Iff.rfl

theorem isHorizontalWitness_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness M P ↔ Avoids M P ∧ ∃ j, IsColExpandable M P j := Iff.rfl

/-- A horizontal witness avoids `P`. -/
theorem IsHorizontalWitness.avoids {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : IsHorizontalWitness M P) : Avoids M P := h.1

/-- A horizontal witness has at least one empty column. -/
theorem IsHorizontalWitness.hasEmptyCol {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : IsHorizontalWitness M P) : HasEmptyCol M := match h.2 with | ⟨j, hj⟩ => ⟨j, hj.1⟩

/-- `M` is a vertical witness for `P` if `M` avoids `P` and possesses a `P`-expandable
empty row. -/
@[expose]
def IsVerticalWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  Avoids M P ∧ ∃ i, IsRowExpandable M P i

theorem isVerticalWitness_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness M P ↔ Avoids M P ∧ ∃ i, IsRowExpandable M P i := Iff.rfl

theorem isVerticalWitness_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness M P ↔ Avoids M P ∧ ∃ i, IsRowExpandable M P i := Iff.rfl

/-- A vertical witness avoids `P`. -/
theorem IsVerticalWitness.avoids {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : IsVerticalWitness M P) : Avoids M P := h.1

/-- A vertical witness has at least one empty row. -/
theorem IsVerticalWitness.hasEmptyRow {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : IsVerticalWitness M P) : HasEmptyRow M := match h.2 with | ⟨i, hi⟩ => ⟨i, hi.1⟩

@[simp, grind =] theorem isHorizontalWitness_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness Mᵀ Pᵀ ↔ IsVerticalWitness M P := by
  simp only [isHorizontalWitness_iff, isVerticalWitness_iff, avoids_transpose_iff,
    isColExpandable_transpose_iff]

@[simp, grind =] theorem isVerticalWitness_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness Mᵀ Pᵀ ↔ IsHorizontalWitness M P := by
  simp only [isVerticalWitness_iff, isHorizontalWitness_iff, avoids_transpose_iff,
    isRowExpandable_transpose_iff]

/-- `M` is a witness for `P` if `M` is both a horizontal witness and a vertical witness for `P`. -/
@[expose]
def IsWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  IsHorizontalWitness M P ∧ IsVerticalWitness M P

theorem isWitness_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness M P ↔ IsHorizontalWitness M P ∧ IsVerticalWitness M P := Iff.rfl

theorem isWitness_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness M P ↔ IsHorizontalWitness M P ∧ IsVerticalWitness M P := Iff.rfl

@[simp, grind =] theorem isWitness_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness Mᵀ Pᵀ ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_transpose_iff, isVerticalWitness_transpose_iff]
  exact and_comm

/-- `M` is an explicit witness for `P` if `M` is `P`-saturated and has both an empty row and
an empty column. -/
@[expose]
def IsExplicitWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  IsSaturated M P ∧ HasEmptyRow M ∧ HasEmptyCol M

theorem isExplicitWitness_def {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsExplicitWitness M P ↔ IsSaturated M P ∧ HasEmptyRow M ∧ HasEmptyCol M := Iff.rfl

theorem isExplicitWitness_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsExplicitWitness M P ↔ IsSaturated M P ∧ HasEmptyRow M ∧ HasEmptyCol M := Iff.rfl

@[simp, grind =] theorem isExplicitWitness_transpose_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsExplicitWitness Mᵀ Pᵀ ↔ IsExplicitWitness M P := by
  simp only [isExplicitWitness_iff, isSaturated_transpose_iff, hasEmptyRow_transpose_iff,
    hasEmptyCol_transpose_iff]
  exact and_congr_right fun _ ↦ and_comm

/-- Every explicit witness for `P` is a witness for `P`. -/
theorem IsExplicitWitness.isWitness {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (h : IsExplicitWitness M P) : IsWitness M P := by
  obtain ⟨⟨hA, hSat⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  exact ⟨⟨hA, j, hj, fun a ↦ hSat a j (hj a)⟩, ⟨hA, i, hi, fun b ↦ hSat i b (hi b)⟩⟩

end Witnesses

/-! ### 5. Computable Decidability Instances -/

section DecidableInstances

/-- Computable decidability of `IsPermMatrix`. -/
instance instDecidableIsPermMatrix {k : ℕ} : DecidablePred (IsPermMatrix (k := k)) := fun P ↦
  @decidable_of_iff
    ((∀ i : Fin k, ∃ j : Fin k, P i j = true ∧ ∀ y : Fin k, P i y = true → y = j) ∧
     (∀ j : Fin k, ∃ i : Fin k, P i j = true ∧ ∀ x : Fin k, P x j = true → x = i))
    (IsPermMatrix P)
    (by simp [ExistsUnique, isPermMatrix_iff])
    (@instDecidableAnd _ _
      (@Fintype.decidableForallFintype (Fin k) _
        (fun i ↦ @Fintype.decidableExistsFintype (Fin k) _
          (fun j ↦ @instDecidableAnd _ _ inferInstance
            (@Fintype.decidableForallFintype (Fin k) _
              (fun y ↦ @instDecidableForall (P i y = true) (y = j)
                inferInstance inferInstance) _)) _) _)
      (@Fintype.decidableForallFintype (Fin k) _
        (fun j ↦ @Fintype.decidableExistsFintype (Fin k) _
          (fun i ↦ @instDecidableAnd _ _ inferInstance
            (@Fintype.decidableForallFintype (Fin k) _
              (fun x ↦ @instDecidableForall (P x j = true) (x = i)
                inferInstance inferInstance) _)) _) _))

/-- Computable decidability of `IsPattern`. -/
instance instDecidableIsPattern {p q : ℕ} : DecidablePred (IsPattern (p := p) (q := q)) := fun _ ↦
  @Fintype.decidableExistsFintype (Fin p) _
    (fun _ ↦ @Fintype.decidableExistsFintype (Fin q) _ (fun _ ↦ inferInstance) _) _

/-- Computable decidability of `IsEmptyRow`. -/
instance instDecidableIsEmptyRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    DecidablePred (IsEmptyRow M) := fun _ ↦
  @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _

/-- Computable decidability of `IsEmptyCol`. -/
instance instDecidableIsEmptyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    DecidablePred (IsEmptyCol M) := fun _ ↦
  @Fintype.decidableForallFintype (Fin m) _ (fun _ ↦ inferInstance) _

/-- Computable decidability of `Contains`. -/
instance instDecidableContains {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (Contains M P) :=
  have hiff :
      (∃ (r : Fin p → Fin m) (c : Fin q → Fin n),
        (∀ i j, i < j → r i < r j) ∧ (∀ i j, i < j → c i < c j) ∧
        ∀ i j, P i j = true → M (r i) (c j) = true) ↔ Contains M P := by
    constructor
    · rintro ⟨r, c, hr, hc, h⟩
      exact ⟨OrderEmbedding.ofStrictMono r hr, OrderEmbedding.ofStrictMono c hc, h⟩
    · rintro ⟨r, c, h⟩
      exact ⟨r, c, fun _ _ hij ↦ r.strictMono hij, fun _ _ hij ↦ c.strictMono hij, h⟩
  @decidable_of_iff _ _ hiff
    (@Fintype.decidableExistsFintype (Fin p → Fin m) _
      (fun r ↦ @Fintype.decidableExistsFintype (Fin q → Fin n) _
        (fun c ↦ @instDecidableAnd _ _
          (@Fintype.decidableForallFintype (Fin p) _
            (fun i ↦ @Fintype.decidableForallFintype (Fin p) _
              (fun j ↦ @instDecidableForall (i < j) (r i < r j)
                inferInstance inferInstance) _) _)
          (@instDecidableAnd _ _
            (@Fintype.decidableForallFintype (Fin q) _
              (fun i ↦ @Fintype.decidableForallFintype (Fin q) _
                (fun j ↦ @instDecidableForall (i < j) (c i < c j)
                  inferInstance inferInstance) _) _)
            (@Fintype.decidableForallFintype (Fin p) _
              (fun i ↦ @Fintype.decidableForallFintype (Fin q) _
                (fun j ↦ @instDecidableForall (P i j = true) (M (r i) (c j) = true)
                  inferInstance inferInstance) _) _))) _) _)

/-- Computable decidability of `Avoids`. -/
instance instDecidableAvoids {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (Avoids M P) := inferInstanceAs (Decidable (¬ Contains M P))

/-- Computable decidability of `IsSaturated`. -/
instance instDecidableIsSaturated {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (IsSaturated M P) :=
  @instDecidableAnd _ _ inferInstance
    (@Fintype.decidableForallFintype (Fin m) _
      (fun i ↦ @Fintype.decidableForallFintype (Fin n) _
        (fun j ↦ @instDecidableForall (M i j = false) (Contains (insertEntry M i j) P)
          inferInstance inferInstance) _) _)

/-- Computable decidability of `HasEmptyRow`. -/
instance instDecidableHasEmptyRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    Decidable (HasEmptyRow M) := @Fintype.decidableExistsFintype (Fin m) _ (fun _ ↦ inferInstance) _

/-- Computable decidability of `HasEmptyCol`. -/
instance instDecidableHasEmptyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    Decidable (HasEmptyCol M) := @Fintype.decidableExistsFintype (Fin n) _ (fun _ ↦ inferInstance) _

/-- Computable decidability of `NoEmptyRowCol`. -/
instance instDecidableNoEmptyRowCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    Decidable (NoEmptyRowCol M) :=
  @instDecidableAnd _ _
    (@Fintype.decidableForallFintype (Fin m) _
      (fun _ ↦ @Fintype.decidableExistsFintype (Fin n) _ (fun _ ↦ inferInstance) _) _)
    (@Fintype.decidableForallFintype (Fin n) _
      (fun _ ↦ @Fintype.decidableExistsFintype (Fin m) _ (fun _ ↦ inferInstance) _) _)

/-- Computable decidability of `IsRowExpandable`. -/
instance instDecidableIsRowExpandable {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    DecidablePred (IsRowExpandable M P) := fun _ ↦
  @instDecidableAnd _ _ inferInstance
    (@Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _)

/-- Computable decidability of `IsColExpandable`. -/
instance instDecidableIsColExpandable {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    DecidablePred (IsColExpandable M P) := fun _ ↦
  @instDecidableAnd _ _ inferInstance
    (@Fintype.decidableForallFintype (Fin m) _ (fun _ ↦ inferInstance) _)

/-- Computable decidability of `IsHorizontalWitness`. -/
instance instDecidableIsHorizontalWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (IsHorizontalWitness M P) :=
  @instDecidableAnd _ _ inferInstance
    (@Fintype.decidableExistsFintype (Fin n) _ (fun _ ↦ inferInstance) _)

/-- Computable decidability of `IsVerticalWitness`. -/
instance instDecidableIsVerticalWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (IsVerticalWitness M P) :=
  @instDecidableAnd _ _ inferInstance
    (@Fintype.decidableExistsFintype (Fin m) _ (fun _ ↦ inferInstance) _)

/-- Computable decidability of `IsWitness`. -/
instance instDecidableIsWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (IsWitness M P) :=
  inferInstanceAs (Decidable (IsHorizontalWitness M P ∧ IsVerticalWitness M P))

/-- Computable decidability of `IsExplicitWitness`. -/
instance instDecidableIsExplicitWitness {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Decidable (IsExplicitWitness M P) :=
  inferInstanceAs (Decidable (IsSaturated M P ∧ HasEmptyRow M ∧ HasEmptyCol M))

end DecidableInstances

end PaperLib.MatrixPattern
