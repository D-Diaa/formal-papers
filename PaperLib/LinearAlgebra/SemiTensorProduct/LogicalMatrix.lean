module

public import PaperLib.Analysis.FixedPoint.ModuleMetric.Matrix
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding

/-!
# Logical Matrices, Entrywise Order, and Algebraic State-Space Representation

Algebraic state-space representation (ASSR) foundations for Cheng's semi-tensor product inside
`namespace Matrix`: canonical basis vectors (`Matrix.IsDeltaVec`), column-indexed logical matrices
(`Matrix.logicalMatrix`), bridge characterizations with `PaperLib.Matrix.IsLogicalMatrix` (from
`PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization`), entrywise order criteria against
`{0, 1}`-matrices under `PaperLib.MatrixEntrywiseOrder`, logical-matrix and ASSR bridge identities
for `PaperLib.Matrix.khatriRaoReindex`, `PaperLib.Matrix.iteratedKhatriRao`, and
`PaperLib.Matrix.stpPowerReduced` (from `PaperLib.LinearAlgebra.Matrix.KhatriRao.Basic`),
closed-loop semi-tensor composition identities, and unique structure matrices of multi-valued
finite functions (`Matrix.assrStructureMatrix`).

## Main declarations

* `Matrix.IsDeltaVec`, `Matrix.vecKronecker_single_single`, `Matrix.iteratedSemiTensorVec_single`:
  canonical basis vectors $\Delta_n$ and closure under row-major Kronecker products.
* `Matrix.logicalMatrix`, `Matrix.isLogicalMatrix_iff_forall_isDeltaVec`,
  `Matrix.isLogicalMatrix_iff_existsUnique`, `Matrix.logicalMatrix_mul`,
  `Matrix.isLogicalMatrix_mul`, `Matrix.kroneckerReindex_logicalMatrix`: logical matrices
  $\mathcal{L}_{m \times n}$ and closure under multiplication, submatrices, and row-major
  Kronecker products.
* `Matrix.logicalMatrix_le_iff_of_isZeroOne`, `Matrix.le_logicalMatrix_iff_of_isZeroOne`,
  `Matrix.logicalMatrix_submatrix_le_iff_of_isZeroOne`,
  `Matrix.le_logicalMatrix_submatrix_iff_of_isZeroOne`: entrywise order characterizations of
  logical matrices against `{0, 1}`-matrices (`Matrix.IsZeroOne`).
* `Matrix.khatriRaoReindex_col_eq_vecKronecker`, `Matrix.khatriRaoReindex_logicalMatrix`,
  `Matrix.iteratedKhatriRao_logicalMatrix`, `Matrix.semiTensor_colMat_single_self`,
  `Matrix.semiTensor_mul_left_of_dvd`, `Matrix.semiTensor_logicalMatrix_mul_stpPowerReduced`:
  Khatri–Rao logical-matrix bridges, power-reducing vector identities, and closed-loop semi-tensor
  composition.
* `Matrix.assrStructureMatrix`, `Matrix.existsUnique_assrStructureMatrix`,
  `Matrix.existsUnique_isLogicalMatrix_assrStructureMatrix`: existence and uniqueness of the ASSR
  structure matrix of a multi-valued finite function under standard Lean axioms.

## References

* D. Cheng, H. Qi, and Z. Li, *Analysis and Control of Boolean Networks: A Semi-tensor Product
  Approach*, Springer, 2011, Chapters 2–3.
-/

public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Canonical basis vectors (`IsDeltaVec`) -/

section DeltaVec

/-- A vector `v : Fin n → R` belongs to $\Delta_n$ if it equals a standard basis vector
`Pi.single i 1` for some `i : Fin n`. -/
def IsDeltaVec {n : ℕ} {R : Type*} [Zero R] [One R] (v : Fin n → R) : Prop :=
  ∃ i : Fin n, v = Pi.single i 1

theorem isDeltaVec_def {n : ℕ} {R : Type*} [Zero R] [One R] (v : Fin n → R) :
    IsDeltaVec v = ∃ i : Fin n, v = Pi.single i 1 := by rfl

theorem isDeltaVec_iff {n : ℕ} {R : Type*} [Zero R] [One R] {v : Fin n → R} :
    IsDeltaVec v ↔ ∃ i : Fin n, v = Pi.single i 1 := by rfl

/-- Every standard basis vector `Pi.single i 1` satisfies `Matrix.IsDeltaVec`. -/
theorem isDeltaVec_single {n : ℕ} {R : Type*} [Zero R] [One R] (i : Fin n) :
    IsDeltaVec (Pi.single i (1 : R)) := ⟨i, rfl⟩

/-- Over a nontrivial semiring, standard basis vectors `Pi.single i 1` determine their index `i`. -/
theorem single_one_eq_iff {n : ℕ} {R : Type*} [Semiring R] [Nontrivial R] {i j : Fin n} :
    (Pi.single i (1 : R) : Fin n → R) = Pi.single j 1 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hij
  have hi := congr_fun h i
  simp [hij] at hi

/-- Row-major Kronecker product of two standard basis vectors is the standard basis vector at
`finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem vecKronecker_single_single {m n : ℕ} {R : Type*} [Semiring R] (i : Fin m) (j : Fin n) :
    vecKronecker (Pi.single i (1 : R)) (Pi.single j 1) =
      Pi.single (finProdFinEquiv (i, j)) 1 := by
  ext k
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [vecKronecker_finProdFinEquiv]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha hb; simp
  · subst ha
    have hab : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a, j) := fun h ↦
      hb (Prod.mk.inj (finProdFinEquiv.injective h)).2
    simp [hb, hab]
  · subst hb
    have hab : finProdFinEquiv (a, b) ≠ finProdFinEquiv (i, b) := fun h ↦
      ha (Prod.mk.inj (finProdFinEquiv.injective h)).1
    simp [ha, hab]
  · have hab : finProdFinEquiv (a, b) ≠ finProdFinEquiv (i, j) := fun h ↦
      ha (Prod.mk.inj (finProdFinEquiv.injective h)).1
    simp [ha, hb, hab]

/-- `Matrix.vecKronecker` preserves `Matrix.IsDeltaVec` over any semiring. -/
theorem isDeltaVec_vecKronecker {m n : ℕ} {R : Type*} [Semiring R] {u : Fin m → R}
    {v : Fin n → R} (hu : IsDeltaVec u) (hv : IsDeltaVec v) :
    IsDeltaVec (vecKronecker u v) := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  exact ⟨finProdFinEquiv (i, j), vecKronecker_single_single i j⟩

/-- Iterated row-major Kronecker product of standard basis vectors `Pi.single (i s) 1` equals the
standard basis vector at `lexMultiIndexEquiv n i`. -/
@[simp]
theorem iteratedSemiTensorVec_single {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (i : (s : Fin d) → Fin (n s)) :
    iteratedSemiTensorVec (n := n) (fun s ↦ (Pi.single (i s) 1 : Fin (n s) → R)) =
      (Pi.single (lexMultiIndexEquiv n i) 1 : Fin (∏ s, n s) → R) := by
  ext k
  obtain ⟨j, rfl⟩ := (lexMultiIndexEquiv n).surjective k
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : lexMultiIndexEquiv n j ≠ lexMultiIndexEquiv n i := fun h ↦
      hij ((lexMultiIndexEquiv n).injective h)
    rw [Pi.single_eq_of_ne hne]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Pi.single_eq_of_ne hs 1)

/-- `Matrix.iteratedSemiTensorVec` preserves `Matrix.IsDeltaVec` across finitely many modes. -/
theorem isDeltaVec_iteratedSemiTensorVec {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : ∀ s, IsDeltaVec (x s)) :
    IsDeltaVec (iteratedSemiTensorVec x) := by
  choose i hi using hx
  rw [show x = fun s ↦ Pi.single (i s) 1 from funext hi, iteratedSemiTensorVec_single]
  exact isDeltaVec_single (lexMultiIndexEquiv n i)

end DeltaVec

/-! ### 2. Logical matrices (`logicalMatrix` and `IsLogicalMatrix`) -/

section LogicalMatrix

/-- Logical matrix $\delta_m[f(0), \dots, f(n - 1)] \in \mathcal{L}_{m \times n}$ whose `j`-th
column is the standard basis vector `Pi.single (f j) 1`. -/
def logicalMatrix {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R] :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ if i = f j then 1 else 0

theorem logicalMatrix_def {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R] :
    logicalMatrix f R = Matrix.of fun i j ↦ if i = f j then 1 else 0 := by rfl

@[simp, grind =]
theorem logicalMatrix_apply {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R]
    (i : Fin m) (j : Fin n) :
    logicalMatrix f R i j = if i = f j then 1 else 0 := by rfl

/-- Column `j` of `Matrix.logicalMatrix f R` is `Pi.single (f j) 1`. -/
theorem logicalMatrix_col {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R] (j : Fin n) :
    (fun i ↦ logicalMatrix f R i j) = Pi.single (f j) 1 := by
  ext i
  simp [Pi.single_apply]

/-- A `Fin`-indexed matrix is logical (`PaperLib.Matrix.IsLogicalMatrix`) if and only if every
column belongs to $\Delta_m$ (`Matrix.IsDeltaVec`). -/
theorem isLogicalMatrix_iff_forall_isDeltaVec {m n : ℕ} {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin m) (Fin n) R} :
    IsLogicalMatrix L ↔ ∀ j : Fin n, IsDeltaVec (fun i ↦ L i j) := by
  rw [isLogicalMatrix_iff]
  simp only [isDeltaVec_iff, funext_iff, Pi.single_apply]

/-- Every `Matrix.logicalMatrix f R` satisfies `PaperLib.Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_logicalMatrix {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R] :
    IsLogicalMatrix (logicalMatrix f R) :=
  isLogicalMatrix_iff_forall_isDeltaVec.mpr fun j ↦ ⟨f j, logicalMatrix_col f R j⟩

/-- Every logical matrix is a `{0, 1}`-matrix (`Matrix.IsZeroOne`). -/
theorem isLogicalMatrix_zeroOne {m n : ℕ} {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin m) (Fin n) R} (hL : IsLogicalMatrix L) : L.IsZeroOne := by
  intro i j
  rw [hL.apply_eq_ite]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every `Matrix.logicalMatrix f R` is a `{0, 1}`-matrix. -/
theorem isZeroOne_logicalMatrix {m n : ℕ} (f : Fin n → Fin m) (R : Type*) [Zero R] [One R] :
    (logicalMatrix f R).IsZeroOne :=
  isLogicalMatrix_zeroOne (isLogicalMatrix_logicalMatrix f R)

/-- A matrix satisfies `PaperLib.Matrix.IsLogicalMatrix` if and only if it is of the form
`Matrix.logicalMatrix f R` for some column-index function `f : Fin n → Fin m`. -/
theorem isLogicalMatrix_iff_exists_logicalMatrix {m n : ℕ} {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin m) (Fin n) R} :
    IsLogicalMatrix L ↔ ∃ f : Fin n → Fin m, L = logicalMatrix f R := by
  rw [isLogicalMatrix_iff_forall_isDeltaVec]
  refine ⟨fun hL ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · choose f hf using hL
    refine ⟨f, ?_⟩
    ext i j
    simpa [logicalMatrix_apply, Pi.single_apply] using congr_fun (hf j) i
  · subst hf
    exact fun j ↦ ⟨f j, logicalMatrix_col f R j⟩

/-- Over a nontrivial semiring, `f ↦ Matrix.logicalMatrix f R` is injective. -/
theorem logicalMatrix_injective {m n : ℕ} {R : Type*} [Semiring R] [Nontrivial R] :
    Function.Injective (fun f : Fin n → Fin m ↦ logicalMatrix f R) := by
  intro f g hfg
  funext j
  have hcol : (fun i ↦ logicalMatrix f R i j) = fun i ↦ logicalMatrix g R i j :=
    funext fun i ↦ congr_fun (congr_fun hfg i) j
  rw [logicalMatrix_col, logicalMatrix_col, single_one_eq_iff] at hcol
  exact hcol

@[simp]
theorem logicalMatrix_eq_iff {m n : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    {f g : Fin n → Fin m} :
    logicalMatrix f R = logicalMatrix g R ↔ f = g :=
  logicalMatrix_injective.eq_iff

/-- Over a nontrivial semiring, every logical matrix admits a unique column-index representation
`L = Matrix.logicalMatrix f R`. -/
theorem isLogicalMatrix_iff_existsUnique {m n : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    {L : Matrix (Fin m) (Fin n) R} :
    IsLogicalMatrix L ↔ ∃! f : Fin n → Fin m, L = logicalMatrix f R := by
  rw [isLogicalMatrix_iff_exists_logicalMatrix]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf, fun g hg ↦ ?_⟩, fun ⟨f, hf, _⟩ ↦ ⟨f, hf⟩⟩
  exact (logicalMatrix_eq_iff (R := R)).mp (hg.symm.trans hf)

/-- The identity matrix is the logical matrix of `id`. -/
@[simp]
theorem logicalMatrix_id (m : ℕ) (R : Type*) [Zero R] [One R] :
    logicalMatrix (id : Fin m → Fin m) R = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Multiplication of logical matrices corresponds to composition of column-index maps. -/
@[simp]
theorem logicalMatrix_mul {m n p : ℕ} {R : Type*} [Semiring R] (f : Fin n → Fin m)
    (g : Fin p → Fin n) :
    logicalMatrix f R * logicalMatrix g R = logicalMatrix (f ∘ g) R := by
  ext i j
  simp [Matrix.mul_apply]

/-- Powers of an endomorphic logical matrix correspond to function iteration. -/
theorem logicalMatrix_pow {m : ℕ} {R : Type*} [Semiring R] (f : Fin m → Fin m) (t : ℕ) :
    logicalMatrix f R ^ t = logicalMatrix (f^[t]) R := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih => rw [pow_succ, ih, logicalMatrix_mul, Function.iterate_succ]

/-- Action of `Matrix.logicalMatrix f R` on the standard basis vector `Pi.single j 1`. -/
theorem logicalMatrix_mulVec_single {m n : ℕ} {R : Type*} [Semiring R] (f : Fin n → Fin m)
    (j : Fin n) :
    logicalMatrix f R *ᵥ Pi.single j 1 = Pi.single (f j) 1 := by
  ext i
  simp [mulVec, dotProduct, Pi.single_apply]

/-- Action of a logical matrix on a basis vector preserves `Matrix.IsDeltaVec`. -/
theorem isDeltaVec_mulVec_of_isLogicalMatrix {m n : ℕ} {R : Type*} [Semiring R]
    {L : Matrix (Fin m) (Fin n) R} {v : Fin n → R} (hL : IsLogicalMatrix L)
    (hv : IsDeltaVec v) : IsDeltaVec (L *ᵥ v) := by
  obtain ⟨f, rfl⟩ := isLogicalMatrix_iff_exists_logicalMatrix.mp hL
  obtain ⟨j, rfl⟩ := hv
  rw [logicalMatrix_mulVec_single]
  exact isDeltaVec_single (f j)

/-- Product of two logical matrices is a logical matrix. -/
theorem isLogicalMatrix_mul {m n p : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin p) R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) : IsLogicalMatrix (A * B) :=
  hA.mul hB

/-- Selecting columns of `Matrix.logicalMatrix f R` along `c : Fin p → Fin n` yields
`Matrix.logicalMatrix (f ∘ c) R`. -/
theorem logicalMatrix_submatrix_id_left {m n p : ℕ} (f : Fin n → Fin m) (c : Fin p → Fin n)
    (R : Type*) [Zero R] [One R] :
    (logicalMatrix f R).submatrix id c = logicalMatrix (f ∘ c) R := by
  ext i j
  rfl

/-- Row-major Kronecker product of two `Matrix.logicalMatrix` instances is the logical matrix of
the product map conjugated by `finProdFinEquiv`. -/
theorem kroneckerReindex_logicalMatrix {m n p q : ℕ} {R : Type*} [Semiring R]
    (f : Fin n → Fin m) (g : Fin q → Fin p) :
    kroneckerReindex (logicalMatrix f R) (logicalMatrix g R) =
      logicalMatrix (finProdFinEquiv ∘ Prod.map f g ∘ finProdFinEquiv.symm) R := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kroneckerReindex_apply_finProdFinEquiv, logicalMatrix_apply, logicalMatrix_apply,
    logicalMatrix_apply]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Prod.map_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : i₁ = f j₁ <;> by_cases h2 : i₂ = g j₂ <;> simp [h1, h2]

end LogicalMatrix

/-! ### 3. Entrywise order characterizations vs `{0, 1}`-matrices -/

section EntrywiseOrder

open scoped PaperLib.MatrixEntrywiseOrder

variable {m n : ℕ} {α R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [Nontrivial R]

/-- Column-restricted entrywise upper-bound criterion `(logicalMatrix g R)|_c ≤ T|_c` against a
`{0, 1}`-matrix `T`. -/
theorem logicalMatrix_submatrix_le_iff_of_isZeroOne {g : Fin n → Fin m}
    {T : Matrix (Fin m) (Fin n) R} (hT : T.IsZeroOne) (c : α → Fin n) :
    (logicalMatrix g R).submatrix id c ≤ T.submatrix id c ↔
      ∀ a : α, T (g (c a)) (c a) = 1 := by
  refine ⟨fun hle a ↦ ?_, fun h i a ↦ ?_⟩
  · have ha : (1 : R) ≤ T (g (c a)) (c a) := by simpa using hle (g (c a)) a
    rcases hT (g (c a)) (c a) with h0 | h1
    · rw [h0] at ha
      exact False.elim (not_le_of_gt zero_lt_one ha)
    · exact h1
  · simp only [submatrix_apply, id_eq, logicalMatrix_apply]
    split_ifs with hi
    · subst hi
      rw [h a]
    · rcases hT i (c a) with h0 | h1
      · rw [h0]
      · rw [h1]
        exact zero_le_one

/-- Column-restricted entrywise lower-bound criterion `T|_c ≤ (logicalMatrix g R)|_c` against a
`{0, 1}`-matrix `T`. -/
theorem le_logicalMatrix_submatrix_iff_of_isZeroOne {g : Fin n → Fin m}
    {T : Matrix (Fin m) (Fin n) R} (hT : T.IsZeroOne) (c : α → Fin n) :
    T.submatrix id c ≤ (logicalMatrix g R).submatrix id c ↔
      ∀ (i : Fin m) (a : α), T i (c a) = 1 → i = g (c a) := by
  refine ⟨fun hle i a h1 ↦ ?_, fun h i a ↦ ?_⟩
  · by_contra hne
    have hia : T i (c a) ≤ 0 := by simpa [hne] using hle i a
    rw [h1] at hia
    exact not_le_of_gt zero_lt_one hia
  · simp only [submatrix_apply, id_eq, logicalMatrix_apply]
    rcases hT i (c a) with h0 | h1
    · rw [h0]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [h1, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (h i a h1))]

/-- Entrywise inequality `Matrix.logicalMatrix g R ≤ T` against a `{0, 1}`-matrix `T` holds if and
only if `T (g j) j = 1` for every column `j`. -/
theorem logicalMatrix_le_iff_of_isZeroOne {g : Fin n → Fin m} {T : Matrix (Fin m) (Fin n) R}
    (hT : T.IsZeroOne) :
    logicalMatrix g R ≤ T ↔ ∀ j : Fin n, T (g j) j = 1 :=
  logicalMatrix_submatrix_le_iff_of_isZeroOne hT id

/-- Entrywise inequality `T ≤ Matrix.logicalMatrix g R` against a `{0, 1}`-matrix `T` holds if and
only if every `1`-entry of `T` in column `j` occurs at row `g j`. -/
theorem le_logicalMatrix_iff_of_isZeroOne {g : Fin n → Fin m} {T : Matrix (Fin m) (Fin n) R}
    (hT : T.IsZeroOne) :
    T ≤ logicalMatrix g R ↔ ∀ (i : Fin m) (j : Fin n), T i j = 1 → i = g j :=
  le_logicalMatrix_submatrix_iff_of_isZeroOne hT id

end EntrywiseOrder

/-! ### 4. Khatri–Rao logical-matrix bridges and power-reducing identities -/

section KhatriRaoAndPowerReducing

/-- Column `j` of `PaperLib.Matrix.khatriRaoReindex A B` equals `Matrix.vecKronecker` of column
`j` of `A` and column `j` of `B`. -/
theorem khatriRaoReindex_col_eq_vecKronecker {p q n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) (j : Fin n) :
    (fun r ↦ khatriRaoReindex A B r j) = vecKronecker (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) := by
  ext r
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [khatriRaoReindex_apply_finProdFinEquiv, vecKronecker_finProdFinEquiv]

/-- `PaperLib.Matrix.khatriRaoReindex` of two logical matrices encodes the paired column-index
map `j ↦ finProdFinEquiv (f j, g j)`. -/
theorem khatriRaoReindex_logicalMatrix {p q n : ℕ} {R : Type*} [MulZeroOneClass R]
    (f : Fin n → Fin p) (g : Fin n → Fin q) :
    khatriRaoReindex (logicalMatrix f R) (logicalMatrix g R) =
      logicalMatrix (fun j ↦ finProdFinEquiv (f j, g j)) R := by
  ext r j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [khatriRaoReindex_apply_finProdFinEquiv, logicalMatrix_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : i₁ = f j <;> by_cases h2 : i₂ = g j <;> simp [h1, h2]

/-- Iterated Khatri–Rao product of component logical matrices `Matrix.logicalMatrix (f s) R` equals
the logical matrix of `j ↦ lexMultiIndexEquiv m (fun s ↦ f s j)`. -/
theorem iteratedKhatriRao_logicalMatrix {d n : ℕ} {m : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (f : (s : Fin d) → Fin n → Fin (m s)) :
    iteratedKhatriRao (fun s ↦ logicalMatrix (f s) R) =
      logicalMatrix (fun j ↦ lexMultiIndexEquiv m (fun s ↦ f s j)) R := by
  ext r j
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv m).surjective r
  simp only [iteratedKhatriRao_apply_lex, logicalMatrix_apply,
    (lexMultiIndexEquiv m).injective.eq_iff]
  by_cases hij : i = fun s ↦ f s j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- Power-reducing identity $x \ltimes x = R_k x$ for canonical basis column matrices
$x = \delta_k^s$ (`k ≠ 0`). -/
theorem semiTensor_colMat_single_self {k : ℕ} {R : Type*} [Semiring R] (hk : k ≠ 0) (s : Fin k) :
    reindex (finCongr (by simp : k * (Nat.lcm 1 k / 1) = k * k))
      (finCongr (by
        rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hk), mul_one] :
          1 * (Nat.lcm 1 k / k) = 1))
      (semiTensor (stpColMat (Pi.single s (1 : R))) (stpColMat (Pi.single s (1 : R)))) =
      stpPowerReduced k R * stpColMat (Pi.single s (1 : R)) := by
  rw [semiTensor_colVec_colVec hk, vecKronecker_single_single]
  ext r c
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  have hmul : (stpPowerReduced k R * stpColMat (Pi.single s (1 : R))) r 0 =
      (stpPowerReduced k R *ᵥ Pi.single s 1) r := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmul, stpPowerReduced_mulVec_single, vecKronecker_single_single, stpColMat_apply]

private lemma semiTensor_eq_of_lcm_div {r p m q a b : ℕ} {R : Type*} [Semiring R]
    (ha : Nat.lcm p m / p = a) (hb : Nat.lcm p m / m = b) (hab : p * a = m * b)
    (A : Matrix (Fin r) (Fin p) R) (B : Matrix (Fin m) (Fin q) R) :
    reindex (finCongr (by rw [ha] : r * (Nat.lcm p m / p) = r * a))
      (finCongr (by rw [hb] : q * (Nat.lcm p m / m) = q * b)) (semiTensor A B) =
      kroneckerReindex A (1 : Matrix (Fin a) (Fin a) R) *
        (kroneckerReindex B (1 : Matrix (Fin b) (Fin b) R)).submatrix (Fin.cast hab) id := by
  subst ha hb
  rw [semiTensor_def]
  rfl

/-- When `A` has `m * n` columns and `B` has `m` rows (`m ≠ 0`, `n ≠ 0`), `Matrix.semiTensor A B`
reduces to `A * kroneckerReindex B I_n`. -/
theorem semiTensor_mul_left_of_dvd {r m n q : ℕ} {R : Type*} [Semiring R] (hm : m ≠ 0)
    (hn : n ≠ 0) (A : Matrix (Fin r) (Fin (m * n)) R) (B : Matrix (Fin m) (Fin q) R) :
    reindex (finCongr (by
        rw [Nat.lcm_eq_left (dvd_mul_right m n),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn)), mul_one]))
      (finCongr (by
        rw [Nat.lcm_eq_left (dvd_mul_right m n),
          Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]))
      (semiTensor A B) =
      A * kroneckerReindex B (1 : Matrix (Fin n) (Fin n) R) := by
  have ha : Nat.lcm (m * n) m / (m * n) = 1 := by
    rw [Nat.lcm_eq_left (dvd_mul_right m n),
      Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn))]
  have hb : Nat.lcm (m * n) m / m = n := by
    rw [Nat.lcm_eq_left (dvd_mul_right m n), Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]
  have hstep := semiTensor_eq_of_lcm_div ha hb (mul_one (m * n)) A B
  have hcast : reindex (finCongr (mul_one r)) (Equiv.refl (Fin (q * n)))
      (reindex (finCongr (by rw [ha] : r * (Nat.lcm (m * n) m / (m * n)) = r * 1))
        (finCongr (by rw [hb] : q * (Nat.lcm (m * n) m / m) = q * n)) (semiTensor A B)) =
      reindex (finCongr ((congrArg (r * ·) ha).trans (mul_one r)))
        (finCongr (congrArg (q * ·) hb)) (semiTensor A B) := by
    ext i j; rfl
  rw [← hcast, hstep]
  ext i j
  simp only [reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    finCongr_symm, finCongr_apply, Matrix.mul_apply]
  rw [← (finCongr (mul_one (m * n)).symm).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : Fin.cast (mul_one (m * n)) ((finCongr (mul_one (m * n)).symm) k) = k := by ext; rfl
  rw [hk]
  simp only [finCongr_apply]
  refine congrArg (· * kroneckerReindex B (1 : Matrix (Fin n) (Fin n) R) k j) ?_
  have h1 {c : ℕ} (u : Fin c) :
      finProdFinEquiv (u, (0 : Fin 1)) = Fin.cast (mul_one c).symm u := by
    ext; simp [finProdFinEquiv]
  rw [← h1 i, ← h1 k, kroneckerReindex_apply_finProdFinEquiv]
  simp

/-- Closed-loop semi-tensor product composition $(M_F \ltimes M_G) R_n$ equals the logical matrix
of `j ↦ f (finProdFinEquiv (g j, j))` (`m ≠ 0`, `n ≠ 0`). -/
theorem semiTensor_logicalMatrix_mul_stpPowerReduced {r m n : ℕ} {R : Type*} [Semiring R]
    (hm : m ≠ 0) (hn : n ≠ 0) (f : Fin (m * n) → Fin r) (g : Fin n → Fin m) :
    reindex (finCongr (by
        rw [Nat.lcm_eq_left (dvd_mul_right m n),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn)), mul_one]))
      (finCongr (by
        rw [Nat.lcm_eq_left (dvd_mul_right m n),
          Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]))
      (semiTensor (logicalMatrix f R) (logicalMatrix g R)) * stpPowerReduced n R =
      logicalMatrix (fun j : Fin n ↦ f (finProdFinEquiv (g j, j))) R := by
  rw [semiTensor_mul_left_of_dvd hm hn, ← logicalMatrix_id n R, kroneckerReindex_logicalMatrix,
    stpPowerReduced_eq_khatriRaoReindex_one, ← logicalMatrix_id n R, khatriRaoReindex_logicalMatrix,
    logicalMatrix_mul, logicalMatrix_mul]
  congr 1
  ext j
  simp

end KhatriRaoAndPowerReducing

/-! ### 5. ASSR structure matrix of multi-valued functions -/

section ASSRStructureMatrix

/-- Structure matrix $M_F \in \mathcal{L}_{m \times (\prod_s n_s)}$ of a finite-valued function
`F : ((s : Fin d) → Fin (n s)) → Fin m` in Cheng's algebraic state-space representation. -/
def assrStructureMatrix {d m : ℕ} {n : Fin d → ℕ} (F : ((s : Fin d) → Fin (n s)) → Fin m)
    (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin (∏ s, n s)) R :=
  logicalMatrix (F ∘ (lexMultiIndexEquiv n).symm) R

theorem assrStructureMatrix_def {d m : ℕ} {n : Fin d → ℕ} (F : ((s : Fin d) → Fin (n s)) → Fin m)
    (R : Type*) [Zero R] [One R] :
    assrStructureMatrix F R = logicalMatrix (F ∘ (lexMultiIndexEquiv n).symm) R := by rfl

@[simp, grind =]
theorem assrStructureMatrix_apply {d m : ℕ} {n : Fin d → ℕ}
    (F : ((s : Fin d) → Fin (n s)) → Fin m) (R : Type*) [Zero R] [One R]
    (r : Fin m) (c : Fin (∏ s, n s)) :
    assrStructureMatrix F R r c = if r = F ((lexMultiIndexEquiv n).symm c) then 1 else 0 := by rfl

/-- `Matrix.assrStructureMatrix F R` is a logical matrix. -/
theorem isLogicalMatrix_assrStructureMatrix {d m : ℕ} {n : Fin d → ℕ}
    (F : ((s : Fin d) → Fin (n s)) → Fin m) (R : Type*) [Zero R] [One R] :
    IsLogicalMatrix (assrStructureMatrix F R) :=
  isLogicalMatrix_logicalMatrix _ R

/-- Algebraic evaluation identity $M_F \ltimes_{s=0}^{d-1} \delta_{n_s}^{i_s} = \delta_m^{F(i)}$. -/
theorem assrStructureMatrix_mulVec_iteratedSemiTensorVec {d m : ℕ} {n : Fin d → ℕ}
    {R : Type*} [CommSemiring R] (F : ((s : Fin d) → Fin (n s)) → Fin m)
    (i : (s : Fin d) → Fin (n s)) :
    assrStructureMatrix F R *ᵥ iteratedSemiTensorVec (fun s ↦ Pi.single (i s) 1) =
      Pi.single (F i) 1 := by
  rw [iteratedSemiTensorVec_single, assrStructureMatrix_def, logicalMatrix_mulVec_single,
    Function.comp_apply, Equiv.symm_apply_apply]

/-- Over any commutative semiring, `Matrix.assrStructureMatrix F R` is the unique matrix
satisfying $M \ltimes_{s=0}^{d-1} \delta_{n_s}^{i_s} = \delta_m^{F(i)}$ for all multi-indices `i`.
-/
theorem existsUnique_assrStructureMatrix {d m : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (F : ((s : Fin d) → Fin (n s)) → Fin m) :
    ∃! M : Matrix (Fin m) (Fin (∏ s, n s)) R,
      ∀ i : (s : Fin d) → Fin (n s),
        M *ᵥ iteratedSemiTensorVec (fun s ↦ Pi.single (i s) 1) = Pi.single (F i) 1 := by
  refine ⟨assrStructureMatrix F R, assrStructureMatrix_mulVec_iteratedSemiTensorVec F,
    fun M hM ↦ ?_⟩
  ext r c
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective c
  have h1 := congr_fun (hM i) r
  have h2 := congr_fun (assrStructureMatrix_mulVec_iteratedSemiTensorVec (R := R) F i) r
  rw [iteratedSemiTensorVec_single] at h1 h2
  have hm1 : (M *ᵥ Pi.single (lexMultiIndexEquiv n i) 1) r = M r (lexMultiIndexEquiv n i) := by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hm2 : (assrStructureMatrix F R *ᵥ Pi.single (lexMultiIndexEquiv n i) 1) r =
      assrStructureMatrix F R r (lexMultiIndexEquiv n i) := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [← hm1, h1, ← h2, hm2]

/-- Over any commutative semiring, there exists a unique logical matrix representing a
finite-valued function `F` in canonical basis coordinates. -/
theorem existsUnique_isLogicalMatrix_assrStructureMatrix {d m : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (F : ((s : Fin d) → Fin (n s)) → Fin m) :
    ∃! M : Matrix (Fin m) (Fin (∏ s, n s)) R,
      IsLogicalMatrix M ∧ ∀ i : (s : Fin d) → Fin (n s),
        M *ᵥ iteratedSemiTensorVec (fun s ↦ Pi.single (i s) 1) = Pi.single (F i) 1 := by
  obtain ⟨M, hM, huniq⟩ := existsUnique_assrStructureMatrix (R := R) F
  have hEq : M = assrStructureMatrix F R :=
    (huniq (assrStructureMatrix F R) (assrStructureMatrix_mulVec_iteratedSemiTensorVec F)).symm
  subst hEq
  exact ⟨assrStructureMatrix F R, ⟨isLogicalMatrix_assrStructureMatrix F R, hM⟩,
    fun N hN ↦ huniq N hN.2⟩

end ASSRStructureMatrix

/-! ### 6. Non-commutativity of logical matrices -/

/-- Non-commutativity of `2 × 2` logical matrices over any nontrivial semiring. -/
theorem exists_logicalMatrix_noncomm_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, IsLogicalMatrix A ∧ IsLogicalMatrix B ∧ A * B ≠ B * A := by
  refine ⟨logicalMatrix ![1, 0] R, logicalMatrix ![0, 0] R,
    isLogicalMatrix_logicalMatrix _ R, isLogicalMatrix_logicalMatrix _ R, fun h ↦ ?_⟩
  rw [logicalMatrix_mul, logicalMatrix_mul, logicalMatrix_eq_iff] at h
  have h0 := congr_fun h 0
  simp at h0

end Matrix
