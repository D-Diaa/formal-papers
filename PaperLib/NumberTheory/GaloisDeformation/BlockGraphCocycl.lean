module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Reducibility Graphs of Indecomposable Off-Diagonal GMA Quotients

This file develops multi-block generalized matrix algebra (GMA) off-diagonal filtrations,
indecomposable off-diagonal quotients, oriented reducibility graphs, directed path factorization,
strong connectivity, and bidirectional non-split `1`-cocycle injections following
J. Bellaïche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
Astérisque **324**, Soc. Math. France, §1.3–§1.5.4 (Definition 1.5.3, Lemma 1.5.4, Theorem 1.5.5,
and Remark 1.5.6).

## Main declarations

* `BlockGmaLayout`, `IsMulClosed`, `IsDiagUnital`, `IsGenIrred`, `gmaMatSubmod`, `gmaMatSubalg`,
  `span_gmaMatSubmod_eq_top`: multi-block GMA layouts, matrix subalgebras, and generic fullness.
* `interBlocks`, `decompSubmod`, `decompRelSubmod`, `IndecompQuot`, `indecompMkQ`: decomposable
  intermediate-product submodules and indecomposable quotients `A'_{i,j}`.
* `indecompEdge`, `ValuationGmaTable`, `toPolyLayout`, `indecompEdge_toLayout_iff`:
  oriented reducibility graph edges and the strict triangle inequality over `F[X]`.
* `walkProdSubmod`, `IsIndecompWalk`, `indecompPathSubmod`, `IsTraceInIdeal`, `IsStronglyConn`,
  `offMod_eq_smul_sup_indecompPathSubmod`, `offMod_eq_indecompPathSubmod_of_isLocalRing`,
  `isStronglyConn_of_isLocalRing`, `isStronglyConn_toLayout`: Lemma 1.5.4 and Theorem 1.5.5.
* `cocycleFromDual`, `cocycleFromDual_injective`, `indecompMkQ_mul_entry`,
  `exists_outgoing_cocycleFromDual`, `exists_incoming_cocycleFromDual`: Remark 1.5.6 cocycles.
* `threeCycleLayout`, `fourDiamondLayout`, `upperTriangLayout`, `zeroExpLayout`: ground models.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.BlockGraphCocycl

/-! ### 1. Multi-block GMA fractional submodule layouts and concrete matrix subalgebras -/

/-- Multi-block generalized matrix algebra (GMA) fractional submodule layout on `Fin (m + 2)` over
a commutative ring `A` and commutative `A`-algebra `K` (Bellaïche–Chenevier 2009, §1.3). -/
structure BlockGmaLayout (m : ℕ) (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] where
  /-- The block multiplicity tuple `(d_0, …, d_{m+1})` attached to the `m + 2` blocks. -/
  blockRank : Fin (m + 2) → ℕ
  /-- The `(m + 2) × (m + 2)` array of fractional `A`-submodules `A_{i,j} ⊆ K`. -/
  offMod : Fin (m + 2) → Fin (m + 2) → Submodule A K

section MatrixGma
variable {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- Extensionality for `BlockGmaLayout` across block multiplicities and fractional submodules. -/
@[scoped ext]
theorem BlockGmaLayout.ext {L₁ L₂ : BlockGmaLayout m A K}
    (hRank : L₁.blockRank = L₂.blockRank) (hOff : L₁.offMod = L₂.offMod) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr

/-- Multiplication closure `A_{i,l} · A_{l,j} ⊆ A_{i,j}` for a multi-block GMA layout. -/
def IsMulClosed (L : BlockGmaLayout m A K) : Prop :=
  ∀ i l j : Fin (m + 2), ∀ x ∈ L.offMod i l, ∀ y ∈ L.offMod l j, x * y ∈ L.offMod i j

/-- Diagonal unitality `1 ∈ A_{i,i}` for every block `i : Fin (m + 2)`. -/
def IsDiagUnital (L : BlockGmaLayout m A K) : Prop :=
  ∀ i : Fin (m + 2), (1 : K) ∈ L.offMod i i

/-- Generic irreducibility (nonvanishing of all fractional submodules `A_{i,j} ≠ ⊥`). -/
def IsGenIrred (L : BlockGmaLayout m A K) : Prop :=
  ∀ i j : Fin (m + 2), L.offMod i j ≠ ⊥

/-- Characterization of `IsMulClosed` via Mathlib submodule multiplication `Submodule.mul`. -/
theorem isMulClosed_iff_mul_le (L : BlockGmaLayout m A K) :
    IsMulClosed L ↔ ∀ i l j : Fin (m + 2), L.offMod i l * L.offMod l j ≤ L.offMod i j :=
  ⟨fun h i l j => Submodule.mul_le.mpr (h i l j),
    fun h i l j _ hx _ hy => h i l j (Submodule.mul_mem_mul hx hy)⟩

/-- Under `IsDiagUnital`, every scalar image `algebraMap A K a` belongs to `L.offMod i i`. -/
theorem algebraMap_mem_offMod_diag {L : BlockGmaLayout m A K} (hDiag : IsDiagUnital L)
    (i : Fin (m + 2)) (a : A) : algebraMap A K a ∈ L.offMod i i := by
  have h1 : a • (1 : K) ∈ L.offMod i i := (L.offMod i i).smul_mem a (hDiag i)
  rwa [Algebra.smul_def, mul_one] at h1

/-- Concrete `A`-submodule of `(m + 2) × (m + 2)` matrices over `K` with entries in `L.offMod`. -/
def gmaMatSubmod (L : BlockGmaLayout m A K) :
    Submodule A (Matrix (Fin (m + 2)) (Fin (m + 2)) K) where
  carrier := {M | ∀ i j : Fin (m + 2), M i j ∈ L.offMod i j}
  add_mem' hM hN i j := (L.offMod i j).add_mem (hM i j) (hN i j)
  zero_mem' i j := (L.offMod i j).zero_mem
  smul_mem' a _ hM i j := (L.offMod i j).smul_mem a (hM i j)

/-- Entrywise membership characterization for `gmaMatSubmod`. -/
@[scoped simp]
theorem mem_gmaMatSubmod_iff {L : BlockGmaLayout m A K}
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) K} :
    M ∈ gmaMatSubmod L ↔ ∀ i j : Fin (m + 2), M i j ∈ L.offMod i j := Iff.rfl

/-- An elementary matrix `Matrix.single i j x` lies in `gmaMatSubmod L` iff `x ∈ L.offMod i j`. -/
@[scoped simp]
theorem single_mem_gmaMatSubmod_iff {L : BlockGmaLayout m A K} (i j : Fin (m + 2)) (x : K) :
    Matrix.single i j x ∈ gmaMatSubmod L ↔ x ∈ L.offMod i j := by
  rw [mem_gmaMatSubmod_iff]
  refine ⟨fun h => by simpa only [Matrix.single_apply_same] using h i j, fun hx u v => ?_⟩
  by_cases huv : i = u ∧ j = v
  · rcases huv with ⟨rfl, rfl⟩
    simpa only [Matrix.single_apply_same] using hx
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ huv]
    exact (L.offMod u v).zero_mem

/-- The identity matrix belongs to `gmaMatSubmod L` whenever `L` is diagonally unital. -/
theorem one_mem_gmaMatSubmod {L : BlockGmaLayout m A K} (hDiag : IsDiagUnital L) :
    (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) ∈ gmaMatSubmod L := fun i j => by
  rcases eq_or_ne i j with rfl | hij
  · simpa only [Matrix.one_apply_eq] using hDiag i
  · simpa only [Matrix.one_apply_ne hij] using (L.offMod i j).zero_mem

/-- `gmaMatSubmod L` is closed under matrix multiplication whenever `IsMulClosed L` holds. -/
theorem mul_mem_gmaMatSubmod {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) K}
    (hM : M ∈ gmaMatSubmod L) (hN : N ∈ gmaMatSubmod L) : M * N ∈ gmaMatSubmod L := fun i j => by
  rw [Matrix.mul_apply]
  exact (L.offMod i j).sum_mem fun l _ => hMul i l j (M i l) (hM i l) (N l j) (hN l j)

/-- Concrete GMA `A`-subalgebra of `Matrix (Fin (m + 2)) (Fin (m + 2)) K` attached to `L`. -/
def gmaMatSubalg (L : BlockGmaLayout m A K) (hMul : IsMulClosed L) (hDiag : IsDiagUnital L) :
    Subalgebra A (Matrix (Fin (m + 2)) (Fin (m + 2)) K) where
  carrier := {M | ∀ i j : Fin (m + 2), M i j ∈ L.offMod i j}
  mul_mem' hM hN := mul_mem_gmaMatSubmod hMul hM hN
  one_mem' := one_mem_gmaMatSubmod hDiag
  add_mem' hM hN i j := (L.offMod i j).add_mem (hM i j) (hN i j)
  zero_mem' i j := (L.offMod i j).zero_mem
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (gmaMatSubmod L).smul_mem a (one_mem_gmaMatSubmod hDiag)

/-- Entrywise membership characterization for `gmaMatSubalg`. -/
@[scoped simp]
theorem mem_gmaMatSubalg_iff {L : BlockGmaLayout m A K} {hMul : IsMulClosed L}
    {hDiag : IsDiagUnital L} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) K} :
    M ∈ gmaMatSubalg L hMul hDiag ↔ ∀ i j : Fin (m + 2), M i j ∈ L.offMod i j := Iff.rfl

/-- Every diagonal idempotent `Matrix.single i i 1` belongs to `gmaMatSubalg L hMul hDiag`. -/
theorem single_diag_mem_gmaMatSubalg {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (hDiag : IsDiagUnital L) (i : Fin (m + 2)) :
    Matrix.single i i (1 : K) ∈ gmaMatSubalg L hMul hDiag :=
  (single_mem_gmaMatSubmod_iff i i (1 : K)).mpr (hDiag i)

end MatrixGma

section GenericFullness
variable {m : ℕ} {A F : Type*} [CommRing A] [Field F] [Algebra A F]

/-- Over a field `F`, `IsGenIrred L` puts every `Matrix.single i j 1` in the `F`-span of
`gmaMatSubmod L`. -/
theorem single_one_mem_span_gmaMatSubmod {L : BlockGmaLayout m A F} (hGen : IsGenIrred L)
    (i j : Fin (m + 2)) :
    Matrix.single i j (1 : F) ∈
      Submodule.span F (gmaMatSubmod L : Set (Matrix (Fin (m + 2)) (Fin (m + 2)) F)) := by
  obtain ⟨x, hxMem, hxNe⟩ := (L.offMod i j).exists_mem_ne_zero_of_ne_bot (hGen i j)
  have hSpan := Submodule.smul_mem
    (Submodule.span F (gmaMatSubmod L : Set (Matrix (Fin (m + 2)) (Fin (m + 2)) F)))
    x⁻¹ (Submodule.subset_span ((single_mem_gmaMatSubmod_iff i j x).mpr hxMem))
  rwa [Matrix.smul_single, smul_eq_mul, inv_mul_cancel₀ hxNe] at hSpan

/-- Over a field `F`, `IsGenIrred L` implies the `F`-span of `gmaMatSubmod L` equals `⊤`. -/
theorem span_gmaMatSubmod_eq_top {L : BlockGmaLayout m A F} (hGen : IsGenIrred L) :
    Submodule.span F (gmaMatSubmod L : Set (Matrix (Fin (m + 2)) (Fin (m + 2)) F)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have hSmul : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : F) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hSmul]
  exact Submodule.smul_mem _ (M i j) (single_one_mem_span_gmaMatSubmod hGen i j)

end GenericFullness

/-! ### 2. Decomposable intermediate products and indecomposable off-diagonal quotients -/

section DecompQuotient
variable {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- Finset of intermediate block indices `l : Fin (m + 2)` distinct from both `i` and `j`. -/
def interBlocks (m : ℕ) (i j : Fin (m + 2)) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun l => l ≠ i ∧ l ≠ j

/-- Membership in `interBlocks m i j` holds iff `l ≠ i` and `l ≠ j`. -/
@[scoped simp]
theorem mem_interBlocks_iff {i j l : Fin (m + 2)} :
    l ∈ interBlocks m i j ↔ l ≠ i ∧ l ≠ j := by
  simp only [interBlocks, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Decomposable intermediate-product `A`-submodule `∑_{l ≠ i, j} A_{i,l} · A_{l,j} ≤ K`
(Bellaïche–Chenevier 2009, §1.5.1). -/
def decompSubmod (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) : Submodule A K :=
  (interBlocks m i j).sup fun l => L.offMod i l * L.offMod l j

/-- Every intermediate product `L.offMod i l * L.offMod l j` (`l ≠ i, j`) lies in
`decompSubmod L i j`. -/
theorem mul_le_decompSubmod (L : BlockGmaLayout m A K) {i l j : Fin (m + 2)}
    (hli : l ≠ i) (hlj : l ≠ j) : L.offMod i l * L.offMod l j ≤ decompSubmod L i j :=
  Finset.le_sup (f := fun t => L.offMod i t * L.offMod t j) (mem_interBlocks_iff.mpr ⟨hli, hlj⟩)

/-- For `l ≠ i, j`, any product `x * y` (`x ∈ L.offMod i l`, `y ∈ L.offMod l j`) lies in
`decompSubmod L i j`. -/
theorem mul_mem_decompSubmod (L : BlockGmaLayout m A K) {i l j : Fin (m + 2)}
    (hli : l ≠ i) (hlj : l ≠ j) {x y : K} (hx : x ∈ L.offMod i l) (hy : y ∈ L.offMod l j) :
    x * y ∈ decompSubmod L i j :=
  mul_le_decompSubmod L hli hlj (Submodule.mul_mem_mul hx hy)

/-- Span characterization of `decompSubmod L i j` over intermediate products `x * y`. -/
theorem decompSubmod_eq_span (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    decompSubmod L i j =
      Submodule.span A {z : K | ∃ l : Fin (m + 2), l ≠ i ∧ l ≠ j ∧
        ∃ x ∈ L.offMod i l, ∃ y ∈ L.offMod l j, z = x * y} := by
  apply le_antisymm
  · rw [decompSubmod, Finset.sup_le_iff]
    intro l hl
    rcases mem_interBlocks_iff.mp hl with ⟨hli, hlj⟩
    exact Submodule.mul_le.mpr fun x hx y hy =>
      Submodule.subset_span ⟨l, hli, hlj, x, hx, y, hy, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, hli, hlj, _, hx, _, hy, rfl⟩
    exact mul_mem_decompSubmod L hli hlj hx hy

/-- Under GMA multiplication closure, `decompSubmod L i j` is a submodule of `L.offMod i j`. -/
theorem decompSubmod_le_offMod {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (i j : Fin (m + 2)) : decompSubmod L i j ≤ L.offMod i j :=
  Finset.sup_le_iff.mpr fun l _ => (isMulClosed_iff_mul_le L).mp hMul i l j

/-- Pulled-back submodule `(decompSubmod L i j).comap (L.offMod i j).subtype` in `L.offMod i j`. -/
def decompRelSubmod (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Submodule A (L.offMod i j) :=
  (decompSubmod L i j).comap (L.offMod i j).subtype

/-- Membership in `decompRelSubmod L i j` reduces to membership in `decompSubmod L i j`. -/
@[scoped simp]
theorem mem_decompRelSubmod_iff {L : BlockGmaLayout m A K} {i j : Fin (m + 2)}
    {x : L.offMod i j} : x ∈ decompRelSubmod L i j ↔ (x : K) ∈ decompSubmod L i j := Iff.rfl

/-- Indecomposable off-diagonal GMA quotient `A'_{i,j} = A_{i,j} / ∑_{l ≠ i,j} A_{i,l} A_{l,j}`
realized as `(L.offMod i j) ⧸ decompRelSubmod L i j` (Bellaïche–Chenevier 2009, §1.5.1). -/
def IndecompQuot (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) : Type _ :=
  (L.offMod i j) ⧸ decompRelSubmod L i j

/-- Additive commutative group structure on `IndecompQuot L i j`. -/
scoped instance instAddCommGroupIndecompQuot (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    AddCommGroup (IndecompQuot L i j) :=
  inferInstanceAs (AddCommGroup ((L.offMod i j) ⧸ decompRelSubmod L i j))

/-- Compatible scalar `R`-module structure on `IndecompQuot L i j`. -/
scoped instance instModuleIndecompQuot {R : Type*} [Semiring R] [SMul R A] [Module R K]
    [IsScalarTower R A K] (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Module R (IndecompQuot L i j) :=
  inferInstanceAs (Module R ((L.offMod i j) ⧸ decompRelSubmod L i j))

/-- Scalar-tower compatibility between `R` and `A` on `IndecompQuot L i j`. -/
scoped instance instIsScalarTowerIndecompQuot {R : Type*} [Semiring R] [SMul R A] [Module R K]
    [IsScalarTower R A K] (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    IsScalarTower R A (IndecompQuot L i j) :=
  inferInstanceAs (IsScalarTower R A ((L.offMod i j) ⧸ decompRelSubmod L i j))

/-- Canonical `A`-linear quotient projection `L.offMod i j →ₗ[A] IndecompQuot L i j`. -/
def indecompMkQ (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    L.offMod i j →ₗ[A] IndecompQuot L i j :=
  Submodule.mkQ (decompRelSubmod L i j)

/-- The canonical projection `indecompMkQ L i j` is surjective. -/
theorem indecompMkQ_surjective (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Function.Surjective (indecompMkQ L i j) :=
  Submodule.mkQ_surjective (decompRelSubmod L i j)

/-- `x : L.offMod i j` maps to `0` in `IndecompQuot L i j` iff `(x : K) ∈ decompSubmod L i j`. -/
@[scoped simp]
theorem indecompMkQ_eq_zero_iff {L : BlockGmaLayout m A K} {i j : Fin (m + 2)}
    (x : L.offMod i j) : indecompMkQ L i j x = 0 ↔ (x : K) ∈ decompSubmod L i j := by
  change Submodule.Quotient.mk x = (0 : (L.offMod i j) ⧸ decompRelSubmod L i j) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_decompRelSubmod_iff]

/-- `IndecompQuot L i j` is `Subsingleton` iff `L.offMod i j ≤ decompSubmod L i j`. -/
theorem subsingleton_indecompQuot_iff (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Subsingleton (IndecompQuot L i j) ↔ L.offMod i j ≤ decompSubmod L i j := by
  change Subsingleton ((L.offMod i j) ⧸ decompRelSubmod L i j) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h x hx => h (Submodule.mem_top (x := ⟨x, hx⟩)), fun h ⟨_, hx⟩ _ => h hx⟩

/-- `IndecompQuot L i j` is `Nontrivial` iff `¬ (L.offMod i j ≤ decompSubmod L i j)`. -/
theorem nontrivial_indecompQuot_iff (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Nontrivial (IndecompQuot L i j) ↔ ¬ (L.offMod i j ≤ decompSubmod L i j) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_indecompQuot_iff]

/-- Under `IsMulClosed L`, `IndecompQuot L i j` is `Nontrivial` iff
`decompSubmod L i j < L.offMod i j`. -/
theorem nontrivial_indecompQuot_iff_lt {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (i j : Fin (m + 2)) : Nontrivial (IndecompQuot L i j) ↔ decompSubmod L i j < L.offMod i j := by
  rw [nontrivial_indecompQuot_iff, lt_iff_le_not_ge]
  exact ⟨fun h => ⟨decompSubmod_le_offMod hMul i j, h⟩, fun h => h.2⟩

end DecompQuotient

/-! ### 3. Oriented reducibility graph and polynomial-exponent valuation GMAs -/

section OrientedGraph
variable {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- Directed indecomposable edge relation `i → j` in the oriented reducibility graph `G(R)`
(Bellaïche–Chenevier 2009, Definition 1.5.3): `i ≠ j` and `A'_{i,j} ≠ 0`. -/
def indecompEdge (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) : Prop :=
  i ≠ j ∧ ¬ (L.offMod i j ≤ decompSubmod L i j)

/-- `indecompEdge` has no self-loops. -/
theorem indecompEdge_irrefl (L : BlockGmaLayout m A K) (i : Fin (m + 2)) : ¬ indecompEdge L i i :=
  fun h => h.1 rfl

/-- `indecompEdge L i j` holds iff `i ≠ j` and `IndecompQuot L i j` is `Nontrivial`. -/
theorem indecompEdge_iff_nontrivial (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    indecompEdge L i j ↔ i ≠ j ∧ Nontrivial (IndecompQuot L i j) := by
  rw [indecompEdge, nontrivial_indecompQuot_iff]

/-- Under `IsMulClosed L`, `indecompEdge L i j` holds iff `i ≠ j` and
`decompSubmod L i j < L.offMod i j`. -/
theorem indecompEdge_iff_lt {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (i j : Fin (m + 2)) : indecompEdge L i j ↔ i ≠ j ∧ decompSubmod L i j < L.offMod i j := by
  rw [indecompEdge_iff_nontrivial, nontrivial_indecompQuot_iff_lt hMul]

end OrientedGraph

/-- Discrete valuation / polynomial-exponent GMA specification on `Fin (m + 2)` realizing
`A_{i,j} = (X ^ expMat i j)` inside `Polynomial F`. -/
structure ValuationGmaTable (m : ℕ) where
  /-- The block multiplicity tuple `(d_0, …, d_{m+1})`. -/
  blockRank : Fin (m + 2) → ℕ
  /-- The `(m + 2) × (m + 2)` matrix of valuation exponents `e_{i,j} ∈ ℕ`. -/
  expMat : Fin (m + 2) → Fin (m + 2) → ℕ

section ValuationGma
variable {m : ℕ}

/-- Extensionality for `ValuationGmaTable`. -/
@[scoped ext]
theorem ValuationGmaTable.ext {T₁ T₂ : ValuationGmaTable m}
    (hRank : T₁.blockRank = T₂.blockRank) (hExp : T₁.expMat = T₂.expMat) : T₁ = T₂ := by
  cases T₁
  cases T₂
  congr

/-- Diagonal vanishing `expMat i i = 0` for all `i : Fin (m + 2)`. -/
def IsExpDiagZero (T : ValuationGmaTable m) : Prop :=
  ∀ i : Fin (m + 2), T.expMat i i = 0

/-- Subadditive triangle inequality `expMat i j ≤ expMat i l + expMat l j`. -/
def IsExpTriangle (T : ValuationGmaTable m) : Prop :=
  ∀ i l j : Fin (m + 2), T.expMat i j ≤ T.expMat i l + T.expMat l j

/-- Strict positivity `1 ≤ expMat i j` on all off-diagonal pairs `i ≠ j`. -/
def IsExpPosOffDiag (T : ValuationGmaTable m) : Prop :=
  ∀ i j : Fin (m + 2), i ≠ j → 1 ≤ T.expMat i j

/-- Positive `2`-cycle valuation `1 ≤ expMat i l + expMat l i` for `i ≠ l`. -/
def IsExpPosLoop (T : ValuationGmaTable m) : Prop :=
  ∀ i l : Fin (m + 2), i ≠ l → 1 ≤ T.expMat i l + T.expMat l i

/-- Positive off-diagonal exponents imply positive `2`-cycle valuations. -/
theorem isExpPosLoop_of_posOffDiag {T : ValuationGmaTable m} (hPos : IsExpPosOffDiag T) :
    IsExpPosLoop T := fun i l hil => Nat.le_add_right_of_le (hPos i l hil)

/-- Concrete polynomial-ideal GMA layout over `Polynomial F` attached to `T : ValuationGmaTable m`,
with `(i, j)` fractional submodule `Ideal.span {Polynomial.X ^ T.expMat i j}`. -/
noncomputable def toPolyLayout (F : Type*) [CommRing F] (T : ValuationGmaTable m) :
    BlockGmaLayout m (Polynomial F) (Polynomial F) where
  blockRank := T.blockRank
  offMod i j := Ideal.span {Polynomial.X ^ T.expMat i j}

/-- `IsExpTriangle T` implies GMA multiplication closure of `toPolyLayout F T`. -/
theorem isMulClosed_toLayout (F : Type*) [CommRing F] {T : ValuationGmaTable m}
    (hTri : IsExpTriangle T) : IsMulClosed (toPolyLayout F T) := by
  rw [isMulClosed_iff_mul_le]
  intro i l j
  change Ideal.span {Polynomial.X ^ T.expMat i l} * Ideal.span {Polynomial.X ^ T.expMat l j} ≤
    Ideal.span {Polynomial.X ^ T.expMat i j}
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow Polynomial.X (hTri i l j)

/-- Zero diagonal exponents `IsExpDiagZero T` imply diagonal unitality of `toPolyLayout F T`. -/
theorem isDiagUnital_toLayout (F : Type*) [CommRing F] {T : ValuationGmaTable m}
    (hDiag : IsExpDiagZero T) : IsDiagUnital (toPolyLayout F T) := by
  intro i
  change (1 : Polynomial F) ∈ Ideal.span {Polynomial.X ^ T.expMat i i}
  rw [hDiag i, pow_zero, Ideal.mem_span_singleton]

/-- Over a field `F`, every polynomial-exponent layout `toPolyLayout F T` is generically
irreducible. -/
theorem isGenIrred_toLayout (F : Type*) [Field F] (T : ValuationGmaTable m) :
    IsGenIrred (toPolyLayout F T) := by
  intro i j hBot
  have hMem : (Polynomial.X : Polynomial F) ^ T.expMat i j ∈ (toPolyLayout F T).offMod i j :=
    Ideal.subset_span rfl
  rw [hBot, Submodule.mem_bot] at hMem
  exact pow_ne_zero (T.expMat i j) Polynomial.X_ne_zero hMem

private theorem x_pow_not_dvd_of_lt {F : Type*} [Field F] {a b : ℕ} (hab : a < b) :
    ¬ ((Polynomial.X : Polynomial F) ^ b ∣ Polynomial.X ^ a) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro hCoeff
  have hZero := hCoeff a hab
  simp only [Polynomial.coeff_X_pow, ↓reduceIte] at hZero
  exact one_ne_zero hZero

/-- Algebraic characterization of `indecompEdge` over `Polynomial F`: for `i ≠ j` under
`IsExpTriangle T`, `indecompEdge (toPolyLayout F T) i j` holds iff `expMat` is strictly
subadditive. -/
theorem indecompEdge_toLayout_iff (F : Type*) [Field F] {T : ValuationGmaTable m}
    (hTri : IsExpTriangle T) {i j : Fin (m + 2)} (hij : i ≠ j) :
    indecompEdge (toPolyLayout F T) i j ↔
      ∀ l : Fin (m + 2), l ≠ i → l ≠ j → T.expMat i j < T.expMat i l + T.expMat l j := by
  rw [indecompEdge]
  refine ⟨fun ⟨_, hNotLe⟩ l hli hlj => ?_, fun hStrict => ⟨hij, fun hLe => ?_⟩⟩
  · have hLe := hTri i l j
    by_contra hNotLt
    have hEq : T.expMat i l + T.expMat l j = T.expMat i j := by omega
    have hProd : (toPolyLayout F T).offMod i j ≤
        (toPolyLayout F T).offMod i l * (toPolyLayout F T).offMod l j := by
      change Ideal.span {Polynomial.X ^ T.expMat i j} ≤
        Ideal.span {Polynomial.X ^ T.expMat i l} * Ideal.span {Polynomial.X ^ T.expMat l j}
      rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, hEq]
    exact hNotLe (le_trans hProd (mul_le_decompSubmod (toPolyLayout F T) hli hlj))
  · have hDecompLe : decompSubmod (toPolyLayout F T) i j ≤
        Ideal.span {(Polynomial.X : Polynomial F) ^ (T.expMat i j + 1)} := by
      rw [decompSubmod, Finset.sup_le_iff]
      intro l hl
      rcases mem_interBlocks_iff.mp hl with ⟨hli, hlj⟩
      change Ideal.span {Polynomial.X ^ T.expMat i l} * Ideal.span {Polynomial.X ^ T.expMat l j} ≤
        Ideal.span {Polynomial.X ^ (T.expMat i j + 1)}
      rw [Ideal.span_singleton_mul_span_singleton, ← pow_add,
        Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow Polynomial.X (hStrict l hli hlj)
    exact x_pow_not_dvd_of_lt (Nat.lt_succ_self (T.expMat i j))
      (Ideal.mem_span_singleton.mp (hDecompLe (hLe (Ideal.subset_span rfl))))

end ValuationGma

/-! ### 4. Directed path factorization (Lemma 1.5.4) and strong connectivity (Theorem 1.5.5) -/

section PathFactorization
variable {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

private theorem submod_mul_mono_left {M₁ M₂ N : Submodule A K} (h : M₁ ≤ M₂) :
    M₁ * N ≤ M₂ * N :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h hx) hy

private theorem submod_mul_mono_right {M N₁ N₂ : Submodule A K} (h : N₁ ≤ N₂) :
    M * N₁ ≤ M * N₂ :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (h hy)

/-- Product of off-diagonal fractional `A`-submodules along a walk `i → mid → j`. -/
def walkProdSubmod (L : BlockGmaLayout m A K) :
    Fin (m + 2) → List (Fin (m + 2)) → Fin (m + 2) → Submodule A K
  | i, [], j => L.offMod i j
  | i, v :: vs, j => L.offMod i v * walkProdSubmod L v vs j

/-- Predicate asserting that every step along `i → mid → j` is an `indecompEdge`. -/
def IsIndecompWalk (L : BlockGmaLayout m A K) :
    Fin (m + 2) → List (Fin (m + 2)) → Fin (m + 2) → Prop
  | i, [], j => indecompEdge L i j
  | i, v :: vs, j => indecompEdge L i v ∧ IsIndecompWalk L v vs j

/-- `A`-submodule of `K` generated by products along directed `IsIndecompWalk` paths from `i` to
`j` with at most `m` intermediate vertices (edge length `≤ m + 1`). -/
def indecompPathSubmod (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) : Submodule A K :=
  Submodule.span A {z : K | ∃ mid : List (Fin (m + 2)),
    mid.length ≤ m ∧ IsIndecompWalk L i mid j ∧ z ∈ walkProdSubmod L i mid j}

/-- Residually multiplicity-free trace condition `A_{i,l} · A_{l,i} ⊆ algebraMap(𝔪)` for `i ≠ l`
(Bellaïche–Chenevier 2009, §1.5.1). -/
def IsTraceInIdeal (L : BlockGmaLayout m A K) (𝔪 : Ideal A) : Prop :=
  ∀ i l : Fin (m + 2), i ≠ l →
    ∀ x ∈ L.offMod i l, ∀ y ∈ L.offMod l i, ∃ a ∈ 𝔪, algebraMap A K a = x * y

/-- Strong connectivity of the oriented reducibility graph `G(R)` on `Fin (m + 2)`. -/
def IsStronglyConn (L : BlockGmaLayout m A K) : Prop :=
  ∀ i j : Fin (m + 2), i ≠ j → Relation.TransGen (indecompEdge L) i j

/-- Any `IsIndecompWalk` witnesses `Relation.TransGen (indecompEdge L) i j`. -/
theorem transGen_of_isIndecompWalk {L : BlockGmaLayout m A K} {i j : Fin (m + 2)}
    {mid : List (Fin (m + 2))} (hWalk : IsIndecompWalk L i mid j) :
    Relation.TransGen (indecompEdge L) i j := by
  induction mid generalizing i with
  | nil => exact Relation.TransGen.single hWalk
  | cons _ _ ih => exact Relation.TransGen.head hWalk.1 (ih hWalk.2)

/-- Conversely, `Relation.TransGen (indecompEdge L) i j` yields a finite `IsIndecompWalk`. -/
theorem exists_isIndecompWalk_of_transGen {L : BlockGmaLayout m A K} {i j : Fin (m + 2)}
    (hPath : Relation.TransGen (indecompEdge L) i j) :
    ∃ mid : List (Fin (m + 2)), IsIndecompWalk L i mid j := by
  induction hPath with
  | single hEdge => exact ⟨[], hEdge⟩
  | tail _ hLast ih =>
    rcases ih with ⟨mid, hMid⟩
    have hApp : ∀ (a b c : Fin (m + 2)) (ms : List (Fin (m + 2))),
        IsIndecompWalk L a ms b → indecompEdge L b c → IsIndecompWalk L a (ms ++ [b]) c := by
      intro a b c ms h1 h2
      induction ms generalizing a with
      | nil => exact ⟨h1, h2⟩
      | cons w _ ihw => exact ⟨h1.1, ihw w h1.2⟩
    exact ⟨mid ++ [_], hApp i _ _ mid hMid hLast⟩

/-- Splitting formula for `walkProdSubmod` across list concatenation `mid₁ ++ u :: mid₂`. -/
theorem walkProdSubmod_append (L : BlockGmaLayout m A K) (i : Fin (m + 2))
    (mid₁ : List (Fin (m + 2))) (u : Fin (m + 2)) (mid₂ : List (Fin (m + 2))) (j : Fin (m + 2)) :
    walkProdSubmod L i (mid₁ ++ u :: mid₂) j =
      walkProdSubmod L i mid₁ u * walkProdSubmod L u mid₂ j := by
  induction mid₁ generalizing i with
  | nil => rfl
  | cons w _ ih => simp only [List.cons_append, walkProdSubmod, ih w, mul_assoc]

/-- Under `IsMulClosed L`, every walk product from `i` to `j` lies inside `L.offMod i j`. -/
theorem walkProdSubmod_le_offMod {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (i : Fin (m + 2)) (mid : List (Fin (m + 2))) (j : Fin (m + 2)) :
    walkProdSubmod L i mid j ≤ L.offMod i j := by
  induction mid generalizing i with
  | nil => exact le_rfl
  | cons v _ ih =>
    exact le_trans (submod_mul_mono_right (ih v)) ((isMulClosed_iff_mul_le L).mp hMul i v j)

/-- Under `IsMulClosed L`, `indecompPathSubmod L i j` is contained in `L.offMod i j`. -/
theorem indecompPathSubmod_le_offMod {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    (i j : Fin (m + 2)) : indecompPathSubmod L i j ≤ L.offMod i j :=
  Submodule.span_le.mpr fun _ ⟨mid, _, _, hz⟩ => walkProdSubmod_le_offMod hMul i mid j hz

/-- Any bounded `IsIndecompWalk` contributes its walk product to `indecompPathSubmod L i j`. -/
theorem walkProdSubmod_le_indecompPathSubmod {L : BlockGmaLayout m A K}
    {i j : Fin (m + 2)} {mid : List (Fin (m + 2))}
    (hLen : mid.length ≤ m) (hWalk : IsIndecompWalk L i mid j) :
    walkProdSubmod L i mid j ≤ indecompPathSubmod L i j :=
  fun _ hz => Submodule.subset_span ⟨mid, hLen, hWalk, hz⟩

private def chainStepsNe {m : ℕ} : Fin (m + 2) → List (Fin (m + 2)) → Fin (m + 2) → Prop
  | i, [], j => i ≠ j
  | i, v :: vs, j => i ≠ v ∧ chainStepsNe v vs j

private theorem chainStepsNe_of_nodup {i j : Fin (m + 2)} {mid : List (Fin (m + 2))}
    (hNodup : (i :: (mid ++ [j])).Nodup) : chainStepsNe i mid j := by
  induction mid generalizing i with
  | nil =>
    rw [List.nil_append, List.nodup_cons] at hNodup
    exact fun hEq => hNodup.1 (by simp [hEq])
  | cons _ _ ih =>
    rw [List.cons_append, List.nodup_cons] at hNodup
    exact ⟨fun hEq => hNodup.1 (by simp [hEq]), ih hNodup.2⟩

private theorem chainStepsNe_split {i u j : Fin (m + 2)} {mid₁ mid₂ : List (Fin (m + 2))}
    (h : chainStepsNe i (mid₁ ++ u :: mid₂) j) :
    chainStepsNe i mid₁ u ∧ chainStepsNe u mid₂ j := by
  induction mid₁ generalizing i with
  | nil => exact ⟨h.1, h.2⟩
  | cons _ _ ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

private theorem exists_dup_split {α : Type*} :
    ∀ ls : List α, ¬ ls.Nodup →
      ∃ (pre loop suf : List α) (u : α), ls = pre ++ u :: (loop ++ u :: suf)
  | [], h => absurd List.nodup_nil h
  | v :: vs, h => by
    by_cases hv : v ∈ vs
    · obtain ⟨loop, suf, rfl⟩ := List.append_of_mem hv
      exact ⟨[], loop, suf, v, rfl⟩
    · obtain ⟨pre, loop, suf, u, rfl⟩ :=
        exists_dup_split vs (fun hVs => h (List.nodup_cons.mpr ⟨hv, hVs⟩))
      exact ⟨v :: pre, loop, suf, u, rfl⟩

private theorem loop_walkProd_le_smul {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪)
    {u i j : Fin (m + 2)} {loop : List (Fin (m + 2))} (hStep : chainStepsNe u loop u) :
    walkProdSubmod L u loop u * L.offMod i j ≤ 𝔪 • L.offMod i j := by
  cases loop with
  | nil => exact absurd rfl hStep
  | cons w ws =>
    have hLoopLe := submod_mul_mono_right (M := L.offMod u w) (walkProdSubmod_le_offMod hMul w ws u)
    refine le_trans (submod_mul_mono_left hLoopLe) (Submodule.mul_le.mpr fun xy hxy z hz => ?_)
    have hSub : L.offMod u w * L.offMod w u ≤
        Submodule.span A {t : K | ∃ a ∈ 𝔪, algebraMap A K a = t} :=
      Submodule.mul_le.mpr fun x hx y hy => Submodule.subset_span (hTr u w hStep.1 x hx y hy)
    refine Submodule.span_induction (p := fun t _ => t * z ∈ 𝔪 • L.offMod i j)
      ?_ ?_ ?_ ?_ (hSub hxy)
    · rintro _ ⟨a, ha, rfl⟩
      simpa only [Algebra.smul_def] using Submodule.smul_mem_smul ha hz
    · simpa only [zero_mul] using (𝔪 • L.offMod i j).zero_mem
    · intro s₁ s₂ _ _ hs₁ hs₂
      simpa only [add_mul] using (𝔪 • L.offMod i j).add_mem hs₁ hs₂
    · intro a s _ hs
      simpa only [Algebra.smul_mul_assoc] using (𝔪 • L.offMod i j).smul_mem a hs

private theorem walkProdSubmod_le_smul_of_not_nodup {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪) {i j : Fin (m + 2)}
    {mid : List (Fin (m + 2))} (hij : i ≠ j) (hStep : chainStepsNe i mid j)
    (hNotNodup : ¬ (i :: (mid ++ [j])).Nodup) : walkProdSubmod L i mid j ≤ 𝔪 • L.offMod i j := by
  by_cases hiMem : i ∈ mid
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hiMem
    rw [walkProdSubmod_append L i s i t j]
    exact le_trans (submod_mul_mono_right (walkProdSubmod_le_offMod hMul i t j))
      (loop_walkProd_le_smul hMul hTr (chainStepsNe_split hStep).1)
  · by_cases hjMem : j ∈ mid
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hjMem
      rw [walkProdSubmod_append L i s j t j, mul_comm]
      exact le_trans (submod_mul_mono_right (walkProdSubmod_le_offMod hMul i s j))
        (loop_walkProd_le_smul hMul hTr (chainStepsNe_split hStep).2)
    · have hMidNotNodup : ¬ mid.Nodup := fun hMidNodup => hNotNodup <| List.nodup_cons.mpr
        ⟨fun h => (List.mem_append.mp h).elim hiMem (fun hj => hij (List.mem_singleton.mp hj)),
          List.nodup_append.mpr ⟨hMidNodup, List.nodup_singleton j, fun _ hx _ hy hxy => by
            rw [hxy, List.mem_singleton.mp hy] at hx
            exact hjMem hx⟩⟩
      obtain ⟨pre, loop, suf, u, rfl⟩ := exists_dup_split mid hMidNotNodup
      have hSplit₂ := chainStepsNe_split (chainStepsNe_split hStep).2
      rw [walkProdSubmod_append L i pre u (loop ++ u :: suf) j,
        walkProdSubmod_append L u loop u suf j, mul_left_comm (walkProdSubmod L i pre u),
        ← walkProdSubmod_append L i pre u suf j]
      exact le_trans (submod_mul_mono_right (walkProdSubmod_le_offMod hMul i (pre ++ u :: suf) j))
        (loop_walkProd_le_smul hMul hTr hSplit₂.1)

private theorem sup_mul_le_sup {ι : Type*} (s : Finset ι) (f : ι → Submodule A K)
    (P : Submodule A K) : s.sup f * P ≤ s.sup (fun l => f l * P) := by
  refine Finset.sup_induction (p := fun M => M * P ≤ s.sup fun l => f l * P) ?_ ?_ ?_
  · rw [Submodule.bot_mul]
    exact bot_le
  · intro M₁ h₁ M₂ h₂
    rw [Submodule.sup_mul]
    exact sup_le h₁ h₂
  · exact fun l hl => Finset.le_sup (f := fun t => f t * P) hl

private theorem mul_sup_le_sup {ι : Type*} (P : Submodule A K) (s : Finset ι)
    (f : ι → Submodule A K) : P * s.sup f ≤ s.sup (fun l => P * f l) := by
  rw [mul_comm]
  refine le_trans (sup_mul_le_sup s f P) (Finset.sup_le_iff.mpr fun l hl => ?_)
  rw [mul_comm]
  exact Finset.le_sup (f := fun t => P * f t) hl

private theorem walkProdSubmod_le_sup_bypass {L : BlockGmaLayout m A K}
    {i j : Fin (m + 2)} {mid : List (Fin (m + 2))}
    (hStep : chainStepsNe i mid j) (hNotWalk : ¬ IsIndecompWalk L i mid j) :
    ∃ (u v : Fin (m + 2)) (ins : Fin (m + 2) → List (Fin (m + 2))),
      walkProdSubmod L i mid j ≤
        (interBlocks m u v).sup (fun l => walkProdSubmod L i (ins l) j) ∧
      ∀ l ∈ interBlocks m u v,
        (ins l).length = mid.length + 1 ∧ chainStepsNe i (ins l) j ∧
        (∀ x ∈ ins l, x = l ∨ x ∈ mid) := by
  induction mid generalizing i with
  | nil =>
    have hLe : L.offMod i j ≤ decompSubmod L i j := by
      by_contra hNotLe
      exact hNotWalk ⟨hStep, hNotLe⟩
    refine ⟨i, j, fun l => [l], by simpa only [walkProdSubmod, decompSubmod] using hLe, ?_⟩
    intro l hl
    rcases mem_interBlocks_iff.mp hl with ⟨hli, hlj⟩
    exact ⟨rfl, ⟨hli.symm, hlj⟩, fun _ hx => Or.inl (List.mem_singleton.mp hx)⟩
  | cons w ws ih =>
    by_cases hEdge : indecompEdge L i w
    · obtain ⟨u, v, ins', hLe', hProp'⟩ := ih hStep.2 (fun hRest => hNotWalk ⟨hEdge, hRest⟩)
      refine ⟨u, v, fun l => w :: ins' l, ?_, ?_⟩
      · exact le_trans (submod_mul_mono_right hLe')
          (mul_sup_le_sup (L.offMod i w) (interBlocks m u v)
            (fun l => walkProdSubmod L w (ins' l) j))
      · intro l hl
        obtain ⟨hLen', hStep', hMem'⟩ := hProp' l hl
        refine ⟨by simp [hLen'], ⟨hStep.1, hStep'⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · exact (hMem' x hx').imp id (List.mem_cons_of_mem w)
    · have hLe : L.offMod i w ≤ decompSubmod L i w := by
        by_contra hNotLe
        exact hEdge ⟨hStep.1, hNotLe⟩
      refine ⟨i, w, fun l => l :: w :: ws, ?_, ?_⟩
      · refine le_trans (submod_mul_mono_left hLe) ?_
        rw [decompSubmod]
        refine le_trans (sup_mul_le_sup (interBlocks m i w)
          (fun l => L.offMod i l * L.offMod l w) (walkProdSubmod L w ws j))
          (Finset.sup_le_iff.mpr fun l hl => ?_)
        rw [mul_assoc]
        exact Finset.le_sup
          (f := fun t => L.offMod i t * (L.offMod t w * walkProdSubmod L w ws j)) hl
      · intro l hl
        rcases mem_interBlocks_iff.mp hl with ⟨hli, hlw⟩
        exact ⟨rfl, ⟨hli.symm, hlw, hStep.2⟩, fun _ hx => List.mem_cons.mp hx⟩

private theorem nodup_mid_length_le {i j : Fin (m + 2)} {mid : List (Fin (m + 2))}
    (hNodup : (i :: (mid ++ [j])).Nodup) : mid.length ≤ m := by
  have hLen := hNodup.length_le_card
  simp only [Fintype.card_fin, List.length_cons, List.length_append] at hLen
  omega

private theorem walkProdSubmod_le_smul_sup_path {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪) {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∀ (fuel : ℕ) (mid : List (Fin (m + 2))), (i :: (mid ++ [j])).Nodup → m ≤ mid.length + fuel →
      walkProdSubmod L i mid j ≤ 𝔪 • L.offMod i j ⊔ indecompPathSubmod L i j
  | fuel, mid, hNodup, hFuel => by
    by_cases hWalk : IsIndecompWalk L i mid j
    · exact le_trans (walkProdSubmod_le_indecompPathSubmod (nodup_mid_length_le hNodup) hWalk)
        le_sup_right
    · obtain ⟨u, v, ins, hBypass, hProps⟩ :=
        walkProdSubmod_le_sup_bypass (chainStepsNe_of_nodup hNodup) hWalk
      refine le_trans hBypass (Finset.sup_le_iff.mpr fun l hl => ?_)
      obtain ⟨hLenIns, hStepIns, _⟩ := hProps l hl
      by_cases hNodupIns : (i :: (ins l ++ [j])).Nodup
      · cases fuel with
        | zero =>
          have hB := nodup_mid_length_le hNodupIns
          omega
        | succ k =>
          exact walkProdSubmod_le_smul_sup_path hMul hTr hij k (ins l) hNodupIns (by omega)
      · exact le_trans (walkProdSubmod_le_smul_of_not_nodup hMul hTr hij hStepIns hNodupIns)
          le_sup_left

/-- **Bellaïche–Chenevier Lemma 1.5.4 (Ideal-Filtered Directed Path Factorization)**:
for any multiplication-closed layout `L` satisfying `IsTraceInIdeal L 𝔪` and any `i ≠ j`,
`L.offMod i j = (𝔪 • L.offMod i j) ⊔ indecompPathSubmod L i j`. -/
theorem offMod_eq_smul_sup_indecompPathSubmod {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪) {i j : Fin (m + 2)} (hij : i ≠ j) :
    L.offMod i j = 𝔪 • L.offMod i j ⊔ indecompPathSubmod L i j :=
  le_antisymm (walkProdSubmod_le_smul_sup_path hMul hTr hij m [] (by simp [hij]) (by omega))
    (sup_le (Submodule.smul_le.mpr fun a _ _ hx => (L.offMod i j).smul_mem a hx)
      (indecompPathSubmod_le_offMod hMul i j))

/-- **Bellaïche–Chenevier Lemma 1.5.4 over a Local Ring**:
when `A` is local, `IsMulClosed L`, `IsTraceInIdeal L (maximalIdeal A)`, and `(L.offMod i j).FG`
hold, Nakayama reduction yields `L.offMod i j = indecompPathSubmod L i j`. -/
theorem offMod_eq_indecompPathSubmod_of_isLocalRing [IsLocalRing A] {L : BlockGmaLayout m A K}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L (IsLocalRing.maximalIdeal A))
    {i j : Fin (m + 2)} (hij : i ≠ j) (hFG : (L.offMod i j).FG) :
    L.offMod i j = indecompPathSubmod L i j := by
  refine le_antisymm ?_ (indecompPathSubmod_le_offMod hMul i j)
  refine Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal A) hFG ?_ ?_
  · rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  · rw [sup_comm, ← offMod_eq_smul_sup_indecompPathSubmod hMul hTr hij]

/-- Existence of a bounded directed `IsIndecompWalk` (edge length `≤ m + 1`) between any `i ≠ j`
whenever `L.offMod i j` is not absorbed by `𝔪 • L.offMod i j`. -/
theorem exists_isIndecompWalk_of_not_le_smul {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪)
    {i j : Fin (m + 2)} (hij : i ≠ j) (hNotSmul : ¬ (L.offMod i j ≤ 𝔪 • L.offMod i j)) :
    ∃ mid : List (Fin (m + 2)), mid.length ≤ m ∧ IsIndecompWalk L i mid j := by
  by_contra hNoWalk
  have hPathBot : indecompPathSubmod L i j = ⊥ := by
    rw [indecompPathSubmod, eq_bot_iff, Submodule.span_le]
    exact fun _ ⟨mid, hLen, hWalk, _⟩ => absurd ⟨mid, hLen, hWalk⟩ hNoWalk
  have hDecomp := offMod_eq_smul_sup_indecompPathSubmod hMul hTr hij
  rw [hPathBot, sup_bot_eq] at hDecomp
  exact hNotSmul hDecomp.le

/-- **Bellaïche–Chenevier Theorem 1.5.5 (Strong Connectivity under Non-Self-Absorption)**:
whenever `IsMulClosed L`, `IsTraceInIdeal L 𝔪`, and no off-diagonal submodule satisfies
`L.offMod i j ≤ 𝔪 • L.offMod i j`, the reducibility graph `G(R)` is strongly connected. -/
theorem isStronglyConn_of_not_le_smul {L : BlockGmaLayout m A K} {𝔪 : Ideal A}
    (hMul : IsMulClosed L) (hTr : IsTraceInIdeal L 𝔪)
    (hNotSmul : ∀ i j : Fin (m + 2), i ≠ j → ¬ (L.offMod i j ≤ 𝔪 • L.offMod i j)) :
    IsStronglyConn L := fun i j hij => by
  obtain ⟨_, _, hWalk⟩ := exists_isIndecompWalk_of_not_le_smul hMul hTr hij (hNotSmul i j hij)
  exact transGen_of_isIndecompWalk hWalk

/-- **Bellaïche–Chenevier Theorem 1.5.5 over a Local Ring**:
if `A` is local, `IsMulClosed L`, `IsGenIrred L`, `IsTraceInIdeal L (maximalIdeal A)`, and every
`L.offMod i j` is finitely generated, then `IsStronglyConn L` holds. -/
theorem isStronglyConn_of_isLocalRing [IsLocalRing A] {L : BlockGmaLayout m A K}
    (hMul : IsMulClosed L) (hGen : IsGenIrred L)
    (hTr : IsTraceInIdeal L (IsLocalRing.maximalIdeal A))
    (hFG : ∀ i j : Fin (m + 2), (L.offMod i j).FG) : IsStronglyConn L := by
  refine isStronglyConn_of_not_le_smul hMul hTr fun i j _ hLe => ?_
  have hJac : IsLocalRing.maximalIdeal A ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  exact hGen i j (Submodule.eq_bot_of_le_smul_of_le_jacobson
    (IsLocalRing.maximalIdeal A) (L.offMod i j) (hFG i j) hLe hJac)

end PathFactorization

section ValuationConnectivity
variable {m : ℕ}

/-- Total valuation exponent sum along a walk `i → mid → j` in `ValuationGmaTable m`. -/
def walkExpSum (T : ValuationGmaTable m) : Fin (m + 2) → List (Fin (m + 2)) → Fin (m + 2) → ℕ
  | i, [], j => T.expMat i j
  | i, v :: vs, j => T.expMat i v + walkExpSum T v vs j

/-- For `toPolyLayout F T`, `walkProdSubmod` equals `Ideal.span {X ^ walkExpSum T i mid j}`. -/
theorem walkProdSubmod_toLayout_eq (F : Type*) [CommRing F] (T : ValuationGmaTable m)
    (i : Fin (m + 2)) (mid : List (Fin (m + 2))) (j : Fin (m + 2)) :
    walkProdSubmod (toPolyLayout F T) i mid j =
      Ideal.span {(Polynomial.X : Polynomial F) ^ walkExpSum T i mid j} := by
  induction mid generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [walkProdSubmod, walkExpSum, ih v]
    change Ideal.span {Polynomial.X ^ T.expMat i v} *
      Ideal.span {Polynomial.X ^ walkExpSum T v vs j} = _
    rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]

/-- Under `IsExpTriangle T`, every walk exponent sum is at least `T.expMat i j`. -/
theorem expMat_le_walkExpSum {T : ValuationGmaTable m} (hTri : IsExpTriangle T)
    (i : Fin (m + 2)) (mid : List (Fin (m + 2))) (j : Fin (m + 2)) :
    T.expMat i j ≤ walkExpSum T i mid j := by
  induction mid generalizing i with
  | nil => exact le_rfl
  | cons v _ ih =>
    simp only [walkExpSum]
    have h1 := hTri i v j
    have h2 := ih v
    omega

/-- Positive `2`-cycle valuations `IsExpPosLoop T` imply `IsTraceInIdeal` wrt `Ideal.span {X}`. -/
theorem isTraceInIdeal_toLayout (F : Type*) [CommRing F] {T : ValuationGmaTable m}
    (hLoop : IsExpPosLoop T) :
    IsTraceInIdeal (toPolyLayout F T) (Ideal.span {(Polynomial.X : Polynomial F)}) := by
  intro i l hil x hx y hy
  have hSub : (toPolyLayout F T).offMod i l * (toPolyLayout F T).offMod l i ≤
      Ideal.span {(Polynomial.X : Polynomial F)} := by
    change Ideal.span {Polynomial.X ^ T.expMat i l} *
      Ideal.span {Polynomial.X ^ T.expMat l i} ≤ Ideal.span {Polynomial.X}
    rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, Ideal.span_singleton_le_span_singleton]
    simpa only [pow_one] using pow_dvd_pow Polynomial.X (hLoop i l hil)
  exact ⟨x * y, hSub (Submodule.mul_mem_mul hx hy), rfl⟩

private theorem smul_span_X_toLayout_le (F : Type*) [CommRing F] (T : ValuationGmaTable m)
    (i j : Fin (m + 2)) :
    Ideal.span {(Polynomial.X : Polynomial F)} • (toPolyLayout F T).offMod i j ≤
      Ideal.span {(Polynomial.X : Polynomial F) ^ (T.expMat i j + 1)} := by
  rw [Submodule.smul_le]
  intro a ha b hb
  change b ∈ Ideal.span {Polynomial.X ^ T.expMat i j} at hb
  rw [Ideal.mem_span_singleton] at ha hb ⊢
  rw [smul_eq_mul, pow_succ']
  exact mul_dvd_mul ha hb

private theorem not_offMod_toLayout_le_smul_X (F : Type*) [Field F] (T : ValuationGmaTable m)
    (i j : Fin (m + 2)) :
    ¬ ((toPolyLayout F T).offMod i j ≤
        Ideal.span {(Polynomial.X : Polynomial F)} • (toPolyLayout F T).offMod i j) := fun hLe => by
  have hMem := smul_span_X_toLayout_le F T i j (hLe (Ideal.subset_span rfl))
  rw [Ideal.mem_span_singleton] at hMem
  exact x_pow_not_dvd_of_lt (Nat.lt_succ_self (T.expMat i j)) hMem

/-- **Bellaïche–Chenevier Lemma 1.5.4 (Valuation-Graded Exact Path Factorization)**:
over `Polynomial F` (`F` a field), whenever `IsExpTriangle T` and `IsExpPosLoop T` hold,
`(toPolyLayout F T).offMod i j = indecompPathSubmod (toPolyLayout F T) i j` for every `i ≠ j`. -/
theorem offMod_toLayout_eq_indecompPathSubmod (F : Type*) [Field F] {T : ValuationGmaTable m}
    (hTri : IsExpTriangle T) (hLoop : IsExpPosLoop T) {i j : Fin (m + 2)} (hij : i ≠ j) :
    (toPolyLayout F T).offMod i j = indecompPathSubmod (toPolyLayout F T) i j := by
  have hMul := isMulClosed_toLayout F hTri
  refine le_antisymm ?_ (indecompPathSubmod_le_offMod hMul i j)
  by_contra hNotLe
  have hPathLe : indecompPathSubmod (toPolyLayout F T) i j ≤
      Ideal.span {(Polynomial.X : Polynomial F) ^ (T.expMat i j + 1)} := by
    rw [indecompPathSubmod, Submodule.span_le]
    rintro z ⟨mid, hLen, hWalk, hz⟩
    rw [walkProdSubmod_toLayout_eq] at hz
    have hGe := expMat_le_walkExpSum hTri i mid j
    have hGt : T.expMat i j + 1 ≤ walkExpSum T i mid j := by
      by_contra hNotGt
      have hEq : walkExpSum T i mid j = T.expMat i j := by omega
      have hEqMod : walkProdSubmod (toPolyLayout F T) i mid j = (toPolyLayout F T).offMod i j := by
        rw [walkProdSubmod_toLayout_eq, hEq]
        rfl
      exact hNotLe (hEqMod ▸ walkProdSubmod_le_indecompPathSubmod hLen hWalk)
    exact (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hGt)) hz
  have hFullLe : (toPolyLayout F T).offMod i j ≤
      Ideal.span {(Polynomial.X : Polynomial F) ^ (T.expMat i j + 1)} := by
    rw [offMod_eq_smul_sup_indecompPathSubmod hMul (isTraceInIdeal_toLayout F hLoop) hij]
    exact sup_le (smul_span_X_toLayout_le F T i j) hPathLe
  have hMem := hFullLe (Ideal.subset_span rfl)
  rw [Ideal.mem_span_singleton] at hMem
  exact x_pow_not_dvd_of_lt (Nat.lt_succ_self (T.expMat i j)) hMem

/-- **Bellaïche–Chenevier Theorem 1.5.5 (Valuation-Graded Strong Connectivity)**:
for any `T : ValuationGmaTable m` with `IsExpTriangle T` and `IsExpPosLoop T` over a field `F`,
`IsStronglyConn (toPolyLayout F T)` holds. -/
theorem isStronglyConn_toLayout (F : Type*) [Field F] {T : ValuationGmaTable m}
    (hTri : IsExpTriangle T) (hLoop : IsExpPosLoop T) : IsStronglyConn (toPolyLayout F T) :=
  isStronglyConn_of_not_le_smul (isMulClosed_toLayout F hTri)
    (isTraceInIdeal_toLayout F hLoop) fun i j _ => not_offMod_toLayout_le_smul_X F T i j

/-- Explicit bounded-length walk companion to `isStronglyConn_toLayout` (`mid.length ≤ m`). -/
theorem exists_isIndecompWalk_toLayout (F : Type*) [Field F] {T : ValuationGmaTable m}
    (hTri : IsExpTriangle T) (hLoop : IsExpPosLoop T) {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∃ mid : List (Fin (m + 2)), mid.length ≤ m ∧ IsIndecompWalk (toPolyLayout F T) i mid j :=
  exists_isIndecompWalk_of_not_le_smul (isMulClosed_toLayout F hTri)
    (isTraceInIdeal_toLayout F hLoop) hij (not_offMod_toLayout_le_smul_X F T i j)

end ValuationConnectivity

/-! ### 5. Bidirectional non-split 1-cocycles and dual-space Hom injection (Remark 1.5.6) -/

section BidirectionalCocycles
variable {m : ℕ} {F A K : Type*} [Field F] [CommRing A] [CommRing K]
  [Algebra F A] [Algebra A K] [Algebra F K] [IsScalarTower F A K]

private theorem exists_other_block (i : Fin (m + 2)) : ∃ j : Fin (m + 2), i ≠ j :=
  if hi : i = 0 then ⟨1, fun h => by simp [hi] at h⟩ else ⟨0, hi⟩

/-- **Bellaïche–Chenevier Remark 1.5.6(a) (Outgoing Non-Split Edge)**:
in any strongly connected GMA layout on `Fin (m + 2)`, every block `i` has out-degree `≥ 1`. -/
theorem exists_outgoing_indecompEdge {L : BlockGmaLayout m A K} (hConn : IsStronglyConn L)
    (i : Fin (m + 2)) : ∃ j : Fin (m + 2), indecompEdge L i j := by
  obtain ⟨t, hit⟩ := exists_other_block i
  rcases Relation.TransGen.head'_iff.mp (hConn i t hit) with ⟨j, hij, _⟩
  exact ⟨j, hij⟩

/-- **Bellaïche–Chenevier Remark 1.5.6(b) (Incoming Non-Split Edge)**:
in any strongly connected GMA layout on `Fin (m + 2)`, every block `i` has in-degree `≥ 1`. -/
theorem exists_incoming_indecompEdge {L : BlockGmaLayout m A K} (hConn : IsStronglyConn L)
    (i : Fin (m + 2)) : ∃ k : Fin (m + 2), indecompEdge L k i := by
  obtain ⟨s, his⟩ := exists_other_block i
  rcases Relation.TransGen.tail'_iff.mp (hConn s i his.symm) with ⟨k, _, hki⟩
  exact ⟨k, hki⟩

variable (F) in
/-- Canonical `F`-linear injection from `Module.Dual F (IndecompQuot L i j)` into `F`-linear forms
on `gmaMatSubmod L`, pulling back `φ` along `(i, j)` entry extraction and `indecompMkQ L i j`. -/
def cocycleFromDual (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Module.Dual F (IndecompQuot L i j) →ₗ[F] (gmaMatSubmod L →ₗ[F] F) :=
  LinearMap.dualMap
    { toFun := fun M => indecompMkQ L i j ⟨M.1 i j, M.2 i j⟩
      map_add' := fun M N => map_add (indecompMkQ L i j) ⟨M.1 i j, M.2 i j⟩ ⟨N.1 i j, N.2 i j⟩
      map_smul' := fun c M => by
        have hSmul : (⟨(c • M).1 i j, (c • M).2 i j⟩ : L.offMod i j) = c • ⟨M.1 i j, M.2 i j⟩ :=
          Subtype.ext (Matrix.smul_apply c M.1 i j)
        rw [hSmul]
        exact ((indecompMkQ L i j).restrictScalars F).map_smul c ⟨M.1 i j, M.2 i j⟩ }

/-- Evaluation formula for `cocycleFromDual` on a GMA matrix `M : gmaMatSubmod L`. -/
@[scoped simp]
theorem cocycleFromDual_apply (L : BlockGmaLayout m A K) (i j : Fin (m + 2))
    (φ : Module.Dual F (IndecompQuot L i j)) (M : gmaMatSubmod L) :
    cocycleFromDual F L i j φ M = φ (indecompMkQ L i j ⟨M.1 i j, M.2 i j⟩) := rfl

/-- `cocycleFromDual F L i j` is injective. -/
theorem cocycleFromDual_injective (L : BlockGmaLayout m A K) (i j : Fin (m + 2)) :
    Function.Injective (cocycleFromDual F L i j) := by
  intro φ ψ hEq
  ext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := indecompMkQ_surjective L i j q
  let E : gmaMatSubmod L := ⟨Matrix.single i j x, (single_mem_gmaMatSubmod_iff i j x).mpr hx⟩
  have hEval : cocycleFromDual F L i j φ E = cocycleFromDual F L i j ψ E := congrArg (· E) hEq
  have hEntry : (⟨E.1 i j, E.2 i j⟩ : L.offMod i j) = ⟨x, hx⟩ :=
    Subtype.ext (Matrix.single_apply_same i j x)
  simpa only [cocycleFromDual_apply, hEntry] using hEval

/-- Bimodule `1`-cocycle / derivation law in `IndecompQuot L i j`: for `i ≠ j` and any two GMA
matrices `M, N ∈ gmaMatSubmod L` (`IsMulClosed L`), all intermediate terms `l ≠ i, j` of
`(M * N) i j` vanish in `IndecompQuot L i j`, leaving `M i i * N i j + M i j * N j j`. -/
theorem indecompMkQ_mul_entry {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    {i j : Fin (m + 2)} (hij : i ≠ j) {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) K}
    (hM : M ∈ gmaMatSubmod L) (hN : N ∈ gmaMatSubmod L) :
    indecompMkQ L i j ⟨(M * N) i j, mul_mem_gmaMatSubmod hMul hM hN i j⟩ =
      indecompMkQ L i j
        ⟨M i i * N i j + M i j * N j j,
          (L.offMod i j).add_mem (hMul i i j _ (hM i i) _ (hN i j))
            (hMul i j j _ (hM i j) _ (hN j j))⟩ := by
  rw [← sub_eq_zero, ← map_sub, indecompMkQ_eq_zero_iff]
  change (M * N) i j - (M i i * N i j + M i j * N j j) ∈ decompSubmod L i j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hCancel :
      M i i * N i j + (M i j * N j j + ∑ l ∈ (Finset.univ.erase i).erase j, M i l * N l j) -
        (M i i * N i j + M i j * N j j) =
        ∑ l ∈ (Finset.univ.erase i).erase j, M i l * N l j := by ring
  rw [hCancel]
  exact (decompSubmod L i j).sum_mem fun l hl =>
    mul_mem_decompSubmod L (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      (Finset.mem_erase.mp hl).1 (hM i l) (hN l j)

/-- Every functional in the image of `cocycleFromDual F L i j` vanishes on products of intermediate
elementary GMA matrices `Matrix.single i l x * Matrix.single l j y` (`l ≠ i, j`). -/
theorem cocycleFromDual_inter_mul_eq_zero {L : BlockGmaLayout m A K} (hMul : IsMulClosed L)
    {i l j : Fin (m + 2)} (hli : l ≠ i) (hlj : l ≠ j)
    {x y : K} (hx : x ∈ L.offMod i l) (hy : y ∈ L.offMod l j)
    (φ : Module.Dual F (IndecompQuot L i j)) :
    cocycleFromDual F L i j φ
      ⟨Matrix.single i l x * Matrix.single l j y,
        mul_mem_gmaMatSubmod hMul ((single_mem_gmaMatSubmod_iff i l x).mpr hx)
          ((single_mem_gmaMatSubmod_iff l j y).mpr hy)⟩ = 0 := by
  rw [cocycleFromDual_apply]
  have hZero : indecompMkQ L i j
      ⟨(Matrix.single i l x * Matrix.single l j y) i j,
        mul_mem_gmaMatSubmod hMul ((single_mem_gmaMatSubmod_iff i l x).mpr hx)
          ((single_mem_gmaMatSubmod_iff l j y).mpr hy) i j⟩ = 0 := by
    rw [indecompMkQ_eq_zero_iff]
    change (Matrix.single i l x * Matrix.single l j y) i j ∈ decompSubmod L i j
    rw [Matrix.single_mul_single_same, Matrix.single_apply_same]
    exact mul_mem_decompSubmod L hli hlj hx hy
  rw [hZero, map_zero]

/-- Over a field `F`, `indecompEdge L i j` makes `Module.Dual F (IndecompQuot L i j)`
nontrivial. -/
theorem nontrivial_dual_of_indecompEdge {L : BlockGmaLayout m A K} {i j : Fin (m + 2)}
    (hEdge : indecompEdge L i j) : Nontrivial (Module.Dual F (IndecompQuot L i j)) := by
  rw [← not_subsingleton_iff_nontrivial, Module.subsingleton_dual_iff,
    not_subsingleton_iff_nontrivial]
  exact ((indecompEdge_iff_nontrivial L i j).mp hEdge).2

/-- **Bellaïche–Chenevier Remark 1.5.6 (Outgoing Non-Zero GMA `1`-Cocycle)**:
under `IsStronglyConn L`, every block `i` admits `j ≠ i` and a nonzero image under
`cocycleFromDual F L i j`. -/
theorem exists_outgoing_cocycleFromDual {L : BlockGmaLayout m A K} (hConn : IsStronglyConn L)
    (i : Fin (m + 2)) :
    ∃ j : Fin (m + 2), i ≠ j ∧
      ∃ φ : Module.Dual F (IndecompQuot L i j), cocycleFromDual F L i j φ ≠ 0 := by
  obtain ⟨j, hEdge⟩ := exists_outgoing_indecompEdge hConn i
  obtain ⟨φ, hφ⟩ := @exists_ne _ (nontrivial_dual_of_indecompEdge (F := F) hEdge) 0
  exact ⟨j, hEdge.1, φ, fun hZero => hφ (cocycleFromDual_injective (F := F) L i j
    (by rw [hZero, map_zero]))⟩

/-- **Bellaïche–Chenevier Remark 1.5.6 (Incoming Non-Zero GMA `1`-Cocycle)**:
under `IsStronglyConn L`, every block `i` admits `k ≠ i` and a nonzero image under
`cocycleFromDual F L k i`. -/
theorem exists_incoming_cocycleFromDual {L : BlockGmaLayout m A K} (hConn : IsStronglyConn L)
    (i : Fin (m + 2)) :
    ∃ k : Fin (m + 2), k ≠ i ∧
      ∃ ψ : Module.Dual F (IndecompQuot L k i), cocycleFromDual F L k i ψ ≠ 0 := by
  obtain ⟨k, hEdge⟩ := exists_incoming_indecompEdge hConn i
  obtain ⟨ψ, hψ⟩ := @exists_ne _ (nontrivial_dual_of_indecompEdge (F := F) hEdge) 0
  exact ⟨k, hEdge.1, ψ, fun hZero => hψ (cocycleFromDual_injective (F := F) L k i
    (by rw [hZero, map_zero]))⟩

/-- Non-coboundary witness: for `i ≠ j` and `φ ≠ 0`, `cocycleFromDual F L i j φ` differs on an
elementary GMA matrix from every functional `δ` vanishing when the `(i, i)` and `(j, j)` entries
vanish. -/
theorem exists_noncoboundary_gmaMat (L : BlockGmaLayout m A K) {i j : Fin (m + 2)} (hij : i ≠ j)
    {φ : Module.Dual F (IndecompQuot L i j)} (hφ : φ ≠ 0)
    (δ : Matrix (Fin (m + 2)) (Fin (m + 2)) K → F)
    (hDiagZero : ∀ M : Matrix (Fin (m + 2)) (Fin (m + 2)) K, M i i = 0 → M j j = 0 → δ M = 0) :
    ∃ M : gmaMatSubmod L, cocycleFromDual F L i j φ M ≠ δ M.1 := by
  obtain ⟨q, hq⟩ := DFunLike.ne_iff.mp hφ
  obtain ⟨⟨x, hx⟩, rfl⟩ := indecompMkQ_surjective L i j q
  let E : gmaMatSubmod L := ⟨Matrix.single i j x, (single_mem_gmaMatSubmod_iff i j x).mpr hx⟩
  have hEntry : (⟨E.1 i j, E.2 i j⟩ : L.offMod i j) = ⟨x, hx⟩ :=
    Subtype.ext (Matrix.single_apply_same i j x)
  refine ⟨E, ?_⟩
  rw [cocycleFromDual_apply, hEntry, hDiagZero E.1 (Matrix.single_apply_of_col_ne i i hij.symm x)
    (Matrix.single_apply_of_row_ne hij j j x)]
  exact hq

end BidirectionalCocycles

/-! ### 6. Concrete closed ground realizations and sharpness counterexamples over `ℚ[X]` -/

/-- Ground Realization 1: directed `3`-cycle valuation GMA table on `Fin 3` (`m = 1`). -/
def threeCycleTable : ValuationGmaTable 1 where
  blockRank := ![1, 1, 1]
  expMat := ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]

/-- Concrete `3`-cycle GMA layout over `Polynomial ℚ` attached to `threeCycleTable`. -/
noncomputable def threeCycleLayout : BlockGmaLayout 1 (Polynomial ℚ) (Polynomial ℚ) :=
  toPolyLayout ℚ threeCycleTable

/-- Ground Realization 2: `4`-block diamond-with-return valuation GMA table on `Fin 4` (`m = 2`). -/
def fourDiamondTable : ValuationGmaTable 2 where
  blockRank := ![1, 2, 2, 1]
  expMat := ![![0, 1, 1, 2], ![2, 0, 3, 1], ![2, 3, 0, 1], ![1, 2, 2, 0]]

/-- Concrete `4`-block diamond GMA layout over `Polynomial ℚ` attached to `fourDiamondTable`. -/
noncomputable def fourDiamondLayout : BlockGmaLayout 2 (Polynomial ℚ) (Polynomial ℚ) :=
  toPolyLayout ℚ fourDiamondTable

/-- Sharpness Counterexample 1: block-upper-triangular `3`-block GMA layout over `Polynomial ℚ`
with `offMod 2 0 = ⊥` and `offMod 2 1 = ⊥` (violating generic irreducibility). -/
noncomputable def upperTriangLayout : BlockGmaLayout 1 (Polynomial ℚ) (Polynomial ℚ) where
  blockRank := ![1, 1, 1]
  offMod :=
    ![![Ideal.span {1}, Ideal.span {Polynomial.X}, Ideal.span {Polynomial.X ^ 2}],
      ![⊥, Ideal.span {1}, Ideal.span {Polynomial.X}],
      ![⊥, ⊥, Ideal.span {1}]]

/-- Sharpness Counterexample 2: degenerate zero-exponent table on `Fin 3` (`expMat = 0`). -/
def zeroExpTable : ValuationGmaTable 1 where
  blockRank := ![1, 1, 1]
  expMat := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Degenerate zero-exponent `3`-block GMA layout over `Polynomial ℚ` attached to `zeroExpTable`. -/
noncomputable def zeroExpLayout : BlockGmaLayout 1 (Polynomial ℚ) (Polynomial ℚ) :=
  toPolyLayout ℚ zeroExpTable

private theorem fin3_forall_iff {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem fin12_forall_iff {P : Fin (1 + 2) → Prop} :
    (∀ i : Fin (1 + 2), P i) ↔ P 0 ∧ P 1 ∧ P 2 := fin3_forall_iff

private theorem fin4_forall_iff {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem fin22_forall_iff {P : Fin (2 + 2) → Prop} :
    (∀ i : Fin (2 + 2), P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fin4_forall_iff

/-- Block rank readout on `threeCycleTable` at block `0`. -/
theorem blockRank_threeCycleTable_zero : threeCycleTable.blockRank 0 = 1 := rfl

/-- Exponent readout `expMat 0 1 = 1` on `threeCycleTable`. -/
theorem expMat_threeCycleTable_01 : threeCycleTable.expMat 0 1 = 1 := rfl

/-- Block rank readout on `threeCycleLayout` at block `0`. -/
theorem blockRank_threeCycleLayout_zero : threeCycleLayout.blockRank 0 = 1 := rfl

/-- Fractional ideal readout `offMod 0 1 = Ideal.span {X}` on `threeCycleLayout`. -/
theorem offMod_threeCycleLayout_01 :
    threeCycleLayout.offMod 0 1 = Ideal.span {(Polynomial.X : Polynomial ℚ)} := by
  simp [threeCycleLayout, toPolyLayout, threeCycleTable]

/-- `threeCycleTable` has zero diagonal exponents. -/
theorem isExpDiagZero_threeCycleTable : IsExpDiagZero threeCycleTable := by
  simp only [IsExpDiagZero, fin12_forall_iff, threeCycleTable]
  norm_num

/-- `threeCycleTable` satisfies the subadditive triangle inequality. -/
theorem isExpTriangle_threeCycleTable : IsExpTriangle threeCycleTable := by
  simp only [IsExpTriangle, fin12_forall_iff, threeCycleTable]
  norm_num

/-- `threeCycleTable` has strictly positive off-diagonal exponents. -/
theorem isExpPosOffDiag_threeCycleTable : IsExpPosOffDiag threeCycleTable := by
  simp only [IsExpPosOffDiag, fin12_forall_iff, threeCycleTable]
  norm_num

/-- `threeCycleTable` has positive `2`-cycle valuations. -/
theorem isExpPosLoop_threeCycleTable : IsExpPosLoop threeCycleTable :=
  isExpPosLoop_of_posOffDiag isExpPosOffDiag_threeCycleTable

/-- `threeCycleLayout` is closed under GMA multiplication. -/
theorem isMulClosed_threeCycleLayout : IsMulClosed threeCycleLayout :=
  isMulClosed_toLayout ℚ isExpTriangle_threeCycleTable

/-- `threeCycleLayout` is diagonally unital. -/
theorem isDiagUnital_threeCycleLayout : IsDiagUnital threeCycleLayout :=
  isDiagUnital_toLayout ℚ isExpDiagZero_threeCycleTable

/-- `threeCycleLayout` is generically irreducible over `Polynomial ℚ`. -/
theorem isGenIrred_threeCycleLayout : IsGenIrred threeCycleLayout :=
  isGenIrred_toLayout ℚ threeCycleTable

/-- `threeCycleLayout` satisfies `IsTraceInIdeal` wrt `Ideal.span {X}`. -/
theorem isTraceInIdeal_threeCycleLayout :
    IsTraceInIdeal threeCycleLayout (Ideal.span {(Polynomial.X : Polynomial ℚ)}) :=
  isTraceInIdeal_toLayout ℚ isExpPosLoop_threeCycleTable

/-- Elementary matrix witness in `gmaMatSubmod threeCycleLayout`. -/
theorem single_mem_gmaMatSubmod_threeCycle :
    Matrix.single (0 : Fin 3) (1 : Fin 3) (Polynomial.X : Polynomial ℚ) ∈
      gmaMatSubmod threeCycleLayout := by
  rw [single_mem_gmaMatSubmod_iff, offMod_threeCycleLayout_01]
  exact Ideal.subset_span rfl

/-- Elementary matrix witness in `gmaMatSubalg threeCycleLayout`. -/
theorem single_mem_gmaMatSubalg_threeCycle :
    Matrix.single (0 : Fin 3) (1 : Fin 3) (Polynomial.X : Polynomial ℚ) ∈
      gmaMatSubalg threeCycleLayout isMulClosed_threeCycleLayout isDiagUnital_threeCycleLayout :=
  single_mem_gmaMatSubmod_threeCycle

/-- Block `2` is the unique intermediate block in `interBlocks 1 0 1`. -/
theorem two_mem_interBlocks_threeCycle : (2 : Fin 3) ∈ interBlocks 1 0 1 := by
  rw [mem_interBlocks_iff]
  exact ⟨by norm_num, by norm_num⟩

/-- `X ^ 2` belongs to `decompSubmod threeCycleLayout 0 2` via `0 → 1 → 2`. -/
theorem x_sq_mem_decompSubmod_threeCycle :
    (Polynomial.X : Polynomial ℚ) ^ 2 ∈ decompSubmod threeCycleLayout 0 2 := by
  rw [sq]
  refine mul_mem_decompSubmod threeCycleLayout (l := 1) (by norm_num) (by norm_num) ?_ ?_
  · simp [threeCycleLayout, toPolyLayout, threeCycleTable]
  · simp [threeCycleLayout, toPolyLayout, threeCycleTable]

/-- Zero element witness in `decompRelSubmod threeCycleLayout 0 1`. -/
theorem zero_mem_decompRelSubmod_threeCycle :
    (0 : threeCycleLayout.offMod 0 1) ∈ decompRelSubmod threeCycleLayout 0 1 :=
  (decompRelSubmod threeCycleLayout 0 1).zero_mem

private theorem indecompEdge_toLayout_fin3_iff (T : ValuationGmaTable 1) (hTri : IsExpTriangle T)
    (i j : Fin 3) :
    indecompEdge (toPolyLayout ℚ T) i j ↔
      i ≠ j ∧ ∀ l : Fin 3, l ≠ i → l ≠ j → T.expMat i j < T.expMat i l + T.expMat l j := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨fun h => absurd h (indecompEdge_irrefl _ i), fun h => absurd rfl h.1⟩
  · rw [indecompEdge_toLayout_iff ℚ hTri hij]
    exact ⟨fun h => ⟨hij, h⟩, fun h => h.2⟩

/-- Exact classification of all indecomposable edges in `threeCycleLayout`: the oriented graph
`G(R)` is precisely the directed `3`-cycle `0 → 1 → 2 → 0`. -/
theorem indecompEdge_threeCycleLayout_iff (i j : Fin 3) :
    indecompEdge threeCycleLayout i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  revert i j
  simp only [fin3_forall_iff, threeCycleLayout,
    indecompEdge_toLayout_fin3_iff threeCycleTable isExpTriangle_threeCycleTable]
  norm_num [threeCycleTable]

/-- `0 → 1` is an indecomposable edge in `threeCycleLayout`. -/
theorem indecompEdge_threeCycle_01 : indecompEdge threeCycleLayout 0 1 :=
  (indecompEdge_threeCycleLayout_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)

/-- `1 → 2` is an indecomposable edge in `threeCycleLayout`. -/
theorem indecompEdge_threeCycle_12 : indecompEdge threeCycleLayout 1 2 :=
  (indecompEdge_threeCycleLayout_iff 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `2 → 0` is an indecomposable edge in `threeCycleLayout`. -/
theorem indecompEdge_threeCycle_20 : indecompEdge threeCycleLayout 2 0 :=
  (indecompEdge_threeCycleLayout_iff 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- `0 → 2` is NOT an indecomposable edge in `threeCycleLayout` (`A'_{0,2} = 0`). -/
theorem not_indecompEdge_threeCycle_02 : ¬ indecompEdge threeCycleLayout 0 2 := by
  rw [indecompEdge_threeCycleLayout_iff]
  norm_num

/-- Nontriviality witness for `IndecompQuot threeCycleLayout 0 1`. -/
theorem nontrivial_indecompQuot_threeCycle_01 : Nontrivial (IndecompQuot threeCycleLayout 0 1) :=
  ((indecompEdge_iff_nontrivial threeCycleLayout 0 1).mp indecompEdge_threeCycle_01).2

/-- Nonvanishing image witness under `indecompMkQ threeCycleLayout 0 1`. -/
theorem exists_indecompMkQ_ne_zero_threeCycle_01 :
    ∃ x : threeCycleLayout.offMod 0 1, indecompMkQ threeCycleLayout 0 1 x ≠ 0 := by
  obtain ⟨q, hq⟩ := @exists_ne _ nontrivial_indecompQuot_threeCycle_01 0
  obtain ⟨x, rfl⟩ := indecompMkQ_surjective threeCycleLayout 0 1 q
  exact ⟨x, hq⟩

/-- Concrete `2`-step `IsIndecompWalk` `0 → 1 → 2` in `threeCycleLayout`. -/
theorem isIndecompWalk_threeCycle_02 : IsIndecompWalk threeCycleLayout 0 [1] 2 :=
  ⟨indecompEdge_threeCycle_01, indecompEdge_threeCycle_12⟩

/-- Walk exponent sum along `0 → 1 → 2` in `threeCycleTable` equals `2`. -/
theorem walkExpSum_threeCycle_012 : walkExpSum threeCycleTable 0 [1] 2 = 2 := rfl

/-- Walk product ideal along `0 → 1 → 2` in `threeCycleLayout` equals `offMod 0 2 = (X ^ 2)`. -/
theorem walkProdSubmod_threeCycle_012 :
    walkProdSubmod threeCycleLayout 0 [1] 2 = threeCycleLayout.offMod 0 2 := by
  rw [threeCycleLayout, walkProdSubmod_toLayout_eq, walkExpSum_threeCycle_012]
  rfl

/-- Exact path factorization on `threeCycleLayout` between `0` and `2`. -/
theorem offMod_threeCycleLayout_eq_pathSubmod :
    threeCycleLayout.offMod 0 2 = indecompPathSubmod threeCycleLayout 0 2 :=
  offMod_toLayout_eq_indecompPathSubmod ℚ isExpTriangle_threeCycleTable
    isExpPosLoop_threeCycleTable (by norm_num)

/-- `threeCycleLayout` is strongly connected (`IsStronglyConn`). -/
theorem isStronglyConn_threeCycleLayout : IsStronglyConn threeCycleLayout :=
  isStronglyConn_toLayout ℚ isExpTriangle_threeCycleTable isExpPosLoop_threeCycleTable

/-- Concrete nonzero `ℚ`-linear GMA `1`-cocycle witness on `threeCycleLayout` from block `0`. -/
theorem exists_cocycle_threeCycle_zero : ∃ j : Fin 3, (0 : Fin 3) ≠ j ∧
    ∃ φ : Module.Dual ℚ (IndecompQuot threeCycleLayout 0 j),
      cocycleFromDual ℚ threeCycleLayout 0 j φ ≠ 0 :=
  exists_outgoing_cocycleFromDual isStronglyConn_threeCycleLayout 0

/-- `fourDiamondTable` has zero diagonal exponents. -/
theorem isExpDiagZero_fourDiamondTable : IsExpDiagZero fourDiamondTable := by
  simp only [IsExpDiagZero, fin22_forall_iff, fourDiamondTable]
  norm_num

/-- `fourDiamondTable` satisfies the subadditive triangle inequality. -/
theorem isExpTriangle_fourDiamondTable : IsExpTriangle fourDiamondTable := by
  simp only [IsExpTriangle, fin22_forall_iff, fourDiamondTable]
  norm_num

/-- `fourDiamondTable` has strictly positive off-diagonal exponents. -/
theorem isExpPosOffDiag_fourDiamondTable : IsExpPosOffDiag fourDiamondTable := by
  simp only [IsExpPosOffDiag, fin22_forall_iff, fourDiamondTable]
  norm_num

/-- `fourDiamondLayout` is strongly connected (`IsStronglyConn`). -/
theorem isStronglyConn_fourDiamondLayout : IsStronglyConn fourDiamondLayout :=
  isStronglyConn_toLayout ℚ isExpTriangle_fourDiamondTable
    (isExpPosLoop_of_posOffDiag isExpPosOffDiag_fourDiamondTable)

/-- Vertex `0` in `fourDiamondLayout` has outgoing edges `0 → 1` and `0 → 2`, while `¬ (0 → 3)`. -/
theorem diamond_branch_fourDiamondLayout : indecompEdge fourDiamondLayout 0 1 ∧
    indecompEdge fourDiamondLayout 0 2 ∧ ¬ indecompEdge fourDiamondLayout 0 3 := by
  rw [fourDiamondLayout,
    indecompEdge_toLayout_iff ℚ isExpTriangle_fourDiamondTable (by norm_num),
    indecompEdge_toLayout_iff ℚ isExpTriangle_fourDiamondTable (by norm_num),
    indecompEdge_toLayout_iff ℚ isExpTriangle_fourDiamondTable (by norm_num)]
  simp only [fin22_forall_iff, fourDiamondTable]
  norm_num

private theorem upperTriang_offMod_eq (i j : Fin 3) :
    upperTriangLayout.offMod i j =
      if i.val ≤ j.val then Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (j.val - i.val)}
      else ⊥ := by
  revert i j
  simp only [fin3_forall_iff, upperTriangLayout]
  exact ⟨⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩

/-- Sharpness Counterexample 1(a): `upperTriangLayout` is multiplication-closed and diagonally
unital. -/
theorem isMulClosed_and_diagUnital_upperTriang :
    IsMulClosed upperTriangLayout ∧ IsDiagUnital upperTriangLayout := by
  refine ⟨(isMulClosed_iff_mul_le _).mpr fun i l j => ?_, fun i => ?_⟩
  · rw [upperTriang_offMod_eq, upperTriang_offMod_eq, upperTriang_offMod_eq]
    by_cases hil : i.val ≤ l.val
    · simp only [hil, ↓reduceIte]
      by_cases hlj : l.val ≤ j.val
      · have hij : i.val ≤ j.val := le_trans hil hlj
        simp only [hlj, hij, ↓reduceIte]
        change Ideal.span {Polynomial.X ^ (l.val - i.val)} *
          Ideal.span {Polynomial.X ^ (j.val - l.val)} ≤ Ideal.span {Polynomial.X ^ (j.val - i.val)}
        rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]
        have hSubEq : l.val - i.val + (j.val - l.val) = j.val - i.val := by omega
        rw [hSubEq]
      · simp only [hlj, ↓reduceIte, Submodule.mul_bot, bot_le]
    · simp only [hil, ↓reduceIte, Submodule.bot_mul, bot_le]
  · rw [upperTriang_offMod_eq]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero]
    exact Ideal.subset_span rfl

/-- Sharpness Counterexample 1(b): `upperTriangLayout` has indecomposable edges `0 → 1` and
`1 → 2`, yet block `2` has ZERO outgoing indecomposable edges and strong connectivity fails
(sharpness of generic irreducibility `IsGenIrred`). -/
theorem upperTriangLayout_sharpness :
    indecompEdge upperTriangLayout 0 1 ∧
      indecompEdge upperTriangLayout 1 2 ∧
      (∀ j : Fin 3, ¬ indecompEdge upperTriangLayout 2 j) ∧
      ¬ IsStronglyConn upperTriangLayout := by
  have hNoOut : ∀ j : Fin 3, ¬ indecompEdge upperTriangLayout 2 j := by
    rw [fin3_forall_iff]
    exact ⟨fun h => h.2 (by simp [upperTriangLayout]), fun h => h.2 (by simp [upperTriangLayout]),
      indecompEdge_irrefl upperTriangLayout 2⟩
  refine ⟨⟨by norm_num, fun hLe => ?_⟩, ⟨by norm_num, fun hLe => ?_⟩, hNoOut, fun hConn => ?_⟩
  · have hBot : decompSubmod upperTriangLayout 0 1 = ⊥ := by
      rw [decompSubmod, Finset.sup_eq_bot_iff, fin12_forall_iff]
      exact ⟨fun h => absurd rfl (mem_interBlocks_iff.mp h).1,
        fun h => absurd rfl (mem_interBlocks_iff.mp h).2, fun _ => by simp [upperTriangLayout]⟩
    rw [hBot] at hLe
    exact Polynomial.X_ne_zero
      ((Submodule.mem_bot (R := Polynomial ℚ)).mp (hLe (by simp [upperTriangLayout])))
  · have hBot : decompSubmod upperTriangLayout 1 2 = ⊥ := by
      rw [decompSubmod, Finset.sup_eq_bot_iff, fin12_forall_iff]
      exact ⟨fun _ => by simp [upperTriangLayout], fun h => absurd rfl (mem_interBlocks_iff.mp h).1,
        fun h => absurd rfl (mem_interBlocks_iff.mp h).2⟩
    rw [hBot] at hLe
    exact Polynomial.X_ne_zero
      ((Submodule.mem_bot (R := Polynomial ℚ)).mp (hLe (by simp [upperTriangLayout])))
  · obtain ⟨j, hj⟩ := exists_outgoing_indecompEdge hConn 2
    exact hNoOut j hj

/-- Sharpness 2(a): `zeroExpTable` has zero diagonal and satisfies `IsExpTriangle`. -/
theorem isExpDiagZero_and_triangle_zeroExpTable :
    IsExpDiagZero zeroExpTable ∧ IsExpTriangle zeroExpTable := by
  simp only [IsExpDiagZero, IsExpTriangle, fin12_forall_iff, zeroExpTable]
  norm_num

/-- Sharpness 2(b): `zeroExpLayout` is generically irreducible, mul-closed, and unital. -/
theorem isGenIrred_and_mulClosed_zeroExpLayout :
    IsGenIrred zeroExpLayout ∧ IsMulClosed zeroExpLayout ∧ IsDiagUnital zeroExpLayout :=
  ⟨isGenIrred_toLayout ℚ zeroExpTable,
    isMulClosed_toLayout ℚ isExpDiagZero_and_triangle_zeroExpTable.2,
    isDiagUnital_toLayout ℚ isExpDiagZero_and_triangle_zeroExpTable.1⟩

/-- Sharpness 2(c): `zeroExpTable` fails `IsExpPosLoop` and `zeroExpLayout` fails connectivity. -/
theorem zeroExpLayout_sharpness :
    ¬ IsExpPosLoop zeroExpTable ∧
      (∀ i j : Fin 3, i ≠ j → decompSubmod zeroExpLayout i j = zeroExpLayout.offMod i j) ∧
      ¬ IsStronglyConn zeroExpLayout := by
  have hZ : ∀ u v : Fin (1 + 2), zeroExpTable.expMat u v = 0 := by
    simp only [fin12_forall_iff, zeroExpTable]
    norm_num
  have hEqAll : ∀ i j : Fin 3, i ≠ j →
      decompSubmod zeroExpLayout i j = zeroExpLayout.offMod i j := by
    intro i j hij
    apply le_antisymm (decompSubmod_le_offMod isGenIrred_and_mulClosed_zeroExpLayout.2.1 i j)
    have hEx : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
      revert i j hij
      simp only [fin3_forall_iff]
      exact ⟨⟨fun h => absurd rfl h, fun _ => ⟨2, by norm_num, by norm_num⟩,
        fun _ => ⟨1, by norm_num, by norm_num⟩⟩, ⟨fun _ => ⟨2, by norm_num, by norm_num⟩,
        fun h => absurd rfl h, fun _ => ⟨0, by norm_num, by norm_num⟩⟩,
        ⟨fun _ => ⟨1, by norm_num, by norm_num⟩, fun _ => ⟨0, by norm_num, by norm_num⟩,
        fun h => absurd rfl h⟩⟩
    obtain ⟨l, hli, hlj⟩ := hEx
    exact le_trans (by simp [zeroExpLayout, toPolyLayout, hZ])
      (mul_le_decompSubmod zeroExpLayout hli hlj)
  refine ⟨fun hLoop => by simpa [zeroExpTable] using hLoop 0 1 (by norm_num), hEqAll, fun hC => ?_⟩
  obtain ⟨j, hj⟩ := exists_outgoing_indecompEdge hC 0
  exact hj.2 (hEqAll 0 j hj.1).ge

end NumberTheory.GaloisDeformation.BlockGraphCocycl
