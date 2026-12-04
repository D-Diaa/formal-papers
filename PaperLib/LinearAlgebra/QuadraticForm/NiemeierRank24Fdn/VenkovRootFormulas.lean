module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic

/-!
# Even Unimodular Lattices, ADE Root Systems, and Venkov's Theta-Series Formulas

This module develops foundational results for positive-definite even unimodular lattices in
Euclidean space `ℝⁿ` (with emphasis on rank 24), their root systems `R(L) = {v ∈ L | ⟪v, v⟫ = 2}`,
simply-laced ADE root system invariants, spherical 2-designs, Venkov's equi-Coxeter and full-rank
theorems for orthogonal root decompositions, and the weight-12 theta-series coefficient identities.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators

namespace PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas

/-! ## Section 1: Even Unimodular Lattices and Root Systems -/

/-- A lattice `L ⊆ ℝⁿ` is *integral* if the inner product of any two lattice vectors is an
integer. -/
def IsIntegralLattice {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = (m : ℝ)

/-- A lattice `L ⊆ ℝⁿ` is *even* if every lattice vector has even integer squared norm. -/
def IsEvenLattice {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪x, x⟫ = 2 * (m : ℝ)

/-- The dual lattice `L* = {y ∈ ℝⁿ | ∀ x ∈ L, ⟪x, y⟫ ∈ ℤ}` of a `ℤ`-submodule `L ⊆ ℝⁿ`. -/
def dualLattice {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | ∀ x ∈ L, ∃ m : ℤ, ⟪x, y⟫ = (m : ℝ)}
  add_mem' := by
    intro a b ha hb x hx
    obtain ⟨ma, hma⟩ := ha x hx
    obtain ⟨mb, hmb⟩ := hb x hx
    exact ⟨ma + mb, by rw [inner_add_right, hma, hmb, Int.cast_add]⟩
  zero_mem' := by
    intro x _
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c a ha x hx
    obtain ⟨m, hm⟩ := ha x hx
    refine ⟨c * m, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, Int.cast_mul]

/-- A lattice `L ⊆ ℝⁿ` is *even unimodular* if it is even and self-dual (`L* = L`). -/
def IsEvenUnimodular {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEvenLattice L ∧ dualLattice L = L

/-- An even unimodular lattice is an even lattice equal to its dual lattice. -/
theorem isEvenUnimodular_iff {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    IsEvenUnimodular L ↔ IsEvenLattice L ∧ dualLattice L = L :=
  Iff.rfl

/-- Every even lattice is integral, by polarization of the quadratic form. -/
lemma isIntegralLattice_of_isEven {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL : IsEvenLattice L) : IsIntegralLattice L := by
  intro x hx y hy
  obtain ⟨mx, hmx⟩ := hL x hx
  obtain ⟨my, hmy⟩ := hL y hy
  obtain ⟨mxy, hmxy⟩ := hL (x + y) (L.add_mem hx hy)
  refine ⟨mxy - mx - my, ?_⟩
  have h : ⟪x + y, x + y⟫ = ⟪x, x⟫ + 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x]
    ring
  push_cast
  linarith

/-- A lattice is integral if and only if it is contained in its dual lattice. -/
lemma le_dualLattice_iff_isIntegral {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    L ≤ dualLattice L ↔ IsIntegralLattice L := by
  constructor
  · intro h x hx y hy
    exact h hy x hx
  · intro h y hy x hx
    exact h x hx y hy

/-- The root set `R(L) = {v ∈ L | ⟪v, v⟫ = 2}` of a lattice `L ⊆ ℝⁿ`. -/
def rootSet {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | v ∈ L ∧ ⟪v, v⟫ = 2}

/-- The root set of any discrete lattice in `ℝⁿ` is finite. -/
theorem rootSet_finite {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] : (rootSet L).Finite := by
  have hL_closed : IsClosed (L : Set (EuclideanSpace ℝ (Fin n))) :=
    L.toAddSubgroup.isClosed_of_discreteTopology
  have hR_closed : IsClosed (rootSet L) :=
    hL_closed.inter (isClosed_eq (continuous_id.inner continuous_id) continuous_const)
  have hR_sub : rootSet L ⊆ Metric.closedBall 0 (Real.sqrt 2) := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖v‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hv.2
    nlinarith [norm_nonneg v, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hR_compact : IsCompact (rootSet L) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt 2)).of_isClosed_subset
      hR_closed hR_sub
  have hopen : ∀ v : rootSet L, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ U ∩ L = {v.1} := by
    intro v
    let x : L := ⟨v.1, v.2.1⟩
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.mp (isOpen_discrete ({x} : Set L))
    refine ⟨U, hU, ?_⟩
    ext y
    constructor
    · rintro ⟨hyU, hyL⟩
      have hmem : (⟨y, hyL⟩ : L) ∈ Subtype.val ⁻¹' U := hyU
      rw [hUx] at hmem
      exact congrArg Subtype.val hmem
    · rintro rfl
      have hmem : x ∈ Subtype.val ⁻¹' U := by rw [hUx]; rfl
      exact ⟨hmem, v.2.1⟩
  choose U hU_open hU_inter using hopen
  have hcover : rootSet L ⊆ ⋃ v : rootSet L, U v := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    have : y ∈ U ⟨y, hy⟩ ∩ L := by rw [hU_inter ⟨y, hy⟩]; rfl
    exact this.1
  obtain ⟨t, ht⟩ := hR_compact.elim_finite_subcover U hU_open hcover
  refine (t.image (Subtype.val : rootSet L → EuclideanSpace ℝ (Fin n))).finite_toSet.subset ?_
  intro y hy
  obtain ⟨v, hv, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hy_eq : y = v.1 := by
    have : y ∈ U v ∩ L := ⟨hyU, hy.1⟩
    rw [hU_inter v] at this
    exact this
  rw [Finset.coe_image]
  exact ⟨v, hv, hy_eq.symm⟩

/-- In an integral lattice, the inner product of any two roots lies in `{-2, -1, 0, 1, 2}`. -/
lemma root_inner_cases {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL : IsIntegralLattice L) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ rootSet L) (hv : v ∈ rootSet L) :
    ⟪u, v⟫ ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
  obtain ⟨m, hm⟩ := hL u hu.1 v hv.1
  have h1 : 0 ≤ ⟪u - v, u - v⟫ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u v, hu.2, hv.2, hm] at h1
  have h2 : 0 ≤ ⟪u + v, u + v⟫ := real_inner_self_nonneg
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm u v, hu.2, hv.2, hm] at h2
  have hm1 : (-2 : ℤ) ≤ m := by exact_mod_cast (by linarith : (-2 : ℝ) ≤ (m : ℝ))
  have hm2 : m ≤ (2 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) ≤ (2 : ℝ))
  have hcases : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rw [hm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Two roots have inner product `2` if and only if they are equal. -/
lemma root_inner_eq_two_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ rootSet L) (hv : v ∈ rootSet L) :
    ⟪u, v⟫ = 2 ↔ u = v := by
  have h : ⟪u - v, u - v⟫ = 4 - 2 * ⟪u, v⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.2, hv.2, real_inner_comm v u]
    ring
  constructor
  · intro huv
    have h0 : ⟪u - v, u - v⟫ = 0 := by linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · rintro rfl
    exact hu.2

/-- Two roots have inner product `-2` if and only if they are negatives of each other. -/
lemma root_inner_eq_neg_two_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ rootSet L) (hv : v ∈ rootSet L) :
    ⟪u, v⟫ = -2 ↔ u = -v := by
  have hadd : ⟪u + v, u + v⟫ = 4 + 2 * ⟪u, v⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm v u, hu.2, hv.2]
    ring
  constructor
  · intro h
    have h0 : ⟪u + v, u + v⟫ = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp h0)
  · rintro rfl
    rw [inner_neg_left, hv.2]

/-- Reflection across the hyperplane orthogonal to a root `α` (assuming `⟪α, α⟫ = 2`). -/
noncomputable def rootReflection {n : ℕ} (α x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - ⟪x, α⟫ • α

/-- Reflection in a norm-2 vector preserves the Euclidean inner product. -/
lemma rootReflection_preserves_inner {n : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    (hα : ⟪α, α⟫ = 2) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪rootReflection α x, rootReflection α y⟫ = ⟪x, y⟫ := by
  simp only [rootReflection, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hα]
  have hcomm : ⟪α, y⟫ = ⟪y, α⟫ := real_inner_comm _ _
  rw [hcomm]
  ring

/-- In an integral lattice, reflection in a root preserves the root set. -/
lemma rootReflection_mem_rootSet {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL : IsIntegralLattice L) {α v : EuclideanSpace ℝ (Fin n)}
    (hα : α ∈ rootSet L) (hv : v ∈ rootSet L) :
    rootReflection α v ∈ rootSet L := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := hL v hv.1 α hα.1
    change v - ⟪v, α⟫ • α ∈ L
    rw [hm, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hv.1 (L.smul_mem m hα.1)
  · rw [rootReflection_preserves_inner hα.2, hv.2]

/-! ## Section 2: Simply-Laced ADE Root System Invariants -/

/-- Classification labels for irreducible simply-laced (ADE) root systems. -/
inductive ADEType : Type
  | A (n : ℕ)
  | D (n : ℕ)
  | E6
  | E7
  | E8
  deriving DecidableEq, Repr

/-- Validity condition for ADE root system labels (`n ≥ 1` for `Aₙ`, `n ≥ 4` for `Dₙ`). -/
def ADEType.IsValid : ADEType → Prop
  | .A n => 1 ≤ n
  | .D n => 4 ≤ n
  | .E6 => True
  | .E7 => True
  | .E8 => True

/-- The rank (dimension of the ambient span) of an ADE root system. -/
def ADEType.rank : ADEType → ℕ
  | .A n => n
  | .D n => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8

/-- The number of roots in an irreducible ADE root system. -/
def ADEType.rootCount : ADEType → ℕ
  | .A n => n * (n + 1)
  | .D n => 2 * n * (n - 1)
  | .E6 => 72
  | .E7 => 126
  | .E8 => 240

/-- The Coxeter number `h` of an irreducible ADE root system. -/
def ADEType.coxeterNumber : ADEType → ℕ
  | .A n => n + 1
  | .D n => 2 * n - 2
  | .E6 => 12
  | .E7 => 18
  | .E8 => 30

/-- Validity characterization for `Aₙ`. -/
@[simp] theorem ADEType.isValid_A (n : ℕ) : (ADEType.A n).IsValid ↔ 1 ≤ n := Iff.rfl

/-- Validity characterization for `Dₙ`. -/
@[simp] theorem ADEType.isValid_D (n : ℕ) : (ADEType.D n).IsValid ↔ 4 ≤ n := Iff.rfl

/-- `E₆` is valid. -/
@[simp] theorem ADEType.isValid_E6 : ADEType.E6.IsValid ↔ True := Iff.rfl

/-- `E₇` is valid. -/
@[simp] theorem ADEType.isValid_E7 : ADEType.E7.IsValid ↔ True := Iff.rfl

/-- `E₈` is valid. -/
@[simp] theorem ADEType.isValid_E8 : ADEType.E8.IsValid ↔ True := Iff.rfl

/-- The rank of `Aₙ` is `n`. -/
@[simp] theorem ADEType.rank_A (n : ℕ) : (ADEType.A n).rank = n := rfl

/-- The rank of `Dₙ` is `n`. -/
@[simp] theorem ADEType.rank_D (n : ℕ) : (ADEType.D n).rank = n := rfl

/-- The rank of `E₆` is `6`. -/
@[simp] theorem ADEType.rank_E6 : ADEType.E6.rank = 6 := rfl

/-- The rank of `E₇` is `7`. -/
@[simp] theorem ADEType.rank_E7 : ADEType.E7.rank = 7 := rfl

/-- The rank of `E₈` is `8`. -/
@[simp] theorem ADEType.rank_E8 : ADEType.E8.rank = 8 := rfl

/-- The Coxeter number of `Aₙ` is `n + 1`. -/
@[simp] theorem ADEType.coxeterNumber_A (n : ℕ) : (ADEType.A n).coxeterNumber = n + 1 := rfl

/-- The Coxeter number of `Dₙ` is `2n - 2`. -/
@[simp] theorem ADEType.coxeterNumber_D (n : ℕ) : (ADEType.D n).coxeterNumber = 2 * n - 2 := rfl

/-- The Coxeter number of `E₆` is `12`. -/
@[simp] theorem ADEType.coxeterNumber_E6 : ADEType.E6.coxeterNumber = 12 := rfl

/-- The Coxeter number of `E₇` is `18`. -/
@[simp] theorem ADEType.coxeterNumber_E7 : ADEType.E7.coxeterNumber = 18 := rfl

/-- The Coxeter number of `E₈` is `30`. -/
@[simp] theorem ADEType.coxeterNumber_E8 : ADEType.E8.coxeterNumber = 30 := rfl

/-- For every valid irreducible ADE root system, the number of roots equals the product of its
rank and Coxeter number: `|R| = r · h`. -/
theorem ADEType.rootCount_eq_rank_mul_coxeterNumber (T : ADEType) (hT : T.IsValid) :
    T.rootCount = T.rank * T.coxeterNumber := by
  cases T with
  | A n => rfl
  | D n =>
    simp only [ADEType.rootCount, ADEType.rank, ADEType.coxeterNumber, ADEType.IsValid] at hT ⊢
    have h : 2 * n - 2 = 2 * (n - 1) := by omega
    rw [h]
    ring
  | E6 => rfl
  | E7 => rfl
  | E8 => rfl

/-- For any list of valid ADE components sharing a common Coxeter number `h`, the total number
of roots equals the total rank multiplied by `h`. -/
theorem adeList_rootCount_eq_totalRank_mul_coxeterNumber (cs : List ADEType) (h : ℕ)
    (hvalid : ∀ T ∈ cs, T.IsValid) (hcox : ∀ T ∈ cs, T.coxeterNumber = h) :
    (cs.map ADEType.rootCount).sum = (cs.map ADEType.rank).sum * h := by
  induction cs with
  | nil => simp
  | cons T ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hvalid hcox
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [ADEType.rootCount_eq_rank_mul_coxeterNumber T hvalid.1, hcox.1, ih hvalid.2 hcox.2]

/-! ## Section 3: Spherical 2-Designs and Venkov's Equi-Coxeter Theorem -/

/-- A finite set `S ⊆ ℝⁿ` is a *spherical 2-design on a subspace `V`* with constant `c` if
`∑ v ∈ S, ⟪v, x⟫² = c · ‖x‖²` for every `x ∈ V`. -/
def IsSpherical2DesignOn {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (EuclideanSpace ℝ (Fin n))) (c : ℝ) : Prop :=
  ∀ x ∈ V, ∑ v ∈ S, ⟪v, x⟫ ^ 2 = c * ‖x‖ ^ 2

/-- Trace identity for a spherical 2-design on a subspace `V`: if every vector in `S ⊆ V` has
squared norm `m`, then `(dim V) · c = m · |S|`. -/
theorem spherical2DesignOn_trace_formula {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (EuclideanSpace ℝ (Fin n))) (c m : ℝ)
    (hS : ∀ v ∈ S, v ∈ V ∧ ⟪v, v⟫ = m) (hdes : IsSpherical2DesignOn V S c) :
    (Module.finrank ℝ V : ℝ) * c = m * (S.card : ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : (Module.finrank ℝ V : ℝ) * c =
      ∑ i : Fin (Module.finrank ℝ V), ∑ v ∈ S, ⟪v, (b i : EuclideanSpace ℝ (Fin n))⟫ ^ 2 := by
    have hterm : ∀ i : Fin (Module.finrank ℝ V),
        ∑ v ∈ S, ⟪v, (b i : EuclideanSpace ℝ (Fin n))⟫ ^ 2 = c := by
      intro i
      rw [hdes (b i : EuclideanSpace ℝ (Fin n)) (b i).2]
      have hnorm : ‖(b i : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 i
      rw [hnorm]
      ring
    simp_rw [hterm]
    simp
  have h2 : ∑ v ∈ S, ∑ i : Fin (Module.finrank ℝ V), ⟪v, (b i : EuclideanSpace ℝ (Fin n))⟫ ^ 2 =
      m * (S.card : ℝ) := by
    have hterm : ∀ v ∈ S,
        ∑ i : Fin (Module.finrank ℝ V), ⟪v, (b i : EuclideanSpace ℝ (Fin n))⟫ ^ 2 = m := by
      intro v hv
      obtain ⟨hvV, hvm⟩ := hS v hv
      let v' : V := ⟨v, hvV⟩
      have hparseval := b.sum_inner_mul_inner v' v'
      have hsq : ∀ i : Fin (Module.finrank ℝ V),
          ⟪v, (b i : EuclideanSpace ℝ (Fin n))⟫ ^ 2 = ⟪v', b i⟫ * ⟪b i, v'⟫ := by
        intro i
        rw [real_inner_comm v' (b i), sq]
        rfl
      simp_rw [hsq]
      rw [hparseval]
      exact hvm
    rw [Finset.sum_congr rfl hterm]
    simp [mul_comm]
  rw [h1, Finset.sum_comm, h2]

/-- Specialization of the trace identity to the full ambient space `ℝⁿ`: `n · c = m · |S|`. -/
theorem spherical2Design_top_trace_formula {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (c m : ℝ)
    (hS : ∀ v ∈ S, ⟪v, v⟫ = m) (hdes : IsSpherical2DesignOn ⊤ S c) :
    (n : ℝ) * c = m * (S.card : ℝ) := by
  have h := spherical2DesignOn_trace_formula (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) S c m
    (fun v hv => ⟨Submodule.mem_top, hS v hv⟩) hdes
  simpa [finrank_top, finrank_euclideanSpace_fin] using h

/-- Helper lemma: if a family of subspaces of `ℝⁿ` is pairwise orthogonal, then the dimension of
their supremum equals the sum of their dimensions. -/
private lemma finrank_biSup_eq_sum_of_orthogonal {n : ℕ} {ι : Type*}
    (J : Finset ι) (V : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (horth : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ x ∈ V j, ∀ y ∈ V k, ⟪x, y⟫ = 0) :
    Module.finrank ℝ (⨆ j ∈ J, V j : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
      ∑ j ∈ J, Module.finrank ℝ (V j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsup : (⨆ k ∈ insert j s, V k) = V j ⊔ ⨆ k ∈ s, V k := by
      simp only [Finset.mem_insert, iSup_or, iSup_iSup_eq_left, iSup_sup_eq]
    have hinf : V j ⊓ ⨆ k ∈ s, V k = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        { carrier := {y | ⟪x, y⟫ = 0}
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [inner_add_right, ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {a} ha => by
            simp only [Set.mem_ofPred_eq] at ha ⊢
            rw [real_inner_smul_right, ha, mul_zero] }
      have hle : (⨆ k ∈ s, V k) ≤ K :=
        iSup₂_le fun k hk y hy =>
          horth j (Finset.mem_insert_self j s) k (Finset.mem_insert_of_mem hk)
            (fun h => hj (h ▸ hk)) x hx.1 y hy
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (hle hx.2))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V j) (⨆ k ∈ s, V k)
    rw [hinf, finrank_bot, add_zero] at hadd
    rw [hsup, hadd, Finset.sum_insert hj]
    congr 1
    exact ih (fun a ha b hb hab =>
      horth a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)

/-- Venkov's equi-Coxeter theorem: if a spherical 2-design `R ⊆ ℝⁿ` of norm-2 vectors decomposes
as a pairwise disjoint union of mutually orthogonal components `R j`, each forming a spherical
2-design on its span `V j` with constant `c j`, then every nonempty component satisfies `c j = c`
and `|R j| · n = |R| · dim(V j)`. -/
theorem venkov_equi_coxeter {n : ℕ} {ι : Type*}
    (J : Finset ι) (R : Finset (EuclideanSpace ℝ (Fin n)))
    (comp : ι → Finset (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (cComp : ι → ℝ)
    (hR_norm : ∀ v ∈ R, ⟪v, v⟫ = 2)
    (hR_eq : R = J.biUnion comp)
    (hdisj : (J : Set ι).PairwiseDisjoint comp)
    (horth : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ u ∈ comp j, ∀ v ∈ comp k, ⟪u, v⟫ = 0)
    (hdes : IsSpherical2DesignOn ⊤ R c)
    (hdesComp : ∀ j ∈ J,
      IsSpherical2DesignOn (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n))))
        (comp j) (cComp j)) :
    ∀ j ∈ J, (comp j).Nonempty →
      cComp j = c ∧
      ((comp j).card : ℝ) * (n : ℝ) =
        (R.card : ℝ) *
          (Module.finrank ℝ (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) := by
  intro j hj ⟨u, hu⟩
  have huR : u ∈ R := by
    rw [hR_eq]
    exact Finset.mem_biUnion.mpr ⟨j, hj, hu⟩
  have hu_norm : ‖u‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hR_norm u huR
  have h1 : ∑ v ∈ R, ⟪v, u⟫ ^ 2 = c * ‖u‖ ^ 2 := hdes u Submodule.mem_top
  have h2 : ∑ v ∈ comp j, ⟪v, u⟫ ^ 2 = cComp j * ‖u‖ ^ 2 :=
    hdesComp j hj u (Submodule.subset_span hu)
  have hsum : ∑ v ∈ R, ⟪v, u⟫ ^ 2 = ∑ v ∈ comp j, ⟪v, u⟫ ^ 2 := by
    rw [hR_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_single j ?_ (fun h => absurd hj h)
    intro k hk hkj
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [horth k hk j hj hkj v hv u hu, zero_pow two_ne_zero]
  rw [hu_norm] at h1 h2
  have hc : cComp j = c := by linarith
  refine ⟨hc, ?_⟩
  have h_tr_comp := spherical2DesignOn_trace_formula
    (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n))))
    (comp j) (cComp j) 2
    (fun v hv => ⟨Submodule.subset_span hv,
      hR_norm v (by rw [hR_eq]; exact Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)⟩)
    (hdesComp j hj)
  have h_tr_top := spherical2Design_top_trace_formula R c 2 hR_norm hdes
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, huR⟩)
    rw [hc0, mul_zero] at h_tr_top
    linarith
  rw [hc] at h_tr_comp
  apply mul_right_cancel₀ hc_ne
  linear_combination ((comp j).card : ℝ) * h_tr_top - (R.card : ℝ) * h_tr_comp

/-- Venkov's full-rank theorem: if a nonempty spherical 2-design `R ⊆ ℝⁿ` of norm-2 vectors
decomposes into mutually orthogonal components `comp j`, then the spans of the components span
all of `ℝⁿ` and their dimensions sum to `n`. -/
theorem venkov_full_rank_of_nonempty {n : ℕ} {ι : Type*}
    (J : Finset ι) (R : Finset (EuclideanSpace ℝ (Fin n)))
    (comp : ι → Finset (EuclideanSpace ℝ (Fin n)))
    (c : ℝ)
    (hR_ne : R.Nonempty)
    (hR_norm : ∀ v ∈ R, ⟪v, v⟫ = 2)
    (hR_eq : R = J.biUnion comp)
    (horth : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ u ∈ comp j, ∀ v ∈ comp k, ⟪u, v⟫ = 0)
    (hdes : IsSpherical2DesignOn ⊤ R c) :
    (⨆ j ∈ J, Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n)))) = ⊤ ∧
    ∑ j ∈ J, Module.finrank ℝ (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n)))) = n := by
  set V : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun j => Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin n)))
  have htrace := spherical2Design_top_trace_formula R c 2 hR_norm hdes
  have hcard_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_ne.card_pos
  have hc_pos : 0 < c := by
    by_contra hc
    push Not at hc
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hVsum_top : (⨆ j ∈ J, V j) = ⊤ := by
    have horth_bot : (⨆ j ∈ J, V j)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal] at hx
      have hsum_zero : ∑ v ∈ R, ⟪v, x⟫ ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        rw [hR_eq, Finset.mem_biUnion] at hv
        obtain ⟨j, hj, hvj⟩ := hv
        have hv_mem : v ∈ ⨆ k ∈ J, V k :=
          le_biSup V hj (Submodule.subset_span hvj)
        have hinner : ⟪v, x⟫ = 0 := hx v hv_mem
        rw [hinner, zero_pow two_ne_zero]
      have hdes_x := hdes x Submodule.mem_top
      rw [hsum_zero] at hdes_x
      have hnorm_sq : ‖x‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    rw [← Submodule.orthogonal_orthogonal (⨆ j ∈ J, V j), horth_bot,
      Submodule.bot_orthogonal_eq_top]
  refine ⟨hVsum_top, ?_⟩
  have horth_V : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ x ∈ V j, ∀ y ∈ V k, ⟪x, y⟫ = 0 := by
    intro j hj k hk hjk x hx y hy
    refine Submodule.span_induction (p := fun x _ => ⟪x, y⟫ = 0)
      (mem := fun u hu => ?_)
      (zero := inner_zero_left y)
      (add := fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (smul := fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero])
      hx
    exact Submodule.span_induction (p := fun y _ => ⟪u, y⟫ = 0)
      (mem := fun v hv => horth j hj k hk hjk u hu v hv)
      (zero := inner_zero_right u)
      (add := fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (smul := fun r a _ ha => by rw [real_inner_smul_right, ha, mul_zero])
      hy
  rw [← finrank_biSup_eq_sum_of_orthogonal J V horth_V, hVsum_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- Rank-24 Venkov root formula: for a spherical 2-design `R ⊆ ℝ²⁴` of norm-2 vectors with
orthogonal spherical 2-design components `comp j`, we have `c = |R| / 12`, and either `R = ∅`
or the component ranks sum to `24` with every nonempty component satisfying
`24 · |comp j| = |R| · dim(V j)`. -/
theorem venkov_rank24_equi_coxeter_formula {ι : Type*}
    (J : Finset ι) (R : Finset (EuclideanSpace ℝ (Fin 24)))
    (comp : ι → Finset (EuclideanSpace ℝ (Fin 24)))
    (c : ℝ) (cComp : ι → ℝ)
    (hR_norm : ∀ v ∈ R, ⟪v, v⟫ = 2)
    (hR_eq : R = J.biUnion comp)
    (hdisj : (J : Set ι).PairwiseDisjoint comp)
    (horth : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ u ∈ comp j, ∀ v ∈ comp k, ⟪u, v⟫ = 0)
    (hdes : IsSpherical2DesignOn ⊤ R c)
    (hdesComp : ∀ j ∈ J,
      IsSpherical2DesignOn (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin 24))))
        (comp j) (cComp j)) :
    c = (R.card : ℝ) / 12 ∧
    (R = ∅ ∨
      (∑ j ∈ J,
          Module.finrank ℝ (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin 24)))) = 24 ∧
        ∀ j ∈ J, (comp j).Nonempty →
          cComp j = c ∧
          24 * ((comp j).card : ℝ) =
            (R.card : ℝ) *
              (Module.finrank ℝ
                (Submodule.span ℝ (comp j : Set (EuclideanSpace ℝ (Fin 24)))) : ℝ))) := by
  refine ⟨?_, ?_⟩
  · have htr := spherical2Design_top_trace_formula R c 2 hR_norm hdes
    simp only [Nat.cast_ofNat] at htr
    linarith
  · rcases R.eq_empty_or_nonempty with rfl | hR_ne
    · exact Or.inl rfl
    · refine Or.inr ⟨(venkov_full_rank_of_nonempty J R comp c hR_ne hR_norm hR_eq horth hdes).2, ?_⟩
      intro j hj hne
      have heq := venkov_equi_coxeter J R comp c cComp hR_norm hR_eq hdisj horth hdes
        hdesComp j hj hne
      simp only [Nat.cast_ofNat] at heq
      exact ⟨heq.1, by linarith [heq.2]⟩

/-! ## Section 4: Concrete `Dₙ` Root System as a Spherical 2-Design -/

/-- Auxiliary vector `±eᵢ ± eⱼ` in `ℝⁿ` parametrized by coordinate indices and sign booleans. -/
private noncomputable def signedPairVec (n : ℕ) (p : Fin n × Fin n) (s : Bool × Bool) :
    EuclideanSpace ℝ (Fin n) :=
  (if s.1 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 1 +
  (if s.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.2 1

/-- Distinct coordinate pairs yield vectors of squared norm `2`. -/
private lemma signedPairVec_inner_self {n : ℕ} {p : Fin n × Fin n} (hp : p.1 < p.2)
    (s : Bool × Bool) :
    ⟪signedPairVec n p s, signedPairVec n p s⟫ = 2 := by
  unfold signedPairVec
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  have h12 : ⟪EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2 (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [hne]
  have h21 : ⟪EuclideanSpace.single p.2 (1 : ℝ), EuclideanSpace.single p.1 (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [hne.symm]
  rw [inner_add_left, inner_add_right, inner_add_right]
  cases s.1 <;> cases s.2 <;>
    simp [h12, h21] <;> norm_num

/-- The parametrization `signedPairVec` is injective on `{p | p.1 < p.2} × (Bool × Bool)`. -/
private lemma signedPairVec_injOn (n : ℕ) :
    Set.InjOn (fun q : (Fin n × Fin n) × (Bool × Bool) => signedPairVec n q.1 q.2)
      ((((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)) ×ˢ
        (Finset.univ : Finset (Bool × Bool))) : Set _) := by
  intro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at h₁ h₂
  have hmem : ∀ {i j k : Fin n} (a b : Bool),
      signedPairVec n (i, j) (a, b) k ≠ 0 → k = i ∨ k = j := by
    intro i j k a b hk
    by_contra h
    push Not at h
    apply hk
    cases a <;> cases b <;>
      simp [signedPairVec, EuclideanSpace.single, h.1, h.2]
  have hval1 : ∀ {i j : Fin n} (_ : i < j) (a b : Bool),
      signedPairVec n (i, j) (a, b) i = if a then 1 else -1 := by
    intro i j hij a b
    cases a <;> cases b <;>
      simp [signedPairVec, EuclideanSpace.single, hij.ne]
  have hval2 : ∀ {i j : Fin n} (_ : i < j) (a b : Bool),
      signedPairVec n (i, j) (a, b) j = if b then 1 else -1 := by
    intro i j hij a b
    cases a <;> cases b <;>
      simp [signedPairVec, EuclideanSpace.single, hij.ne']
  have hi₁ : i₁ = i₂ ∨ i₁ = j₂ := by
    apply hmem a₂ b₂
    rw [← congr_arg (fun v => v i₁) heq, hval1 h₁]
    cases a₁ <;> norm_num
  have hj₁ : j₁ = i₂ ∨ j₁ = j₂ := by
    apply hmem a₂ b₂
    rw [← congr_arg (fun v => v j₁) heq, hval2 h₁]
    cases b₁ <;> norm_num
  have hij : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
    · exact absurd h₁ (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
    · exact absurd h₁ (lt_irrefl _)
  rcases hij with ⟨rfl, rfl⟩
  have ha : a₁ = a₂ := by
    have h := congr_arg (fun v => v i₁) heq
    rw [hval1 h₁, hval1 h₂] at h
    cases a₁ <;> cases a₂ <;> simp at h <;> first | rfl | linarith
  have hb : b₁ = b₂ := by
    have h := congr_arg (fun v => v j₁) heq
    rw [hval2 h₁, hval2 h₂] at h
    cases b₁ <;> cases b₂ <;> simp at h <;> first | rfl | linarith
  simp [ha, hb]

/-- The concrete `Dₙ` root system `{±eᵢ ± eⱼ | 0 ≤ i < j < n}` in `ℝⁿ`. -/
noncomputable def rootSystemD (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)) ×ˢ
    (Finset.univ : Finset (Bool × Bool))).image
    (fun q =>
      (if q.2.1 then (1 : ℝ) else -1) • EuclideanSpace.single q.1.1 1 +
      (if q.2.2 then (1 : ℝ) else -1) • EuclideanSpace.single q.1.2 1)

/-- The concrete `Dₙ` root system consists of norm-2 vectors and forms a spherical 2-design on
`ℝⁿ` with constant `4(n - 1) = 2 h(Dₙ)`. -/
theorem rootSystemD_isSpherical2Design (n : ℕ) :
    (∀ v ∈ rootSystemD n, ⟪v, v⟫ = 2) ∧
    IsSpherical2DesignOn ⊤ (rootSystemD n) (4 * ((n : ℝ) - 1)) := by
  constructor
  · intro v hv
    simp only [rootSystemD, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true] at hv
    obtain ⟨⟨p, s⟩, hp, rfl⟩ := hv
    exact signedPairVec_inner_self hp s
  · intro x _
    rw [rootSystemD,
      Finset.sum_image (by rw [Finset.coe_product]; exact signedPairVec_injOn n),
      Finset.sum_product]
    have hinner : ∀ (p : Fin n × Fin n) (s : Bool × Bool),
        ⟪(if s.1 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 1 +
          (if s.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.2 1, x⟫ =
        (if s.1 then (1 : ℝ) else -1) * x p.1 + (if s.2 then (1 : ℝ) else -1) * x p.2 := by
      intro p s
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp
    have hbool : ∀ p : Fin n × Fin n,
        ∑ s : Bool × Bool,
          ⟪(if s.1 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 1 +
            (if s.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.2 1, x⟫ ^ 2 =
        4 * (x p.1 ^ 2 + x p.2 ^ 2) := by
      intro p
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      simp
      ring
    simp_rw [hbool, ← Finset.mul_sum]
    have hswap :
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (x p.1 ^ 2 + x p.2 ^ 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1),
          (x p.1 ^ 2 + x p.2 ^ 2) := by
      refine Finset.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) ?_ ?_
      · intro p
        simp
      · intro p _
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        ring
    have hunion :
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) ∪
          (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬p.1 = p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hdisj :
        Disjoint
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
    have hne :
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬p.1 = p.2),
          (x p.1 ^ 2 + x p.2 ^ 2) =
        2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (x p.1 ^ 2 + x p.2 ^ 2) := by
      rw [← hunion, Finset.sum_union hdisj, ← hswap, two_mul]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n × Fin n)) (fun p => p.1 = p.2) (fun p => x p.1 ^ 2 + x p.2 ^ 2)
    have hdiag :
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2),
          (x p.1 ^ 2 + x p.2 ^ 2) = 2 * ∑ i : Fin n, x i ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp [two_mul, Finset.sum_add_distrib]
    have hall :
        ∑ p : Fin n × Fin n, (x p.1 ^ 2 + x p.2 ^ 2) =
        2 * (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    linarith

/-! ## Section 5: Venkov's Weight-12 Theta-Series Coefficient Formulas -/

/-- Venkov's weight-12 theta-series `q`-expansion identities: if `Θ = E₄³ + (r - 720) Δ` in
`ℤ⟦q⟧`, where `E₄` has initial coefficients `1, 240, 2160, 6720` and `Δ` has initial
coefficients `0, 1, -24, 252`, then the coefficients of `Θ` satisfy `a₀ = 1`, `a₁ = r`,
`a₂ = 196560 - 24 r`, and `a₃ = 16773120 + 252 r`. -/
theorem venkov_weight12_theta_coeffs (E4 Δ Θ : PowerSeries ℤ) (r : ℤ)
    (hE4_0 : PowerSeries.coeff 0 E4 = 1)
    (hE4_1 : PowerSeries.coeff 1 E4 = 240)
    (hE4_2 : PowerSeries.coeff 2 E4 = 2160)
    (hE4_3 : PowerSeries.coeff 3 E4 = 6720)
    (hΔ_0 : PowerSeries.coeff 0 Δ = 0)
    (hΔ_1 : PowerSeries.coeff 1 Δ = 1)
    (hΔ_2 : PowerSeries.coeff 2 Δ = -24)
    (hΔ_3 : PowerSeries.coeff 3 Δ = 252)
    (hΘ : Θ = E4 ^ 3 + PowerSeries.C (r - 720) * Δ) :
    PowerSeries.coeff 0 Θ = 1 ∧
    PowerSeries.coeff 1 Θ = r ∧
    PowerSeries.coeff 2 Θ = 196560 - 24 * r ∧
    PowerSeries.coeff 3 Θ = 16773120 + 252 * r := by
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hsq0 : PowerSeries.coeff 0 (E4 * E4) = 1 := by
    simp [PowerSeries.coeff_mul, h0, hE4_0]
  have hsq1 : PowerSeries.coeff 1 (E4 * E4) = 480 := by
    simp [PowerSeries.coeff_mul, h1, hE4_0, hE4_1]
  have hsq2 : PowerSeries.coeff 2 (E4 * E4) = 61920 := by
    simp [PowerSeries.coeff_mul, h2, hE4_0, hE4_1, hE4_2]
  have hsq3 : PowerSeries.coeff 3 (E4 * E4) = 1050240 := by
    simp [PowerSeries.coeff_mul, h3, hE4_0, hE4_1, hE4_2, hE4_3]
  have hΘ' : Θ = E4 * (E4 * E4) + PowerSeries.C (r - 720) * Δ := by
    rw [hΘ]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΘ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, h0]
    simp [hE4_0, hsq0, hΔ_0]
  · rw [hΘ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, h1]
    simp [hE4_0, hE4_1, hsq0, hsq1, hΔ_1]
  · rw [hΘ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, h2]
    simp [hE4_0, hE4_1, hE4_2, hsq0, hsq1, hsq2, hΔ_2]
    ring
  · rw [hΘ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, h3]
    simp [hE4_0, hE4_1, hE4_2, hE4_3, hsq0, hsq1, hsq2, hsq3, hΔ_3]
    ring

end PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas
