module

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Balas Disjunctive Programming and Extended Formulations

This module develops the algebraic, polyhedral, and duality theory of Balas disjunctive programs
for finite unions of nonnegative half-space polyhedra over linearly ordered fields `K` (including
`ℝ` and `ℚ`):

1. **Nonnegative half-space polyhedra and zero nonnegative recession**:
   `PaperLib.Optimization.nonnegHalfspacePolyhedron A b = {x : n → K | A *ᵥ x ≤ b ∧ 0 ≤ x}`, its
   convexity (`convex_nonnegHalfspacePolyhedron`), intersection identity with
   `Matrix.halfspacePolyhedron` over `ℝ` (`nonnegHalfspacePolyhedron_eq_halfspacePolyhedron_inter`),
   and `PaperLib.Optimization.HasZeroRecessionNonneg A` characterizing trivial recession cones
   `Set.recessionCone K (nonnegHalfspacePolyhedron A b) = ⊥` whenever
   `(nonnegHalfspacePolyhedron A b).Nonempty`.
2. **Disjunctive unions and Balas extended formulations**:
   `PaperLib.Optimization.disjunctiveUnion A b` for
   `⋃ h : ι, nonnegHalfspacePolyhedron (A h) (b h)`, Balas's perspective-lifted mixed-integer
   projection `PaperLib.Optimization.balasExtendedMIP A b`, its continuous linear relaxation
   `PaperLib.Optimization.balasExtendedLP A b`, elementary inclusions
   (`disjunctiveUnion_subset_balasExtendedMIP`, `balasExtendedMIP_subset_balasExtendedLP`), and
   convexity (`convex_balasExtendedLP`).
3. **Balas's Disjunctive Programming Theorem and dual multipliers**:
   - Exactness of the MIP lifting (`balasExtendedMIP_eq_disjunctiveUnion`) under
     `∀ h, HasZeroRecessionNonneg (A h)`.
   - Exact convex-hull representation (`balasExtendedLP_eq_convexHull`) showing
     `balasExtendedLP A b = convexHull K (disjunctiveUnion A b)` under
     `∀ h, HasZeroRecessionNonneg (A h)` (without assuming nonemptiness of the disjuncts).
   - Linear objective duality over `K` in both upper-bound and lower-bound forms
     (`forall_mem_disjunctiveUnion_dotProduct_le_iff_balasExtendedLP`,
     `forall_mem_disjunctiveUnion_le_dotProduct_iff_balasExtendedLP`).
   - Disjunctive polarity / Farkas multiplier characterizations for nonempty nonnegative polyhedra
     and disjunctive unions via `Matrix.farkas_affine`.
4. **Nontrivial `Fin 2 → ℝ` witnesses and sharpness counterexample**:
   - Positive and nonconvexity separation witness on `Fin 2 → ℝ` for
     `P₀ = {(0, 0)}` and `P₁ = [1, 2] × [0, 1]`, showing `(1 / 2, 0) ∈ balasExtendedLP A b` and
     `(1 / 2, 0) ∉ disjunctiveUnion A b`.
   - Sharpness counterexample when zero nonnegative recession fails (`P₀ = {(0, 0)}`,
     `P₁ = {x ≥ 0 | x 0 ≥ 1}`), showing `(0, 1) ∈ balasExtendedMIP A b`,
     `(0, 1) ∉ disjunctiveUnion A b`, and `(0, 1) ∉ convexHull ℝ (disjunctiveUnion A b)`.

## Main declarations

- `PaperLib.Optimization.nonnegHalfspacePolyhedron`,
  `PaperLib.Optimization.convex_nonnegHalfspacePolyhedron`,
  `PaperLib.Optimization.nonnegHalfspacePolyhedron_eq_halfspacePolyhedron_inter`,
  `PaperLib.Optimization.isClosed_nonnegHalfspacePolyhedron`.
- `PaperLib.Optimization.HasZeroRecessionNonneg`,
  `PaperLib.Optimization.HasZeroRecessionNonneg.eq_zero_of_le`,
  `PaperLib.Optimization.recessionCone_nonnegHalfspacePolyhedron`,
  `PaperLib.Optimization.hasZeroRecessionNonneg_iff_recessionCone_eq_bot`.
- `PaperLib.Optimization.disjunctiveUnion`,
  `PaperLib.Optimization.nonnegHalfspacePolyhedron_subset_disjunctiveUnion`,
  `PaperLib.Optimization.balasExtendedMIP`, `PaperLib.Optimization.balasExtendedLP`,
  `PaperLib.Optimization.disjunctiveUnion_subset_balasExtendedMIP`,
  `PaperLib.Optimization.balasExtendedMIP_subset_balasExtendedLP`,
  `PaperLib.Optimization.convex_balasExtendedLP`,
  `PaperLib.Optimization.convexHull_disjunctiveUnion_subset_balasExtendedLP`.
- `PaperLib.Optimization.balasExtendedMIP_eq_disjunctiveUnion`,
  `PaperLib.Optimization.balasExtendedLP_eq_convexHull`,
  `PaperLib.Optimization.forall_mem_disjunctiveUnion_dotProduct_le_iff_balasExtendedLP`,
  `PaperLib.Optimization.forall_mem_disjunctiveUnion_le_dotProduct_iff_balasExtendedLP`.
- `PaperLib.Optimization.forall_mem_nonnegHalfspacePolyhedron_dotProduct_le_iff_exists_dual`,
  `PaperLib.Optimization.forall_mem_disjunctiveUnion_dotProduct_le_iff_exists_dual`,
  `PaperLib.Optimization.forall_mem_balasExtendedLP_dotProduct_le_iff_exists_dual`.

## References

- E. Balas, *Disjunctive Programming*, Annals of Discrete Mathematics 5, 1979,
  `doi:10.1016/s0167-5060(08)70342-x`; SIAM J. Alg. Disc. Meth. 6, 1985, `doi:10.1137/0606047`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Nonnegative half-space polyhedra and zero nonnegative recession -/

section NonnegHalfspacePolyhedron

/-- The nonnegative half-space polyhedron `{x : n → K | A *ᵥ x ≤ b ∧ 0 ≤ x}` defined by a matrix
`A : Matrix m n K` and right-hand side `b : m → K`. -/
def nonnegHalfspacePolyhedron {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    (A : Matrix m n K) (b : m → K) : Set (n → K) :=
  {x | A *ᵥ x ≤ b ∧ 0 ≤ x}

/-- Definitional equality for `PaperLib.Optimization.nonnegHalfspacePolyhedron`. -/
lemma nonnegHalfspacePolyhedron_def {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    nonnegHalfspacePolyhedron A b = {x | A *ᵥ x ≤ b ∧ 0 ≤ x} := by
  rfl

/-- Membership in `PaperLib.Optimization.nonnegHalfspacePolyhedron A b` holds if and only if
`A *ᵥ x ≤ b ∧ 0 ≤ x`. -/
@[simp, grind =]
lemma mem_nonnegHalfspacePolyhedron_iff {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    x ∈ nonnegHalfspacePolyhedron A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x :=
  Iff.rfl

/-- Every nonnegative half-space polyhedron `nonnegHalfspacePolyhedron A b` is convex over any
ordered commutative semiring `K`. -/
theorem convex_nonnegHalfspacePolyhedron {K m n : Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    Convex K (nonnegHalfspacePolyhedron A b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_nonnegHalfspacePolyhedron_iff] at hx hy ⊢
  refine ⟨?_, add_nonneg (smul_nonneg ha hx.2) (smul_nonneg hc hy.2)⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  calc
    a • (A *ᵥ x) + c • (A *ᵥ y) ≤ a • b + c • b :=
      add_le_add (smul_le_smul_of_nonneg_left hx.1 ha) (smul_le_smul_of_nonneg_left hy.1 hc)
    _ = (a + c) • b := (add_smul a c b).symm
    _ = b := by rw [hac, one_smul]

/-- Over `ℝ`, `nonnegHalfspacePolyhedron A b` is the intersection of `A.halfspacePolyhedron b`
with the nonnegative orthant `Set.Ici (0 : n → ℝ)`. -/
theorem nonnegHalfspacePolyhedron_eq_halfspacePolyhedron_inter {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    nonnegHalfspacePolyhedron A b = A.halfspacePolyhedron b ∩ Set.Ici (0 : n → ℝ) := by
  ext x
  simp

/-- Over `ℝ`, every nonnegative half-space polyhedron `nonnegHalfspacePolyhedron A b` is closed in
the product topology on `n → ℝ`. -/
theorem isClosed_nonnegHalfspacePolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (nonnegHalfspacePolyhedron A b) := by
  rw [nonnegHalfspacePolyhedron_eq_halfspacePolyhedron_inter]
  exact (A.isClosed_halfspacePolyhedron b).inter isClosed_Ici

/-- A matrix `A : Matrix m n K` satisfies the zero nonnegative recession property if `0` is the
only nonnegative vector `x : n → K` with `A *ᵥ x ≤ 0`. -/
def HasZeroRecessionNonneg {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    (A : Matrix m n K) : Prop :=
  ∀ x : n → K, 0 ≤ x → A *ᵥ x ≤ 0 → x = 0

/-- Definitional equality for `PaperLib.Optimization.HasZeroRecessionNonneg`. -/
lemma hasZeroRecessionNonneg_def {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    (A : Matrix m n K) :
    HasZeroRecessionNonneg A = (∀ x : n → K, 0 ≤ x → A *ᵥ x ≤ 0 → x = 0) := by
  rfl

/-- Unfolding characterization of `PaperLib.Optimization.HasZeroRecessionNonneg`. -/
lemma hasZeroRecessionNonneg_iff {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    {A : Matrix m n K} :
    HasZeroRecessionNonneg A ↔ ∀ x : n → K, 0 ≤ x → A *ᵥ x ≤ 0 → x = 0 :=
  Iff.rfl

/-- Any nonnegative vector `x` satisfying `A *ᵥ x ≤ 0` vanishes under
`HasZeroRecessionNonneg A`. -/
theorem HasZeroRecessionNonneg.eq_zero_of_le {K m n : Type*} [Semiring K] [LE K] [Fintype n]
    {A : Matrix m n K} (hA : HasZeroRecessionNonneg A) {x : n → K}
    (hx : 0 ≤ x) (hAx : A *ᵥ x ≤ 0) :
    x = 0 :=
  hA x hx hAx

/-- The recession cone of a nonempty nonnegative half-space polyhedron
`nonnegHalfspacePolyhedron A b` over a linearly ordered field `K` is the homogeneous nonnegative
cone `nonnegHalfspacePolyhedron A 0`. -/
theorem recessionCone_nonnegHalfspacePolyhedron {K m n : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype n]
    {A : Matrix m n K} {b : m → K} (hne : (nonnegHalfspacePolyhedron A b).Nonempty) :
    (Set.recessionCone K (nonnegHalfspacePolyhedron A b) : Set (n → K)) =
      nonnegHalfspacePolyhedron A 0 := by
  let g : m ⊕ n → ((n → K) →ᵃ[K] K) :=
    Sum.elim
      (fun i ↦ (LinearMap.proj i ∘ₗ A.mulVecLin).toAffineMap - AffineMap.const K (n → K) (b i))
      (fun j ↦ -(LinearMap.proj j : (n → K) →ₗ[K] K).toAffineMap)
  have hcarrier : nonnegHalfspacePolyhedron A b = {x : n → K | ∀ r, g r x ≤ 0} := by
    ext x
    simp [g, Sum.forall, Pi.le_def]
  rw [hcarrier, Set.recessionCone_setOf_forall_eq g (hcarrier ▸ hne)]
  ext v
  simp [g, Sum.forall, Pi.le_def]

/-- For a nonempty nonnegative half-space polyhedron `nonnegHalfspacePolyhedron A b` over a
linearly ordered field `K` (in particular over `ℝ`), `HasZeroRecessionNonneg A` holds if and only
if its recession cone is trivial (`⊥`). -/
theorem hasZeroRecessionNonneg_iff_recessionCone_eq_bot {K m n : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype n]
    {A : Matrix m n K} {b : m → K} (hne : (nonnegHalfspacePolyhedron A b).Nonempty) :
    HasZeroRecessionNonneg A ↔ Set.recessionCone K (nonnegHalfspacePolyhedron A b) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro hA v hv
    have hv' : v ∈ (Set.recessionCone K (nonnegHalfspacePolyhedron A b) : Set (n → K)) := hv
    rw [recessionCone_nonnegHalfspacePolyhedron hne, mem_nonnegHalfspacePolyhedron_iff] at hv'
    exact hA.eq_zero_of_le hv'.2 hv'.1
  · intro hbot v hv hAv
    refine hbot v ?_
    change v ∈ (Set.recessionCone K (nonnegHalfspacePolyhedron A b) : Set (n → K))
    rw [recessionCone_nonnegHalfspacePolyhedron hne, mem_nonnegHalfspacePolyhedron_iff]
    exact ⟨hAv, hv⟩

end NonnegHalfspacePolyhedron

/-! ### 2. Disjunctive unions and Balas extended formulations -/

section ExtendedFormulations

/-- The disjunctive union `⋃ h : ι, nonnegHalfspacePolyhedron (A h) (b h)` of a family of
nonnegative half-space polyhedra. -/
def disjunctiveUnion {K ι n : Type*} {m : ι → Type*} [Semiring K] [LE K] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) : Set (n → K) :=
  ⋃ h : ι, nonnegHalfspacePolyhedron (A h) (b h)

/-- Definitional equality for `PaperLib.Optimization.disjunctiveUnion`. -/
lemma disjunctiveUnion_def {K ι n : Type*} {m : ι → Type*} [Semiring K] [LE K] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    disjunctiveUnion A b = ⋃ h : ι, nonnegHalfspacePolyhedron (A h) (b h) := by
  rfl

/-- Membership in `PaperLib.Optimization.disjunctiveUnion A b` holds if and only if `x` is
nonnegative and satisfies `A h *ᵥ x ≤ b h` for at least one disjunct `h : ι`. -/
lemma mem_disjunctiveUnion_iff {K ι n : Type*} {m : ι → Type*} [Semiring K] [LE K] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K} {x : n → K} :
    x ∈ disjunctiveUnion A b ↔ (∃ h : ι, A h *ᵥ x ≤ b h) ∧ 0 ≤ x := by
  simp only [disjunctiveUnion, Set.mem_iUnion, mem_nonnegHalfspacePolyhedron_iff,
    exists_and_right]

/-- Each constituent nonnegative half-space polyhedron is contained in `disjunctiveUnion A b`. -/
lemma nonnegHalfspacePolyhedron_subset_disjunctiveUnion {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) (h : ι) :
    nonnegHalfspacePolyhedron (A h) (b h) ⊆ disjunctiveUnion A b :=
  Set.subset_iUnion (fun i ↦ nonnegHalfspacePolyhedron (A i) (b i)) h

/-- The projection onto `n → K` of Balas's extended mixed-integer formulation for the disjunctive
union `disjunctiveUnion A b`. -/
def balasExtendedMIP {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) : Set (n → K) :=
  {x | ∃ (x' : ι → (n → K)) (z : ι → K),
    (∀ h, z h = 0 ∨ z h = 1) ∧
    (∀ h, 0 ≤ x' h) ∧
    x = ∑ h, x' h ∧
    ∑ h, z h = 1 ∧
    (∀ h, A h *ᵥ x' h ≤ z h • b h)}

/-- Definitional equality for `PaperLib.Optimization.balasExtendedMIP`. -/
lemma balasExtendedMIP_def {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    balasExtendedMIP A b =
      {x | ∃ (x' : ι → (n → K)) (z : ι → K),
        (∀ h, z h = 0 ∨ z h = 1) ∧
        (∀ h, 0 ≤ x' h) ∧
        x = ∑ h, x' h ∧
        ∑ h, z h = 1 ∧
        (∀ h, A h *ᵥ x' h ≤ z h • b h)} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.balasExtendedMIP`. -/
lemma mem_balasExtendedMIP_iff {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K} {x : n → K} :
    x ∈ balasExtendedMIP A b ↔
      ∃ (x' : ι → (n → K)) (z : ι → K),
        (∀ h, z h = 0 ∨ z h = 1) ∧
        (∀ h, 0 ≤ x' h) ∧
        x = ∑ h, x' h ∧
        ∑ h, z h = 1 ∧
        (∀ h, A h *ᵥ x' h ≤ z h • b h) :=
  Iff.rfl

/-- The projection onto `n → K` of Balas's extended linear programming relaxation for the
disjunctive union `disjunctiveUnion A b`. -/
def balasExtendedLP {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) : Set (n → K) :=
  {x | ∃ (x' : ι → (n → K)) (z : ι → K),
    (∀ h, 0 ≤ z h ∧ z h ≤ 1) ∧
    (∀ h, 0 ≤ x' h) ∧
    x = ∑ h, x' h ∧
    ∑ h, z h = 1 ∧
    (∀ h, A h *ᵥ x' h ≤ z h • b h)}

/-- Definitional equality for `PaperLib.Optimization.balasExtendedLP`. -/
lemma balasExtendedLP_def {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    balasExtendedLP A b =
      {x | ∃ (x' : ι → (n → K)) (z : ι → K),
        (∀ h, 0 ≤ z h ∧ z h ≤ 1) ∧
        (∀ h, 0 ≤ x' h) ∧
        x = ∑ h, x' h ∧
        ∑ h, z h = 1 ∧
        (∀ h, A h *ᵥ x' h ≤ z h • b h)} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.balasExtendedLP`. -/
lemma mem_balasExtendedLP_iff {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [LE K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K} {x : n → K} :
    x ∈ balasExtendedLP A b ↔
      ∃ (x' : ι → (n → K)) (z : ι → K),
        (∀ h, 0 ≤ z h ∧ z h ≤ 1) ∧
        (∀ h, 0 ≤ x' h) ∧
        x = ∑ h, x' h ∧
        ∑ h, z h = 1 ∧
        (∀ h, A h *ᵥ x' h ≤ z h • b h) :=
  Iff.rfl

/-- Every point of `disjunctiveUnion A b` belongs to `balasExtendedMIP A b` unconditionally. -/
theorem disjunctiveUnion_subset_balasExtendedMIP {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [PartialOrder K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    disjunctiveUnion A b ⊆ balasExtendedMIP A b := by
  classical
  intro x hx
  rw [mem_disjunctiveUnion_iff] at hx
  rcases hx with ⟨⟨h₀, hAx⟩, hx0⟩
  refine ⟨fun h ↦ if h = h₀ then x else 0, fun h ↦ if h = h₀ then 1 else 0,
    fun h ↦ by by_cases hh : h = h₀ <;> simp [hh],
    fun h ↦ by by_cases hh : h = h₀ <;> simp [hh, hx0], ?_, ?_, fun h ↦ ?_⟩
  · simp
  · simp
  · by_cases hh : h = h₀
    · subst hh
      simpa [one_smul] using hAx
    · simp [hh]

/-- Relaxing binary variables `z h ∈ {0, 1}` to `0 ≤ z h ≤ 1` embeds `balasExtendedMIP A b`
into `balasExtendedLP A b`. -/
theorem balasExtendedMIP_subset_balasExtendedLP {K ι n : Type*} {m : ι → Type*}
    [Semiring K] [PartialOrder K] [IsOrderedRing K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    balasExtendedMIP A b ⊆ balasExtendedLP A b := by
  rintro x ⟨x', z, hz, hx', hx_eq, hz_sum, hAx'⟩
  refine ⟨x', z, fun h ↦ ?_, hx', hx_eq, hz_sum, hAx'⟩
  rcases hz h with h0 | h1
  · exact ⟨h0 ▸ le_rfl, h0 ▸ zero_le_one⟩
  · exact ⟨h1 ▸ zero_le_one, h1 ▸ le_rfl⟩

/-- The projection `balasExtendedLP A b` of Balas's extended LP relaxation is convex over any
ordered commutative semiring `K`. -/
theorem convex_balasExtendedLP {K ι n : Type*} {m : ι → Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    Convex K (balasExtendedLP A b) := by
  rintro x₁ ⟨x'₁, z₁, hz₁, hx'₁, hx₁_eq, hz₁_sum, hAx'₁⟩
    x₂ ⟨x'₂, z₂, hz₂, hx'₂, hx₂_eq, hz₂_sum, hAx'₂⟩ a c ha hc hac
  refine ⟨fun h ↦ a • x'₁ h + c • x'₂ h, fun h ↦ a * z₁ h + c * z₂ h, fun h ↦ ⟨?_, ?_⟩,
    fun h ↦ add_nonneg (smul_nonneg ha (hx'₁ h)) (smul_nonneg hc (hx'₂ h)), ?_, ?_, fun h ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hz₁ h).1) (mul_nonneg hc (hz₂ h).1)
  · calc
      a * z₁ h + c * z₂ h ≤ a * 1 + c * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₁ h).2 ha) (mul_le_mul_of_nonneg_left (hz₂ h).2 hc)
      _ = 1 := by rw [mul_one, mul_one, hac]
  · rw [hx₁_eq, hx₂_eq, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
  · calc
      ∑ h, (a * z₁ h + c * z₂ h) = a * ∑ h, z₁ h + c * ∑ h, z₂ h := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by rw [hz₁_sum, hz₂_sum, mul_one, mul_one, hac]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      a • (A h *ᵥ x'₁ h) + c • (A h *ᵥ x'₂ h) ≤ a • (z₁ h • b h) + c • (z₂ h • b h) :=
        add_le_add (smul_le_smul_of_nonneg_left (hAx'₁ h) ha)
          (smul_le_smul_of_nonneg_left (hAx'₂ h) hc)
      _ = (a * z₁ h + c * z₂ h) • b h := by rw [smul_smul, smul_smul, ← add_smul]

/-- The convex hull of `disjunctiveUnion A b` is always contained in `balasExtendedLP A b`. -/
theorem convexHull_disjunctiveUnion_subset_balasExtendedLP {K ι n : Type*} {m : ι → Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Fintype ι] [Fintype n]
    (A : ∀ h : ι, Matrix (m h) n K) (b : ∀ h : ι, m h → K) :
    convexHull K (disjunctiveUnion A b) ⊆ balasExtendedLP A b :=
  convexHull_min
    ((disjunctiveUnion_subset_balasExtendedMIP A b).trans
      (balasExtendedMIP_subset_balasExtendedLP A b))
    (convex_balasExtendedLP A b)

end ExtendedFormulations

/-! ### 3. Balas's Disjunctive Programming Theorem and dual multipliers -/

section BalasTheorem

private lemma forall_mem_convexHull_dotProduct_le_iff {K n : Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Fintype n]
    (s : Set (n → K)) (c : n → K) (α : K) :
    (∀ x ∈ convexHull K s, c ⬝ᵥ x ≤ α) ↔ (∀ x ∈ s, c ⬝ᵥ x ≤ α) := by
  refine ⟨fun h x hx ↦ h x (subset_convexHull K s hx), fun h x hx ↦ ?_⟩
  have hconv : Convex K {y : n → K | c ⬝ᵥ y ≤ α} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * (c ⬝ᵥ y₁) + b * (c ⬝ᵥ y₂) ≤ a * α + b * α :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ = α := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun y hy ↦ h y hy) hconv hx

private lemma forall_mem_convexHull_le_dotProduct_iff {K n : Type*}
    [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Fintype n]
    (s : Set (n → K)) (c : n → K) (α : K) :
    (∀ x ∈ convexHull K s, α ≤ c ⬝ᵥ x) ↔ (∀ x ∈ s, α ≤ c ⬝ᵥ x) := by
  refine ⟨fun h x hx ↦ h x (subset_convexHull K s hx), fun h x hx ↦ ?_⟩
  have hconv : Convex K {y : n → K | α ≤ c ⬝ᵥ y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      α = a * α + b * α := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (c ⬝ᵥ y₁) + b * (c ⬝ᵥ y₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  exact convexHull_min (fun y hy ↦ h y hy) hconv hx

/-- **Balas's Extended MIP Exactness Theorem.** Over a strictly ordered ring `K`, if every
constraint matrix `A h` has zero nonnegative recession (`HasZeroRecessionNonneg (A h)`), then the
extended mixed-integer projection `balasExtendedMIP A b` equals `disjunctiveUnion A b`. -/
theorem balasExtendedMIP_eq_disjunctiveUnion {K ι n : Type*} {m : ι → Type*}
    [Ring K] [PartialOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hrec : ∀ h, HasZeroRecessionNonneg (A h)) :
    balasExtendedMIP A b = disjunctiveUnion A b := by
  classical
  refine Set.Subset.antisymm ?_ (disjunctiveUnion_subset_balasExtendedMIP A b)
  rintro x ⟨x', z, hz, hx', hx_eq, hz_sum, hAx'⟩
  have hz_nonneg : ∀ h, 0 ≤ z h := fun h ↦ by
    rcases hz h with h0 | h1
    · exact h0 ▸ le_rfl
    · exact h1 ▸ zero_le_one
  have hex : ∃ h₀ : ι, z h₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ h : ι, z h = 0 := Finset.sum_eq_zero fun h _ ↦ hnone h
    rw [hzero] at hz_sum
    exact zero_ne_one hz_sum
  obtain ⟨h₀, hh₀⟩ := hex
  have hz₀ : z h₀ = 1 := (hz h₀).resolve_left hh₀
  have hz_erase : ∑ h ∈ Finset.univ.erase h₀, z h = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ h₀)
    rw [hz₀, hz_sum] at hsplit
    exact add_eq_left.mp hsplit
  have hz_other : ∀ h, h ≠ h₀ → z h = 0 := fun h hne ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hz_nonneg i).mp hz_erase h
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ h⟩)
  have hx'_other : ∀ h, h ≠ h₀ → x' h = 0 := fun h hne ↦ by
    apply (hrec h).eq_zero_of_le (hx' h)
    simpa [hz_other h hne] using hAx' h
  have hx_single : x = x' h₀ := by
    rw [hx_eq, ← Finset.add_sum_erase Finset.univ x' (Finset.mem_univ h₀)]
    have hsum_zero : ∑ h ∈ Finset.univ.erase h₀, x' h = 0 :=
      Finset.sum_eq_zero fun h hh ↦ hx'_other h (Finset.mem_erase.mp hh).1
    rw [hsum_zero, add_zero]
  refine nonnegHalfspacePolyhedron_subset_disjunctiveUnion A b h₀ ?_
  rw [hx_single, mem_nonnegHalfspacePolyhedron_iff]
  refine ⟨?_, hx' h₀⟩
  simpa [hz₀, one_smul] using hAx' h₀

/-- **Balas's Convex-Hull Theorem.** Over a linearly ordered field `K`, if every constraint matrix
`A h` has zero nonnegative recession (`HasZeroRecessionNonneg (A h)`), then the projection
`balasExtendedLP A b` of Balas's extended LP relaxation equals
`convexHull K (disjunctiveUnion A b)`. No nonemptiness assumption on the disjuncts is needed. -/
theorem balasExtendedLP_eq_convexHull {K ι n : Type*} {m : ι → Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hrec : ∀ h, HasZeroRecessionNonneg (A h)) :
    balasExtendedLP A b = convexHull K (disjunctiveUnion A b) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_disjunctiveUnion_subset_balasExtendedLP A b)
  rintro x ⟨x', z, hz, hx', hx_eq, hz_sum, hAx'⟩
  let S : Finset ι := Finset.univ.filter fun h ↦ z h ≠ 0
  have hx'_zero : ∀ h, h ∉ S → x' h = 0 := fun h hS ↦ by
    have hz0 : z h = 0 := by
      simpa [S] using hS
    apply (hrec h).eq_zero_of_le (hx' h)
    simpa [hz0] using hAx' h
  have hS_sum_z : ∑ h ∈ S, z h = 1 := by
    rw [← hz_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hS ↦ ?_
    simpa [S] using hS
  have hS_sum_x' : ∑ h ∈ S, x' h = x := by
    rw [hx_eq]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun h _ hS ↦ hx'_zero h hS
  let y : ι → (n → K) := fun h ↦ (z h)⁻¹ • x' h
  have hy_mem : ∀ h ∈ S, y h ∈ disjunctiveUnion A b := fun h hS ↦ by
    have hz_ne : z h ≠ 0 := (Finset.mem_filter.mp hS).2
    have hz_pos : 0 < z h := lt_of_le_of_ne (hz h).1 hz_ne.symm
    refine nonnegHalfspacePolyhedron_subset_disjunctiveUnion A b h ?_
    rw [mem_nonnegHalfspacePolyhedron_iff]
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr hz_pos.le) (hx' h)⟩
    dsimp [y]
    rw [Matrix.mulVec_smul]
    calc
      (z h)⁻¹ • (A h *ᵥ x' h) ≤ (z h)⁻¹ • (z h • b h) :=
        smul_le_smul_of_nonneg_left (hAx' h) (inv_nonneg.mpr hz_pos.le)
      _ = b h := by rw [smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
  have hcomb : S.centerMass z y = x := by
    rw [Finset.centerMass_eq_of_sum_1 S y hS_sum_z, ← hS_sum_x']
    refine Finset.sum_congr rfl fun h hS ↦ ?_
    have hz_ne : z h ≠ 0 := (Finset.mem_filter.mp hS).2
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  rw [← hcomb]
  exact S.centerMass_mem_convexHull (fun h _ ↦ (hz h).1) (hS_sum_z.symm ▸ zero_lt_one) hy_mem

/-- **Balas Linear Objective Duality (Upper-Bound Form).** Over a linearly ordered field `K`,
assuming `∀ h, HasZeroRecessionNonneg (A h)`, a linear inequality `c ⬝ᵥ x ≤ α` holds for every
`x ∈ disjunctiveUnion A b` if and only if it holds for every `x ∈ balasExtendedLP A b`. -/
theorem forall_mem_disjunctiveUnion_dotProduct_le_iff_balasExtendedLP {K ι n : Type*}
    {m : ι → Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hrec : ∀ h, HasZeroRecessionNonneg (A h)) (c : n → K) (α : K) :
    (∀ x ∈ disjunctiveUnion A b, c ⬝ᵥ x ≤ α) ↔ (∀ x ∈ balasExtendedLP A b, c ⬝ᵥ x ≤ α) := by
  rw [balasExtendedLP_eq_convexHull hrec,
    forall_mem_convexHull_dotProduct_le_iff (disjunctiveUnion A b) c α]

/-- **Balas Linear Objective Duality (Lower-Bound Form).** Over a linearly ordered field `K`,
assuming `∀ h, HasZeroRecessionNonneg (A h)`, a linear inequality `α ≤ c ⬝ᵥ x` holds for every
`x ∈ disjunctiveUnion A b` if and only if it holds for every `x ∈ balasExtendedLP A b`. -/
theorem forall_mem_disjunctiveUnion_le_dotProduct_iff_balasExtendedLP {K ι n : Type*}
    {m : ι → Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype n]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hrec : ∀ h, HasZeroRecessionNonneg (A h)) (c : n → K) (α : K) :
    (∀ x ∈ disjunctiveUnion A b, α ≤ c ⬝ᵥ x) ↔ (∀ x ∈ balasExtendedLP A b, α ≤ c ⬝ᵥ x) := by
  rw [balasExtendedLP_eq_convexHull hrec,
    forall_mem_convexHull_le_dotProduct_iff (disjunctiveUnion A b) c α]

/-- **Farkas Polarity on a Nonempty Nonnegative Polyhedron.** Over a linearly ordered field `K`, if
`nonnegHalfspacePolyhedron A b` is nonempty, then `c ⬝ᵥ x ≤ α` holds on
`nonnegHalfspacePolyhedron A b` if and only if there exists `u ≥ 0` with `c ≤ Aᵀ *ᵥ u` and
`u ⬝ᵥ b ≤ α`. -/
theorem forall_mem_nonnegHalfspacePolyhedron_dotProduct_le_iff_exists_dual {K m n : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {A : Matrix m n K} {b : m → K} (hne : (nonnegHalfspacePolyhedron A b).Nonempty)
    (c : n → K) (α : K) :
    (∀ x ∈ nonnegHalfspacePolyhedron A b, c ⬝ᵥ x ≤ α) ↔
      ∃ u : m → K, 0 ≤ u ∧ c ≤ Aᵀ *ᵥ u ∧ u ⬝ᵥ b ≤ α := by
  classical
  let M : Matrix (m ⊕ n) n K :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun j' ↦ if j' = j then (-1 : K) else 0) r
  let d : m ⊕ n → K := Sum.elim b 0
  have hM : ∀ x : n → K, M *ᵥ x ≤ d ↔ x ∈ nonnegHalfspacePolyhedron A b := fun x ↦ by
    rw [mem_nonnegHalfspacePolyhedron_iff]
    refine ⟨fun hMx ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hAx, hx0⟩ r ↦ ?_⟩
    · simpa [M, d, Matrix.mulVec, dotProduct] using hMx (Sum.inl i)
    · have hj := hMx (Sum.inr j)
      simp only [M, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] at hj
      exact neg_nonpos.mp (by simpa using hj)
    · cases r with
      | inl i => simpa [M, d, Matrix.mulVec, dotProduct] using hAx i
      | inr j => simpa [M, d, Matrix.mulVec, dotProduct] using neg_nonpos.mpr (hx0 j)
  have hM_ne : ∃ x : n → K, M *ᵥ x ≤ d := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hM x).mpr hx⟩
  have hMt (w : m ⊕ n → K) (j : n) :
      (Mᵀ *ᵥ w) j = (Aᵀ *ᵥ fun i ↦ w (Sum.inl i)) j - w (Sum.inr j) := by
    simp [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      sub_eq_add_neg]
  have hfarkas := M.farkas_affine hM_ne c α
  have hforall : (∀ x ∈ nonnegHalfspacePolyhedron A b, c ⬝ᵥ x ≤ α) ↔
      ∀ x : n → K, M *ᵥ x ≤ d → c ⬝ᵥ x ≤ α :=
    forall_congr' fun x ↦ ⟨fun h hx ↦ h ((hM x).mp hx), fun h hx ↦ h ((hM x).mpr hx)⟩
  rw [hforall, hfarkas]
  constructor
  · rintro ⟨w, hw0, hMw, hwd⟩
    refine ⟨fun i ↦ w (Sum.inl i), fun i ↦ hw0 (Sum.inl i), fun j ↦ ?_, ?_⟩
    · have hj := congrFun hMw j
      rw [hMt] at hj
      have hw_nonneg : 0 ≤ w (Sum.inr j) := hw0 (Sum.inr j)
      linarith
    · have hdot : w ⬝ᵥ d = (fun i ↦ w (Sum.inl i)) ⬝ᵥ b := by
        simp [d, dotProduct, Fintype.sum_sum_type]
      rwa [← hdot]
  · rintro ⟨u, hu0, hAu, hub⟩
    refine ⟨Sum.elim u (Aᵀ *ᵥ u - c), fun r ↦ ?_, ?_, ?_⟩
    · cases r with
      | inl i => exact hu0 i
      | inr j => exact sub_nonneg.mpr (hAu j)
    · ext j
      rw [hMt]
      simp
    · simpa [d, dotProduct, Fintype.sum_sum_type] using hub

/-- **Balas Disjunctive Polarity (Farkas Multiplier Characterization).** Over a linearly ordered
field `K`, if every constituent `nonnegHalfspacePolyhedron (A h) (b h)` is nonempty, then a linear
inequality `c ⬝ᵥ x ≤ α` is valid on `disjunctiveUnion A b` if and only if for each `h : ι` there
exists a nonnegative dual multiplier `u : m h → K` with `c ≤ (A h)ᵀ *ᵥ u` and `u ⬝ᵥ b h ≤ α`. -/
theorem forall_mem_disjunctiveUnion_dotProduct_le_iff_exists_dual {K ι n : Type*} {m : ι → Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype n] [∀ h, Fintype (m h)]
    {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hne : ∀ h : ι, (nonnegHalfspacePolyhedron (A h) (b h)).Nonempty) (c : n → K) (α : K) :
    (∀ x ∈ disjunctiveUnion A b, c ⬝ᵥ x ≤ α) ↔
      ∀ h : ι, ∃ u : m h → K, 0 ≤ u ∧ c ≤ (A h)ᵀ *ᵥ u ∧ u ⬝ᵥ b h ≤ α := by
  have hsplit : (∀ x ∈ disjunctiveUnion A b, c ⬝ᵥ x ≤ α) ↔
      ∀ h : ι, ∀ x ∈ nonnegHalfspacePolyhedron (A h) (b h), c ⬝ᵥ x ≤ α := by
    refine ⟨fun H h x hx ↦ H x (nonnegHalfspacePolyhedron_subset_disjunctiveUnion A b h hx),
      fun H x hx ↦ ?_⟩
    obtain ⟨h, hx_mem⟩ := Set.mem_iUnion.mp hx
    exact H h x hx_mem
  rw [hsplit]
  exact forall_congr' fun h ↦
    forall_mem_nonnegHalfspacePolyhedron_dotProduct_le_iff_exists_dual (hne h) c α

/-- Combined Balas LP duality and Farkas multiplier characterization: under both nonemptiness
and zero nonnegative recession of every constituent polyhedron, a linear inequality `c ⬝ᵥ x ≤ α`
holds on `balasExtendedLP A b` if and only if each disjunct admits a nonnegative dual certificate
`u : m h → K` with `c ≤ (A h)ᵀ *ᵥ u` and `u ⬝ᵥ b h ≤ α`. -/
theorem forall_mem_balasExtendedLP_dotProduct_le_iff_exists_dual {K ι n : Type*} {m : ι → Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype n]
    [∀ h, Fintype (m h)] {A : ∀ h : ι, Matrix (m h) n K} {b : ∀ h : ι, m h → K}
    (hne : ∀ h : ι, (nonnegHalfspacePolyhedron (A h) (b h)).Nonempty)
    (hrec : ∀ h : ι, HasZeroRecessionNonneg (A h)) (c : n → K) (α : K) :
    (∀ x ∈ balasExtendedLP A b, c ⬝ᵥ x ≤ α) ↔
      ∀ h : ι, ∃ u : m h → K, 0 ≤ u ∧ c ≤ (A h)ᵀ *ᵥ u ∧ u ⬝ᵥ b h ≤ α := by
  rw [← forall_mem_disjunctiveUnion_dotProduct_le_iff_balasExtendedLP hrec c α]
  exact forall_mem_disjunctiveUnion_dotProduct_le_iff_exists_dual hne c α

end BalasTheorem

/-! ### 4. Nontrivial `Fin 2 → ℝ` witnesses and sharpness counterexample -/

section Witnesses

/-- **Positive & nonconvexity separation witness on `Fin 2 → ℝ`.** For the disjunctive pair
`P₀ = {(0, 0)}` and `P₁ = [1, 2] × [0, 1]`, both matrices satisfy `HasZeroRecessionNonneg`,
`balasExtendedMIP A b = disjunctiveUnion A b`,
`balasExtendedLP A b = convexHull ℝ (disjunctiveUnion A b)`, and the midpoint `(1 / 2, 0)` belongs
to `balasExtendedLP A b` (hence to `convexHull ℝ (disjunctiveUnion A b)`) while lying outside
`disjunctiveUnion A b`. -/
private theorem exists_nontrivial_disjunctive_nonconvex_witness :
    ∃ (A : ∀ _ : Fin 2, Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 2 → (Fin 3 → ℝ))
      (x : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        nonnegHalfspacePolyhedron (A 0) (b 0) = {(0 : Fin 2 → ℝ)} ∧
        nonnegHalfspacePolyhedron (A 1) (b 1) =
          {y : Fin 2 → ℝ | 1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} ∧
        (∀ h : Fin 2, HasZeroRecessionNonneg (A h)) ∧
        balasExtendedMIP A b = disjunctiveUnion A b ∧
        balasExtendedLP A b = convexHull ℝ (disjunctiveUnion A b) ∧
        x ∈ balasExtendedLP A b ∧
        x ∉ disjunctiveUnion A b := by
  let A₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1 else if i.val = 1 ∧ j.val = 1 then 1 else 0
  let b₀ : Fin 3 → ℝ := 0
  let A₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then -1
    else if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 2 ∧ j.val = 1 then 1
    else 0
  let b₁ : Fin 3 → ℝ := fun i ↦
    if i.val = 0 then -1 else if i.val = 1 then 2 else 1
  let A : ∀ _ : Fin 2, Matrix (Fin 3) (Fin 2) ℝ := fun h ↦ if h.val = 0 then A₀ else A₁
  let b : Fin 2 → (Fin 3 → ℝ) := fun h ↦ if h.val = 0 then b₀ else b₁
  let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then (1 / 2 : ℝ) else 0
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
  have hP₀ : nonnegHalfspacePolyhedron (A 0) (b 0) = {(0 : Fin 2 → ℝ)} := by
    ext y
    simp only [A, b, A₀, b₀, Fin.val_zero, ↓reduceIte, mem_nonnegHalfspacePolyhedron_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAy, hy0⟩
      ext j
      rcases hfin2 j with rfl | rfl
      · have h0 := hAy 0
        have hyj := hy0 0
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 hyj
        simp only [Pi.zero_apply]
        linarith
      · have h1 := hAy 1
        have hyj := hy0 1
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 hyj
        simp only [Pi.zero_apply]
        linarith
    · rintro rfl
      simp
  have hP₁ : nonnegHalfspacePolyhedron (A 1) (b 1) =
      {y : Fin 2 → ℝ | 1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} := by
    ext y
    simp only [A, b, A₁, b₁, Fin.val_one, one_ne_zero, ↓reduceIte,
      mem_nonnegHalfspacePolyhedron_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hAy, hy0⟩
      have r0 := hAy 0
      have r1 := hAy 1
      have r2 := hAy 2
      have hy1 := hy0 1
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at r0 r1 r2 hy1
      exact ⟨by linarith, by linarith, hy1, by linarith⟩
    · rintro ⟨hy0_ge, hy0_le, hy1_ge, hy1_le⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rcases hfin3 i with rfl | rfl | rfl <;>
          norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
      · rcases hfin2 j with rfl | rfl <;> norm_num <;> linarith
  have hrec : ∀ h : Fin 2, HasZeroRecessionNonneg (A h) := by
    intro h y hy0 hAy
    rcases hfin2 h with rfl | rfl
    · have h0 := hAy 0
      have h1 := hAy 1
      have hy0_0 := hy0 0
      have hy0_1 := hy0 1
      norm_num [A, A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 hy0_0 hy0_1
      ext j
      rcases hfin2 j with rfl | rfl <;> simp <;> linarith
    · have h1 := hAy 1
      have h2 := hAy 2
      have hy0_0 := hy0 0
      have hy0_1 := hy0 1
      norm_num [A, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 hy0_0 hy0_1
      ext j
      rcases hfin2 j with rfl | rfl <;> simp <;> linarith
  have hx_lp : x ∈ balasExtendedLP A b := by
    let x' : Fin 2 → (Fin 2 → ℝ) := fun h ↦ if h.val = 0 then 0 else x
    let z : Fin 2 → ℝ := fun _ ↦ 1 / 2
    refine ⟨x', z, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun h j ↦ ?_, ?_, ?_, fun h i ↦ ?_⟩
    · fin_cases h <;> fin_cases j <;> norm_num [x', x]
    · ext j
      fin_cases j <;> simp [x', x, Fin.sum_univ_two]
    · simp [z]
    · fin_cases h <;> fin_cases i <;>
        norm_num [A, b, A₀, A₁, b₀, b₁, x', x, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_not : x ∉ disjunctiveUnion A b := by
    intro hx_union
    obtain ⟨h, hx_mem⟩ := Set.mem_iUnion.mp hx_union
    rcases hfin2 h with rfl | rfl
    · rw [hP₀, Set.mem_singleton_iff] at hx_mem
      have hx0 := congrFun hx_mem 0
      norm_num [x] at hx0
    · rw [hP₁, Set.mem_ofPred_eq] at hx_mem
      norm_num [x] at hx_mem
  exact ⟨A, b, x, inferInstance, hP₀, hP₁, hrec,
    balasExtendedMIP_eq_disjunctiveUnion hrec,
    balasExtendedLP_eq_convexHull hrec, hx_lp, hx_not⟩

/-- **Sharpness counterexample when `HasZeroRecessionNonneg` fails.** For `P₀ = {(0, 0)}` and the
unbounded nonnegative half-plane `P₁ = {y : Fin 2 → ℝ | 0 ≤ y ∧ 1 ≤ y 0}`, `A 1` fails
`HasZeroRecessionNonneg` along `(0, 1)`, and the point `(0, 1)` belongs to
`balasExtendedMIP A b` (and `balasExtendedLP A b`) while lying outside both `disjunctiveUnion A b`
and `convexHull ℝ (disjunctiveUnion A b)`. -/
private theorem exists_nontrivial_zeroRecession_sharpness_witness :
    ∃ (A : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → (Fin 2 → ℝ))
      (x : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        nonnegHalfspacePolyhedron (A 0) (b 0) = {(0 : Fin 2 → ℝ)} ∧
        nonnegHalfspacePolyhedron (A 1) (b 1) = {y : Fin 2 → ℝ | 0 ≤ y ∧ 1 ≤ y 0} ∧
        HasZeroRecessionNonneg (A 0) ∧
        ¬ HasZeroRecessionNonneg (A 1) ∧
        x ∈ balasExtendedMIP A b ∧
        x ∉ disjunctiveUnion A b ∧
        x ∈ balasExtendedLP A b ∧
        x ∉ convexHull ℝ (disjunctiveUnion A b) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let b₀ : Fin 2 → ℝ := 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let A : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun h ↦ if h.val = 0 then A₀ else A₁
  let b : Fin 2 → (Fin 2 → ℝ) := fun h ↦ if h.val = 0 then b₀ else b₁
  let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then (0 : ℝ) else 1
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hP₀ : nonnegHalfspacePolyhedron (A 0) (b 0) = {(0 : Fin 2 → ℝ)} := by
    ext y
    simp only [A, b, A₀, b₀, Fin.val_zero, ↓reduceIte, mem_nonnegHalfspacePolyhedron_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAy, hy0⟩
      ext j
      rcases hfin2 j with rfl | rfl
      · have h0 := hAy 0
        have hyj := hy0 0
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 hyj
        simp only [Pi.zero_apply]
        linarith
      · have h1 := hAy 1
        have hyj := hy0 1
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 hyj
        simp only [Pi.zero_apply]
        linarith
    · rintro rfl
      simp
  have hP₁ : nonnegHalfspacePolyhedron (A 1) (b 1) = {y : Fin 2 → ℝ | 0 ≤ y ∧ 1 ≤ y 0} := by
    ext y
    simp only [A, b, A₁, b₁, Fin.val_one, one_ne_zero, ↓reduceIte,
      mem_nonnegHalfspacePolyhedron_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hAy, hy0⟩
      have h0 := hAy 0
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      exact ⟨hy0, by linarith⟩
    · rintro ⟨hy0, hy0_ge⟩
      refine ⟨fun i ↦ ?_, hy0⟩
      rcases hfin2 i with rfl | rfl <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have hrec₀ : HasZeroRecessionNonneg (A 0) := by
    intro y hy0 hAy
    have h0 := hAy 0
    have h1 := hAy 1
    have hy0_0 := hy0 0
    have hy0_1 := hy0 1
    norm_num [A, A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 hy0_0 hy0_1
    ext j
    rcases hfin2 j with rfl | rfl <;> simp <;> linarith
  have hnot_rec₁ : ¬ HasZeroRecessionNonneg (A 1) := by
    intro hrec₁
    have hAx : A 1 *ᵥ x ≤ 0 := fun i ↦ by
      fin_cases i <;> simp [A, A₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx0 : 0 ≤ x := fun j ↦ by
      fin_cases j <;> norm_num [x]
    have hx_eq : x = 0 := hrec₁.eq_zero_of_le hx0 hAx
    have hx1 := congrFun hx_eq 1
    norm_num [x] at hx1
  have hx_mip : x ∈ balasExtendedMIP A b := by
    let x' : Fin 2 → (Fin 2 → ℝ) := fun h ↦ if h.val = 0 then 0 else x
    let z : Fin 2 → ℝ := fun h ↦ if h.val = 0 then 1 else 0
    refine ⟨x', z, fun h ↦ by fin_cases h <;> simp [z], fun h j ↦ ?_, ?_, ?_, fun h i ↦ ?_⟩
    · fin_cases h <;> fin_cases j <;> norm_num [x', x]
    · ext j
      fin_cases j <;> simp [x', x, Fin.sum_univ_two]
    · simp [z]
    · fin_cases h <;> fin_cases i <;>
        norm_num [A, b, A₀, A₁, b₀, b₁, x', x, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_lp : x ∈ balasExtendedLP A b :=
    balasExtendedMIP_subset_balasExtendedLP A b hx_mip
  have hx_not_union : x ∉ disjunctiveUnion A b := by
    intro hx_union
    obtain ⟨h, hx_mem⟩ := Set.mem_iUnion.mp hx_union
    rcases hfin2 h with rfl | rfl
    · rw [hP₀, Set.mem_singleton_iff] at hx_mem
      have hx1 := congrFun hx_mem 1
      norm_num [x] at hx1
    · rw [hP₁, Set.mem_ofPred_eq] at hx_mem
      norm_num [x] at hx_mem
  have hx_not_hull : x ∉ convexHull ℝ (disjunctiveUnion A b) := by
    let C : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ (y 0 = 0 → y 1 = 0)}
    have hC_conv : Convex ℝ C := by
      intro u hu v hv a c ha hc _hac
      simp only [C, Set.mem_ofPred_eq] at hu hv ⊢
      refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hc hv.1), fun hw0 ↦ ?_⟩
      change a * u 0 + c * v 0 = 0 at hw0
      have hau0 : a * u 0 = 0 := by nlinarith [mul_nonneg ha hu.1, mul_nonneg hc hv.1]
      have hcv0 : c * v 0 = 0 := by nlinarith [mul_nonneg ha hu.1, mul_nonneg hc hv.1]
      have hau1 : a * u 1 = 0 := by
        rcases mul_eq_zero.mp hau0 with ha0 | hu0
        · rw [ha0, zero_mul]
        · rw [hu.2 hu0, mul_zero]
      have hcv1 : c * v 1 = 0 := by
        rcases mul_eq_zero.mp hcv0 with hc0 | hv0
        · rw [hc0, zero_mul]
        · rw [hv.2 hv0, mul_zero]
      change a * u 1 + c * v 1 = 0
      rw [hau1, hcv1, add_zero]
    have hsub : disjunctiveUnion A b ⊆ C := by
      intro y hy
      obtain ⟨h, hy_mem⟩ := Set.mem_iUnion.mp hy
      rcases hfin2 h with rfl | rfl
      · rw [hP₀, Set.mem_singleton_iff] at hy_mem
        subst hy_mem
        simp [C]
      · rw [hP₁, Set.mem_ofPred_eq] at hy_mem
        refine ⟨by linarith [hy_mem.2], fun hy0 ↦ ?_⟩
        linarith [hy_mem.2]
    intro hx_hull
    have hxC : x ∈ C := convexHull_min hsub hC_conv hx_hull
    have hx1 := hxC.2 (by simp [x])
    norm_num [x] at hx1
  exact ⟨A, b, x, inferInstance, hP₀, hP₁, hrec₀, hnot_rec₁,
    hx_mip, hx_not_union, hx_lp, hx_not_hull⟩

end Witnesses

end PaperLib.Optimization
