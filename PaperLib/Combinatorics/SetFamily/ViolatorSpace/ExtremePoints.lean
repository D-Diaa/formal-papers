module

public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Basic
public import PaperLib.Combinatorics.SetFamily.ViolatorSpace.Cospanning
public import Mathlib.Order.Minimal

import Mathlib.Data.Finset.Interval

/-!
# Extreme Points, Uniquely Generated Violator Spaces, and Hypercube Partitions

This module develops generators, minimal bases, extreme-point operators, uniquely generated
violator spaces, Krein–Milman properties, and Brise–Gärtner hypercube interval partitions
(Brise–Gärtner, 2011; Kempner–Levit, 2018, 2021) directly on `Finset α`:

1. **Generators, bases, and extreme points**:
   - `PaperLib.Finset.IsSetGenerator E αOp X B`: `B ⊆ E ∧ αOp B = αOp X`.
   - `PaperLib.Finset.IsSetBasis E αOp X B`: inclusion-minimal generator
     `Minimal (IsSetGenerator E αOp X) B` (not required to be contained in `X`).
   - `PaperLib.Finset.IsUniquelyGeneratedOp E αOp`: every `X ⊆ E` admits a unique basis
     `∃! B, IsSetBasis E αOp X B`.
   - `PaperLib.Finset.violatorExtremePoints αOp X`: `{x ∈ X | x ∉ αOp (X.erase x)}`, with
     intersection characterization `violatorExtremePoints φ X = ⋂ {B ⊆ X | φ B = φ X}` and
     monotonicity `violatorExtremePoints φ (φ X) ⊆ violatorExtremePoints φ X`.
2. **Uniquely generated violator spaces and Krein–Milman properties**:
   - Full equivalence between unique generation (`IsUniquelyGeneratedOp E φ`), intersection
     stability (`φ X = φ Y → φ (X ∩ Y) = φ X`), the Krein–Milman hull identity
     `φ (ex X) = φ X` (**X6**), the outcast property for `ex` (**X5**), and the Krein–Milman
     extreme-point identity `ex (φ X) = ex X` (**X7**).
   - Unique basis identification `IsSetBasis E φ X B ↔ B = ex X`, intersection formula over all
     generators, interval equality `[X]_φ = [X]_{ex} = {C | ex X ⊆ C ∧ C ⊆ φ X}`, and derived
     operator identities **X1**–**X4**.
3. **Hypercube interval partitions**:
   - `PaperLib.Finset.groundHypercubeGraph E`: the induced Boolean hypercube graph `H(E)` on
     `E.powerset` (inherited from `PaperLib.SimpleGraph.subsetHypercubeGraph α`), with graph
     isomorphism to `SimpleGraph.hypercubeGraph E.card`.
   - `PaperLib.Finset.IsHypercubeIntervalPartition E P`: `Setoid.IsPartition P` on
     `Set E.powerset` whose blocks are nonempty intervals `[A, B]`, together with Brise–Gärtner's
     bidirectional characterization.

## Main definitions

- `PaperLib.Finset.IsSetGenerator`, `PaperLib.Finset.IsSetBasis`,
  `PaperLib.Finset.IsUniquelyGeneratedOp`, `PaperLib.Finset.violatorExtremePoints`: generators,
  minimal bases, unique generation, and extreme points.
- `PaperLib.Finset.groundHypercubeGraph`, `PaperLib.Finset.groundHypercubeGraphIsoSubset`,
  `PaperLib.Finset.groundHypercubeGraphIsoHypercubeGraph`, `PaperLib.Finset.cospanningClasses`,
  `PaperLib.Finset.IsHypercubeIntervalPartition`: hypercube graph `H(E)`, cospanning partition,
  and hypercube interval partitions.

## Main results

- `PaperLib.Finset.IsViolatorOp.violatorExtremePoints_eq_of_isSetBasis`,
  `PaperLib.Finset.IsViolatorOp.mem_violatorExtremePoints_iff_forall_subset_generator`,
  `PaperLib.Finset.IsViolatorOp.violatorExtremePoints_apply_subset`: basis fixed-point lemma,
  subset-generator intersection characterization, and closure monotonicity.
- `PaperLib.Finset.IsViolatorOp.isUniquelyGeneratedOp_iff_inter_eq`,
  `PaperLib.Finset.IsViolatorOp.isUniquelyGeneratedOp_iff_apply_extremePoints`,
  `PaperLib.Finset.IsViolatorOp.isUniquelyGeneratedOp_iff_hasOutcast_extremePoints`,
  `PaperLib.Finset.IsViolatorOp.isUniquelyGeneratedOp_iff_extremePoints_apply`,
  `PaperLib.Finset.IsViolatorOp.isUniquelyGeneratedOp_tfae`: intersection, extreme-point,
  outcast, and Krein–Milman characterizations of uniquely generated violator spaces.
- `PaperLib.Finset.IsViolatorOp.isSetBasis_iff_eq_extremePoints`,
  `PaperLib.Finset.IsViolatorOp.cospanningClass_eq_Icc`,
  `PaperLib.Finset.IsViolatorOp.cospanningClass_eq_cospanningClass_extremePoints`,
  `PaperLib.Finset.IsViolatorOp.extremePoints_idempotent`,
  `PaperLib.Finset.IsViolatorOp.extremePoints_union_eq_of_eq`,
  `PaperLib.Finset.IsViolatorOp.extremePoints_convexity`,
  `PaperLib.Finset.IsViolatorOp.extremePoints_inter_eq_of_eq`: unique basis identification
  `ex(X)`, interval representation `[A]_φ = [ex A, φ A]`, and operator laws **X1**–**X4**.
- `PaperLib.Finset.IsViolatorOp.isHypercubeIntervalPartition_cospanningClasses`,
  `PaperLib.Finset.IsHypercubeIntervalPartition.exists_isViolatorOp_cospanningClasses_eq`:
  Brise–Gärtner bidirectional characterization of hypercube interval partitions.

## References

- B. Gärtner, J. Matoušek, L. Rüst, and P. Škovroň, *Violator spaces: Structure and algorithms*,
  Discrete Appl. Math. **156** (2008), 2124–2141, `doi:10.1016/j.dam.2007.08.048`.
- P. H. Edelman and R. E. Jamison, *The theory of convex geometries*, Geom. Dedicata **19** (1985),
  247–270, `doi:10.1007/bf00149365`.
- B. L. Dietrich, *A circuit set characterization of antimatroids*, J. Combin. Theory Ser. B (1987),
  `doi:10.1016/0095-8956(87)90007-4`.
- M. Sharir and E. Welzl, *A combinatorial bound for linear programming and related problems*,
  Lecture Notes in Comput. Sci. (1992), `doi:10.1007/3-540-55210-3_213`.
- B. Korte, L. Lovász, and R. Schrader, *Greedoids*, Algorithms and Combinatorics, vol. 4,
  Springer, Berlin, 1991, `doi:10.1007/978-3-642-58191-5`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, Springer, New York,
  2002, `doi:10.1007/978-1-4613-0039-7`.
- W. Brise and B. Gärtner, *Violator spaces and their duals*, Discrete Appl. Math. (2011).
- Y. Kempner and V. E. Levit, *Geometry of violator spaces*, Discrete Appl. Math. **246** (2018),
  98–104, `doi:10.1016/j.dam.2017.07.018`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset hiding sdiff_sdiff_eq_self

variable {α β : Type*}

/-! ### Generators, Bases, Unique Generation, and Extreme Points -/

section GeneratorsAndBases

/-- A subset `B : Finset α` is a *generator* of `X : Finset α` in `(E, αOp)` if `B ⊆ E` and
`αOp B = αOp X`. -/
@[expose]
def IsSetGenerator (E : Finset α) (αOp : Finset α → β) (X B : Finset α) : Prop :=
  B ⊆ E ∧ αOp B = αOp X

@[simp, grind =]
theorem isSetGenerator_iff {E : Finset α} {αOp : Finset α → β} {X B : Finset α} :
    IsSetGenerator E αOp X B ↔ B ⊆ E ∧ αOp B = αOp X :=
  Iff.rfl

/-- Every `X ⊆ E` generates itself. -/
theorem isSetGenerator_self {E : Finset α} (αOp : Finset α → β) {X : Finset α} (hXE : X ⊆ E) :
    IsSetGenerator E αOp X X :=
  ⟨hXE, rfl⟩

/-- A subset `B : Finset α` is a *basis* (inclusion-minimal generator) of `X : Finset α` in
`(E, αOp)` if `B` is minimal under `⊆` among all subsets `B' ⊆ E` with `αOp B' = αOp X` (note
that `B` is not required to be contained in `X`). -/
@[expose]
def IsSetBasis (E : Finset α) (αOp : Finset α → β) (X B : Finset α) : Prop :=
  Minimal (IsSetGenerator E αOp X) B

/-- Explicit unfolding of `PaperLib.Finset.IsSetBasis` in terms of generatorhood and subset
minimality. -/
theorem isSetBasis_iff {E : Finset α} {αOp : Finset α → β} {X B : Finset α} :
    IsSetBasis E αOp X B ↔
      (B ⊆ E ∧ αOp B = αOp X) ∧
        ∀ ⦃C : Finset α⦄, C ⊆ E → αOp C = αOp X → C ⊆ B → B ⊆ C := by
  simp only [IsSetBasis, Minimal, IsSetGenerator, and_imp]

/-- Every basis of `X` is a generator of `X`. -/
theorem IsSetBasis.isSetGenerator {E : Finset α} {αOp : Finset α → β} {X B : Finset α}
    (hB : IsSetBasis E αOp X B) : IsSetGenerator E αOp X B :=
  hB.prop

/-- Ground containment `B ⊆ E` for a basis `B`. -/
theorem IsSetBasis.subset_ground {E : Finset α} {αOp : Finset α → β} {X B : Finset α}
    (hB : IsSetBasis E αOp X B) : B ⊆ E :=
  hB.prop.1

/-- Operator equality `αOp B = αOp X` for a basis `B` of `X`. -/
theorem IsSetBasis.apply_eq {E : Finset α} {αOp : Finset α → β} {X B : Finset α}
    (hB : IsSetBasis E αOp X B) : αOp B = αOp X :=
  hB.prop.2

/-- If `C` is a generator of `X` contained in a basis `B` of `X`, then `C = B`. -/
theorem IsSetBasis.eq_of_subset {E : Finset α} {αOp : Finset α → β} {X B C : Finset α}
    (hB : IsSetBasis E αOp X B) (hCE : C ⊆ E) (hCeq : αOp C = αOp X) (hCB : C ⊆ B) :
    C = B :=
  Subset.antisymm hCB (hB.le_of_le ⟨hCE, hCeq⟩ hCB)

/-- Every generator `G` of `X` in `(E, αOp)` contains an inclusion-minimal basis `B ⊆ G` of `X`.
-/
theorem exists_isSetBasis_subset_of_isSetGenerator {E : Finset α} {αOp : Finset α → β}
    {X G : Finset α} (hG : IsSetGenerator E αOp X G) :
    ∃ B : Finset α, B ⊆ G ∧ IsSetBasis E αOp X B := by
  classical
  have hfin : {B : Finset α | B ⊆ G ∧ IsSetGenerator E αOp X B}.Finite :=
    (G.powerset.finite_toSet).subset fun B hB ↦ mem_coe.mpr (mem_powerset.mpr hB.1)
  obtain ⟨B, hBmin⟩ := hfin.exists_minimal ⟨G, Subset.rfl, hG⟩
  refine ⟨B, hBmin.prop.1, ⟨hBmin.prop.2, fun C hC hCB ↦ ?_⟩⟩
  exact hBmin.le_of_le ⟨hCB.trans hBmin.prop.1, hC⟩ hCB

/-- Every subset `X ⊆ E` possesses at least one basis in `(E, αOp)` contained in `X`. -/
theorem exists_isSetBasis_subset {E : Finset α} (αOp : Finset α → β) {X : Finset α}
    (hXE : X ⊆ E) : ∃ B : Finset α, B ⊆ X ∧ IsSetBasis E αOp X B :=
  exists_isSetBasis_subset_of_isSetGenerator (isSetGenerator_self αOp hXE)

/-- A space `(E, αOp)` is *uniquely generated* if every subset `X ⊆ E` has a unique basis. -/
@[expose]
def IsUniquelyGeneratedOp (E : Finset α) (αOp : Finset α → β) : Prop :=
  ∀ ⦃X : Finset α⦄, X ⊆ E → ∃! B : Finset α, IsSetBasis E αOp X B

/-- Characterization of `PaperLib.Finset.IsUniquelyGeneratedOp`. -/
theorem isUniquelyGeneratedOp_iff {E : Finset α} {αOp : Finset α → β} :
    IsUniquelyGeneratedOp E αOp ↔
      ∀ ⦃X : Finset α⦄, X ⊆ E → ∃! B : Finset α, IsSetBasis E αOp X B :=
  Iff.rfl

/-- Since every `X ⊆ E` has at least one basis, `(E, αOp)` is uniquely generated iff any two
bases of any `X ⊆ E` are equal. -/
theorem isUniquelyGeneratedOp_iff_subsingleton {E : Finset α} {αOp : Finset α → β} :
    IsUniquelyGeneratedOp E αOp ↔
      ∀ ⦃X B₁ B₂ : Finset α⦄, X ⊆ E →
        IsSetBasis E αOp X B₁ → IsSetBasis E αOp X B₂ → B₁ = B₂ := by
  refine ⟨fun hug X B₁ B₂ hXE hB₁ hB₂ ↦ (hug hXE).unique hB₁ hB₂, fun huniq X hXE ↦ ?_⟩
  obtain ⟨B, _, hB⟩ := exists_isSetBasis_subset αOp hXE
  exact ⟨B, hB, fun B' hB' ↦ huniq hXE hB' hB⟩

end GeneratorsAndBases

/-! ### Extreme Point Operator on Violator Spaces -/

section ExtremePoints

variable [DecidableEq α]

/-- The *extreme point operator* `ex(X) = {x ∈ X | x ∉ αOp (X \ {x})}` of a set operator
`αOp : Finset α → Finset α`. -/
def violatorExtremePoints (αOp : Finset α → Finset α) (X : Finset α) : Finset α :=
  X.filter (fun x ↦ x ∉ αOp (X.erase x))

@[simp, grind =]
theorem mem_violatorExtremePoints_iff {αOp : Finset α → Finset α} {X : Finset α} {x : α} :
    x ∈ violatorExtremePoints αOp X ↔ x ∈ X ∧ x ∉ αOp (X.erase x) := by
  exact mem_filter

/-- `violatorExtremePoints αOp X` is always a subset of `X`, so `violatorExtremePoints αOp` is a
contracting operator on every ground set `E`. -/
theorem violatorExtremePoints_subset (αOp : Finset α → Finset α) (X : Finset α) :
    violatorExtremePoints αOp X ⊆ X :=
  filter_subset _ _

/-- `violatorExtremePoints αOp` satisfies `IsContractingOp E` on every `E`. -/
theorem isContractingOp_violatorExtremePoints (E : Finset α) (αOp : Finset α → Finset α) :
    IsContractingOp E (violatorExtremePoints αOp) :=
  fun _ _ ↦ violatorExtremePoints_subset αOp _

@[simp]
theorem violatorExtremePoints_empty (αOp : Finset α → Finset α) :
    violatorExtremePoints αOp ∅ = ∅ := by
  rfl

/-- In a violator space `(E, φ)`, every basis `B` of `X` consists solely of extreme points:
`ex(B) = B`. -/
theorem IsViolatorOp.violatorExtremePoints_eq_of_isSetBasis {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) {X B : Finset α}
    (hB : IsSetBasis E φ X B) : violatorExtremePoints φ B = B := by
  refine Subset.antisymm (violatorExtremePoints_subset φ B) fun b hbB ↦ ?_
  rw [mem_violatorExtremePoints_iff]
  refine ⟨hbB, fun hbφ ↦ ?_⟩
  have hBE : B ⊆ E := hB.subset_ground
  have herase_E : B.erase b ⊆ E := (erase_subset b B).trans hBE
  have hB_sub : B ⊆ φ (B.erase b) := by
    intro y hyB
    by_cases hyb : y = b
    · exact hyb ▸ hbφ
    · exact hφ.subset_apply herase_E (mem_erase.mpr ⟨hyb, hyB⟩)
  have heq : φ (B.erase b) = φ B := hφ.selfConvex herase_E (erase_subset b B) hB_sub
  have hgen_eq : B.erase b = B :=
    hB.eq_of_subset herase_E (heq.trans hB.apply_eq) (erase_subset b B)
  exact notMem_erase b B (hgen_eq.symm ▸ hbB)

/-- **Subset-generator intersection characterization of extreme points (membership form)**: in a
violator space `(E, φ)`, an element `x` belongs to `violatorExtremePoints φ X` (for `X ⊆ E`) if
and only if `x ∈ X` and `x ∈ B` for every subset `B ⊆ X` with `φ B = φ X`. -/
theorem IsViolatorOp.mem_violatorExtremePoints_iff_forall_subset_generator {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) {X : Finset α} (hXE : X ⊆ E) {x : α} :
    x ∈ violatorExtremePoints φ X ↔
      x ∈ X ∧ ∀ ⦃B : Finset α⦄, B ⊆ X → φ B = φ X → x ∈ B := by
  rw [mem_violatorExtremePoints_iff]
  refine ⟨fun ⟨hxX, hxnot⟩ ↦ ⟨hxX, fun B hBX hφB ↦ ?_⟩,
    fun ⟨hxX, hall⟩ ↦ ⟨hxX, fun hxφ ↦ ?_⟩⟩
  · by_contra hxB
    have hB_erase : B ⊆ X.erase x := fun y hyB ↦
      mem_erase.mpr ⟨fun hyx ↦ hxB (hyx ▸ hyB), hBX hyB⟩
    have heq : φ (X.erase x) = φ B :=
      hφ.convexity hXE hB_erase (erase_subset x X) hφB
    have hx_mem : x ∈ φ (X.erase x) := by
      rw [heq, hφB]
      exact hφ.subset_apply hXE hxX
    exact hxnot hx_mem
  · have herase_E : X.erase x ⊆ E := (erase_subset x X).trans hXE
    have hX_sub : X ⊆ φ (X.erase x) := by
      intro y hyX
      by_cases hyx : y = x
      · exact hyx ▸ hxφ
      · exact hφ.subset_apply herase_E (mem_erase.mpr ⟨hyx, hyX⟩)
    have heq : φ (X.erase x) = φ X := hφ.selfConvex herase_E (erase_subset x X) hX_sub
    exact notMem_erase x X (hall (erase_subset x X) heq)

/-- **Subset-generator intersection characterization of extreme points (set-intersection form)**:
for `X ⊆ E` in a violator space `(E, φ)`, `(violatorExtremePoints φ X : Set α)` equals the
intersection over all `B ⊆ X` with `φ B = φ X`. -/
theorem IsViolatorOp.violatorExtremePoints_eq_biInter {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X : Finset α} (hXE : X ⊆ E) :
    (violatorExtremePoints φ X : Set α) =
      ⋂ B : {B : Finset α // B ⊆ X ∧ φ B = φ X}, (B.1 : Set α) := by
  ext x
  simp only [mem_coe, hφ.mem_violatorExtremePoints_iff_forall_subset_generator hXE,
    Set.mem_iInter, Subtype.forall]
  exact ⟨fun ⟨_, hall⟩ B ⟨hBX, hφB⟩ ↦ hall hBX hφB,
    fun hall ↦ ⟨hall X ⟨Subset.rfl, rfl⟩, fun B hBX hφB ↦ hall B ⟨hBX, hφB⟩⟩⟩

/-- **Extreme-point inclusion under operator application**: in a violator space `(E, φ)`,
`violatorExtremePoints φ (φ X) ⊆ violatorExtremePoints φ X` for every `X ⊆ E`. -/
theorem IsViolatorOp.violatorExtremePoints_apply_subset {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X : Finset α} (hXE : X ⊆ E) :
    violatorExtremePoints φ (φ X) ⊆ violatorExtremePoints φ X := by
  intro x hx
  rw [mem_violatorExtremePoints_iff] at hx ⊢
  obtain ⟨hxφX, hxnot⟩ := hx
  have hxX : x ∈ X := by
    by_contra hxX
    have hX_sub : X ⊆ (φ X).erase x := fun y hyX ↦
      mem_erase.mpr ⟨fun hyx ↦ hxX (hyx ▸ hyX), hφ.subset_apply hXE hyX⟩
    have heq : φ X = φ ((φ X).erase x) :=
      hφ.selfConvex hXE hX_sub (erase_subset x (φ X))
    exact hxnot (heq ▸ hxφX)
  refine ⟨hxX, fun hx_erase ↦ ?_⟩
  have herase_E : X.erase x ⊆ E := (erase_subset x X).trans hXE
  have hX_sub : X ⊆ φ (X.erase x) := by
    intro y hyX
    by_cases hyx : y = x
    · exact hyx ▸ hx_erase
    · exact hφ.subset_apply herase_E (mem_erase.mpr ⟨hyx, hyX⟩)
  have heq1 : φ (X.erase x) = φ X := hφ.selfConvex herase_E (erase_subset x X) hX_sub
  have hsub2 : (φ X).erase x ⊆ φ (X.erase x) :=
    (erase_subset x (φ X)).trans (heq1.symm ▸ Subset.rfl)
  have herase_sub : X.erase x ⊆ (φ X).erase x :=
    erase_subset_erase x (hφ.subset_apply hXE)
  have heq2 : φ (X.erase x) = φ ((φ X).erase x) :=
    hφ.selfConvex herase_E herase_sub hsub2
  exact hxnot (heq2 ▸ heq1.symm ▸ hxφX)

end ExtremePoints

/-! ### Uniquely Generated Violator Spaces and Krein–Milman Characterizations -/

section UniquelyGenerated

variable [DecidableEq α]

/-- **Intersection characterization of unique generation**: a violator space `(E, φ)` is uniquely
generated if and only if for all `X, Y ⊆ E`, `φ X = φ Y` implies `φ (X ∩ Y) = φ X`. -/
theorem IsViolatorOp.isUniquelyGeneratedOp_iff_inter_eq {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) :
    IsUniquelyGeneratedOp E φ ↔
      ∀ ⦃X Y : Finset α⦄, X ⊆ E → Y ⊆ E → φ X = φ Y → φ (X ∩ Y) = φ X := by
  rw [isUniquelyGeneratedOp_iff_subsingleton]
  constructor
  · intro huniq X Y hXE hYE hXY
    obtain ⟨B₁, hB₁X, hB₁⟩ := exists_isSetBasis_subset φ hXE
    obtain ⟨B₂, hB₂Y, hB₂⟩ := exists_isSetBasis_subset φ hYE
    have hB₂_basis_X : IsSetBasis E φ X B₂ := by
      rw [isSetBasis_iff] at hB₂ ⊢
      refine ⟨⟨hB₂.1.1, hB₂.1.2.trans hXY.symm⟩, fun C hCE hCX hCB₂ ↦ ?_⟩
      exact hB₂.2 hCE (hCX.trans hXY) hCB₂
    have hBeq : B₁ = B₂ := huniq hXE hB₁ hB₂_basis_X
    have hB₁_inter : B₁ ⊆ X ∩ Y := subset_inter hB₁X (hBeq ▸ hB₂Y)
    exact (hφ.convexity hXE hB₁_inter inter_subset_left hB₁.apply_eq).trans hB₁.apply_eq
  · intro hinter X B₁ B₂ _ hB₁ hB₂
    have hB₁₂ : φ B₁ = φ B₂ := hB₁.apply_eq.trans hB₂.apply_eq.symm
    have hinter_eq : φ (B₁ ∩ B₂) = φ X :=
      (hinter hB₁.subset_ground hB₂.subset_ground hB₁₂).trans hB₁.apply_eq
    have hinter_E : B₁ ∩ B₂ ⊆ E := inter_subset_left.trans hB₁.subset_ground
    have h1 : B₁ ∩ B₂ = B₁ := hB₁.eq_of_subset hinter_E hinter_eq inter_subset_left
    have h2 : B₁ ∩ B₂ = B₂ := hB₂.eq_of_subset hinter_E hinter_eq inter_subset_right
    exact h1.symm.trans h2

/-- **Krein–Milman hull characterization (X6)**: a violator space `(E, φ)` is uniquely generated if
and only if `φ (violatorExtremePoints φ X) = φ X` for every `X ⊆ E`. -/
theorem IsViolatorOp.isUniquelyGeneratedOp_iff_apply_extremePoints {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) :
    IsUniquelyGeneratedOp E φ ↔
      ∀ ⦃X : Finset α⦄, X ⊆ E → φ (violatorExtremePoints φ X) = φ X := by
  rw [hφ.isUniquelyGeneratedOp_iff_inter_eq]
  constructor
  · intro hinter X hXE
    have hind : ∀ (S : Finset α), S ⊆ X \ violatorExtremePoints φ X →
        φ (X \ S) = φ X := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a U haU ih =>
        have ha_mem : a ∈ X \ violatorExtremePoints φ X := hS (mem_cons_self a U)
        have hU_sub : U ⊆ X \ violatorExtremePoints φ X :=
          fun u hu ↦ hS (mem_cons.mpr (Or.inr hu))
        have ihU : φ (X \ U) = φ X := ih hU_sub
        rw [mem_sdiff, mem_violatorExtremePoints_iff, not_and] at ha_mem
        obtain ⟨haX, hnot_not⟩ := ha_mem
        have haφ : a ∈ φ (X.erase a) := Classical.not_not.mp (hnot_not haX)
        have herase_E : X.erase a ⊆ E := (erase_subset a X).trans hXE
        have hX_sub : X ⊆ φ (X.erase a) := by
          intro y hyX
          by_cases hya : y = a
          · exact hya ▸ haφ
          · exact hφ.subset_apply herase_E (mem_erase.mpr ⟨hya, hyX⟩)
        have herase_eq : φ (X.erase a) = φ X :=
          hφ.selfConvex herase_E (erase_subset a X) hX_sub
        have h_inter : (X \ U) ∩ X.erase a = X \ cons a U haU := by
          ext y
          simp only [mem_inter, mem_sdiff, mem_erase, mem_cons]
          tauto
        rw [← h_inter]
        exact (hinter (sdiff_subset.trans hXE) herase_E (ihU.trans herase_eq.symm)).trans ihU
    have hfinal := hind (X \ violatorExtremePoints φ X) Subset.rfl
    rwa [sdiff_sdiff_eq_self (violatorExtremePoints_subset φ X)] at hfinal
  · intro hex
    rw [← hφ.isUniquelyGeneratedOp_iff_inter_eq, isUniquelyGeneratedOp_iff_subsingleton]
    intro X B₁ B₂ _ hB₁ hB₂
    have hB_eq : ∀ {B : Finset α}, IsSetBasis E φ X B →
        ∀ {Y : Finset α}, Y ⊆ E → φ Y = φ X → B ⊆ Y := by
      intro B hB Y hYE hφY
      have hunion_E : B ∪ Y ⊆ E := union_subset hB.subset_ground hYE
      have hunion_eq : φ (B ∪ Y) = φ B :=
        hφ.union_eq_of_eq hB.subset_ground hYE (hB.apply_eq.trans hφY.symm)
      have hex_sub_B : violatorExtremePoints φ (B ∪ Y) ⊆ B := fun z hz ↦
        (hφ.mem_violatorExtremePoints_iff_forall_subset_generator hunion_E).mp hz |>.2
          subset_union_left hunion_eq.symm
      have hex_sub_Y : violatorExtremePoints φ (B ∪ Y) ⊆ Y := fun z hz ↦
        (hφ.mem_violatorExtremePoints_iff_forall_subset_generator hunion_E).mp hz |>.2
          subset_union_right (hφY.trans (hB.apply_eq.symm.trans hunion_eq.symm))
      have hex_eq : φ (violatorExtremePoints φ (B ∪ Y)) = φ X :=
        (hex hunion_E).trans (hunion_eq.trans hB.apply_eq)
      have hex_E : violatorExtremePoints φ (B ∪ Y) ⊆ E :=
        (violatorExtremePoints_subset φ (B ∪ Y)).trans hunion_E
      have hBeq := hB.eq_of_subset hex_E hex_eq hex_sub_B
      exact hBeq ▸ hex_sub_Y
    exact Subset.antisymm (hB_eq hB₁ hB₂.subset_ground hB₂.apply_eq)
      (hB_eq hB₂ hB₁.subset_ground hB₁.apply_eq)

/-- **Unique basis identification via extreme points**: in a uniquely generated violator space
`(E, φ)`, for every `X ⊆ E`, `violatorExtremePoints φ X` is the unique basis of `X`. -/
theorem IsViolatorOp.isSetBasis_iff_eq_extremePoints {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {X B : Finset α} (hXE : X ⊆ E) :
    IsSetBasis E φ X B ↔ B = violatorExtremePoints φ X := by
  have hex_apply : φ (violatorExtremePoints φ X) = φ X :=
    (hφ.isUniquelyGeneratedOp_iff_apply_extremePoints.mp hug) hXE
  have hex_basis : IsSetBasis E φ X (violatorExtremePoints φ X) := by
    rw [isSetBasis_iff]
    refine ⟨⟨(violatorExtremePoints_subset φ X).trans hXE, hex_apply⟩,
      fun C _ hCeq hCsub ↦ ?_⟩
    intro z hz
    exact (hφ.mem_violatorExtremePoints_iff_forall_subset_generator hXE).mp hz |>.2
      (hCsub.trans (violatorExtremePoints_subset φ X)) hCeq
  exact ⟨fun hB ↦ (hug hXE).unique hB hex_basis, fun h ↦ h ▸ hex_basis⟩

/-- **All-generator intersection characterization**: in a uniquely generated violator space
`(E, φ)`, the unique basis `violatorExtremePoints φ X` of `X ⊆ E` is the intersection of *all*
generators `Y ⊆ E` with `φ Y = φ X` (not merely those contained in `X`). -/
theorem IsViolatorOp.mem_extremePoints_iff_forall_isSetGenerator {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ)
    {X : Finset α} (hXE : X ⊆ E) {x : α} :
    x ∈ violatorExtremePoints φ X ↔
      x ∈ E ∧ ∀ ⦃Y : Finset α⦄, Y ⊆ E → φ Y = φ X → x ∈ Y := by
  refine ⟨fun hx ↦ ⟨(violatorExtremePoints_subset φ X).trans hXE hx, fun Y hYE hφY ↦ ?_⟩,
    fun ⟨_, hall⟩ ↦ ?_⟩
  · obtain ⟨B, hBY, hB⟩ := exists_isSetBasis_subset_of_isSetGenerator (E := E) (αOp := φ)
      (X := X) ⟨hYE, hφY⟩
    have hBeq : B = violatorExtremePoints φ X :=
      (hφ.isSetBasis_iff_eq_extremePoints hug hXE).mp hB
    exact hBY (hBeq.symm ▸ hx)
  · have hex_apply : φ (violatorExtremePoints φ X) = φ X :=
      (hφ.isUniquelyGeneratedOp_iff_apply_extremePoints.mp hug) hXE
    exact hall ((violatorExtremePoints_subset φ X).trans hXE) hex_apply

/-- **Interval representation of cospanning classes**: in a uniquely generated violator space
`(E, φ)`, for every `A ⊆ E`, `[A]_φ = [ex(A), φ(A)]`. -/
theorem IsViolatorOp.cospanningClass_eq_Icc {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {A : Finset α} (hAE : A ⊆ E) :
    cospanningClass E φ A =
      Set.Icc (violatorExtremePoints φ A) (φ A) := by
  ext C
  simp only [mem_cospanningClass_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hCE, hφC⟩
    refine ⟨fun x hx ↦
        (hφ.mem_extremePoints_iff_forall_isSetGenerator hug hAE).mp hx |>.2 hCE hφC,
      hφC ▸ hφ.subset_apply hCE⟩
  · rintro ⟨hexC, hCφA⟩
    have hCE : C ⊆ E := hCφA.trans (hφ.subset_ground hAE)
    have hex_apply : φ (violatorExtremePoints φ A) = φ A :=
      (hφ.isUniquelyGeneratedOp_iff_apply_extremePoints.mp hug) hAE
    have hφ_idem : φ (violatorExtremePoints φ A) = φ (φ A) :=
      hex_apply.trans (hφ.idempotent hAE).symm
    have hφC : φ C = φ (violatorExtremePoints φ A) :=
      hφ.convexity (hφ.subset_ground hAE) hexC hCφA hφ_idem
    exact ⟨hCE, hφC.trans hex_apply⟩

/-- In a uniquely generated violator space `(E, φ)`, `ex(X) = ex(A)` whenever `φ(X) = φ(A)` for
`X, A ⊆ E`, and consequently `[A]_φ = [A]_{ex}`. -/
theorem IsViolatorOp.cospanningClass_eq_cospanningClass_extremePoints {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ)
    {A : Finset α} (hAE : A ⊆ E) :
    cospanningClass E φ A = cospanningClass E (violatorExtremePoints φ) A := by
  ext X
  simp only [mem_cospanningClass_iff]
  constructor
  · rintro ⟨hXE, hφX⟩
    refine ⟨hXE, ?_⟩
    have hbasisX : IsSetBasis E φ A (violatorExtremePoints φ X) := by
      have hb : IsSetBasis E φ X (violatorExtremePoints φ X) :=
        (hφ.isSetBasis_iff_eq_extremePoints hug hXE).mpr rfl
      rw [isSetBasis_iff] at hb ⊢
      exact ⟨⟨hb.1.1, hb.1.2.trans hφX⟩, fun C hCE hCA hCsub ↦
        hb.2 hCE (hCA.trans hφX.symm) hCsub⟩
    exact (hφ.isSetBasis_iff_eq_extremePoints hug hAE).mp hbasisX
  · rintro ⟨hXE, hexX⟩
    have h1 := (hφ.isUniquelyGeneratedOp_iff_apply_extremePoints.mp hug) hXE
    have h2 := (hφ.isUniquelyGeneratedOp_iff_apply_extremePoints.mp hug) hAE
    exact ⟨hXE, h1.symm.trans ((congrArg φ hexX).trans h2)⟩

/-- Equality of cospanning equivalence relations `cospanningSetoid E φ = cospanningSetoid E (ex)`
for a uniquely generated violator space `(E, φ)`. -/
theorem IsViolatorOp.cospanningSetoid_eq_cospanningSetoid_extremePoints {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) :
    cospanningSetoid E φ = cospanningSetoid E (violatorExtremePoints φ) := by
  ext ⟨X, hX⟩ ⟨Y, hY⟩
  have hXE : X ⊆ E := mem_powerset.mp hX
  have hYE : Y ⊆ E := mem_powerset.mp hY
  have hcl := hφ.cospanningClass_eq_cospanningClass_extremePoints hug hYE
  have hiff := Set.ext_iff.mp hcl X
  simpa [mem_cospanningClass_iff, hXE] using hiff

/-- **Idempotence of extreme points (X1)**: in a uniquely generated violator space `(E, φ)`,
`ex(ex(X)) = ex(X)` for every `X ⊆ E`. -/
theorem IsViolatorOp.extremePoints_idempotent {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {X : Finset α} (hXE : X ⊆ E) :
    violatorExtremePoints φ (violatorExtremePoints φ X) = violatorExtremePoints φ X :=
  hφ.violatorExtremePoints_eq_of_isSetBasis
    ((hφ.isSetBasis_iff_eq_extremePoints hug hXE).mpr rfl)

/-- **Union stability of extreme points (X2)**: in a uniquely generated violator space `(E, φ)`,
`ex(X) = ex(Y)` implies `ex(X ∪ Y) = ex(X)` for all `X, Y ⊆ E`. -/
theorem IsViolatorOp.extremePoints_union_eq_of_eq {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {X Y : Finset α}
    (hXE : X ⊆ E) (hYE : Y ⊆ E)
    (hXY : violatorExtremePoints φ X = violatorExtremePoints φ Y) :
    violatorExtremePoints φ (X ∪ Y) = violatorExtremePoints φ X := by
  have hcosp := hφ.cospanningSetoid_eq_cospanningSetoid_extremePoints hug
  have hφXY : φ X = φ Y :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩).mpr hXY
  have hφ_union : φ (X ∪ Y) = φ X := hφ.union_eq_of_eq hXE hYE hφXY
  exact (Setoid.ext_iff.mp hcosp ⟨X ∪ Y, mem_powerset.mpr (union_subset hXE hYE)⟩
    ⟨X, mem_powerset.mpr hXE⟩).mp hφ_union

/-- **Order-convexity of extreme points (X3)**: in a uniquely generated violator space `(E, φ)`,
`X ⊆ Y ⊆ Z ⊆ E` and `ex(X) = ex(Z)` imply `ex(Y) = ex(X)`. -/
theorem IsViolatorOp.extremePoints_convexity {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {X Y Z : Finset α}
    (hZE : Z ⊆ E) (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (hXZ : violatorExtremePoints φ X = violatorExtremePoints φ Z) :
    violatorExtremePoints φ Y = violatorExtremePoints φ X := by
  have hXE : X ⊆ E := (hXY.trans hYZ).trans hZE
  have hYE : Y ⊆ E := hYZ.trans hZE
  have hcosp := hφ.cospanningSetoid_eq_cospanningSetoid_extremePoints hug
  have hφXZ : φ X = φ Z :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩ ⟨Z, mem_powerset.mpr hZE⟩).mpr hXZ
  have hφYX : φ Y = φ X := hφ.convexity hZE hXY hYZ hφXZ
  exact (Setoid.ext_iff.mp hcosp ⟨Y, mem_powerset.mpr hYE⟩ ⟨X, mem_powerset.mpr hXE⟩).mp hφYX

/-- **Intersection stability of extreme points (X4)**: in a uniquely generated violator space
`(E, φ)`, `ex(X) = ex(Y)` implies `ex(X ∩ Y) = ex(X)` for all `X, Y ⊆ E`. -/
theorem IsViolatorOp.extremePoints_inter_eq_of_eq {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) {X Y : Finset α}
    (hXE : X ⊆ E) (hYE : Y ⊆ E)
    (hXY : violatorExtremePoints φ X = violatorExtremePoints φ Y) :
    violatorExtremePoints φ (X ∩ Y) = violatorExtremePoints φ X := by
  have hcosp := hφ.cospanningSetoid_eq_cospanningSetoid_extremePoints hug
  have hφXY : φ X = φ Y :=
    (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩).mpr hXY
  have hφ_inter : φ (X ∩ Y) = φ X :=
    (hφ.isUniquelyGeneratedOp_iff_inter_eq.mp hug) hXE hYE hφXY
  exact (Setoid.ext_iff.mp hcosp ⟨X ∩ Y, mem_powerset.mpr (inter_subset_left.trans hXE)⟩
    ⟨X, mem_powerset.mpr hXE⟩).mp hφ_inter

/-- **Outcast property characterization (X5)**: a violator space `(E, φ)` is uniquely generated if
and only if `violatorExtremePoints φ` satisfies `HasOutcast E` (equivalently,
`(E, violatorExtremePoints φ)` is a co-violator space). -/
theorem IsViolatorOp.isUniquelyGeneratedOp_iff_hasOutcast_extremePoints {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) :
    IsUniquelyGeneratedOp E φ ↔ HasOutcast E (violatorExtremePoints φ) := by
  constructor
  · intro hug X Y hXE hexY hYX
    have hmem : Y ∈ cospanningClass E φ X := by
      rw [hφ.cospanningClass_eq_Icc hug hXE]
      exact ⟨hexY, hYX.trans (hφ.subset_apply hXE)⟩
    rw [hφ.cospanningClass_eq_cospanningClass_extremePoints hug hXE,
      mem_cospanningClass_iff] at hmem
    exact hmem.2.symm
  · intro houtcast
    rw [isUniquelyGeneratedOp_iff_subsingleton]
    intro X B₁ B₂ _ hB₁ hB₂
    have hunion_E : B₁ ∪ B₂ ⊆ E := union_subset hB₁.subset_ground hB₂.subset_ground
    have hunion_eq₁ : φ (B₁ ∪ B₂) = φ B₁ :=
      hφ.union_eq_of_eq hB₁.subset_ground hB₂.subset_ground
        (hB₁.apply_eq.trans hB₂.apply_eq.symm)
    have hunion_eq₂ : φ B₂ = φ (B₁ ∪ B₂) :=
      (hB₂.apply_eq.trans hB₁.apply_eq.symm).trans hunion_eq₁.symm
    have hex_sub₁ : violatorExtremePoints φ (B₁ ∪ B₂) ⊆ B₁ := fun z hz ↦
      (hφ.mem_violatorExtremePoints_iff_forall_subset_generator hunion_E).mp hz |>.2
        subset_union_left hunion_eq₁.symm
    have hex_sub₂ : violatorExtremePoints φ (B₁ ∪ B₂) ⊆ B₂ := fun z hz ↦
      (hφ.mem_violatorExtremePoints_iff_forall_subset_generator hunion_E).mp hz |>.2
        subset_union_right hunion_eq₂
    have heq₁ : violatorExtremePoints φ (B₁ ∪ B₂) = violatorExtremePoints φ B₁ :=
      houtcast hunion_E hex_sub₁ subset_union_left
    have heq₂ : violatorExtremePoints φ (B₁ ∪ B₂) = violatorExtremePoints φ B₂ :=
      houtcast hunion_E hex_sub₂ subset_union_right
    calc
      B₁ = violatorExtremePoints φ B₁ := (hφ.violatorExtremePoints_eq_of_isSetBasis hB₁).symm
      _ = violatorExtremePoints φ (B₁ ∪ B₂) := heq₁.symm
      _ = violatorExtremePoints φ B₂ := heq₂
      _ = B₂ := hφ.violatorExtremePoints_eq_of_isSetBasis hB₂

/-- Co-violator space formulation of the outcast equivalence: `(E, violatorExtremePoints φ)` is a
co-violator space iff `(E, φ)` is uniquely generated. -/
theorem IsViolatorOp.isCoViolatorOp_extremePoints_iff {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) :
    IsCoViolatorOp E (violatorExtremePoints φ) ↔ IsUniquelyGeneratedOp E φ := by
  refine ⟨fun h ↦ hφ.isUniquelyGeneratedOp_iff_hasOutcast_extremePoints.mpr h.2, fun h ↦ ?_⟩
  exact ⟨isContractingOp_violatorExtremePoints E φ,
    hφ.isUniquelyGeneratedOp_iff_hasOutcast_extremePoints.mp h⟩

/-- **Krein–Milman extreme-point property (X7)**: a violator space `(E, φ)` is uniquely generated if
and only if `violatorExtremePoints φ (φ X) = violatorExtremePoints φ X` for every `X ⊆ E`. -/
theorem IsViolatorOp.isUniquelyGeneratedOp_iff_extremePoints_apply {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) :
    IsUniquelyGeneratedOp E φ ↔
      ∀ ⦃X : Finset α⦄, X ⊆ E →
        violatorExtremePoints φ (φ X) = violatorExtremePoints φ X := by
  constructor
  · intro hug X hXE
    have hmem : φ X ∈ cospanningClass E φ X :=
      mem_cospanningClass_iff.mpr ⟨hφ.subset_ground hXE, hφ.idempotent hXE⟩
    rw [hφ.cospanningClass_eq_cospanningClass_extremePoints hug hXE,
      mem_cospanningClass_iff] at hmem
    exact hmem.2
  · intro hexφ
    rw [isUniquelyGeneratedOp_iff_subsingleton]
    intro X B₁ B₂ _ hB₁ hB₂
    have hφB : φ B₁ = φ B₂ := hB₁.apply_eq.trans hB₂.apply_eq.symm
    calc
      B₁ = violatorExtremePoints φ B₁ := (hφ.violatorExtremePoints_eq_of_isSetBasis hB₁).symm
      _ = violatorExtremePoints φ (φ B₁) := (hexφ hB₁.subset_ground).symm
      _ = violatorExtremePoints φ (φ B₂) := by rw [hφB]
      _ = violatorExtremePoints φ B₂ := hexφ hB₂.subset_ground
      _ = B₂ := hφ.violatorExtremePoints_eq_of_isSetBasis hB₂

/-- **Four-way characterization of uniquely generated violator spaces (`List.TFAE`)**: for any
violator space `(E, φ)`, the assertions (i) `(E, φ)` is uniquely generated, (ii) `ex` satisfies the
outcast property **X5**, (iii) `φ(ex(X)) = φ(X)` for all `X ⊆ E` (**X6**), and
(iv) `ex(φ(X)) = ex(X)` for all `X ⊆ E` (**X7**) are all equivalent. -/
theorem IsViolatorOp.isUniquelyGeneratedOp_tfae {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) :
    List.TFAE [
      IsUniquelyGeneratedOp E φ,
      HasOutcast E (violatorExtremePoints φ),
      ∀ ⦃X : Finset α⦄, X ⊆ E → φ (violatorExtremePoints φ X) = φ X,
      ∀ ⦃X : Finset α⦄, X ⊆ E → violatorExtremePoints φ (φ X) = violatorExtremePoints φ X] := by
  tfae_have 1 ↔ 2 := hφ.isUniquelyGeneratedOp_iff_hasOutcast_extremePoints
  tfae_have 1 ↔ 3 := hφ.isUniquelyGeneratedOp_iff_apply_extremePoints
  tfae_have 1 ↔ 4 := hφ.isUniquelyGeneratedOp_iff_extremePoints_apply
  tfae_finish

end UniquelyGenerated

/-! ### Hypercube Graph `H(E)` and Hypercube Interval Partitions -/

section HypercubeGraph

variable [DecidableEq α]

/-- The Boolean hypercube graph `H(E)` on the finite subsets `E.powerset` of `E : Finset α`,
in which two subsets `A, B ⊆ E` are adjacent iff they differ in a single element (`#(A ∆ B) = 1`),
defined by inducing `PaperLib.SimpleGraph.subsetHypercubeGraph α` on
`(E.powerset : Set (Finset α))`. -/
def groundHypercubeGraph (E : Finset α) : SimpleGraph E.powerset :=
  (PaperLib.SimpleGraph.subsetHypercubeGraph α).induce (E.powerset : Set (Finset α))

/-- Two vertices `A, B ∈ E.powerset` are adjacent in `groundHypercubeGraph E` iff `#(A ∆ B) = 1`. -/
@[simp, grind =]
theorem groundHypercubeGraph_adj {E : Finset α} {A B : E.powerset} :
    (groundHypercubeGraph E).Adj A B ↔ (symmDiff A.1 B.1).card = 1 :=
  PaperLib.SimpleGraph.subsetHypercubeGraph_adj

/-- Canonical graph isomorphism between `groundHypercubeGraph E` (`H(E)`) and
`PaperLib.SimpleGraph.subsetHypercubeGraph E`, identifying subsets of `E` with `Finset E`. -/
def groundHypercubeGraphIsoSubset (E : Finset α) :
    groundHypercubeGraph E ≃g PaperLib.SimpleGraph.subsetHypercubeGraph E where
  toFun A := E.attach.filter (fun x ↦ x.1 ∈ A.1)
  invFun S := ⟨S.map (Function.Embedding.subtype _),
    mem_powerset.mpr fun x hx ↦ by
      rcases mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2⟩
  left_inv A := by
    ext x
    simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hyA, hyeq⟩ ↦ hyeq ▸ hyA,
      fun hxA ↦ ⟨x, mem_powerset.mp A.2 hxA, hxA, rfl⟩⟩
  right_inv S := by
    ext ⟨x, hxE⟩
    simp
  map_rel_iff' {A B} := by
    simp only [PaperLib.SimpleGraph.subsetHypercubeGraph_adj, groundHypercubeGraph_adj,
      Equiv.coe_fn_mk]
    have hbij : symmDiff A.1 B.1 =
        (symmDiff (E.attach.filter (fun x ↦ x.1 ∈ A.1))
          (E.attach.filter (fun x ↦ x.1 ∈ B.1))).map (Function.Embedding.subtype _) := by
      ext x
      simp only [mem_symmDiff, mem_map, mem_filter, mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro (⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
        · exact ⟨x, mem_powerset.mp A.2 hxA, Or.inl ⟨hxA, hxB⟩, rfl⟩
        · exact ⟨x, mem_powerset.mp B.2 hxB, Or.inr ⟨hxB, hxA⟩, rfl⟩
      · rintro ⟨y, _, (⟨hyA, hyB⟩ | ⟨hyB, hyA⟩), rfl⟩
        · exact Or.inl ⟨hyA, hyB⟩
        · exact Or.inr ⟨hyB, hyA⟩
    rw [hbij, card_map]

@[simp, grind =]
theorem groundHypercubeGraphIsoSubset_apply (E : Finset α) (A : E.powerset) :
    groundHypercubeGraphIsoSubset E A = E.attach.filter (fun x ↦ x.1 ∈ A.1) := by
  rfl

@[simp, grind =]
theorem groundHypercubeGraphIsoSubset_symm_apply (E : Finset α) (S : Finset E) :
    ((groundHypercubeGraphIsoSubset E).symm S).1 = S.map (Function.Embedding.subtype _) := by
  rfl

/-- Noncomputable graph isomorphism `groundHypercubeGraph E ≃g SimpleGraph.hypercubeGraph E.card`
witnessing that `H(E)` is the `|E|`-dimensional Boolean hypercube graph. -/
noncomputable def groundHypercubeGraphIsoHypercubeGraph (E : Finset α) :
    groundHypercubeGraph E ≃g SimpleGraph.hypercubeGraph E.card :=
  (groundHypercubeGraphIsoSubset E).trans <|
    (PaperLib.SimpleGraph.subsetHypercubeGraphCongr
      ((Fintype.equivFin E).trans (finCongr (Fintype.card_coe E)))).trans
      (PaperLib.SimpleGraph.hypercubeGraphIsoSubsetHypercubeGraph E.card).symm

end HypercubeGraph

section HypercubePartition

/-- The cospanning partition `𝒫_σ = (cospanningSetoid E σ).classes` of the vertex set `E.powerset`
of `H(E)` into cospanning equivalence classes. -/
def cospanningClasses (E : Finset α) (σ : Finset α → β) : Set (Set E.powerset) :=
  (cospanningSetoid E σ).classes

/-- `cospanningClasses E σ` is always a partition of `E.powerset`. -/
theorem isPartition_cospanningClasses (E : Finset α) (σ : Finset α → β) :
    Setoid.IsPartition (cospanningClasses E σ) :=
  Setoid.isPartition_classes (cospanningSetoid E σ)

/-- A collection `P : Set (Set E.powerset)` of vertex sets of `H(E)` is a *hypercube partition*
if `P` is a partition of `E.powerset` into pairwise disjoint nonempty subsets and every block
`C ∈ P` is an order interval `Set.Icc A B = {X : E.powerset | A.1 ⊆ X.1 ∧ X.1 ⊆ B.1}` for some
`A, B ∈ E.powerset` with `A ≤ B`. -/
@[expose]
def IsHypercubeIntervalPartition (E : Finset α) (P : Set (Set E.powerset)) : Prop :=
  Setoid.IsPartition P ∧ ∀ C ∈ P, ∃ A B : E.powerset, A ≤ B ∧ C = Set.Icc A B

/-- Characterization of `PaperLib.Finset.IsHypercubeIntervalPartition`. -/
theorem isHypercubeIntervalPartition_iff {E : Finset α} {P : Set (Set E.powerset)} :
    IsHypercubeIntervalPartition E P ↔
      Setoid.IsPartition P ∧ ∀ C ∈ P, ∃ A B : E.powerset, A ≤ B ∧ C = Set.Icc A B :=
  Iff.rfl

/-- **Brise–Gärtner Hypercube Partition Theorem (forward direction)**: if `(E, φ)` is a uniquely
generated violator space, then its cospanning partition `cospanningClasses E φ` is a hypercube
interval partition of `H(E)`, with each equivalence class `[A]_φ` equal to the interval
`[ex(A), φ(A)]`. -/
theorem IsViolatorOp.isHypercubeIntervalPartition_cospanningClasses {E : Finset α}
    {φ : Finset α → Finset α} (hφ : IsViolatorOp E φ) (hug : IsUniquelyGeneratedOp E φ) :
    IsHypercubeIntervalPartition E (cospanningClasses E φ) := by
  classical
  refine ⟨isPartition_cospanningClasses E φ, ?_⟩
  rintro C ⟨A, rfl⟩
  have hAE : A.1 ⊆ E := mem_powerset.mp A.2
  let exA : E.powerset :=
    ⟨violatorExtremePoints φ A.1, mem_powerset.mpr ((violatorExtremePoints_subset φ A.1).trans hAE)⟩
  let φA : E.powerset := ⟨φ A.1, mem_powerset.mpr (hφ.subset_ground hAE)⟩
  have hle : exA ≤ φA := (violatorExtremePoints_subset φ A.1).trans (hφ.subset_apply hAE)
  refine ⟨exA, φA, hle, ?_⟩
  ext X
  have hXE : X.1 ⊆ E := mem_powerset.mp X.2
  have hcl := Set.ext_iff.mp (hφ.cospanningClass_eq_Icc hug hAE) X.1
  change φ X.1 = φ A.1 ↔ violatorExtremePoints φ A.1 ⊆ X.1 ∧ X.1 ⊆ φ A.1
  simpa [mem_cospanningClass_iff, hXE, Set.mem_Icc] using hcl

/-- **Brise–Gärtner Hypercube Partition Theorem (converse direction)**: every hypercube interval
partition `P` of `H(E)` is the cospanning partition `cospanningClasses E φ` of a uniquely
generated violator operator `φ` on `E` (and `φ` is uniquely determined on all subsets of `E`). -/
theorem IsHypercubeIntervalPartition.exists_isViolatorOp_cospanningClasses_eq {E : Finset α}
    {P : Set (Set E.powerset)} (hP : IsHypercubeIntervalPartition E P) :
    ∃ φ : Finset α → Finset α,
      IsViolatorOp E φ ∧ IsUniquelyGeneratedOp E φ ∧ cospanningClasses E φ = P := by
  classical
  obtain ⟨hpart, hint⟩ := hP
  let R : Setoid E.powerset := Setoid.mkClasses P hpart.2
  have hR_classes : R.classes = P := Setoid.classes_mkClasses P hpart
  have hR1 : IsUnionClosedSetoid E R := by
    intro X Y hXY
    obtain ⟨C, ⟨hCP, hXC⟩, _⟩ := hpart.2 X
    have hYC : Y ∈ C := hXY C hCP hXC
    obtain ⟨A, B, _, rfl⟩ := hint C hCP
    have hUXY : (⟨X.1 ∪ Y.1,
        mem_powerset.mpr (union_subset (mem_powerset.mp X.2) (mem_powerset.mp Y.2))⟩ : E.powerset) ∈
        Set.Icc A B :=
      ⟨hXC.1.trans subset_union_left, union_subset hXC.2 hYC.2⟩
    intro D hDP hXD
    have hDC : D = Set.Icc A B := Setoid.eq_of_mem_eqv_class hpart.2 hDP hXD hCP hXC
    exact hDC ▸ hUXY
  have hR2 : IsOrderConvexSetoid E R := by
    intro X Y Z hXY hYZ hXZ
    obtain ⟨C, ⟨hCP, hXC⟩, _⟩ := hpart.2 X
    have hZC : Z ∈ C := hXZ C hCP hXC
    obtain ⟨A, B, _, rfl⟩ := hint C hCP
    have hYC : Y ∈ Set.Icc A B := ⟨hXC.1.trans hXY, hYZ.trans hZC.2⟩
    intro D hDP hXD
    have hDC : D = Set.Icc A B := Setoid.eq_of_mem_eqv_class hpart.2 hDP hXD hCP hXC
    exact hDC ▸ hYC
  have hR3 : IsInterClosedSetoid E R := by
    intro X Y hXY
    obtain ⟨C, ⟨hCP, hXC⟩, _⟩ := hpart.2 X
    have hYC : Y ∈ C := hXY C hCP hXC
    obtain ⟨A, B, _, rfl⟩ := hint C hCP
    have hIXY : (⟨X.1 ∩ Y.1,
        mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp X.2))⟩ : E.powerset) ∈
        Set.Icc A B :=
      ⟨subset_inter hXC.1 hYC.1, inter_subset_left.trans hXC.2⟩
    intro D hDP hXD
    have hDC : D = Set.Icc A B := Setoid.eq_of_mem_eqv_class hpart.2 hDP hXD hCP hXC
    exact hDC ▸ hIXY
  let φ := maxInSetoidClass E R
  have hφ : IsViolatorOp E φ := isViolatorOp_maxInSetoidClass hR1 hR2
  have hcosp : cospanningSetoid E φ = R := cospanningSetoid_maxInSetoidClass hR1
  have hug : IsUniquelyGeneratedOp E φ := by
    rw [hφ.isUniquelyGeneratedOp_iff_inter_eq]
    intro X Y hXE hYE hφXY
    have hRXY : R.r ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩ :=
      (Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩ ⟨Y, mem_powerset.mpr hYE⟩).mp hφXY
    have hR_inter := hR3 hRXY
    exact ((Setoid.ext_iff.mp hcosp ⟨X, mem_powerset.mpr hXE⟩
      ⟨X ∩ Y, mem_powerset.mpr (inter_subset_left.trans hXE)⟩).mpr hR_inter).symm
  refine ⟨φ, hφ, hug, ?_⟩
  change (cospanningSetoid E φ).classes = P
  rw [hcosp, hR_classes]

end HypercubePartition

end PaperLib.Finset
