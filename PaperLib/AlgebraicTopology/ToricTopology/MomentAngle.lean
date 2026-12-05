module

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action

import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Moment-Angle Complexes, Coordinate Isotropy Subgroups, and Cubical Orbit Homeomorphisms

For an arbitrary index type $\iota$ and $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$, this module
develops coordinate subgroups, coordinatewise equivariant polyhedral products, complex and real
moment-angle complexes ($\mathcal{Z}_F$, $\mathbb{R}\mathcal{Z}_F$), cubical polyhedral complexes
($\mathcal{C}_F$), exact zero-support isotropy subgroups and face witnesses, the conjugation-fixed
closed embedding $\mathbb{R}\mathcal{Z}_F \hookrightarrow \mathcal{Z}_F$, Buchstaber--Panov cubical
orbit homeomorphisms, and `Nontrivial` witnesses on $\mathrm{Fin}\,2$.

## Main declarations

- `Subgroup.piCoord`, `AddSubgroup.piCoord`: coordinate subgroups supported on $S \subseteq \iota$.
- `TopologicalSpace.IsInvariantPair`, `TopologicalSpace.polyhedralSupport_smul_eq`,
  `TopologicalSpace.instMulActionPolyhedralProduct`,
  `TopologicalSpace.instMulActionComplementPolyhedralProduct`: equivariant polyhedral products.
- `TopologicalSpace.unitComplexDisk`, `TopologicalSpace.norm_coe_unitComplexDisk_le_one`,
  `TopologicalSpace.unitComplexCircle`,
  `TopologicalSpace.momentAngleComplex`, `TopologicalSpace.realMomentAngleComplex`,
  `TopologicalSpace.unitIntervalOne`, `TopologicalSpace.cubicalPolyhedralComplex`: moment-angle and
  cubical polyhedral complexes.
- `TopologicalSpace.complexZeroSupport`, `TopologicalSpace.stabilizer_momentAngleComplex`,
  `TopologicalSpace.momentAngleFacePoint`, `TopologicalSpace.realZeroSupport`,
  `TopologicalSpace.stabilizer_realMomentAngleComplex`, `TopologicalSpace.realMomentAngleFacePoint`,
  `TopologicalSpace.intUnitsToCircle`, `TopologicalSpace.realToComplexMomentAngle`,
  `TopologicalSpace.isClosedEmbedding_realToComplexMomentAngle`: isotropy and real-locus embedding.
- `TopologicalSpace.momentAngleOrbitHomeomorphCubical`,
  `TopologicalSpace.realMomentAngleOrbitHomeomorphCubical`,
  `TopologicalSpace.momentAngleOrbitHomeomorphRealMomentAngleOrbit`: cubical orbit homeomorphisms.
-/
@[expose] public section
namespace Subgroup
section PiCoord
variable {ι : Type*}
/-- Coordinate subgroup $G^{(S)} = \{g \mid \forall i \notin S,\, g_i = 1\}$. -/
@[to_additive /-- Additive coordinate subgroup $A^{(S)}$ vanishing outside $S$. -/]
def piCoord (G : ι → Type*) [∀ i, Group (G i)] (S : Set ι) : Subgroup (∀ i, G i) where
  carrier := {g : ∀ i, G i | ∀ i, i ∉ S → g i = 1}
  mul_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  one_mem' _ _ := rfl
  inv_mem' ha i hi := by simp [ha i hi]

/-- Definitional unfolding of `Subgroup.piCoord`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.piCoord`. -/]
lemma piCoord_def (G : ι → Type*) [∀ i, Group (G i)] (S : Set ι) :
    (piCoord G S : Set (∀ i, G i)) = {g : ∀ i, G i | ∀ i, i ∉ S → g i = 1} := rfl

/-- Membership in `Subgroup.piCoord G S` means vanishing outside $S$. -/
@[to_additive (attr := grind =)
  /-- Membership in `AddSubgroup.piCoord A S` means vanishing outside $S$. -/]
lemma mem_piCoord_iff {G : ι → Type*} [∀ i, Group (G i)] {S : Set ι} {g : ∀ i, G i} :
    g ∈ piCoord G S ↔ ∀ i, i ∉ S → g i = 1 := Iff.rfl

/-- Over `∅`, `Subgroup.piCoord G ∅` is `⊥`. -/
@[to_additive (attr := simp) /-- Over `∅`, `AddSubgroup.piCoord A ∅` is `⊥`. -/]
theorem piCoord_empty (G : ι → Type*) [∀ i, Group (G i)] : piCoord G ∅ = ⊥ := by
  ext g; simp [mem_piCoord_iff, funext_iff]

/-- Over `Set.univ`, `Subgroup.piCoord G Set.univ` is `⊤`. -/
@[to_additive (attr := simp) /-- Over `Set.univ`, `AddSubgroup.piCoord A Set.univ` is `⊤`. -/]
theorem piCoord_univ (G : ι → Type*) [∀ i, Group (G i)] : piCoord G Set.univ = ⊤ := by
  ext g; simp [mem_piCoord_iff]

/-- Inclusion $S \subseteq T$ induces `piCoord G S ≤ piCoord G T`. -/
@[to_additive /-- Inclusion $S \subseteq T$ induces `piCoord A S ≤ piCoord A T`. -/]
theorem piCoord_mono {G : ι → Type*} [∀ i, Group (G i)] {S T : Set ι} (hST : S ⊆ T) :
    piCoord G S ≤ piCoord G T := fun _ hg i hiT ↦ hg i fun hiS ↦ hiT (hST hiS)

/-- Coordinate subgroups preserve binary intersections. -/
@[to_additive (attr := simp) /-- Additive coordinate subgroups preserve binary intersections. -/]
theorem piCoord_inter (G : ι → Type*) [∀ i, Group (G i)] (S T : Set ι) :
    piCoord G (S ∩ T) = piCoord G S ⊓ piCoord G T := by
  ext g; simp only [mem_piCoord_iff, Set.mem_inter_iff, not_and_or, Subgroup.mem_inf]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun ⟨hS, hT⟩ i hi ↦ hi.elim (hS i) (hT i)⟩
end PiCoord
end Subgroup

namespace TopologicalSpace
open scoped ContinuousMap
/-- A coordinatewise action of $(G_i)_{i \in \iota}$ on $(X_i)_{i \in \iota}$ preserves
$(A_i)_{i \in \iota}$ if $g_i \cdot A_i \subseteq A_i$ for all $i$ and $g_i$. -/
class IsInvariantPair {ι : Type*} (G : ι → Type*) {X : ι → Type*} [∀ i, SMul (G i) (X i)]
    (A : ∀ i, Set (X i)) : Prop where
  /-- Every scalar $g_i \in G_i$ maps $A_i$ into $A_i$. -/
  mapsTo : ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i)

/-- Unfolding characterization of `TopologicalSpace.IsInvariantPair`. -/
@[grind =] theorem isInvariantPair_iff {ι : Type*} (G : ι → Type*) {X : ι → Type*}
    [∀ i, SMul (G i) (X i)] (A : ∀ i, Set (X i)) :
    IsInvariantPair G A ↔ ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i) :=
  ⟨fun h ↦ h.mapsTo, fun h ↦ ⟨h⟩⟩

section EquivariantSetTheory
variable {ι : Type*} {G : ι → Type*} {X : ι → Type*} [∀ i, Group (G i)]
  [∀ i, MulAction (G i) (X i)] {A : ∀ i, Set (X i)}
/-- Group actions preserving each $A_i$ satisfy $g \cdot x \in A_i \iff x \in A_i$. -/
theorem smul_mem_iff_of_mapsTo (hA : ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i))
    (i : ι) (g : G i) (x : X i) : g • x ∈ A i ↔ x ∈ A i :=
  ⟨fun hgx ↦ by simpa using hA i g⁻¹ hgx, fun hx ↦ hA i g hx⟩

/-- Coordinatewise group actions preserving each $A_i$ leave `polyhedralSupport` invariant. -/
theorem polyhedralSupport_smul_eq (hA : ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i))
    (g : ∀ i, G i) (x : ∀ i, X i) : polyhedralSupport A (g • x) = polyhedralSupport A x := by
  ext i; simp [smul_mem_iff_of_mapsTo hA]

/-- An `IsInvariantPair` action preserves `polyhedralSupport A`. -/
@[simp, grind =] theorem polyhedralSupport_smul [IsInvariantPair G A] (g : ∀ i, G i)
    (x : ∀ i, X i) : polyhedralSupport A (g • x) = polyhedralSupport A x :=
  polyhedralSupport_smul_eq IsInvariantPair.mapsTo g x

/-- Coordinatewise scalar multiplication preserves `polyhedralProduct A F` under invariance. -/
theorem smul_mem_polyhedralProduct {F : LowerSet (Set ι)}
    (hA : ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i)) (g : ∀ i, G i) {x : ∀ i, X i}
    (hx : x ∈ polyhedralProduct A F) : g • x ∈ polyhedralProduct A F := by
  rw [mem_polyhedralProduct_iff] at hx ⊢; rwa [polyhedralSupport_smul_eq hA]

/-- Scalar multiplication preserves `complementPolyhedralProduct A F` under invariance. -/
theorem smul_mem_complementPolyhedralProduct {F : LowerSet (Set ι)}
    (hA : ∀ i (g : G i), Set.MapsTo (g • ·) (A i) (A i)) (g : ∀ i, G i) {x : ∀ i, X i}
    (hx : x ∈ complementPolyhedralProduct A F) : g • x ∈ complementPolyhedralProduct A F := by
  rw [mem_complementPolyhedralProduct_iff] at hx ⊢; rwa [polyhedralSupport_smul_eq hA]

/-- Coordinatewise scalar action of $\prod_{i \in \iota} G_i$ on `polyhedralProduct A F`. -/
instance instSMulPolyhedralProduct [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    SMul (∀ i, G i) (polyhedralProduct A F) :=
  ⟨fun g x ↦ ⟨g • x.1, smul_mem_polyhedralProduct IsInvariantPair.mapsTo g x.2⟩⟩

/-- Coordinatewise scalar action of $\prod_{i \in \iota} G_i$ on $\mathcal{U}_F$. -/
instance instSMulComplementPolyhedralProduct [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    SMul (∀ i, G i) (complementPolyhedralProduct A F) :=
  ⟨fun g x ↦ ⟨g • x.1, smul_mem_complementPolyhedralProduct IsInvariantPair.mapsTo g x.2⟩⟩

/-- Coercion from `polyhedralProduct A F` commutes with scalar multiplication. -/
@[simp, grind =] lemma coe_smul_polyhedralProduct [IsInvariantPair G A] (F : LowerSet (Set ι))
    (g : ∀ i, G i) (x : polyhedralProduct A F) :
    ((g • x : polyhedralProduct A F) : ∀ i, X i) = g • (x : ∀ i, X i) := rfl

/-- Coercion from `complementPolyhedralProduct A F` commutes with scalar multiplication. -/
@[simp, grind =] lemma coe_smul_complementPolyhedralProduct [IsInvariantPair G A]
    (F : LowerSet (Set ι)) (g : ∀ i, G i) (x : complementPolyhedralProduct A F) :
    ((g • x : complementPolyhedralProduct A F) : ∀ i, X i) = g • (x : ∀ i, X i) := rfl

/-- Associative unital action of $\prod_{i \in \iota} G_i$ on `polyhedralProduct A F`. -/
instance instMulActionPolyhedralProduct [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    MulAction (∀ i, G i) (polyhedralProduct A F) where
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- Associative unital action of $\prod_{i \in \iota} G_i$ on $\mathcal{U}_F$. -/
instance instMulActionComplementPolyhedralProduct [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    MulAction (∀ i, G i) (complementPolyhedralProduct A F) where
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
end EquivariantSetTheory

section EquivariantTopology
variable {ι : Type*} {G : ι → Type*} {X : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, MulAction (G i) (X i)] {A : ∀ i, Set (X i)}
/-- Coordinatewise continuous translations pass to `polyhedralProduct A F`. -/
instance instContinuousConstSMulPolyhedralProduct [∀ i, ContinuousConstSMul (G i) (X i)]
    [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    ContinuousConstSMul (∀ i, G i) (polyhedralProduct A F) :=
  ⟨fun g ↦ Continuous.subtype_mk (continuous_pi fun i ↦ (continuous_const_smul (g i)).comp
    ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- Coordinatewise continuous translations pass to `complementPolyhedralProduct A F`. -/
instance instContinuousConstSMulComplementPolyhedralProduct [∀ i, ContinuousConstSMul (G i) (X i)]
    [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    ContinuousConstSMul (∀ i, G i) (complementPolyhedralProduct A F) :=
  ⟨fun g ↦ Continuous.subtype_mk (continuous_pi fun i ↦ (continuous_const_smul (g i)).comp
    ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- Every subgroup $K \le \prod_{i \in \iota} G_i$ acts by continuous translations on
`polyhedralProduct A F`. -/
theorem continuous_subgroup_smul_polyhedralProduct [∀ i, ContinuousConstSMul (G i) (X i)]
    [IsInvariantPair G A] (F : LowerSet (Set ι)) (K : Subgroup (∀ i, G i)) (k : K) :
    Continuous fun x : polyhedralProduct A F ↦ k • x :=
  (TauCeti.Subgroup.continuousConstSMul K).continuous_const_smul k

/-- Jointly continuous coordinatewise actions pass to `polyhedralProduct A F`. -/
instance instContinuousSMulPolyhedralProduct [∀ i, TopologicalSpace (G i)]
    [∀ i, ContinuousSMul (G i) (X i)] [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    ContinuousSMul (∀ i, G i) (polyhedralProduct A F) :=
  Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl

/-- Jointly continuous coordinatewise actions pass to `complementPolyhedralProduct A F`. -/
instance instContinuousSMulComplementPolyhedralProduct [∀ i, TopologicalSpace (G i)]
    [∀ i, ContinuousSMul (G i) (X i)] [IsInvariantPair G A] (F : LowerSet (Set ι)) :
    ContinuousSMul (∀ i, G i) (complementPolyhedralProduct A F) :=
  Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
end EquivariantTopology

section CoordinatePairs
/-- The closed unit complex disk $\mathbb{D}^2 = \{z \in \mathbb{C} \mid \|z\| \le 1\}$. -/
abbrev unitComplexDisk : Type := Metric.closedBall (0 : ℂ) 1

/-- Every point of `unitComplexDisk` has complex norm at most $1$. -/
theorem norm_coe_unitComplexDisk_le_one (z : unitComplexDisk) : ‖(z : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp z.2

/-- Boundary unit circle $\mathbb{S}^1 = \{z \in \mathbb{D}^2 \mid \|z\| = 1\}$. -/
def unitComplexCircle : Set unitComplexDisk := {z : unitComplexDisk | ‖(z : ℂ)‖ = 1}

/-- Definitional unfolding of `unitComplexCircle`. -/
lemma unitComplexCircle_def : unitComplexCircle = {z : unitComplexDisk | ‖(z : ℂ)‖ = 1} := rfl

/-- Membership criterion for `unitComplexCircle`. -/
@[simp, grind =] lemma mem_unitComplexCircle_iff {z : unitComplexDisk} :
    z ∈ unitComplexCircle ↔ ‖(z : ℂ)‖ = 1 := Iff.rfl

/-- `unitComplexCircle` is closed in `unitComplexDisk`. -/
theorem isClosed_unitComplexCircle : IsClosed unitComplexCircle :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- `unitComplexCircle` is compact in `unitComplexDisk`. -/
theorem isCompact_unitComplexCircle : IsCompact unitComplexCircle :=
  isClosed_unitComplexCircle.isCompact

/-- Multiplicative action of `Circle` on `unitComplexDisk` via complex multiplication. -/
noncomputable scoped instance instMulActionCircleUnitComplexDisk :
    MulAction Circle unitComplexDisk :=
  inferInstanceAs (MulAction (Metric.sphere (0 : ℂ) 1) unitComplexDisk)

/-- Coercion of `u • z` for `u : Circle` and `z : unitComplexDisk` to `ℂ`. -/
@[simp, grind =] lemma coe_smul_unitComplexDisk (u : Circle) (z : unitComplexDisk) :
    ((u • z : unitComplexDisk) : ℂ) = (u : ℂ) * (z : ℂ) := rfl

/-- Jointly continuous action of `Circle` on `unitComplexDisk`. -/
scoped instance instContinuousSMulCircleUnitComplexDisk : ContinuousSMul Circle unitComplexDisk :=
  inferInstanceAs (ContinuousSMul (Metric.sphere (0 : ℂ) 1) unitComplexDisk)

/-- Constant families of `(unitComplexDisk, unitComplexCircle)` are `Circle`-invariant pairs. -/
instance instIsInvariantPairCircleUnitComplexCircle {ι : Type*} :
    IsInvariantPair (fun _ : ι ↦ Circle) (fun _ : ι ↦ unitComplexCircle) :=
  ⟨fun _ u _ hz ↦ by
    rw [mem_unitComplexCircle_iff] at hz ⊢
    rw [coe_smul_unitComplexDisk, norm_mul, Circle.norm_coe, one_mul, hz]⟩

/-- Sign-multiplication action of `ℤˣ` on `Set.Icc (-1 : ℝ) 1`. -/
noncomputable scoped instance instMulActionIntUnitsIcc : MulAction ℤˣ (Set.Icc (-1 : ℝ) 1) where
  smul u x := ⟨((u : ℤ) : ℝ) * (x : ℝ), by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [Units.val_one, Int.cast_one, one_mul]; exact x.2
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
  one_smul x := Subtype.ext (by
    change (((1 : ℤˣ) : ℤ) : ℝ) * (x : ℝ) = (x : ℝ); simp)
  mul_smul u v x := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) * (x : ℝ) = ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * (x : ℝ))
    simp [Units.val_mul, mul_assoc])

/-- Coercion of `u • x` for `u : ℤˣ` and `x : Set.Icc (-1 : ℝ) 1` to `ℝ`. -/
@[simp, grind =] lemma coe_smul_intUnits_Icc (u : ℤˣ) (x : Set.Icc (-1 : ℝ) 1) :
    ((u • x : Set.Icc (-1 : ℝ) 1) : ℝ) = ((u : ℤ) : ℝ) * (x : ℝ) := rfl

/-- Continuous-translation action of `ℤˣ` on `Set.Icc (-1 : ℝ) 1`. -/
scoped instance instContinuousConstSMulIntUnitsIcc : ContinuousConstSMul ℤˣ (Set.Icc (-1 : ℝ) 1) :=
  ⟨fun u ↦ Continuous.subtype_mk ((continuous_const (y := ((u : ℤ) : ℝ))).mul
    continuous_subtype_val) _⟩

/-- A point $x \in [-1, 1]$ lies in `unitIntervalBoundary` iff $|x| = 1$. -/
theorem mem_unitIntervalBoundary_iff_abs_eq_one {x : Set.Icc (-1 : ℝ) 1} :
    x ∈ unitIntervalBoundary ↔ |(x : ℝ)| = 1 := by
  rw [mem_unitIntervalBoundary_iff]
  refine ⟨fun h ↦ by rcases h with h | h <;> simp [h], fun h ↦ ?_⟩
  rcases abs_cases (x : ℝ) with ⟨hx, _⟩ | ⟨hx, _⟩
  · exact Or.inr (hx.symm.trans h)
  · exact Or.inl (by linarith)

/-- Constant families of `(Set.Icc (-1 : ℝ) 1, unitIntervalBoundary)` are `ℤˣ`-invariant pairs. -/
instance instIsInvariantPairIntUnitsUnitIntervalBoundary {ι : Type*} :
    IsInvariantPair (fun _ : ι ↦ ℤˣ) (fun _ : ι ↦ unitIntervalBoundary) :=
  ⟨fun _ u x hx ↦ by
    rw [mem_unitIntervalBoundary_iff_abs_eq_one] at hx ⊢
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hx
    · simpa [Units.val_neg] using hx⟩

/-- Singleton right endpoint $\{1\}$ inside the unit interval $[0, 1]$. -/
def unitIntervalOne : Set (Set.Icc (0 : ℝ) 1) := {(⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)}

/-- Definitional unfolding of `unitIntervalOne`. -/
lemma unitIntervalOne_def : unitIntervalOne = {(⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} := rfl

/-- Membership criterion for `unitIntervalOne`. -/
@[simp, grind =] lemma mem_unitIntervalOne_iff {y : Set.Icc (0 : ℝ) 1} :
    y ∈ unitIntervalOne ↔ (y : ℝ) = 1 := Subtype.ext_iff

/-- `unitIntervalOne` is closed in `Set.Icc (0 : ℝ) 1`. -/
theorem isClosed_unitIntervalOne : IsClosed unitIntervalOne := isClosed_singleton

/-- `unitIntervalOne` is compact in `Set.Icc (0 : ℝ) 1`. -/
theorem isCompact_unitIntervalOne : IsCompact unitIntervalOne := isCompact_singleton
end CoordinatePairs

section MomentAngleDefs
variable {ι : Type*}
/-- Complex moment-angle complex $\mathcal{Z}_F = (\mathbb{D}^2, \mathbb{S}^1)^F$. -/
def momentAngleComplex (F : LowerSet (Set ι)) : Set (ι → unitComplexDisk) :=
  polyhedralProduct (fun _ : ι ↦ unitComplexCircle) F

/-- Definitional unfolding of `TopologicalSpace.momentAngleComplex`. -/
lemma momentAngleComplex_def (F : LowerSet (Set ι)) :
    momentAngleComplex F = polyhedralProduct (fun _ : ι ↦ unitComplexCircle) F := rfl

/-- Membership criterion for `TopologicalSpace.momentAngleComplex F`. -/
@[simp, grind =] theorem mem_momentAngleComplex_iff {F : LowerSet (Set ι)}
    {z : ι → unitComplexDisk} : z ∈ momentAngleComplex F ↔ {i : ι | ‖(z i : ℂ)‖ ≠ 1} ∈ F :=
  mem_polyhedralProduct_iff

/-- Coordinatewise torus action of `(ι → Circle)` on `momentAngleComplex F`. -/
noncomputable instance instMulActionCircleMomentAngleComplex (F : LowerSet (Set ι)) :
    MulAction (ι → Circle) (momentAngleComplex F) :=
  inferInstanceAs (MulAction (ι → Circle) (polyhedralProduct (fun _ : ι ↦ unitComplexCircle) F))

/-- Coercion from `momentAngleComplex F` commutes with the `(ι → Circle)` action. -/
@[simp, grind =] lemma coe_smul_momentAngleComplex (F : LowerSet (Set ι)) (t : ι → Circle)
    (z : momentAngleComplex F) :
    ((t • z : momentAngleComplex F) : ι → unitComplexDisk) = t • (z : ι → unitComplexDisk) := rfl

/-- Jointly continuous torus action of `(ι → Circle)` on `momentAngleComplex F`. -/
instance instContinuousSMulCircleMomentAngleComplex (F : LowerSet (Set ι)) :
    ContinuousSMul (ι → Circle) (momentAngleComplex F) :=
  inferInstanceAs
    (ContinuousSMul (ι → Circle) (polyhedralProduct (fun _ : ι ↦ unitComplexCircle) F))

/-- `momentAngleComplex F` is closed whenever $F$ is finite. -/
theorem isClosed_momentAngleComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsClosed (momentAngleComplex F) :=
  isClosed_polyhedralProduct_of_finite (fun _ ↦ isClosed_unitComplexCircle) hF

/-- `momentAngleComplex F` is compact whenever $F$ is finite. -/
theorem isCompact_momentAngleComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsCompact (momentAngleComplex F) :=
  isCompact_polyhedralProduct_of_finite (fun _ ↦ isCompact_unitComplexCircle) hF

/-- Over finite $\iota$, `momentAngleComplex F` is closed in $(\mathbb{D}^2)^\iota$. -/
theorem isClosed_momentAngleComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsClosed (momentAngleComplex F) :=
  isClosed_polyhedralProduct (fun _ ↦ isClosed_unitComplexCircle) F

/-- Over finite $\iota$, `momentAngleComplex F` is compact in $(\mathbb{D}^2)^\iota$. -/
theorem isCompact_momentAngleComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsCompact (momentAngleComplex F) :=
  isCompact_polyhedralProduct (fun _ ↦ isCompact_unitComplexCircle) F

/-- Real moment-angle complex $\mathbb{R}\mathcal{Z}_F = ([-1, 1], \{-1, 1\})^F$. -/
def realMomentAngleComplex (F : LowerSet (Set ι)) : Set (ι → Set.Icc (-1 : ℝ) 1) :=
  polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary) F

/-- Definitional unfolding of `TopologicalSpace.realMomentAngleComplex`. -/
lemma realMomentAngleComplex_def (F : LowerSet (Set ι)) :
    realMomentAngleComplex F = polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary) F := rfl

/-- Membership criterion for `TopologicalSpace.realMomentAngleComplex F`. -/
@[simp, grind =] theorem mem_realMomentAngleComplex_iff {F : LowerSet (Set ι)}
    {x : ι → Set.Icc (-1 : ℝ) 1} :
    x ∈ realMomentAngleComplex F ↔ {i : ι | x i ∉ unitIntervalBoundary} ∈ F :=
  mem_polyhedralProduct_iff

/-- Coordinatewise sign action of `(ι → ℤˣ)` on `realMomentAngleComplex F`. -/
noncomputable instance instMulActionIntUnitsRealMomentAngleComplex (F : LowerSet (Set ι)) :
    MulAction (ι → ℤˣ) (realMomentAngleComplex F) :=
  inferInstanceAs (MulAction (ι → ℤˣ) (polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary) F))

/-- Coercion from `realMomentAngleComplex F` commutes with the `(ι → ℤˣ)` action. -/
@[simp, grind =] lemma coe_smul_realMomentAngleComplex (F : LowerSet (Set ι)) (ε : ι → ℤˣ)
    (x : realMomentAngleComplex F) :
    ((ε • x : realMomentAngleComplex F) : ι → Set.Icc (-1 : ℝ) 1) =
      ε • (x : ι → Set.Icc (-1 : ℝ) 1) := rfl

/-- Continuous-translation sign action of `(ι → ℤˣ)` on `realMomentAngleComplex F`. -/
instance instContinuousConstSMulIntUnitsRealMomentAngleComplex (F : LowerSet (Set ι)) :
    ContinuousConstSMul (ι → ℤˣ) (realMomentAngleComplex F) :=
  inferInstanceAs (ContinuousConstSMul (ι → ℤˣ)
    (polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary) F))

/-- Over `simplexOneBoundary`, `realMomentAngleComplex` equals `realMomentAngleSquare`. -/
theorem realMomentAngleComplex_simplexOneBoundary :
    realMomentAngleComplex simplexOneBoundary = realMomentAngleSquare := by
  rw [realMomentAngleComplex_def, realMomentAngleSquare_def]

/-- `realMomentAngleComplex F` is closed whenever $F$ is finite. -/
theorem isClosed_realMomentAngleComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsClosed (realMomentAngleComplex F) :=
  isClosed_polyhedralProduct_of_finite (fun _ ↦ isClosed_unitIntervalBoundary) hF

/-- `realMomentAngleComplex F` is compact whenever $F$ is finite. -/
theorem isCompact_realMomentAngleComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsCompact (realMomentAngleComplex F) :=
  isCompact_polyhedralProduct_of_finite (fun _ ↦ isCompact_unitIntervalBoundary) hF

/-- Over finite $\iota$, `realMomentAngleComplex F` is closed in $[-1, 1]^\iota$. -/
theorem isClosed_realMomentAngleComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsClosed (realMomentAngleComplex F) :=
  isClosed_polyhedralProduct (fun _ ↦ isClosed_unitIntervalBoundary) F

/-- Over finite $\iota$, `realMomentAngleComplex F` is compact in $[-1, 1]^\iota$. -/
theorem isCompact_realMomentAngleComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsCompact (realMomentAngleComplex F) :=
  isCompact_polyhedralProduct (fun _ ↦ isCompact_unitIntervalBoundary) F

/-- Cubical polyhedral complex $\mathcal{C}_F = ([0, 1], \{1\})^F \subseteq [0, 1]^\iota$. -/
def cubicalPolyhedralComplex (F : LowerSet (Set ι)) : Set (ι → Set.Icc (0 : ℝ) 1) :=
  polyhedralProduct (fun _ : ι ↦ unitIntervalOne) F

/-- Definitional unfolding of `TopologicalSpace.cubicalPolyhedralComplex`. -/
lemma cubicalPolyhedralComplex_def (F : LowerSet (Set ι)) :
    cubicalPolyhedralComplex F = polyhedralProduct (fun _ : ι ↦ unitIntervalOne) F := rfl

/-- Membership criterion for `TopologicalSpace.cubicalPolyhedralComplex F`. -/
@[simp, grind =] theorem mem_cubicalPolyhedralComplex_iff {F : LowerSet (Set ι)}
    {y : ι → Set.Icc (0 : ℝ) 1} :
    y ∈ cubicalPolyhedralComplex F ↔ {i : ι | (y i : ℝ) ≠ 1} ∈ F := by
  rw [cubicalPolyhedralComplex_def, mem_polyhedralProduct_iff]; congr! 1; ext i; simp

/-- `cubicalPolyhedralComplex F` is closed whenever $F$ is finite. -/
theorem isClosed_cubicalPolyhedralComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsClosed (cubicalPolyhedralComplex F) :=
  isClosed_polyhedralProduct_of_finite (fun _ ↦ isClosed_unitIntervalOne) hF

/-- `cubicalPolyhedralComplex F` is compact whenever $F$ is finite. -/
theorem isCompact_cubicalPolyhedralComplex_of_finite {F : LowerSet (Set ι)}
    (hF : (F : Set (Set ι)).Finite) : IsCompact (cubicalPolyhedralComplex F) :=
  isCompact_polyhedralProduct_of_finite (fun _ ↦ isCompact_unitIntervalOne) hF

/-- Over finite $\iota$, `cubicalPolyhedralComplex F` is closed in $[0, 1]^\iota$. -/
theorem isClosed_cubicalPolyhedralComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsClosed (cubicalPolyhedralComplex F) :=
  isClosed_polyhedralProduct (fun _ ↦ isClosed_unitIntervalOne) F

/-- Over finite $\iota$, `cubicalPolyhedralComplex F` is compact in $[0, 1]^\iota$. -/
theorem isCompact_cubicalPolyhedralComplex [Finite ι] (F : LowerSet (Set ι)) :
    IsCompact (cubicalPolyhedralComplex F) :=
  isCompact_polyhedralProduct (fun _ ↦ isCompact_unitIntervalOne) F
end MomentAngleDefs
end TopologicalSpace

namespace PreAbstractSimplicialComplex
section SimplicialMomentAngle
variable {ι : Type*}
/-- Complex moment-angle complex $\mathcal{Z}_K$ over a pre-abstract simplicial complex `K`. -/
def momentAngleComplex (K : PreAbstractSimplicialComplex ι) :
    Set (ι → TopologicalSpace.unitComplexDisk) := TopologicalSpace.momentAngleComplex K.faceIdeal

/-- Definitional unfolding of `PreAbstractSimplicialComplex.momentAngleComplex`. -/
lemma momentAngleComplex_def (K : PreAbstractSimplicialComplex ι) :
    K.momentAngleComplex = TopologicalSpace.momentAngleComplex K.faceIdeal := rfl

/-- Membership criterion for `PreAbstractSimplicialComplex.momentAngleComplex`. -/
@[simp, grind =] lemma mem_momentAngleComplex_iff {K : PreAbstractSimplicialComplex ι}
    {z : ι → TopologicalSpace.unitComplexDisk} :
    z ∈ K.momentAngleComplex ↔ {i : ι | ‖(z i : ℂ)‖ ≠ 1} ∈ K.faceIdeal :=
  TopologicalSpace.mem_momentAngleComplex_iff

/-- Real moment-angle complex $\mathbb{R}\mathcal{Z}_K$ over a precomplex `K`. -/
def realMomentAngleComplex (K : PreAbstractSimplicialComplex ι) : Set (ι → Set.Icc (-1 : ℝ) 1) :=
  TopologicalSpace.realMomentAngleComplex K.faceIdeal

/-- Definitional unfolding of `PreAbstractSimplicialComplex.realMomentAngleComplex`. -/
lemma realMomentAngleComplex_def (K : PreAbstractSimplicialComplex ι) :
    K.realMomentAngleComplex = TopologicalSpace.realMomentAngleComplex K.faceIdeal := rfl

/-- Membership criterion for `PreAbstractSimplicialComplex.realMomentAngleComplex`. -/
@[simp, grind =] lemma mem_realMomentAngleComplex_iff {K : PreAbstractSimplicialComplex ι}
    {x : ι → Set.Icc (-1 : ℝ) 1} :
    x ∈ K.realMomentAngleComplex ↔
      {i : ι | x i ∉ TopologicalSpace.unitIntervalBoundary} ∈ K.faceIdeal :=
  TopologicalSpace.mem_realMomentAngleComplex_iff

/-- Cubical polyhedral complex $\mathcal{C}_K$ over a pre-abstract simplicial complex `K`. -/
def cubicalPolyhedralComplex (K : PreAbstractSimplicialComplex ι) : Set (ι → Set.Icc (0 : ℝ) 1) :=
  TopologicalSpace.cubicalPolyhedralComplex K.faceIdeal

/-- Definitional unfolding of `PreAbstractSimplicialComplex.cubicalPolyhedralComplex`. -/
lemma cubicalPolyhedralComplex_def (K : PreAbstractSimplicialComplex ι) :
    K.cubicalPolyhedralComplex = TopologicalSpace.cubicalPolyhedralComplex K.faceIdeal := rfl

/-- Membership criterion for `PreAbstractSimplicialComplex.cubicalPolyhedralComplex`. -/
@[simp, grind =] lemma mem_cubicalPolyhedralComplex_iff {K : PreAbstractSimplicialComplex ι}
    {y : ι → Set.Icc (0 : ℝ) 1} :
    y ∈ K.cubicalPolyhedralComplex ↔ {i : ι | (y i : ℝ) ≠ 1} ∈ K.faceIdeal :=
  TopologicalSpace.mem_cubicalPolyhedralComplex_iff
end SimplicialMomentAngle
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section SimplicialMomentAngle
variable {ι : Type*}
/-- Complex moment-angle complex $\mathcal{Z}_K$ over an abstract simplicial complex `K`. -/
def momentAngleComplex (K : AbstractSimplicialComplex ι) :
    Set (ι → TopologicalSpace.unitComplexDisk) := TopologicalSpace.momentAngleComplex K.faceIdeal

/-- Definitional unfolding of `AbstractSimplicialComplex.momentAngleComplex`. -/
lemma momentAngleComplex_def (K : AbstractSimplicialComplex ι) :
    K.momentAngleComplex = TopologicalSpace.momentAngleComplex K.faceIdeal := rfl

/-- Membership criterion for `AbstractSimplicialComplex.momentAngleComplex`. -/
@[simp, grind =] lemma mem_momentAngleComplex_iff {K : AbstractSimplicialComplex ι}
    {z : ι → TopologicalSpace.unitComplexDisk} :
    z ∈ K.momentAngleComplex ↔ {i : ι | ‖(z i : ℂ)‖ ≠ 1} ∈ K.faceIdeal :=
  TopologicalSpace.mem_momentAngleComplex_iff

/-- Real moment-angle complex $\mathbb{R}\mathcal{Z}_K$ over an abstract simplicial complex `K`. -/
def realMomentAngleComplex (K : AbstractSimplicialComplex ι) : Set (ι → Set.Icc (-1 : ℝ) 1) :=
  TopologicalSpace.realMomentAngleComplex K.faceIdeal

/-- Definitional unfolding of `AbstractSimplicialComplex.realMomentAngleComplex`. -/
lemma realMomentAngleComplex_def (K : AbstractSimplicialComplex ι) :
    K.realMomentAngleComplex = TopologicalSpace.realMomentAngleComplex K.faceIdeal := rfl

/-- Membership criterion for `AbstractSimplicialComplex.realMomentAngleComplex`. -/
@[simp, grind =] lemma mem_realMomentAngleComplex_iff {K : AbstractSimplicialComplex ι}
    {x : ι → Set.Icc (-1 : ℝ) 1} :
    x ∈ K.realMomentAngleComplex ↔
      {i : ι | x i ∉ TopologicalSpace.unitIntervalBoundary} ∈ K.faceIdeal :=
  TopologicalSpace.mem_realMomentAngleComplex_iff

/-- Cubical polyhedral complex $\mathcal{C}_K$ over an abstract simplicial complex `K`. -/
def cubicalPolyhedralComplex (K : AbstractSimplicialComplex ι) : Set (ι → Set.Icc (0 : ℝ) 1) :=
  TopologicalSpace.cubicalPolyhedralComplex K.faceIdeal

/-- Definitional unfolding of `AbstractSimplicialComplex.cubicalPolyhedralComplex`. -/
lemma cubicalPolyhedralComplex_def (K : AbstractSimplicialComplex ι) :
    K.cubicalPolyhedralComplex = TopologicalSpace.cubicalPolyhedralComplex K.faceIdeal := rfl

/-- Membership criterion for `AbstractSimplicialComplex.cubicalPolyhedralComplex`. -/
@[simp, grind =] lemma mem_cubicalPolyhedralComplex_iff {K : AbstractSimplicialComplex ι}
    {y : ι → Set.Icc (0 : ℝ) 1} :
    y ∈ K.cubicalPolyhedralComplex ↔ {i : ι | (y i : ℝ) ≠ 1} ∈ K.faceIdeal :=
  TopologicalSpace.mem_cubicalPolyhedralComplex_iff
end SimplicialMomentAngle
end AbstractSimplicialComplex

namespace TopologicalSpace
open scoped ContinuousMap

section IsotropyAndRealLocus
variable {ι : Type*}
/-- Complex zero-coordinate support $Z_{\mathbb{C}}(z) = \{i \in \iota \mid z_i = 0\}$. -/
def complexZeroSupport (z : ι → unitComplexDisk) : Set ι := {i : ι | (z i : ℂ) = 0}

/-- Definitional unfolding of `TopologicalSpace.complexZeroSupport`. -/
lemma complexZeroSupport_def (z : ι → unitComplexDisk) :
    complexZeroSupport z = {i : ι | (z i : ℂ) = 0} := rfl

/-- Membership criterion for `TopologicalSpace.complexZeroSupport`. -/
@[simp, grind =] lemma mem_complexZeroSupport_iff {z : ι → unitComplexDisk} {i : ι} :
    i ∈ complexZeroSupport z ↔ (z i : ℂ) = 0 := Iff.rfl

/-- For every $z \in \mathcal{Z}_F$, $Z_{\mathbb{C}}(z) \in F$. -/
theorem complexZeroSupport_mem {F : LowerSet (Set ι)} (z : momentAngleComplex F) :
    complexZeroSupport z.1 ∈ F :=
  F.lower (fun i hi ↦ by
    rw [mem_complexZeroSupport_iff] at hi
    rw [mem_polyhedralSupport_iff, mem_unitComplexCircle_iff, hi, norm_zero]; exact zero_ne_one)
    (mem_polyhedralProduct_iff.mp z.2)

/-- The isotropy subgroup of $z \in \mathcal{Z}_F$ in `(ι → Circle)` equals `(S¹)^(Z_ℂ(z))`. -/
@[simp, grind =] theorem stabilizer_momentAngleComplex {F : LowerSet (Set ι)}
    (z : momentAngleComplex F) :
    MulAction.stabilizer (ι → Circle) z =
      Subgroup.piCoord (fun _ : ι ↦ Circle) (complexZeroSupport z.1) := by
  ext t; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_piCoord_iff, Subtype.ext_iff,
    coe_smul_momentAngleComplex, funext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ Subtype.ext ?_⟩
  · have hi' : (t i : ℂ) * (z.1 i : ℂ) = (z.1 i : ℂ) := by
      simpa [Pi.smul_apply] using congrArg (fun w : unitComplexDisk ↦ (w : ℂ)) (h i)
    have hmul : ((t i : ℂ) - 1) * (z.1 i : ℂ) = 0 := by linear_combination hi'
    exact (mul_eq_zero.mp hmul).elim (fun ht ↦ Circle.coe_injective (sub_eq_zero.mp ht))
      (fun hz ↦ False.elim (hi hz))
  · by_cases hi : i ∈ complexZeroSupport z.1
    · rw [mem_complexZeroSupport_iff] at hi; simp [hi]
    · simp [h i hi]

/-- Canonical face witness $z^{(S)} \in \mathcal{Z}_F$ ($0$ on $S$, $1$ outside $S$). -/
noncomputable def momentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    momentAngleComplex F :=
  ⟨fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ⟨0, by simp⟩ ⟨1, by simp⟩, by
    rw [mem_momentAngleComplex_iff]
    refine F.lower (fun i hi ↦ by_contra fun hiS ↦ hi ?_) hS; split_ifs; simp⟩

/-- Definitional unfolding of `TopologicalSpace.momentAngleFacePoint`. -/
lemma momentAngleFacePoint_def (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    (momentAngleFacePoint F S hS).1 =
      fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ⟨0, by simp⟩ ⟨1, by simp⟩ := rfl

/-- At $i \in S$, the $i$-th coordinate of `momentAngleFacePoint F S hS` is $0$. -/
@[simp, grind =] lemma coe_momentAngleFacePoint_of_mem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∈ S) :
    (((momentAngleFacePoint F S hS).1 i : unitComplexDisk) : ℂ) = 0 := by
  rw [momentAngleFacePoint_def]; dsimp only; split_ifs; rfl

/-- At $i \notin S$, the $i$-th coordinate of `momentAngleFacePoint F S hS` is $1$. -/
@[simp, grind =] lemma coe_momentAngleFacePoint_of_notMem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∉ S) :
    (((momentAngleFacePoint F S hS).1 i : unitComplexDisk) : ℂ) = 1 := by
  rw [momentAngleFacePoint_def]; dsimp only; split_ifs; rfl

/-- The complex zero-coordinate support of `momentAngleFacePoint F S hS` is `S`. -/
@[simp, grind =] theorem complexZeroSupport_momentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι)
    (hS : S ∈ F) : complexZeroSupport (momentAngleFacePoint F S hS).1 = S := by
  ext i; rw [mem_complexZeroSupport_iff]; by_cases hi : i ∈ S <;> simp [hi]

/-- The `(ι → Circle)`-stabilizer of `momentAngleFacePoint F S hS` is `piCoord _ S`. -/
theorem stabilizer_momentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    MulAction.stabilizer (ι → Circle) (momentAngleFacePoint F S hS) =
      Subgroup.piCoord (fun _ : ι ↦ Circle) S := by
  rw [stabilizer_momentAngleComplex, complexZeroSupport_momentAngleFacePoint]

/-- Real zero-coordinate support $Z_{\mathbb{R}}(x) = \{i \in \iota \mid x_i = 0\}$. -/
def realZeroSupport (x : ι → Set.Icc (-1 : ℝ) 1) : Set ι := {i : ι | (x i : ℝ) = 0}

/-- Definitional unfolding of `TopologicalSpace.realZeroSupport`. -/
lemma realZeroSupport_def (x : ι → Set.Icc (-1 : ℝ) 1) :
    realZeroSupport x = {i : ι | (x i : ℝ) = 0} := rfl

/-- Membership criterion for `TopologicalSpace.realZeroSupport`. -/
@[simp, grind =] lemma mem_realZeroSupport_iff {x : ι → Set.Icc (-1 : ℝ) 1} {i : ι} :
    i ∈ realZeroSupport x ↔ (x i : ℝ) = 0 := Iff.rfl

/-- For every $x \in \mathbb{R}\mathcal{Z}_F$, $Z_{\mathbb{R}}(x) \in F$. -/
theorem realZeroSupport_mem {F : LowerSet (Set ι)} (x : realMomentAngleComplex F) :
    realZeroSupport x.1 ∈ F :=
  F.lower (fun i hi ↦ by
    rw [mem_realZeroSupport_iff] at hi
    rw [mem_polyhedralSupport_iff, mem_unitIntervalBoundary_iff, hi]; norm_num)
    (mem_polyhedralProduct_iff.mp x.2)

/-- Isotropy subgroup of $x \in \mathbb{R}\mathcal{Z}_F$ in `(ι → ℤˣ)` equals `(ℤˣ)^(Z_ℝ(x))`. -/
@[simp, grind =] theorem stabilizer_realMomentAngleComplex {F : LowerSet (Set ι)}
    (x : realMomentAngleComplex F) :
    MulAction.stabilizer (ι → ℤˣ) x =
      Subgroup.piCoord (fun _ : ι ↦ ℤˣ) (realZeroSupport x.1) := by
  ext ε; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_piCoord_iff, Subtype.ext_iff,
    coe_smul_realMomentAngleComplex, funext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ Subtype.ext ?_⟩
  · rw [mem_realZeroSupport_iff] at hi
    have hi' : ((ε i : ℤ) : ℝ) * (x.1 i : ℝ) = (x.1 i : ℝ) := by
      simpa [Pi.smul_apply] using congrArg (fun r : Set.Icc (-1 : ℝ) 1 ↦ (r : ℝ)) (h i)
    rcases Int.units_eq_one_or (ε i) with h1 | hm1
    · exact h1
    · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hi'
      exact False.elim (hi (by linarith))
  · by_cases hi : i ∈ realZeroSupport x.1
    · rw [mem_realZeroSupport_iff] at hi; simp [hi]
    · simp [h i hi]

/-- Canonical real face witness $x^{(S)} \in \mathbb{R}\mathcal{Z}_F$ ($0$ on $S$, $1$ on $S^c$). -/
noncomputable def realMomentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    realMomentAngleComplex F :=
  ⟨fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩, by
    rw [mem_realMomentAngleComplex_iff]
    refine F.lower (fun i hi ↦ by_contra fun hiS ↦ hi ?_) hS
    rw [mem_unitIntervalBoundary_iff]; right; split_ifs; rfl⟩

/-- Definitional unfolding of `TopologicalSpace.realMomentAngleFacePoint`. -/
lemma realMomentAngleFacePoint_def (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    (realMomentAngleFacePoint F S hS).1 =
      fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ := rfl

/-- At $i \in S$, the $i$-th coordinate of `realMomentAngleFacePoint F S hS` is $0$. -/
@[simp, grind =] lemma coe_realMomentAngleFacePoint_of_mem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∈ S) :
    (((realMomentAngleFacePoint F S hS).1 i : Set.Icc (-1 : ℝ) 1) : ℝ) = 0 := by
  rw [realMomentAngleFacePoint_def]; dsimp only; split_ifs; rfl

/-- At $i \notin S$, the $i$-th coordinate of `realMomentAngleFacePoint F S hS` is $1$. -/
@[simp, grind =] lemma coe_realMomentAngleFacePoint_of_notMem {F : LowerSet (Set ι)} {S : Set ι}
    (hS : S ∈ F) {i : ι} (hi : i ∉ S) :
    (((realMomentAngleFacePoint F S hS).1 i : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := by
  rw [realMomentAngleFacePoint_def]; dsimp only; split_ifs; rfl

/-- The real zero-coordinate support of `realMomentAngleFacePoint F S hS` is `S`. -/
@[simp, grind =] theorem realZeroSupport_realMomentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι)
    (hS : S ∈ F) : realZeroSupport (realMomentAngleFacePoint F S hS).1 = S := by
  ext i; rw [mem_realZeroSupport_iff]; by_cases hi : i ∈ S <;> simp [hi]

/-- The `(ι → ℤˣ)`-stabilizer of `realMomentAngleFacePoint F S hS` is `piCoord _ S`. -/
theorem stabilizer_realMomentAngleFacePoint (F : LowerSet (Set ι)) (S : Set ι) (hS : S ∈ F) :
    MulAction.stabilizer (ι → ℤˣ) (realMomentAngleFacePoint F S hS) =
      Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S := by
  rw [stabilizer_realMomentAngleComplex, realZeroSupport_realMomentAngleFacePoint]

/-- Canonical group monomorphism $\mathbb{Z}^\times \hookrightarrow S^1$ ($\pm 1 \mapsto \pm 1$). -/
noncomputable def intUnitsToCircle : ℤˣ →* Circle where
  toFun u := ⟨((u : ℤ) : ℂ), by
    change ((u : ℤ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℂ) = ((u : ℤ) : ℂ) * ((v : ℤ) : ℂ); simp [Units.val_mul])

/-- Coercion of `intUnitsToCircle u` to `ℂ`. -/
@[simp, grind =] lemma coe_intUnitsToCircle (u : ℤˣ) :
    (intUnitsToCircle u : ℂ) = ((u : ℤ) : ℂ) := rfl

/-- `intUnitsToCircle` is injective. -/
theorem intUnitsToCircle_injective : Function.Injective intUnitsToCircle := fun _ _ huv ↦
  Units.ext <| Int.cast_injective (α := ℂ) <| by
    simpa using congrArg (fun w : Circle ↦ (w : ℂ)) huv

/-- Coordinatewise real inclusion $\eta_F : \mathbb{R}\mathcal{Z}_F \to \mathcal{Z}_F$. -/
def realToComplexMomentAngle (F : LowerSet (Set ι)) :
    C(realMomentAngleComplex F, momentAngleComplex F) where
  toFun x := ⟨fun i ↦ ⟨((x.1 i : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (x.1 i).2⟩,
    by
      rw [mem_momentAngleComplex_iff]
      have h_eq : {i : ι | ‖(((x.1 i : ℝ) : ℂ))‖ ≠ 1} = {i : ι | x.1 i ∉ unitIntervalBoundary} := by
        ext i; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_iff_not,
          mem_unitIntervalBoundary_iff_abs_eq_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h_eq]; exact mem_realMomentAngleComplex_iff.mp x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))

/-- Coordinate formula for `realToComplexMomentAngle F`. -/
@[simp, grind =] lemma coe_realToComplexMomentAngle_apply (F : LowerSet (Set ι))
    (x : realMomentAngleComplex F) (i : ι) :
    (((realToComplexMomentAngle F x).1 i : unitComplexDisk) : ℂ) = ((x.1 i : ℝ) : ℂ) := rfl

/-- `realToComplexMomentAngle F` is equivariant along `intUnitsToCircle`. -/
theorem realToComplexMomentAngle_smul (F : LowerSet (Set ι)) (ε : ι → ℤˣ)
    (x : realMomentAngleComplex F) :
    realToComplexMomentAngle F (ε • x) =
      (fun i ↦ intUnitsToCircle (ε i)) • realToComplexMomentAngle F x := by ext i; simp

/-- Image of `realToComplexMomentAngle F` as the conjugation-fixed locus in $\mathcal{Z}_F$. -/
theorem range_realToComplexMomentAngle (F : LowerSet (Set ι)) :
    Set.range (realToComplexMomentAngle F) =
      {z : momentAngleComplex F | ∀ i, starRingEnd ℂ (z.1 i : ℂ) = (z.1 i : ℂ)} := by
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ i ↦ hx ▸ by simp, fun hz ↦ ?_⟩
  let x0 : ι → Set.Icc (-1 : ℝ) 1 := fun i ↦ ⟨(z.1 i : ℂ).re, Set.mem_Icc.mpr <| abs_le.mp <|
    (Complex.abs_re_le_norm (z.1 i : ℂ)).trans (norm_coe_unitComplexDisk_le_one (z.1 i))⟩
  have hx0_re : ∀ i, ((x0 i : ℝ) : ℂ) = (z.1 i : ℂ) := fun i ↦ Complex.conj_eq_iff_re.mp (hz i)
  have hx0_mem : x0 ∈ realMomentAngleComplex F := by
    rw [mem_realMomentAngleComplex_iff]
    have h_eq : {i : ι | x0 i ∉ unitIntervalBoundary} = {i : ι | ‖(z.1 i : ℂ)‖ ≠ 1} := by
      ext i; change x0 i ∉ unitIntervalBoundary ↔ ‖(z.1 i : ℂ)‖ ≠ 1
      rw [not_iff_not, mem_unitIntervalBoundary_iff_abs_eq_one, ← hx0_re i,
        Complex.norm_real, Real.norm_eq_abs]
    rw [h_eq]; exact mem_momentAngleComplex_iff.mp z.2
  exact ⟨⟨x0, hx0_mem⟩, Subtype.ext <| funext fun i ↦ Subtype.ext <|
    (coe_realToComplexMomentAngle_apply F ⟨x0, hx0_mem⟩ i).trans (hx0_re i)⟩

/-- `realToComplexMomentAngle F` is a closed topological embedding for arbitrary $\iota$ and $F$. -/
theorem isClosedEmbedding_realToComplexMomentAngle (F : LowerSet (Set ι)) :
    Topology.IsClosedEmbedding (realToComplexMomentAngle F) := by
  let η : (ι → Set.Icc (-1 : ℝ) 1) → (ι → unitComplexDisk) := fun x i ↦ ⟨((x i : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (x i).2⟩
  let ρ : (ι → unitComplexDisk) → (ι → Set.Icc (-1 : ℝ) 1) := fun z i ↦
    ⟨(z i : ℂ).re, Set.mem_Icc.mpr <| abs_le.mp <|
      (Complex.abs_re_le_norm (z i : ℂ)).trans (norm_coe_unitComplexDisk_le_one (z i))⟩
  have hη_cont : Continuous η := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply i))
  have hρ_cont : Continuous ρ := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    exact Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply i))
  have h_left : Function.LeftInverse ρ η := fun x ↦
    funext fun i ↦ Subtype.ext (Complex.ofReal_re (x i : ℝ))
  have h_emb : Topology.IsEmbedding (realToComplexMomentAngle F) := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    have h_comp : (Subtype.val : momentAngleComplex F → _) ∘ realToComplexMomentAngle F =
        η ∘ Subtype.val := funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
    rw [h_comp]; exact (h_left.isEmbedding hρ_cont hη_cont).comp Topology.IsEmbedding.subtypeVal
  refine ⟨h_emb, ?_⟩; rw [range_realToComplexMomentAngle]
  have h_iInter : {z : momentAngleComplex F | ∀ i, starRingEnd ℂ (z.1 i : ℂ) = (z.1 i : ℂ)} =
      ⋂ i : ι, {z : momentAngleComplex F | starRingEnd ℂ (z.1 i : ℂ) = (z.1 i : ℂ)} := by
    ext z; simp
  rw [h_iInter]; refine isClosed_iInter fun i ↦ isClosed_eq ?_ ?_
  · exact Complex.continuous_conj.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
end IsotropyAndRealLocus

section CubicalOrbitHomeomorph
private noncomputable def orbitHomeomorphOfSection {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] (f : C(X, Y)) (s : C(Y, X))
    (hfib : ∀ x x' : X, f x = f x' ↔ MulAction.orbitRel G X x x')
    (hsec : ∀ y : Y, f (s y) = y) :
    MulAction.orbitRel.Quotient G X ≃ₜ Y where
  toFun := Quotient.lift f fun _ _ h ↦ (hfib _ _).mpr h
  invFun y := Quotient.mk'' (s y)
  left_inv := Quotient.ind fun x ↦ Quotient.sound <| (hfib _ _).mp (hsec (f x))
  right_inv := hsec
  continuous_toFun := continuous_quot_lift _ f.continuous
  continuous_invFun := continuous_quot_mk.comp s.continuous
variable {ι : Type*}
/-- Coordinatewise modulus map $\mu_{\mathbb{C}} : \mathcal{Z}_F \to \mathcal{C}_F$. -/
noncomputable def momentAngleToCubical (F : LowerSet (Set ι)) :
    C(momentAngleComplex F, cubicalPolyhedralComplex F) where
  toFun z := ⟨fun i ↦ ⟨‖(z.1 i : ℂ)‖, Set.mem_Icc.mpr
      ⟨norm_nonneg _, norm_coe_unitComplexDisk_le_one (z.1 i)⟩⟩,
    mem_cubicalPolyhedralComplex_iff.mpr (mem_momentAngleComplex_iff.mp z.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact continuous_norm.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))

/-- Coordinate formula for `momentAngleToCubical F`. -/
@[simp, grind =] lemma coe_momentAngleToCubical_apply (F : LowerSet (Set ι))
    (z : momentAngleComplex F) (i : ι) :
    (((momentAngleToCubical F z).1 i : Set.Icc (0 : ℝ) 1) : ℝ) = ‖(z.1 i : ℂ)‖ := rfl

/-- `momentAngleToCubical F` is invariant under the `(ι → Circle)`-action. -/
@[simp] theorem momentAngleToCubical_smul (F : LowerSet (Set ι)) (t : ι → Circle)
    (z : momentAngleComplex F) :
    momentAngleToCubical F (t • z) = momentAngleToCubical F z := by ext i; simp

/-- Non-negative real section $\sigma_{\mathbb{C}} : \mathcal{C}_F \to \mathcal{Z}_F$. -/
def cubicalToMomentAngle (F : LowerSet (Set ι)) :
    C(cubicalPolyhedralComplex F, momentAngleComplex F) where
  toFun y := ⟨fun i ↦ ⟨((y.1 i : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (Set.mem_Icc.mp (y.1 i).2).1]; exact (Set.mem_Icc.mp (y.1 i).2).2⟩, by
    rw [mem_momentAngleComplex_iff]
    have h_eq : {i : ι | ‖(((y.1 i : ℝ) : ℂ))‖ ≠ 1} = {i : ι | (y.1 i : ℝ) ≠ 1} := by
      ext i; simp [Complex.norm_real, abs_of_nonneg (Set.mem_Icc.mp (y.1 i).2).1]
    rw [h_eq]; exact mem_cubicalPolyhedralComplex_iff.mp y.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))

/-- Coordinate formula for `cubicalToMomentAngle F`. -/
@[simp, grind =] lemma coe_cubicalToMomentAngle_apply (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) (i : ι) :
    (((cubicalToMomentAngle F y).1 i : unitComplexDisk) : ℂ) = ((y.1 i : ℝ) : ℂ) := rfl

/-- `cubicalToMomentAngle F` is a right inverse (section) of `momentAngleToCubical F`. -/
@[simp, grind =] theorem momentAngleToCubical_cubicalToMomentAngle (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) :
    momentAngleToCubical F (cubicalToMomentAngle F y) = y := by
  ext i; simp [abs_of_nonneg (Set.mem_Icc.mp (y.1 i).2).1]

/-- Fibers of `momentAngleToCubical F` coincide with `(ι → Circle)`-orbits. -/
theorem momentAngleToCubical_eq_iff_orbitRel {F : LowerSet (Set ι)} {z w : momentAngleComplex F} :
    momentAngleToCubical F z = momentAngleToCubical F w ↔
      MulAction.orbitRel (ι → Circle) (momentAngleComplex F) z w := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ momentAngleToCubical_smul F t w⟩
  have h_coord : ∀ i, ∃ u : Circle, u • w.1 i = z.1 i := fun i ↦ by
    have hnorm : ‖(z.1 i : ℂ)‖ = ‖(w.1 i : ℂ)‖ := by
      simpa using congrArg (fun y : cubicalPolyhedralComplex F ↦
        ((y.1 i : Set.Icc (0 : ℝ) 1) : ℝ)) h
    by_cases hw0 : (w.1 i : ℂ) = 0
    · have hz0 : (z.1 i : ℂ) = 0 := norm_eq_zero.mp (by simpa [hw0] using hnorm)
      exact ⟨1, Subtype.ext (by simp [hw0, hz0])⟩
    · refine ⟨⟨(z.1 i : ℂ) / (w.1 i : ℂ), ?_⟩, Subtype.ext ?_⟩
      · change (z.1 i : ℂ) / (w.1 i : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, hnorm]; exact div_self (norm_ne_zero_iff.mpr hw0)
      · change ((z.1 i : ℂ) / (w.1 i : ℂ)) * (w.1 i : ℂ) = (z.1 i : ℂ)
        exact div_mul_cancel₀ _ hw0
  choose t ht using h_coord; exact ⟨t, Subtype.ext (funext ht)⟩

/-- *Buchstaber--Panov complex cubical orbit homeomorphism*:
$\mathcal{Z}_F / (S^1)^\iota \simeq_{\mathrm{t}} \mathcal{C}_F$ for arbitrary $\iota$ and $F$. -/
@[no_expose] noncomputable def momentAngleOrbitHomeomorphCubical (F : LowerSet (Set ι)) :
    MulAction.orbitRel.Quotient (ι → Circle) (momentAngleComplex F) ≃ₜ
      cubicalPolyhedralComplex F :=
  orbitHomeomorphOfSection (momentAngleToCubical F) (cubicalToMomentAngle F)
    (fun _ _ ↦ momentAngleToCubical_eq_iff_orbitRel)
    (momentAngleToCubical_cubicalToMomentAngle F)

/-- Definitional unfolding of `momentAngleOrbitHomeomorphCubical F` as a quotient lift. -/
lemma momentAngleOrbitHomeomorphCubical_def (F : LowerSet (Set ι)) :
    (momentAngleOrbitHomeomorphCubical F : _ → cubicalPolyhedralComplex F) =
      Quotient.lift (momentAngleToCubical F)
        (fun _ _ h ↦ momentAngleToCubical_eq_iff_orbitRel.mpr h) := by rfl

/-- Evaluation of `momentAngleOrbitHomeomorphCubical F` on an orbit class `Quotient.mk'' z`. -/
@[simp, grind =] lemma momentAngleOrbitHomeomorphCubical_mk (F : LowerSet (Set ι))
    (z : momentAngleComplex F) :
    momentAngleOrbitHomeomorphCubical F (Quotient.mk'' z) = momentAngleToCubical F z := by rfl

/-- Evaluation of `(momentAngleOrbitHomeomorphCubical F).symm` via `cubicalToMomentAngle F`. -/
@[simp, grind =] lemma momentAngleOrbitHomeomorphCubical_symm_apply (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) :
    (momentAngleOrbitHomeomorphCubical F).symm y = Quotient.mk'' (cubicalToMomentAngle F y) := by
  rfl

/-- `momentAngleToCubical F` is a quotient map for arbitrary $\iota$ and $F$. -/
theorem isQuotientMap_momentAngleToCubical (F : LowerSet (Set ι)) :
    Topology.IsQuotientMap (momentAngleToCubical F) :=
  (momentAngleOrbitHomeomorphCubical F).isQuotientMap.comp isQuotientMap_quot_mk

/-- Absolute-value map $\mu_{\mathbb{R}} : \mathbb{R}\mathcal{Z}_F \to \mathcal{C}_F$. -/
def realMomentAngleToCubical (F : LowerSet (Set ι)) :
    C(realMomentAngleComplex F, cubicalPolyhedralComplex F) where
  toFun x := ⟨fun i ↦ ⟨|(x.1 i : ℝ)|, Set.mem_Icc.mpr ⟨abs_nonneg _, abs_le.mpr (x.1 i).2⟩⟩, by
    rw [mem_cubicalPolyhedralComplex_iff]
    have h_eq : {i : ι | |(x.1 i : ℝ)| ≠ 1} = {i : ι | x.1 i ∉ unitIntervalBoundary} := by
      ext i; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_iff_not,
        mem_unitIntervalBoundary_iff_abs_eq_one]
    rw [h_eq]; exact mem_realMomentAngleComplex_iff.mp x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact continuous_abs.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))

/-- Coordinate formula for `realMomentAngleToCubical F`. -/
@[simp, grind =] lemma coe_realMomentAngleToCubical_apply (F : LowerSet (Set ι))
    (x : realMomentAngleComplex F) (i : ι) :
    (((realMomentAngleToCubical F x).1 i : Set.Icc (0 : ℝ) 1) : ℝ) = |(x.1 i : ℝ)| := rfl

/-- `realMomentAngleToCubical F` is invariant under the `(ι → ℤˣ)`-action. -/
@[simp] theorem realMomentAngleToCubical_smul (F : LowerSet (Set ι)) (ε : ι → ℤˣ)
    (x : realMomentAngleComplex F) :
    realMomentAngleToCubical F (ε • x) = realMomentAngleToCubical F x := by
  ext i; rcases Int.units_eq_one_or (ε i) with h1 | hm1
  · simp [h1]
  · simp [hm1, Units.val_neg]

/-- Non-negative section $\sigma_{\mathbb{R}} : \mathcal{C}_F \to \mathbb{R}\mathcal{Z}_F$. -/
def cubicalToRealMomentAngle (F : LowerSet (Set ι)) :
    C(cubicalPolyhedralComplex F, realMomentAngleComplex F) where
  toFun y := ⟨fun i ↦ ⟨(y.1 i : ℝ), Set.mem_Icc.mpr
      ⟨by linarith [(Set.mem_Icc.mp (y.1 i).2).1], (Set.mem_Icc.mp (y.1 i).2).2⟩⟩, by
    rw [mem_realMomentAngleComplex_iff]
    have h_eq : {i : ι | (⟨(y.1 i : ℝ), Set.mem_Icc.mpr
          ⟨by linarith [(Set.mem_Icc.mp (y.1 i).2).1], (Set.mem_Icc.mp (y.1 i).2).2⟩⟩ :
          Set.Icc (-1 : ℝ) 1) ∉ unitIntervalBoundary} = {i : ι | (y.1 i : ℝ) ≠ 1} := by
      ext i; change (⟨(y.1 i : ℝ), _⟩ : Set.Icc (-1 : ℝ) 1) ∉ unitIntervalBoundary ↔ (y.1 i : ℝ) ≠ 1
      rw [not_iff_not, mem_unitIntervalBoundary_iff_abs_eq_one,
        abs_of_nonneg (Set.mem_Icc.mp (y.1 i).2).1]
    rw [h_eq]; exact mem_cubicalPolyhedralComplex_iff.mp y.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)

/-- Coordinate formula for `cubicalToRealMomentAngle F`. -/
@[simp, grind =] lemma coe_cubicalToRealMomentAngle_apply (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) (i : ι) :
    (((cubicalToRealMomentAngle F y).1 i : Set.Icc (-1 : ℝ) 1) : ℝ) = (y.1 i : ℝ) := rfl

/-- `cubicalToRealMomentAngle F` is a right inverse (section) of `realMomentAngleToCubical F`. -/
@[simp, grind =] theorem realMomentAngleToCubical_cubicalToRealMomentAngle (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) :
    realMomentAngleToCubical F (cubicalToRealMomentAngle F y) = y := by
  ext i; simp [abs_of_nonneg (Set.mem_Icc.mp (y.1 i).2).1]

/-- Fibers of `realMomentAngleToCubical F` coincide with `(ι → ℤˣ)`-orbits. -/
theorem realMomentAngleToCubical_eq_iff_orbitRel {F : LowerSet (Set ι)}
    {x x' : realMomentAngleComplex F} :
    realMomentAngleToCubical F x = realMomentAngleToCubical F x' ↔
      MulAction.orbitRel (ι → ℤˣ) (realMomentAngleComplex F) x x' := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε⟩ ↦ hε ▸ realMomentAngleToCubical_smul F ε x'⟩
  have h_coord : ∀ i, ∃ u : ℤˣ, u • x'.1 i = x.1 i := fun i ↦ by
    have habs : |(x.1 i : ℝ)| = |(x'.1 i : ℝ)| := by
      simpa using congrArg (fun y : cubicalPolyhedralComplex F ↦
        ((y.1 i : Set.Icc (0 : ℝ) 1) : ℝ)) h
    exact (abs_eq_abs.mp habs).elim (fun heq ↦ ⟨1, Subtype.ext (by simp [heq])⟩)
      (fun hneg ↦ ⟨-1, Subtype.ext (by simp [Units.val_neg, hneg])⟩)
  choose ε hε using h_coord; exact ⟨ε, Subtype.ext (funext hε)⟩

/-- *Buchstaber--Panov real cubical orbit homeomorphism*:
$\mathbb{R}\mathcal{Z}_F / (\mathbb{Z}^\times)^\iota \simeq_{\mathrm{t}} \mathcal{C}_F$. -/
@[no_expose] noncomputable def realMomentAngleOrbitHomeomorphCubical (F : LowerSet (Set ι)) :
    MulAction.orbitRel.Quotient (ι → ℤˣ) (realMomentAngleComplex F) ≃ₜ
      cubicalPolyhedralComplex F :=
  orbitHomeomorphOfSection (realMomentAngleToCubical F) (cubicalToRealMomentAngle F)
    (fun _ _ ↦ realMomentAngleToCubical_eq_iff_orbitRel)
    (realMomentAngleToCubical_cubicalToRealMomentAngle F)

/-- Definitional unfolding of `realMomentAngleOrbitHomeomorphCubical F` as a quotient lift. -/
lemma realMomentAngleOrbitHomeomorphCubical_def (F : LowerSet (Set ι)) :
    (realMomentAngleOrbitHomeomorphCubical F : _ → cubicalPolyhedralComplex F) =
      Quotient.lift (realMomentAngleToCubical F)
        (fun _ _ h ↦ realMomentAngleToCubical_eq_iff_orbitRel.mpr h) := by rfl

/-- Evaluation of `realMomentAngleOrbitHomeomorphCubical F` on `Quotient.mk'' x`. -/
@[simp, grind =] lemma realMomentAngleOrbitHomeomorphCubical_mk (F : LowerSet (Set ι))
    (x : realMomentAngleComplex F) :
    realMomentAngleOrbitHomeomorphCubical F (Quotient.mk'' x) = realMomentAngleToCubical F x := by
  rfl

/-- Evaluation of `(realMomentAngleOrbitHomeomorphCubical F).symm` via
`cubicalToRealMomentAngle F`. -/
@[simp, grind =] lemma realMomentAngleOrbitHomeomorphCubical_symm_apply (F : LowerSet (Set ι))
    (y : cubicalPolyhedralComplex F) :
    (realMomentAngleOrbitHomeomorphCubical F).symm y =
      Quotient.mk'' (cubicalToRealMomentAngle F y) := by rfl

/-- `realMomentAngleToCubical F` is a quotient map for arbitrary $\iota$ and $F$. -/
theorem isQuotientMap_realMomentAngleToCubical (F : LowerSet (Set ι)) :
    Topology.IsQuotientMap (realMomentAngleToCubical F) :=
  (realMomentAngleOrbitHomeomorphCubical F).isQuotientMap.comp isQuotientMap_quot_mk

/-- Canonical orbit-space homeomorphism
between complex and real moment-angle orbit spaces over arbitrary $\iota$ and $F$. -/
noncomputable def momentAngleOrbitHomeomorphRealMomentAngleOrbit (F : LowerSet (Set ι)) :
    MulAction.orbitRel.Quotient (ι → Circle) (momentAngleComplex F) ≃ₜ
      MulAction.orbitRel.Quotient (ι → ℤˣ) (realMomentAngleComplex F) :=
  (momentAngleOrbitHomeomorphCubical F).trans (realMomentAngleOrbitHomeomorphCubical F).symm

/-- Definitional unfolding of `momentAngleOrbitHomeomorphRealMomentAngleOrbit F`. -/
lemma momentAngleOrbitHomeomorphRealMomentAngleOrbit_def (F : LowerSet (Set ι)) :
    momentAngleOrbitHomeomorphRealMomentAngleOrbit F =
      (momentAngleOrbitHomeomorphCubical F).trans
        (realMomentAngleOrbitHomeomorphCubical F).symm := rfl

/-- Evaluation of `momentAngleOrbitHomeomorphRealMomentAngleOrbit F` on `Quotient.mk'' z`. -/
@[simp, grind =] lemma momentAngleOrbitHomeomorphRealMomentAngleOrbit_mk (F : LowerSet (Set ι))
    (z : momentAngleComplex F) :
    momentAngleOrbitHomeomorphRealMomentAngleOrbit F (Quotient.mk'' z) =
      Quotient.mk'' (cubicalToRealMomentAngle F (momentAngleToCubical F z)) := by rfl

/-- Evaluation of `(momentAngleOrbitHomeomorphRealMomentAngleOrbit F).symm` on `Quotient.mk'' x`. -/
@[simp, grind =] lemma momentAngleOrbitHomeomorphRealMomentAngleOrbit_symm_mk (F : LowerSet (Set ι))
    (x : realMomentAngleComplex F) :
    (momentAngleOrbitHomeomorphRealMomentAngleOrbit F).symm (Quotient.mk'' x) =
      Quotient.mk'' (cubicalToMomentAngle F (realMomentAngleToCubical F x)) := by rfl
end CubicalOrbitHomeomorph

section ConcreteWitnesses
/-- Non-tautology witness: $\{1\} \subseteq [-1, 1]$ is not preserved by `ℤˣ`. -/
theorem not_isInvariantPair_intUnits_singleton_one :
    ¬ IsInvariantPair (fun _ : Fin 2 ↦ ℤˣ)
      (fun _ : Fin 2 ↦ ({(⟨1, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)} : Set (Set.Icc (-1 : ℝ) 1))) := by
  rw [isInvariantPair_iff]; intro h
  have hmem := h 0 (-1) (Set.mem_singleton _)
  rw [Set.mem_singleton_iff, Subtype.ext_iff, coe_smul_intUnits_Icc] at hmem
  norm_num [Units.val_neg] at hmem

/-- A subset $S \subseteq \mathrm{Fin}\,2$ lies in `simplexOneBoundary` iff
$(0 : \mathrm{Fin}\,2) \notin S$ or $(1 : \mathrm{Fin}\,2) \notin S$. -/
theorem mem_simplexOneBoundary_iff_notMem {S : Set (Fin 2)} :
    S ∈ simplexOneBoundary ↔ (0 : Fin 2) ∉ S ∨ (1 : Fin 2) ∉ S := by
  rw [mem_simplexOneBoundary_iff, Set.subset_singleton_iff, Set.subset_singleton_iff,
    Fin.forall_fin_two, Fin.forall_fin_two]
  simp [or_comm]

/-- Explicit membership criterion for $\mathcal{Z}_{\partial \Delta^1}$ on `Fin 2`. -/
theorem mem_momentAngleComplex_simplexOneBoundary_iff {z : Fin 2 → unitComplexDisk} :
    z ∈ momentAngleComplex simplexOneBoundary ↔ ‖(z 0 : ℂ)‖ = 1 ∨ ‖(z 1 : ℂ)‖ = 1 := by
  rw [mem_momentAngleComplex_iff, mem_simplexOneBoundary_iff_notMem]; simp

/-- Positive witness: $(0, 1) \in \mathcal{Z}_{\partial \Delta^1}$. -/
theorem mem_momentAngleComplex_simplexOneBoundary_zero_one :
    (fun i : Fin 2 ↦ if i = 0 then (⟨0, by simp⟩ : unitComplexDisk) else ⟨1, by simp⟩) ∈
      momentAngleComplex simplexOneBoundary := by
  rw [mem_momentAngleComplex_simplexOneBoundary_iff]; exact Or.inr (by simp)

/-- Positive witness: $(1, 0) \in \mathcal{Z}_{\partial \Delta^1}$. -/
theorem mem_momentAngleComplex_simplexOneBoundary_one_zero :
    (fun i : Fin 2 ↦ if i = 0 then (⟨1, by simp⟩ : unitComplexDisk) else ⟨0, by simp⟩) ∈
      momentAngleComplex simplexOneBoundary := by
  rw [mem_momentAngleComplex_simplexOneBoundary_iff]; exact Or.inl (by simp)

/-- Negative witness: $(0, 0) \notin \mathcal{Z}_{\partial \Delta^1}$. -/
theorem notMem_momentAngleComplex_simplexOneBoundary_origin :
    (fun _ : Fin 2 ↦ (⟨0, by simp⟩ : unitComplexDisk)) ∉
      momentAngleComplex simplexOneBoundary := by
  rw [mem_momentAngleComplex_simplexOneBoundary_iff]; simp

/-- Stabilizer of $(0, 1) \in \mathcal{Z}_{\partial \Delta^1}$ in `(Fin 2 → Circle)` is
`Subgroup.piCoord (fun _ : Fin 2 ↦ Circle) {0}`. -/
theorem stabilizer_momentAngleComplex_simplexOneBoundary_zero_one :
    MulAction.stabilizer (Fin 2 → Circle)
      (⟨fun i : Fin 2 ↦ if i = 0 then (⟨0, by simp⟩ : unitComplexDisk) else ⟨1, by simp⟩,
        mem_momentAngleComplex_simplexOneBoundary_zero_one⟩ :
        momentAngleComplex simplexOneBoundary) =
      Subgroup.piCoord (fun _ : Fin 2 ↦ Circle) ({0} : Set (Fin 2)) := by
  rw [stabilizer_momentAngleComplex]; congr 1; ext i; fin_cases i <;> simp

/-- `momentAngleComplex simplexOneBoundary` is `Nontrivial`. -/
scoped instance instNontrivialMomentAngleComplexSimplexOneBoundary :
    Nontrivial (momentAngleComplex simplexOneBoundary) := by
  refine ⟨⟨_, mem_momentAngleComplex_simplexOneBoundary_zero_one⟩,
    ⟨_, mem_momentAngleComplex_simplexOneBoundary_one_zero⟩, fun h ↦ zero_ne_one (α := ℂ) ?_⟩
  simpa using congrArg (fun z : momentAngleComplex simplexOneBoundary ↦
    ((z.1 0 : unitComplexDisk) : ℂ)) h

/-- `realMomentAngleComplex simplexOneBoundary` is `Nontrivial`. -/
scoped instance instNontrivialRealMomentAngleComplexSimplexOneBoundary :
    Nontrivial (realMomentAngleComplex simplexOneBoundary) := by
  have h0 : ({0} : Set (Fin 2)) ∈ simplexOneBoundary := Or.inl Set.Subset.rfl
  have h1 : ({1} : Set (Fin 2)) ∈ simplexOneBoundary := Or.inr Set.Subset.rfl
  refine ⟨realMomentAngleFacePoint simplexOneBoundary {0} h0,
    realMomentAngleFacePoint simplexOneBoundary {1} h1, fun h ↦ ?_⟩
  have hval := congrArg (fun x : realMomentAngleComplex simplexOneBoundary ↦
    ((x.1 0 : Set.Icc (-1 : ℝ) 1) : ℝ)) h
  simp only [coe_realMomentAngleFacePoint_of_mem h0 (Set.mem_singleton 0),
    coe_realMomentAngleFacePoint_of_notMem h1 (by decide : (0 : Fin 2) ∉ ({1} : Set (Fin 2)))]
    at hval
  exact zero_ne_one hval

/-- Explicit membership criterion for $\mathcal{C}_{\partial \Delta^1} \subseteq [0, 1]^2$. -/
theorem mem_cubicalPolyhedralComplex_simplexOneBoundary_iff {y : Fin 2 → Set.Icc (0 : ℝ) 1} :
    y ∈ cubicalPolyhedralComplex simplexOneBoundary ↔ (y 0 : ℝ) = 1 ∨ (y 1 : ℝ) = 1 := by
  rw [mem_cubicalPolyhedralComplex_iff, mem_simplexOneBoundary_iff_notMem]; simp

/-- Positive witness: $(0, 1) \in \mathcal{C}_{\partial \Delta^1}$. -/
theorem mem_cubicalPolyhedralComplex_simplexOneBoundary_zero_one :
    (fun i : Fin 2 ↦
      if i = 0 then (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) else ⟨1, by norm_num⟩) ∈
      cubicalPolyhedralComplex simplexOneBoundary := by
  rw [mem_cubicalPolyhedralComplex_simplexOneBoundary_iff]; exact Or.inr rfl

/-- Positive witness: $(1, 0) \in \mathcal{C}_{\partial \Delta^1}$. -/
theorem mem_cubicalPolyhedralComplex_simplexOneBoundary_one_zero :
    (fun i : Fin 2 ↦
      if i = 0 then (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) else ⟨0, by norm_num⟩) ∈
      cubicalPolyhedralComplex simplexOneBoundary := by
  rw [mem_cubicalPolyhedralComplex_simplexOneBoundary_iff]; exact Or.inl rfl

/-- Negative witness: $(0, 0) \notin \mathcal{C}_{\partial \Delta^1}$. -/
theorem notMem_cubicalPolyhedralComplex_simplexOneBoundary_origin :
    (fun _ : Fin 2 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∉
      cubicalPolyhedralComplex simplexOneBoundary := by
  rw [mem_cubicalPolyhedralComplex_simplexOneBoundary_iff]; norm_num

/-- `cubicalPolyhedralComplex simplexOneBoundary` is `Nontrivial`. -/
scoped instance instNontrivialCubicalPolyhedralComplexSimplexOneBoundary :
    Nontrivial (cubicalPolyhedralComplex simplexOneBoundary) := by
  refine ⟨⟨_, mem_cubicalPolyhedralComplex_simplexOneBoundary_zero_one⟩,
    ⟨_, mem_cubicalPolyhedralComplex_simplexOneBoundary_one_zero⟩, fun h ↦ zero_ne_one (α := ℝ) ?_⟩
  simpa using congrArg (fun y : cubicalPolyhedralComplex simplexOneBoundary ↦
    ((y.1 0 : Set.Icc (0 : ℝ) 1) : ℝ)) h
end ConcreteWitnesses
end TopologicalSpace
