module

public import PaperLib.Geometry.SubRiemannian.PolygonalCarnot
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Geometry.Group.WordMetric

/-!
# Polygonal Carnot Geodesic Structure, Almost Dead Ends, and Rough Isometry

Busemann's polygonal isoperimetric inequality, Duchin–Mooney's geodesic structure characterization,
polynomial-depth almost dead ends, and dilation-concatenation geodesic rigidity on `(H_3(ℝ),
polygonalCCNorm L)`, together with higher real Heisenberg groups `H_{2m+1}(ℝ)`, cubical central
commutator norms and almost dead ends, limiting generator polygons of `H_3(ℤ)`, and Krat–Tashiro
lattice rough isometry.

## Main declarations

- `Heisenberg.HasPolygonalBusemannIsoperimetry`, `Heisenberg.IsPolygonalCCGeodesic`,
  `Heisenberg.IsUnstablePolygonalPath`, `Heisenberg.IsPolygonalIsoperimetrixLoop`,
  `Heisenberg.IsRegularIsoperimetrixArc`, `Heisenberg.HasDuchinMooneyStructure`.
- `Heisenberg.exists_almost_dead_ends_polygonalCCNorm`,
  `Heisenberg.not_exists_dilation_concat_geodesics`.
- `Heisenberg.HigherRealHeisenberg`, `Heisenberg.polygonalCCNormHigherStd`,
  `Heisenberg.polygonalCCNormHigherCube`, `Heisenberg.polygonalCCNormHigherCube_central`,
  `Heisenberg.exists_almost_dead_ends_polygonalCCNormHigherCube`.
- `Heisenberg.intToSymmHeisenberg`, `Heisenberg.generatorPolygon`,
  `Heisenberg.isSymmetricConvexPolygon_generatorPolygon`,
  `Heisenberg.HasKratTashiroRoughIsometry`, `Heisenberg.HasHigherKratTashiroRoughIsometry`.
-/

@[expose] public section

open Set Metric
open scoped Pointwise Topology

noncomputable section

namespace Heisenberg

/-! ### 1. Busemann Polygonal Isoperimetry, Duchin–Mooney Geodesic Structure, and Consequences -/

/-- **Busemann's polygonal isoperimetric inequality**: every closed polygonal horizontal path `p`
satisfies `|p.balayageArea| * (polygonalCCNorm L (0, 0, 1)) ^ 2 ≤ (p.minkowskiLength L) ^ 2`. -/
def HasPolygonalBusemannIsoperimetry (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p : HorizPolygonalPath, p.endpoint = 0 →
    |p.balayageArea| * (polygonalCCNorm L (0, 0, 1)) ^ 2 ≤ (p.minkowskiLength L) ^ 2

lemma hasPolygonalBusemannIsoperimetry_def (L : Set (EuclideanSpace ℝ (Fin 2))) :
    HasPolygonalBusemannIsoperimetry L = (∀ p : HorizPolygonalPath, p.endpoint = 0 →
      |p.balayageArea| * (polygonalCCNorm L (0, 0, 1)) ^ 2 ≤ (p.minkowskiLength L) ^ 2) := rfl

@[simp, grind =] lemma hasPolygonalBusemannIsoperimetry_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    HasPolygonalBusemannIsoperimetry L ↔ ∀ p : HorizPolygonalPath, p.endpoint = 0 →
      |p.balayageArea| * (polygonalCCNorm L (0, 0, 1)) ^ 2 ≤ (p.minkowskiLength L) ^ 2 := Iff.rfl

/-- A polygonal horizontal path `p` is a CC-geodesic if its Minkowski length equals
`polygonalCCNorm L p.toHeisenberg`. -/
def IsPolygonalCCGeodesic (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) : Prop :=
  p.minkowskiLength L = polygonalCCNorm L p.toHeisenberg

lemma isPolygonalCCGeodesic_def (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) :
    IsPolygonalCCGeodesic L p = (p.minkowskiLength L = polygonalCCNorm L p.toHeisenberg) := rfl

@[simp, grind =] lemma isPolygonalCCGeodesic_iff {L : Set (EuclideanSpace ℝ (Fin 2))}
    {p : HorizPolygonalPath} :
    IsPolygonalCCGeodesic L p ↔ p.minkowskiLength L = polygonalCCNorm L p.toHeisenberg := Iff.rfl

/-- An **unstable polygonal path** has all steps in a single adjacent extreme-ray cone of `L`. -/
def IsUnstablePolygonalPath (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) : Prop :=
  ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), Convex.IsAdjacentExtremePair L s₁ s₂ ∧
    ∀ v ∈ p.steps, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = a • s₁ + b • s₂

lemma isUnstablePolygonalPath_def (L : Set (EuclideanSpace ℝ (Fin 2))) (p : HorizPolygonalPath) :
    IsUnstablePolygonalPath L p = (∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2),
      Convex.IsAdjacentExtremePair L s₁ s₂ ∧
      ∀ v ∈ p.steps, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = a • s₁ + b • s₂) := rfl

@[simp, grind =] lemma isUnstablePolygonalPath_iff {L : Set (EuclideanSpace ℝ (Fin 2))}
    {p : HorizPolygonalPath} :
    IsUnstablePolygonalPath L p ↔ ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2),
      Convex.IsAdjacentExtremePair L s₁ s₂ ∧
      ∀ v ∈ p.steps, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = a • s₁ + b • s₂ := Iff.rfl

/-- Every unstable polygonal path has Minkowski length `gauge L p.endpoint`. -/
theorem IsUnstablePolygonalPath.minkowskiLength_eq_gauge_endpoint
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsCenteredSymmetricConvexBody L)
    {p : HorizPolygonalPath} (hp : IsUnstablePolygonalPath L p) :
    p.minkowskiLength L = gauge L p.endpoint := by
  obtain ⟨s₁, s₂, hadj, hsteps⟩ := hp; rcases p with ⟨l⟩
  suffices h : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ l.sum = A • s₁ + B • s₂ ∧
      (l.map (gauge L)).sum = A + B by
    obtain ⟨A, B, hA, hB, hsum, hlen⟩ := h
    rw [HorizPolygonalPath.minkowskiLength_def, HorizPolygonalPath.endpoint_def, hlen, hsum,
      hadj.gauge_combo hL hA hB]
  induction l with
  | nil => exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨a, b, ha, hb, hv⟩ := hsteps v List.mem_cons_self
    obtain ⟨A, B, hA, hB, hsum, hlen⟩ := ih (fun w hw ↦ hsteps w (List.mem_cons_of_mem v hw))
    exact ⟨a + A, b + B, add_nonneg ha hA, add_nonneg hb hB,
      by simp only [List.sum_cons, hv, hsum, add_smul]; abel,
      by simp only [List.map_cons, List.sum_cons, hv, hadj.gauge_combo hL ha hb, hlen]; ring⟩

/-- Every unstable polygonal path is a polygonal CC-geodesic. -/
theorem IsUnstablePolygonalPath.isPolygonalCCGeodesic
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsCenteredSymmetricConvexBody L)
    {p : HorizPolygonalPath} (hp : IsUnstablePolygonalPath L p) : IsPolygonalCCGeodesic L p :=
  le_antisymm (by rw [hp.minkowskiLength_eq_gauge_endpoint hL, ← p.horizProj_toHeisenberg]
                  exact gauge_horizProj_le_polygonalCCNorm hL p.toHeisenberg)
    (polygonalCCNorm_le_minkowskiLength L p)

/-- Cyclic path traversing `k` consecutive edges of an `n`-periodic side family from `idx`. -/
def cyclicPolygonPath (n : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)) (idx k : ℕ) :
    HorizPolygonalPath := ⟨(List.range k).map (fun j ↦ sides ((idx + j) % n))⟩

lemma steps_cyclicPolygonPath (n : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)) (idx k : ℕ) :
    (cyclicPolygonPath n sides idx k).steps =
      (List.range k).map (fun j ↦ sides ((idx + j) % n)) := rfl

lemma cyclicPolygonPath_add (n : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)) (idx k₁ k₂ : ℕ) :
    cyclicPolygonPath n sides idx (k₁ + k₂) =
      cyclicPolygonPath n sides idx k₁ ++ cyclicPolygonPath n sides (idx + k₁) k₂ := by
  ext1; simp [steps_cyclicPolygonPath, List.range_add, Function.comp_def, Nat.add_assoc]

private lemma periodic_mod_eq {n : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hper : ∀ j, f (j + n) = f j) (t : ℕ) : f (t % n) = f t := by
  conv_rhs => rw [← Nat.div_add_mod t n, mul_comm]
  generalize t / n = q; induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Nat.add_right_comm, hper, ih]

/-- Cyclic invariance of `endpoint`, `minkowskiLength`, and `balayageArea` over a full period. -/
lemma cyclicPolygonPath_shift_full (n : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2))
    (hper : ∀ j, sides (j + n) = sides j) (hclosed : (cyclicPolygonPath n sides 0 n).endpoint = 0)
    (L : Set (EuclideanSpace ℝ (Fin 2))) (idx : ℕ) :
    (cyclicPolygonPath n sides idx n).endpoint = 0 ∧
      (cyclicPolygonPath n sides idx n).minkowskiLength L =
        (cyclicPolygonPath n sides 0 n).minkowskiLength L ∧
      (cyclicPolygonPath n sides idx n).balayageArea =
        (cyclicPolygonPath n sides 0 n).balayageArea := by
  induction idx with
  | zero => exact ⟨hclosed, rfl, rfl⟩
  | succ i ih =>
    have h1 : cyclicPolygonPath n sides i (1 + n) =
        HorizPolygonalPath.single (sides i) ++ cyclicPolygonPath n sides (i + 1) n := by
      rw [cyclicPolygonPath_add]; congr 1; ext1
      simp [steps_cyclicPolygonPath, periodic_mod_eq hper]
    have h2 : cyclicPolygonPath n sides i (n + 1) =
        cyclicPolygonPath n sides i n ++ HorizPolygonalPath.single (sides (i + n)) := by
      rw [cyclicPolygonPath_add]; congr 1; ext1
      simp [steps_cyclicPolygonPath, periodic_mod_eq hper]
    have heq : HorizPolygonalPath.single (sides i) ++ cyclicPolygonPath n sides (i + 1) n =
        cyclicPolygonPath n sides i n ++ HorizPolygonalPath.single (sides i) := by
      rw [← h1, Nat.add_comm 1 n, h2, hper]
    have hend : (cyclicPolygonPath n sides (i + 1) n).endpoint = 0 := by
      have := congrArg HorizPolygonalPath.endpoint heq
      simp only [HorizPolygonalPath.endpoint_append, HorizPolygonalPath.endpoint_single,
        ih.1, zero_add] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    have hlen : (cyclicPolygonPath n sides (i + 1) n).minkowskiLength L =
        (cyclicPolygonPath n sides 0 n).minkowskiLength L := by
      have := congrArg (HorizPolygonalPath.minkowskiLength L) heq
      simp only [HorizPolygonalPath.minkowskiLength_append,
        HorizPolygonalPath.minkowskiLength_single, ih.2.1] at this; linarith
    exact ⟨hend, hlen, by
      simpa [HorizPolygonalPath.balayageArea_append, hend, ih.1, ih.2.2] using
        congrArg HorizPolygonalPath.balayageArea heq⟩

/-- A **polygonal Busemann isoperimetrix loop** `(m, sides)` for `L`: a centrally symmetric closed
convex `(2 * m)`-gon (`2 ≤ m`) of unit enclosed area, perimeter `polygonalCCNorm L (0, 0, 1)`, and
corners dual to every adjacent extreme pair of `L`. -/
structure IsPolygonalIsoperimetrixLoop (L : Set (EuclideanSpace ℝ (Fin 2)))
    (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Half-number of sides (`2 * m ≥ 4`). -/
  two_le : 2 ≤ m
  /-- `(2 * m)`-periodicity of the cyclic edge sequence. -/
  periodic : ∀ j : ℕ, sides (j + 2 * m) = sides j
  /-- Central symmetry of opposite edges: `sides (j + m) = -sides j`. -/
  half_period_neg : ∀ j : ℕ, sides (j + m) = -sides j
  /-- Every side is nonzero. -/
  side_ne_zero : ∀ j : ℕ, sides j ≠ 0
  /-- Adjacent consecutive sides turn strictly positively. -/
  consecutive_cross_pos : ∀ j : ℕ, 0 < EuclideanGeometry.planarCross (sides j) (sides (j + 1))
  /-- Full `(2 * m)`-cycle closes at `0`. -/
  closed : (cyclicPolygonPath (2 * m) sides 0 (2 * m)).endpoint = 0
  /-- Unit commutator area normalization: full cycle encloses balayage area `1`. -/
  unit_area : (cyclicPolygonPath (2 * m) sides 0 (2 * m)).balayageArea = 1
  /-- Full cycle has Minkowski length `polygonalCCNorm L (0, 0, 1)`. -/
  length_eq_ccNorm_unit :
    (cyclicPolygonPath (2 * m) sides 0 (2 * m)).minkowskiLength L = polygonalCCNorm L (0, 0, 1)
  /-- Duality between consecutive extreme pairs of `L` and consecutive edges of the loop. -/
  exists_corner_for_adjacent :
    ∀ s₁ s₂ : EuclideanSpace ℝ (Fin 2), Convex.IsAdjacentExtremePair L s₁ s₂ →
      (∃ (j : ℕ) (ℓ₁ ℓ₂ : ℝ), 0 < ℓ₁ ∧ 0 < ℓ₂ ∧
        sides j = -(ℓ₁ • s₂) ∧ sides (j + 1) = -(ℓ₂ • s₁)) ∨
      (∃ (j : ℕ) (ℓ₁ ℓ₂ : ℝ), 0 < ℓ₁ ∧ 0 < ℓ₂ ∧
        sides j = -(ℓ₁ • s₁) ∧ sides (j + 1) = -(ℓ₂ • s₂))

/-- Oriented edge sequence of a `(2 * m)`-sided isoperimetrix (`true` forward, `false` reversed). -/
def orientedIsoSides (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)) (orient : Bool) (j : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if orient then sides (j % (2 * m)) else -sides ((2 * m - 1 - (j % (2 * m))) % (2 * m))

/-- Canonical unsubdivided regular polygonal arc along `(m, sides)`. -/
def canonicalIsoArc (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ) (orient : Bool) (idx k : ℕ) (a b : ℝ) : HorizPolygonalPath :=
  let d := orientedIsoSides m sides orient
  HorizPolygonalPath.single ((lam * a) • d idx) ++ lam • cyclicPolygonPath (2 * m) d (idx + 1) k ++
    (if b = 0 then HorizPolygonalPath.nil
      else HorizPolygonalPath.single ((lam * b) • d (idx + 1 + k)))

/-- Positive collinear subdivision relation between step lists. -/
inductive RefinesCanonicalSteps :
    List (EuclideanSpace ℝ (Fin 2)) → List (EuclideanSpace ℝ (Fin 2)) → Prop
  | nil_zero : RefinesCanonicalSteps [] []
  | zero_cons {l cs} (h : RefinesCanonicalSteps l cs) : RefinesCanonicalSteps (0 :: l) cs
  | step_done {l cs} (h : RefinesCanonicalSteps l cs) : RefinesCanonicalSteps l (0 :: cs)
  | split_head {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ} {l cs}
      (ht0 : 0 < t) (ht1 : t ≤ 1) (h : RefinesCanonicalSteps l (((1 - t) • w) :: cs)) :
      RefinesCanonicalSteps ((t • w) :: l) (w :: cs)

lemma RefinesCanonicalSteps.toHeisenberg_and_length {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsCenteredSymmetricConvexBody L)
    {l cs : List (EuclideanSpace ℝ (Fin 2))} (h : RefinesCanonicalSteps l cs) :
    (HorizPolygonalPath.mk l).toHeisenberg = (HorizPolygonalPath.mk cs).toHeisenberg ∧
      (HorizPolygonalPath.mk l).minkowskiLength L =
        (HorizPolygonalPath.mk cs).minkowskiLength L := by
  induction h with
  | nil_zero => exact ⟨rfl, rfl⟩
  | @zero_cons l cs _ ih =>
    simpa [show (⟨0 :: l⟩ : HorizPolygonalPath) = HorizPolygonalPath.single 0 ++ ⟨l⟩ from rfl]
      using ih
  | @step_done l cs _ ih =>
    simpa [show (⟨0 :: cs⟩ : HorizPolygonalPath) = HorizPolygonalPath.single 0 ++ ⟨cs⟩ from rfl]
      using ih
  | @split_head w t l cs ht0 ht1 _ ih =>
    have hseg_mul : symmMul (horizSegment (t • w)) (horizSegment ((1 - t) • w)) =
        horizSegment w := by ext <;> simp [horizSegment_def] <;> ring
    refine ⟨?_, ?_⟩
    · rw [show (⟨(t • w) :: l⟩ : HorizPolygonalPath) =
          HorizPolygonalPath.single (t • w) ++ ⟨l⟩ from rfl,
        HorizPolygonalPath.toHeisenberg_append, ih.1,
        show (⟨((1 - t) • w) :: cs⟩ : HorizPolygonalPath) =
          HorizPolygonalPath.single ((1 - t) • w) ++ ⟨cs⟩ from rfl,
        HorizPolygonalPath.toHeisenberg_append, ← symmMul_assoc,
        HorizPolygonalPath.toHeisenberg_single, HorizPolygonalPath.toHeisenberg_single, hseg_mul,
        show (⟨w :: cs⟩ : HorizPolygonalPath) = HorizPolygonalPath.single w ++ ⟨cs⟩ from rfl,
        HorizPolygonalPath.toHeisenberg_append, HorizPolygonalPath.toHeisenberg_single]
    · simp only [HorizPolygonalPath.minkowskiLength_def, List.map_cons, List.sum_cons,
        hL.gauge_smul, abs_of_pos ht0, abs_of_nonneg (sub_nonneg.mpr ht1)] at ih ⊢; linarith

lemma RefinesCanonicalSteps.refl (l : List (EuclideanSpace ℝ (Fin 2))) :
    RefinesCanonicalSteps l l := by
  induction l with
  | nil => exact .nil_zero
  | cons w ws ih =>
    nth_rw 1 [← one_smul ℝ w]; refine RefinesCanonicalSteps.split_head zero_lt_one le_rfl ?_
    rw [sub_self, zero_smul]; exact RefinesCanonicalSteps.step_done ih

/-- A polygonal horizontal path `p` is a **regular polygonal isoperimetrix arc** along `(m, sides)`
if it refines a canonical subarc of scale `lam > 0` covering at most one full perimeter. -/
def IsRegularIsoperimetrixArc (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2))
    (p : HorizPolygonalPath) : Prop :=
  ∃ (lam : ℝ) (orient : Bool) (idx k : ℕ) (a b : ℝ),
    0 < lam ∧ idx < 2 * m ∧ k < 2 * m ∧ 0 < a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (k + 1 = 2 * m → a + b ≤ 1) ∧
      RefinesCanonicalSteps p.steps (canonicalIsoArc m sides lam orient idx k a b).steps

/-- **Duchin–Mooney Geodesic Structure Theorem**: there exists a polygonal isoperimetrix loop
`(m, sides)` such that every element of `H_3(ℝ)` admits a polygonal CC-geodesic, and a path is a
CC-geodesic iff it is unstable or a regular isoperimetrix arc. -/
def HasDuchinMooneyStructure (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)),
    IsPolygonalIsoperimetrixLoop L m sides ∧
    (∀ g : ℝ × ℝ × ℝ, ∃ p : HorizPolygonalPath, p.toHeisenberg = g ∧ IsPolygonalCCGeodesic L p) ∧
    (∀ p : HorizPolygonalPath, IsPolygonalCCGeodesic L p ↔
      IsUnstablePolygonalPath L p ∨ IsRegularIsoperimetrixArc m sides p)

lemma hasDuchinMooneyStructure_def (L : Set (EuclideanSpace ℝ (Fin 2))) :
    HasDuchinMooneyStructure L = (∃ (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsPolygonalIsoperimetrixLoop L m sides ∧
      (∀ g : ℝ × ℝ × ℝ, ∃ p : HorizPolygonalPath,
        p.toHeisenberg = g ∧ IsPolygonalCCGeodesic L p) ∧
      (∀ p : HorizPolygonalPath, IsPolygonalCCGeodesic L p ↔
        IsUnstablePolygonalPath L p ∨ IsRegularIsoperimetrixArc m sides p)) := rfl

@[simp, grind =] lemma hasDuchinMooneyStructure_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    HasDuchinMooneyStructure L ↔ ∃ (m : ℕ) (sides : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsPolygonalIsoperimetrixLoop L m sides ∧
      (∀ g : ℝ × ℝ × ℝ, ∃ p : HorizPolygonalPath,
        p.toHeisenberg = g ∧ IsPolygonalCCGeodesic L p) ∧
      (∀ p : HorizPolygonalPath, IsPolygonalCCGeodesic L p ↔
        IsUnstablePolygonalPath L p ∨ IsRegularIsoperimetrixArc m sides p) := Iff.rfl

private lemma planarCross_self_neg (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross u (-u) = 0 := by simp [EuclideanGeometry.planarCross_def]; ring

private lemma symmMul_horizSegment_neg_smul (a b : ℝ) (s w : EuclideanSpace ℝ (Fin 2))
    (hw : -(a • s) + -(b • s) = w) :
    symmMul (horizSegment (-(a • s))) (horizSegment (-(b • s))) = horizSegment w := by
  ext
  · simpa [horizSegment_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw
  · simpa [horizSegment_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw
  · simp [symmMul_snd_snd, horizSegment_def]; ring

/-- Polynomial-depth almost dead ends in `(H_3(ℝ), polygonalCCNorm L)`. -/
theorem exists_almost_dead_ends_polygonalCCNorm {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsSymmetricConvexPolygon L) (hBus : HasPolygonalBusemannIsoperimetry L)
    (hDM : HasDuchinMooneyStructure L) :
    ∀ M : ℝ, 0 < M → ∃ C D₀ : ℝ, 0 < C ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∀ n : ℝ, C * D ^ 4 ≤ n → ∀ h : ℝ × ℝ × ℝ, polygonalCCNorm L h ≤ D →
        polygonalCCNorm L (symmMul (0, 0, n) h) ≤
          polygonalCCNorm L (0, 0, n) - gauge L (horizProj h) + M := by
  intro M hM; obtain ⟨m, sides, hIso, _, _⟩ := hDM
  have hz_pos : 0 < polygonalCCNorm L (0, 0, 1) := polygonalCCNorm_unit_vertical_pos hL.1
  have hm_pos : 0 < 2 * m := by have := hIso.two_le; omega
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin (2 * m) ↦ gauge L (sides j.1)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let ℓ_min := gauge L (sides j_min.1)
  have hℓ_min_pos : 0 < ℓ_min := hL.1.pos_gauge_of_ne_zero (hIso.side_ne_zero j_min.1)
  have hℓ_min_le : ∀ j : ℕ, ℓ_min ≤ gauge L (sides j) := fun j ↦
    periodic_mod_eq hIso.periodic j ▸ hj_min ⟨j % (2 * m), Nat.mod_lt j hm_pos⟩ (Finset.mem_univ _)
  let z₀ := polygonalCCNorm L (0, 0, 1)
  let C := max (4 / (M ^ 2 * z₀ ^ 2)) (8 / z₀ ^ 2 + 2 / ℓ_min ^ 2)
  refine ⟨C, 1, lt_of_lt_of_le (by positivity) (le_max_left _ _), le_rfl, fun D hD1 n hn h hhD ↦ ?_⟩
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  obtain ⟨s₁, s₂, α, β, hadj, hα, hβ, hh_proj, hg_ab⟩ :
      ∃ (s₁' s₂' : EuclideanSpace ℝ (Fin 2)) (α' β' : ℝ),
        Convex.IsAdjacentExtremePair L s₁' s₂' ∧ 0 ≤ α' ∧ 0 ≤ β' ∧
          horizProj h = α' • s₁' + β' • s₂' ∧ gauge L (horizProj h) = α' + β' ∧
          ∃ (j : ℕ) (ℓ₁ ℓ₂ : ℝ), 0 < ℓ₁ ∧ 0 < ℓ₂ ∧
            sides j = -(ℓ₁ • s₂') ∧ sides (j + 1) = -(ℓ₂ • s₁') := by
    obtain ⟨s₁, s₂, α, β, hadj, hα, hβ, hh_proj, hg_ab⟩ := hL.exists_cone_combo (horizProj h)
    rcases hIso.exists_corner_for_adjacent s₁ s₂ hadj with
      ⟨j, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsj, hsj1⟩ | ⟨j, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsj, hsj1⟩
    · exact ⟨s₁, s₂, α, β, hadj, hα, hβ, hh_proj, hg_ab, j, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsj, hsj1⟩
    · exact ⟨s₂, s₁, β, α, hadj.symm, hβ, hα, by rw [add_comm, hh_proj], by rw [add_comm, hg_ab],
        j, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsj, hsj1⟩
  rcases hg_ab with ⟨hg_ab, j, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hsj, hsj1⟩
  have hab_le_D : α + β ≤ D := hg_ab ▸ (gauge_horizProj_le_polygonalCCNorm hL.1 h).trans hhD
  let τ : HorizPolygonalPath := ⟨[-(β • s₂), -(α • s₁)]⟩
  have hτ_end : τ.endpoint = -horizProj h := by
    simp [τ, HorizPolygonalPath.endpoint_def, hh_proj, neg_add_rev]
  have hs₁_g1 : gauge L s₁ = 1 := hL.gauge_eq_one_of_mem_extremePoints hadj.1
  have hs₂_g1 : gauge L s₂ = 1 := hL.gauge_eq_one_of_mem_extremePoints hadj.2.1
  have hτ_len : τ.minkowskiLength L = gauge L (horizProj h) := by
    simp [τ, HorizPolygonalPath.minkowskiLength_def, hL.1.gauge_neg, hL.1.gauge_smul,
      abs_of_nonneg hα, abs_of_nonneg hβ, hs₁_g1, hs₂_g1, hg_ab, add_comm]
  let B := τ.balayageArea
  have habs_Ah_B : |h.2.2 + B| ≤ (2 * D / z₀) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hz_pos)]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ := min 1 (ε / (4 * D + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨p_h, hp_h, hp_len⟩ := exists_path_minkowskiLength_lt L h hδ_pos
    have hbus := hBus (p_h ++ τ) (by
      rw [HorizPolygonalPath.endpoint_append, ← HorizPolygonalPath.horizProj_toHeisenberg, hp_h,
        hτ_end, add_neg_cancel])
    rw [HorizPolygonalPath.balayageArea_append, HorizPolygonalPath.balayageArea_def,
      ← HorizPolygonalPath.horizProj_toHeisenberg, hp_h, hτ_end, planarCross_self_neg, mul_zero,
      add_zero, HorizPolygonalPath.minkowskiLength_append, hτ_len] at hbus
    have hsq_le := pow_le_pow_left₀ (add_nonneg (p_h.minkowskiLength_nonneg L) (gauge_nonneg _))
      (by linarith [show gauge L (horizProj h) ≤ D from hg_ab ▸ hab_le_D] :
        p_h.minkowskiLength L + gauge L (horizProj h) ≤ 2 * D + δ) 2
    have hδ_le2 : δ * (4 * D + 2) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity))
    calc |h.2.2 + B| * z₀ ^ 2 ≤ (2 * D + δ) ^ 2 := hbus.trans hsq_le
      _ = (2 * D) ^ 2 + δ * (4 * D + δ) := by ring
      _ < (2 * D) ^ 2 + ε := by nlinarith [min_le_left 1 (ε / (4 * D + 2)), hδ_pos]
  have hn_ge2 : (8 / z₀ ^ 2 + 2 / ℓ_min ^ 2) * D ^ 4 ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn
  have hD2_le_D4 : D ^ 2 ≤ D ^ 4 := by nlinarith [show 1 ≤ D ^ 2 by nlinarith]
  have hrad_ge_D2 : (D / ℓ_min) ^ 2 ≤ n + h.2.2 + B := by
    have hlow := (abs_le.mp habs_Ah_B).1
    rw [show (2 * D / z₀) ^ 2 = 4 * D ^ 2 / z₀ ^ 2 by rw [div_pow]; ring] at hlow
    have h1 : 4 * D ^ 2 / z₀ ^ 2 ≤ (8 / z₀ ^ 2) * D ^ 4 := by
      calc 4 * D ^ 2 / z₀ ^ 2 ≤ (8 * D ^ 4) / z₀ ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [hD2_le_D4, show 0 ≤ D ^ 4 by positivity])
              (sq_nonneg z₀)
        _ = (8 / z₀ ^ 2) * D ^ 4 := by ring
    have hrad_ge : (2 / ℓ_min ^ 2) * D ^ 4 ≤ n + h.2.2 + B := by
      linarith only [hlow, h1, hn_ge2, show (8 / z₀ ^ 2) * D ^ 4 + (2 / ℓ_min ^ 2) * D ^ 4 =
        (8 / z₀ ^ 2 + 2 / ℓ_min ^ 2) * D ^ 4 by ring]
    rw [div_pow]
    have h2 : D ^ 2 / ℓ_min ^ 2 ≤ (2 * D ^ 4) / ℓ_min ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hD2_le_D4, show 0 ≤ D ^ 4 by positivity])
        (sq_nonneg ℓ_min)
    linarith only [h2, hrad_ge, show (2 * D ^ 4) / ℓ_min ^ 2 = (2 / ℓ_min ^ 2) * D ^ 4 by ring]
  let lam := Real.sqrt (n + h.2.2 + B)
  have hlam_ge : D / ℓ_min ≤ lam := by
    rw [← Real.sqrt_sq (div_nonneg hD_pos.le hℓ_min_pos.le)]; exact Real.sqrt_le_sqrt hrad_ge_D2
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos hD_pos hℓ_min_pos) hlam_ge
  have hlam_ℓ_min : D ≤ lam * ℓ_min := (div_le_iff₀ hℓ_min_pos).mp hlam_ge
  have hlen_s_j1 : lam * ℓ₂ = gauge L (lam • sides (j + 1)) := by
    rw [hsj1, smul_neg, hL.1.gauge_neg, smul_smul, hL.1.gauge_smul, hs₁_g1, mul_one,
      abs_of_pos (mul_pos hlam_pos hℓ₂)]
  have hlen_s_j : lam * ℓ₁ = gauge L (lam • sides j) := by
    rw [hsj, smul_neg, hL.1.gauge_neg, smul_smul, hL.1.gauge_smul, hs₂_g1, mul_one,
      abs_of_pos (mul_pos hlam_pos hℓ₁)]
  have hα_le_side : α ≤ lam * ℓ₂ :=
    (by linarith : α ≤ D).trans (hlam_ℓ_min.trans ((mul_le_mul_of_nonneg_left (hℓ_min_le (j + 1))
      hlam_pos.le).trans_eq (by rw [hlen_s_j1, hL.1.gauge_smul, abs_of_pos hlam_pos])))
  have hβ_le_side : β ≤ lam * ℓ₁ :=
    (by linarith : β ≤ D).trans (hlam_ℓ_min.trans ((mul_le_mul_of_nonneg_left (hℓ_min_le j)
      hlam_pos.le).trans_eq (by rw [hlen_s_j, hL.1.gauge_smul, abs_of_pos hlam_pos])))
  let mid := lam • cyclicPolygonPath (2 * m) sides (j + 2) (2 * m - 2)
  let u_first := -((lam * ℓ₂ - α) • s₁); let u_last := -((lam * ℓ₁ - β) • s₂)
  let β_path := HorizPolygonalPath.single u_first ++ mid ++ HorizPolygonalPath.single u_last
  let full := lam • cyclicPolygonPath (2 * m) sides (j + 1) (2 * m)
  have hfull_props := cyclicPolygonPath_shift_full (2 * m) sides hIso.periodic hIso.closed L (j + 1)
  have hfull_decomp : full = HorizPolygonalPath.single (lam • sides (j + 1)) ++ mid ++
      HorizPolygonalPath.single (lam • sides j) := by
    have hm2 : 2 * m = 1 + (2 * m - 2) + 1 := by have := hIso.two_le; omega
    dsimp only [full, mid]; nth_rw 2 [hm2]
    rw [cyclicPolygonPath_add, cyclicPolygonPath_add, HorizPolygonalPath.smul_append,
      HorizPolygonalPath.smul_append]
    congr 2
    · ext1; simp [steps_cyclicPolygonPath, periodic_mod_eq hIso.periodic]
    · ext1; have hidx : j + 1 + (1 + (2 * m - 2)) + 0 = j + 2 * m := by have := hIso.two_le; omega
      simp [steps_cyclicPolygonPath, hidx, periodic_mod_eq hIso.periodic, hIso.periodic]
  have hfirst_mul : symmMul (horizSegment (-(α • s₁))) (horizSegment u_first) =
      horizSegment (lam • sides (j + 1)) :=
    symmMul_horizSegment_neg_smul α (lam * ℓ₂ - α) s₁ (lam • sides (j + 1))
      (by rw [hsj1]; ext i; simp; ring)
  have hlast_mul : symmMul (horizSegment u_last) (horizSegment (-(β • s₂))) =
      horizSegment (lam • sides j) :=
    symmMul_horizSegment_neg_smul (lam * ℓ₁ - β) β s₂ (lam • sides j)
      (by rw [hsj]; ext i; simp; ring)
  have hfull_heis1 : full.toHeisenberg = (0, 0, lam ^ 2) := by
    rw [HorizPolygonalPath.toHeisenberg_eq_triple]
    simp [full, hfull_props.1, hfull_props.2.2, hIso.unit_area]
  have hfull_heis2 : full.toHeisenberg =
      symmMul (symmMul (horizSegment (-(α • s₁))) β_path.toHeisenberg)
        (horizSegment (-(β • s₂))) := by
    rw [hfull_decomp]; simp only [β_path, HorizPolygonalPath.toHeisenberg_append,
      HorizPolygonalPath.toHeisenberg_single, ← hfirst_mul, ← hlast_mul, symmMul_assoc]
  have hβ_heis : β_path.toHeisenberg = symmMul (0, 0, n) h := by
    have heq := hfull_heis1.symm.trans hfull_heis2
    have hend_eq : horizProj full.toHeisenberg = -(α • s₁) + β_path.endpoint + -(β • s₂) := by
      rw [hfull_heis2, horizProj_symmMul, horizProj_symmMul, horizProj_horizSegment,
        horizProj_horizSegment, HorizPolygonalPath.horizProj_toHeisenberg]
    rw [hfull_heis1, show horizProj (0, 0, lam ^ 2) = 0 from by ext i; fin_cases i <;> rfl]
      at hend_eq
    have hβ_end : β_path.endpoint = horizProj h := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hend_eq
      have hhi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hh_proj
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul] at hi hhi ⊢; linarith only [hi, hhi]
    have hz_eq := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) heq
    simp only [symmMul_snd_snd, symmMul_fst, symmMul_snd_fst, horizSegment_def, zero_add,
      add_zero] at hz_eq
    have hp0 : β_path.toHeisenberg.1 = (horizProj h) 0 := by
      rw [← horizProj_apply_zero, HorizPolygonalPath.horizProj_toHeisenberg, hβ_end]
    have hp1 : β_path.toHeisenberg.2.1 = (horizProj h) 1 := by
      rw [← horizProj_apply_one, HorizPolygonalPath.horizProj_toHeisenberg, hβ_end]
    have hh0 : (horizProj h) 0 = α * s₁ 0 + β * s₂ 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hh_proj
    have hh1 : (horizProj h) 1 = α * s₁ 1 + β * s₂ 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hh_proj
    have hB_coord : B = (1 / 2) * (α * β) * (s₂.ofLp 0 * s₁.ofLp 1 - s₂.ofLp 1 * s₁.ofLp 0) := by
      rw [show B = τ.balayageArea from rfl, show τ = HorizPolygonalPath.single (-(β • s₂)) ++
          HorizPolygonalPath.single (-(α • s₁)) from rfl,
        HorizPolygonalPath.balayageArea_append, HorizPolygonalPath.balayageArea_single,
        HorizPolygonalPath.balayageArea_single, HorizPolygonalPath.endpoint_single,
        HorizPolygonalPath.endpoint_single, EuclideanGeometry.planarCross_def]; simp; ring
    have hlam_sq : lam ^ 2 = n + h.2.2 + B :=
      Real.sq_sqrt ((sq_nonneg (D / ℓ_min)).trans hrad_ge_D2)
    rw [hp0, hp1, hh0, hh1, hlam_sq, hB_coord] at hz_eq
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hz_eq
    refine Prod.ext (by simpa [horizProj_def] using hp0)
      (Prod.ext (by simpa [horizProj_def] using hp1) ?_)
    simp only [symmMul_snd_snd, mul_zero, sub_zero]; linarith only [hz_eq]
  have hβ_len : β_path.minkowskiLength L = lam * z₀ - gauge L (horizProj h) := by
    have hfull_len : full.minkowskiLength L = lam * z₀ := by
      simp [full, HorizPolygonalPath.minkowskiLength_smul hL.1, abs_of_pos hlam_pos,
        hfull_props.2.1, hIso.length_eq_ccNorm_unit, z₀]
    have hfull_len2 : full.minkowskiLength L =
        gauge L (lam • sides (j + 1)) + mid.minkowskiLength L + gauge L (lam • sides j) := by
      rw [hfull_decomp]; simp
    have hβ_len_sum : β_path.minkowskiLength L =
        (lam * ℓ₂ - α) + mid.minkowskiLength L + (lam * ℓ₁ - β) := by
      simp [β_path, u_first, u_last, hL.1.gauge_neg, hL.1.gauge_smul, hs₁_g1, hs₂_g1,
        abs_of_nonneg (sub_nonneg.mpr hα_le_side), abs_of_nonneg (sub_nonneg.mpr hβ_le_side)]
    linarith [hlen_s_j1, hlen_s_j, hg_ab]
  have hn_pos : 0 < n := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (pow_pos hD_pos 4)) hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlam_upper : lam ≤ Real.sqrt n + (2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt n + (2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2))]
    refine Real.sqrt_le_sqrt ?_
    have hup := (abs_le.mp habs_Ah_B).2
    rw [show (2 * D / z₀) ^ 2 = 4 * D ^ 2 / z₀ ^ 2 by rw [div_pow]; ring] at hup
    have hexpand : (Real.sqrt n + (2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) ^ 2 =
        n + 4 * D ^ 2 / z₀ ^ 2 + ((2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hn_pos.le]; congr 1
      field_simp [hsqrt_n_pos.ne', hz_pos.ne']; ring
    rw [hexpand]; linarith [sq_nonneg ((2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2))]
  have hrem_le_M : ((2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) * z₀ ≤ M := by
    have hn_ge1 : (4 / (M ^ 2 * z₀ ^ 2)) * D ^ 4 ≤ n :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hn
    have hsqrt_ge : (2 * D ^ 2) / (M * z₀) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * D ^ 2) / (M * z₀))]
      refine Real.sqrt_le_sqrt (hn_ge1.trans_eq' ?_); field_simp [hM.ne', hz_pos.ne']; ring
    rw [show ((2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) * z₀ = (2 * D ^ 2) / (Real.sqrt n * z₀) by
        field_simp [hsqrt_n_pos.ne', hz_pos.ne'], div_le_iff₀ (mul_pos hsqrt_n_pos hz_pos)]
    linarith [(div_le_iff₀ (mul_pos hM hz_pos)).mp hsqrt_ge]
  have hnorm_gn : polygonalCCNorm L (0, 0, n) = Real.sqrt n * z₀ := by
    rw [polygonalCCNorm_vertical hL.1 n, abs_of_pos hn_pos]
  calc polygonalCCNorm L (symmMul (0, 0, n) h)
      ≤ β_path.minkowskiLength L := hβ_heis ▸ polygonalCCNorm_le_minkowskiLength L β_path
    _ = lam * z₀ - gauge L (horizProj h) := hβ_len
    _ ≤ (Real.sqrt n + (2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) * z₀ - gauge L (horizProj h) := by
          linarith [mul_le_mul_of_nonneg_right hlam_upper hz_pos.le]
    _ = Real.sqrt n * z₀ - gauge L (horizProj h) +
          ((2 * D ^ 2) / (Real.sqrt n * z₀ ^ 2)) * z₀ := by ring
    _ ≤ polygonalCCNorm L (0, 0, n) - gauge L (horizProj h) + M := by rw [hnorm_gn]; linarith

private lemma exists_large_t_contradiction (A₁ A₂ K z₀ gv : ℝ)
    (hS : 0 < A₁ + A₂) (hK : 0 < K) (hz₀ : 0 < z₀) (hgv : 0 < gv)
    (hbound : ∀ t : ℝ, 0 < t → K ≤ (t + 1) ^ 2 * A₁ + t ^ 2 * A₂ →
      K ≤ t ^ 2 * A₁ + (t + 1) ^ 2 * A₂ →
      (2 * t + 1) * (Real.sqrt (A₁ + A₂) * z₀) ≤
        (Real.sqrt ((t + 1) ^ 2 * A₁ + t ^ 2 * A₂) +
          Real.sqrt (t ^ 2 * A₁ + (t + 1) ^ 2 * A₂)) * z₀ - (4 / 3) * gv) : False := by
  let S := A₁ + A₂
  let t₁ := (4 * (|A₁| + |A₂| + 1)) / S
  let t₂ := Real.sqrt ((4 * (K + 1)) / S)
  let t₃ := (3 * (Real.sqrt S * z₀ + 1)) / gv
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + t₁ + t₂ + t₃ := ⟨_, rfl⟩
  have ht₁_nn : 0 ≤ t₁ := by positivity
  have ht₂_nn : 0 ≤ t₂ := Real.sqrt_nonneg _
  have ht₃_nn : 0 ≤ t₃ := by positivity
  have ht_ge1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_lin : 4 * (|A₁| + |A₂| + 1) ≤ S * t :=
    ((div_le_iff₀ hS).mp (by linarith : t₁ ≤ t)).trans_eq (mul_comm t S)
  have ht_quad : 3 * (|A₁| + |A₂|) * t ≤ (3 / 4) * S * t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      ((by linarith : 3 * (|A₁| + |A₂|) ≤ (3 / 4) * (4 * (|A₁| + |A₂| + 1))).trans
        (mul_le_mul_of_nonneg_left ht_lin (by positivity))) ht_pos.le
    linarith only [hmul, show (3 / 4) * (S * t) * t = (3 / 4) * S * t ^ 2 by ring]
  have ht_sqrt : K ≤ (1 / 4) * S * t ^ 2 := by
    have hsq : (4 * (K + 1)) / S ≤ t ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ ht₂_nn (by linarith : t₂ ≤ t) 2)
    linarith only [((div_le_iff₀ hS).mp hsq).trans_eq (mul_comm (t ^ 2) S)]
  have hZ_ge : ∀ X Y : ℝ, X + Y = S → |X| + |Y| = |A₁| + |A₂| → K ≤ (t + 1) ^ 2 * X + t ^ 2 * Y :=
    fun X Y hXY habs ↦ by
      have h2 : -(2 * |X| * t) ≤ 2 * X * t := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le X) ht_pos.le; linarith
      linarith only [show (t + 1) ^ 2 * X + t ^ 2 * Y = S * t ^ 2 + (2 * X * t + X) by
          rw [← hXY]; ring,
        neg_abs_le X, h2, le_mul_of_one_le_right (abs_nonneg X) ht_ge1,
        mul_nonneg (abs_nonneg Y) ht_pos.le, show 3 * (|X| + |Y|) * t ≤ (3 / 4) * S * t ^ 2 by
          rwa [habs], ht_sqrt]
  have hZp_ge : K ≤ (t + 1) ^ 2 * A₁ + t ^ 2 * A₂ := hZ_ge A₁ A₂ rfl rfl
  have hZm_ge : K ≤ t ^ 2 * A₁ + (t + 1) ^ 2 * A₂ :=
    (hZ_ge A₂ A₁ (add_comm _ _) (add_comm _ _)).trans_eq (by ring)
  obtain ⟨Zp, hZp_eq⟩ : ∃ Zp : ℝ, Zp = (t + 1) ^ 2 * A₁ + t ^ 2 * A₂ := ⟨_, rfl⟩
  obtain ⟨Zm, hZm_eq⟩ : ∃ Zm : ℝ, Zm = t ^ 2 * A₁ + (t + 1) ^ 2 * A₂ := ⟨_, rfl⟩
  have hcomb : (2 * t + 1) * (Real.sqrt S * z₀) ≤
      (Real.sqrt Zp + Real.sqrt Zm) * z₀ - (4 / 3) * gv := by
    rw [hZp_eq, hZm_eq]; exact hbound t ht_pos hZp_ge hZm_ge
  have hZp_pos : 0 < Zp := lt_of_lt_of_le hK (hZp_eq ▸ hZp_ge)
  have hZm_pos : 0 < Zm := lt_of_lt_of_le hK (hZm_eq ▸ hZm_ge)
  have h2t1 : 0 < 2 * t + 1 := by linarith
  have hcs_sq : (Real.sqrt Zp + Real.sqrt Zm) ^ 2 ≤ ((2 * t + 1) + 1 / (2 * t + 1)) ^ 2 * S := by
    have hid : (Real.sqrt Zp + Real.sqrt Zm) ^ 2 + (Real.sqrt Zp - Real.sqrt Zm) ^ 2 =
        2 * (Real.sqrt Zp ^ 2 + Real.sqrt Zm ^ 2) := by ring
    have h1 : 2 * (Zp + Zm) = ((2 * t + 1) ^ 2 + 1) * S := by rw [hZp_eq, hZm_eq]; dsimp [S]; ring
    have h2 : ((2 * t + 1) + 1 / (2 * t + 1)) ^ 2 * S =
        ((2 * t + 1) ^ 2 + 1) * S + (1 + (1 / (2 * t + 1)) ^ 2) * S := by
      linear_combination 2 * S * (mul_one_div_cancel h2t1.ne')
    linarith only [Real.sq_sqrt hZp_pos.le, Real.sq_sqrt hZm_pos.le,
      sq_nonneg (Real.sqrt Zp - Real.sqrt Zm), hid, h1, h2,
      show 0 ≤ (1 + (1 / (2 * t + 1)) ^ 2) * S by positivity]
  have hcs_sqrt : Real.sqrt Zp + Real.sqrt Zm ≤
      ((2 * t + 1) + 1 / (2 * t + 1)) * Real.sqrt S := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq (by positivity : 0 ≤ ((2 * t + 1) + 1 / (2 * t + 1)) * Real.sqrt S)]
    exact Real.sqrt_le_sqrt (hcs_sq.trans_eq (by rw [mul_pow, Real.sq_sqrt hS.le]))
  have hdiv_lt : (Real.sqrt S * z₀) / (2 * t + 1) < gv / 3 := by
    have hmul : 3 * (Real.sqrt S * z₀ + 1) ≤ t * gv :=
      (div_le_iff₀ hgv).mp (by linarith : t₃ ≤ t)
    exact (div_lt_div_iff₀ h2t1 (by norm_num : (0 : ℝ) < 3)).mpr
      (by linarith [mul_pos ht_pos hgv, hmul, hgv])
  have hfin : (Real.sqrt Zp + Real.sqrt Zm) * z₀ ≤
      (2 * t + 1) * (Real.sqrt S * z₀) + (Real.sqrt S * z₀) / (2 * t + 1) :=
    (mul_le_mul_of_nonneg_right hcs_sqrt hz₀.le).trans_eq (by ring)
  linarith only [hcomb, hfin, hdiv_lt, hgv]

/-- **Dilation-concatenation geodesic rigidity**: under `IsSymmetricConvexPolygon L`,
`HasPolygonalBusemannIsoperimetry L`, and `HasDuchinMooneyStructure L`, no nontrivial `h₁, h₂` with
`horizProj h₁ + horizProj h₂ = 0` give additive CC-norms for all dilations `a, b > 0`. -/
theorem not_exists_dilation_concat_geodesics {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : Convex.IsSymmetricConvexPolygon L) (hBus : HasPolygonalBusemannIsoperimetry L)
    (hDM : HasDuchinMooneyStructure L) :
    ¬ ∃ h₁ h₂ : ℝ × ℝ × ℝ, h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ horizProj h₁ + horizProj h₂ = 0 ∧
        ∀ a b : ℝ, 0 < a → 0 < b →
          polygonalCCNorm L (symmMul (symmDilation a h₁) (symmDilation b h₂)) =
            polygonalCCNorm L (symmDilation a h₁) + polygonalCCNorm L (symmDilation b h₂) := by
  rintro ⟨h₁, h₂, hh₁_ne, hh₂_ne, hproj_sum, hadd⟩
  have hz_pos : 0 < polygonalCCNorm L (0, 0, 1) := polygonalCCNorm_unit_vertical_pos hL.1
  let z₀ := polygonalCCNorm L (0, 0, 1)
  have hA_ne : h₁.2.2 + h₂.2.2 ≠ 0 := fun hA0 ↦ by
    have hmul0 : symmMul h₁ h₂ = 0 := by
      have hp0 := eq_neg_of_add_eq_zero_right (by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hproj_sum)
      have hp1 := eq_neg_of_add_eq_zero_right (by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hproj_sum)
      ext <;> simp [hp0, hp1]; linarith
    have h11 := hadd 1 1 zero_lt_one zero_lt_one
    rw [symmDilation_one, symmDilation_one, hmul0, polygonalCCNorm_zero] at h11
    linarith [polygonalCCNorm_pos_of_ne_zero hL.1 hh₁_ne,
      polygonalCCNorm_pos_of_ne_zero hL.1 hh₂_ne]
  obtain ⟨h₁, h₂, hh₁_ne, hh₂_ne, hproj_sum, hS_pos, hadd⟩ :
      ∃ g₁ g₂ : ℝ × ℝ × ℝ, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ horizProj g₁ + horizProj g₂ = 0 ∧
        0 < g₁.2.2 + g₂.2.2 ∧ ∀ a b : ℝ, 0 < a → 0 < b →
          polygonalCCNorm L (symmMul (symmDilation a g₁) (symmDilation b g₂)) =
            polygonalCCNorm L (symmDilation a g₁) + polygonalCCNorm L (symmDilation b g₂) := by
    rcases lt_or_gt_of_ne hA_ne with hneg | hpos
    · refine ⟨symmInv h₂, symmInv h₁, fun h ↦ hh₂_ne (by simpa using congrArg symmInv h),
        fun h ↦ hh₁_ne (by simpa using congrArg symmInv h),
        by rw [horizProj_symmInv, horizProj_symmInv, ← neg_add, add_comm, hproj_sum, neg_zero],
        by simp; linarith, fun a b ha hb ↦ ?_⟩
      rw [show symmMul (symmDilation a (symmInv h₂)) (symmDilation b (symmInv h₁)) =
          symmInv (symmMul (symmDilation b h₁) (symmDilation a h₂)) by
        rw [symmInv_symmMul, symmDilation_symmInv, symmDilation_symmInv],
        polygonalCCNorm_symmInv hL.1, hadd b a hb ha, symmDilation_symmInv, symmDilation_symmInv,
        polygonalCCNorm_symmInv hL.1, polygonalCCNorm_symmInv hL.1, add_comm]
    · exact ⟨h₁, h₂, hh₁_ne, hh₂_ne, hproj_sum, hpos, hadd⟩
  let v := horizProj h₁
  have hv₂ : horizProj h₂ = -v := eq_neg_of_add_eq_zero_right hproj_sum
  have hv20 : h₂.1 = -v 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv₂
  have hv21 : h₂.2.1 = -v 1 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv₂
  have hmul11 : symmMul h₁ h₂ = (0, 0, h₁.2.2 + h₂.2.2) := by
    ext <;> simp [hv20, hv21, show h₁.1 = v 0 from rfl, show h₁.2.1 = v 1 from rfl]
  have hsum_L : polygonalCCNorm L h₁ + polygonalCCNorm L h₂ = Real.sqrt (h₁.2.2 + h₂.2.2) * z₀ := by
    have h1 := hadd 1 1 zero_lt_one zero_lt_one
    rw [symmDilation_one, symmDilation_one, hmul11, polygonalCCNorm_vertical hL.1,
      abs_of_pos hS_pos] at h1; exact h1.symm
  by_cases hv0 : v = 0
  · have h10 : h₁.1 = 0 := by change v 0 = 0; simp [hv0]
    have h11 : h₁.2.1 = 0 := by change v 1 = 0; simp [hv0]
    have h20 : h₂.1 = 0 := by simp [hv20, hv0]
    have h21 : h₂.2.1 = 0 := by simp [hv21, hv0]
    have hA₁_ne : h₁.2.2 ≠ 0 := fun hA ↦ hh₁_ne (by ext <;> simp [h10, h11, hA])
    have hA₂_ne : h₂.2.2 ≠ 0 := fun hA ↦ hh₂_ne (by ext <;> simp [h20, h21, hA])
    have hL₁_eq : polygonalCCNorm L h₁ = Real.sqrt |h₁.2.2| * z₀ := by
      rw [← polygonalCCNorm_vertical hL.1 h₁.2.2,
        show (0, 0, h₁.2.2) = h₁ by ext <;> simp [h10, h11]]
    have hL₂_eq : polygonalCCNorm L h₂ = Real.sqrt |h₂.2.2| * z₀ := by
      rw [← polygonalCCNorm_vertical hL.1 h₂.2.2,
        show (0, 0, h₂.2.2) = h₂ by ext <;> simp [h20, h21]]
    rw [hL₁_eq, hL₂_eq, ← add_mul, mul_eq_mul_right_iff] at hsum_L
    have hsq := congrArg (· ^ 2) (hsum_L.resolve_right hz_pos.ne')
    rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
      Real.sq_sqrt hS_pos.le] at hsq
    linarith only [hsq, (le_abs_self (h₁.2.2 + h₂.2.2)).trans (abs_add_le h₁.2.2 h₂.2.2),
      mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hA₁_ne)) (Real.sqrt_pos.mpr (abs_pos.mpr hA₂_ne))]
  · have hgv_pos : 0 < gauge L v := hL.1.pos_gauge_of_ne_zero hv0
    obtain ⟨C, D₀, hC_pos, _, hdead⟩ :=
      exists_almost_dead_ends_polygonalCCNorm hL hBus hDM (gauge L v / 3) (by positivity)
    let D := max D₀ (gauge L v)
    have hD_pos : 0 < D := lt_of_lt_of_le hgv_pos (le_max_right _ _)
    refine exists_large_t_contradiction h₁.2.2 h₂.2.2 (C * D ^ 4) z₀ (gauge L v) hS_pos
      (mul_pos hC_pos (pow_pos hD_pos 4)) hz_pos hgv_pos fun t ht_pos hZp_ge hZm_ge ↦ ?_
    have ht1_pos : 0 < t + 1 := by linarith
    let Zp := (t + 1) ^ 2 * h₁.2.2 + t ^ 2 * h₂.2.2
    let Zm := t ^ 2 * h₁.2.2 + (t + 1) ^ 2 * h₂.2.2
    have hmul_p : symmMul (symmDilation (t + 1) h₁) (symmDilation t h₂) =
        symmMul (0, 0, Zp) (horizSegment v) := by
      ext <;> simp [Zp, horizSegment_def, hv20, hv21,
        show h₁.1 = v 0 from rfl, show h₁.2.1 = v 1 from rfl] <;> ring
    have hmul_m : symmMul (symmDilation t h₁) (symmDilation (t + 1) h₂) =
        symmMul (0, 0, Zm) (horizSegment (-v)) := by
      ext <;> simp [Zm, horizSegment_def, hv20, hv21,
        show h₁.1 = v 0 from rfl, show h₁.2.1 = v 1 from rfl] <;> ring
    have hdead_p := hdead D (le_max_left _ _) Zp hZp_ge (horizSegment v)
      (by rw [polygonalCCNorm_horizSegment hL.1]; exact le_max_right _ _)
    have hdead_m := hdead D (le_max_left _ _) Zm hZm_ge (horizSegment (-v))
      (by rw [polygonalCCNorm_horizSegment hL.1, hL.1.gauge_neg]; exact le_max_right _ _)
    rw [← hmul_p, hadd (t + 1) t ht1_pos ht_pos, polygonalCCNorm_symmDilation hL.1,
      polygonalCCNorm_symmDilation hL.1, abs_of_pos ht1_pos, abs_of_pos ht_pos,
      horizProj_horizSegment, polygonalCCNorm_vertical hL.1 Zp,
      abs_of_pos (lt_of_lt_of_le (mul_pos hC_pos (pow_pos hD_pos 4)) hZp_ge)] at hdead_p
    rw [← hmul_m, hadd t (t + 1) ht_pos ht1_pos, polygonalCCNorm_symmDilation hL.1,
      polygonalCCNorm_symmDilation hL.1, abs_of_pos ht_pos, abs_of_pos ht1_pos,
      horizProj_horizSegment, hL.1.gauge_neg, polygonalCCNorm_vertical hL.1 Zm,
      abs_of_pos (lt_of_lt_of_le (mul_pos hC_pos (pow_pos hD_pos 4)) hZm_ge)] at hdead_m
    have hsum_le := add_le_add hdead_p hdead_m
    rw [show (t + 1) * polygonalCCNorm L h₁ + t * polygonalCCNorm L h₂ +
          (t * polygonalCCNorm L h₁ + (t + 1) * polygonalCCNorm L h₂) =
        (2 * t + 1) * (polygonalCCNorm L h₁ + polygonalCCNorm L h₂) by ring, hsum_L] at hsum_le
    linarith only [hsum_le]

/-! ### 2. Higher Real Heisenberg Groups `H_{2m+1}(ℝ)` and Krat–Tashiro Rough Isometry -/

/-- Higher real Heisenberg group `H_{2m+1}(ℝ)` in symmetric coordinates. -/
@[ext]
structure HigherRealHeisenberg (m : ℕ) where
  /-- Planar horizontal projection in each of the `m` symplectic planes. -/
  horiz : Fin m → EuclideanSpace ℝ (Fin 2)
  /-- Central vertical coordinate. -/
  vert : ℝ

namespace HigherRealHeisenberg

instance (m : ℕ) : Zero (HigherRealHeisenberg m) := ⟨⟨0, 0⟩⟩

@[simp, grind =] lemma zero_horiz (m : ℕ) : (0 : HigherRealHeisenberg m).horiz = 0 := rfl

@[simp, grind =] lemma zero_vert (m : ℕ) : (0 : HigherRealHeisenberg m).vert = 0 := rfl

instance (m : ℕ) : Nonempty (HigherRealHeisenberg m) := ⟨0⟩

instance instNontrivialOne : Nontrivial (HigherRealHeisenberg 1) :=
  ⟨0, ⟨0, 1⟩, fun h ↦ by simpa using congrArg vert h⟩

/-- Symmetric group multiplication on `H_{2m+1}(ℝ)` amalgamating the `m` symplectic forms. -/
def symmMul {m : ℕ} (g h : HigherRealHeisenberg m) : HigherRealHeisenberg m :=
  ⟨g.horiz + h.horiz,
    g.vert + h.vert + (1 / 2) * ∑ i : Fin m, EuclideanGeometry.planarCross (g.horiz i) (h.horiz i)⟩

/-- Group inverse, parabolic dilation, and central embedding `z ↦ (0, z)` on `H_{2m+1}(ℝ)`. -/
def symmInv {m : ℕ} (g : HigherRealHeisenberg m) : HigherRealHeisenberg m := ⟨-g.horiz, -g.vert⟩

/-- Anisotropic parabolic Carnot dilation `δ_r(x, z) = (r • x, r ^ 2 * z)` on `H_{2m+1}(ℝ)`. -/
def symmDilation {m : ℕ} (r : ℝ) (g : HigherRealHeisenberg m) : HigherRealHeisenberg m :=
  ⟨r • g.horiz, r ^ 2 * g.vert⟩

/-- Central embedding `z ↦ (0, z)` into `H_{2m+1}(ℝ)`. -/
def central (m : ℕ) (z : ℝ) : HigherRealHeisenberg m := ⟨0, z⟩

lemma symmMul_def {m : ℕ} (g h : HigherRealHeisenberg m) :
    symmMul g h = ⟨g.horiz + h.horiz, g.vert + h.vert +
      (1 / 2) * ∑ i : Fin m, EuclideanGeometry.planarCross (g.horiz i) (h.horiz i)⟩ := rfl

lemma symmInv_def {m : ℕ} (g : HigherRealHeisenberg m) : symmInv g = ⟨-g.horiz, -g.vert⟩ := rfl

lemma symmDilation_def {m : ℕ} (r : ℝ) (g : HigherRealHeisenberg m) :
    symmDilation r g = ⟨r • g.horiz, r ^ 2 * g.vert⟩ := rfl

lemma central_def (m : ℕ) (z : ℝ) : central m z = ⟨0, z⟩ := rfl

@[simp, grind =] lemma symmMul_horiz {m : ℕ} (g h : HigherRealHeisenberg m) :
    (symmMul g h).horiz = g.horiz + h.horiz := rfl

@[simp, grind =] lemma symmMul_vert {m : ℕ} (g h : HigherRealHeisenberg m) :
    (symmMul g h).vert = g.vert + h.vert +
      (1 / 2) * ∑ i : Fin m, EuclideanGeometry.planarCross (g.horiz i) (h.horiz i) := rfl

@[simp, grind =] lemma symmInv_horiz {m : ℕ} (g : HigherRealHeisenberg m) :
    (symmInv g).horiz = -g.horiz := rfl

@[simp, grind =] lemma symmInv_vert {m : ℕ} (g : HigherRealHeisenberg m) :
    (symmInv g).vert = -g.vert := rfl

@[simp, grind =] lemma symmDilation_horiz {m : ℕ} (r : ℝ) (g : HigherRealHeisenberg m) :
    (symmDilation r g).horiz = r • g.horiz := rfl

@[simp, grind =] lemma symmDilation_vert {m : ℕ} (r : ℝ) (g : HigherRealHeisenberg m) :
    (symmDilation r g).vert = r ^ 2 * g.vert := rfl

@[simp, grind =] lemma central_horiz (m : ℕ) (z : ℝ) : (central m z).horiz = 0 := rfl

@[simp, grind =] lemma central_vert (m : ℕ) (z : ℝ) : (central m z).vert = z := rfl

@[simp, grind =] lemma symmMul_zero {m : ℕ} (g : HigherRealHeisenberg m) :
    symmMul g 0 = g := by ext <;> simp

@[simp, grind =] lemma zero_symmMul {m : ℕ} (g : HigherRealHeisenberg m) :
    symmMul 0 g = g := by ext <;> simp

theorem symmMul_assoc {m : ℕ} (f g h : HigherRealHeisenberg m) :
    symmMul (symmMul f g) h = symmMul f (symmMul g h) := by
  ext
  · simp [add_assoc]
  · simp only [symmMul_vert, symmMul_horiz, Pi.add_apply, EuclideanGeometry.planarCross_add_left,
      EuclideanGeometry.planarCross_add_right, Finset.sum_add_distrib, mul_add]; ring

@[simp, grind =] theorem symmDilation_symmMul {m : ℕ} (r : ℝ) (g h : HigherRealHeisenberg m) :
    symmDilation r (symmMul g h) = symmMul (symmDilation r g) (symmDilation r h) := by
  ext
  · simp [smul_add]
  · simp only [symmDilation_vert, symmMul_vert, symmDilation_horiz, Pi.smul_apply,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      ← Finset.mul_sum]; ring

end HigherRealHeisenberg

private noncomputable def univMaxNonneg {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then
    (Finset.univ.image f).max' ⟨f ⟨0, hm⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  else 0

private lemma univMaxNonneg_nonneg {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ univMaxNonneg f := by
  by_cases hm : 0 < m
  · simp only [univMaxNonneg, hm, ↓reduceDIte]
    exact (hf ⟨0, hm⟩).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ _)))
  · simp [univMaxNonneg, hm]

private lemma apply_le_univMaxNonneg {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    f i ≤ univMaxNonneg f := by
  simp only [univMaxNonneg, i.pos, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))

private lemma univMaxNonneg_le_iff {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (B : ℝ) :
    univMaxNonneg f ≤ B ↔ ∀ i : Fin m, f i ≤ B := by
  simp only [univMaxNonneg, hm, ↓reduceDIte]
  exact ⟨fun h i ↦ (Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))).trans h,
    fun h ↦ Finset.max'_le _ _ _ fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact h i⟩

/-- Standard-like polygonal Carnot–Carathéodory norm on `H_{2m+1}(ℝ)`. -/
def polygonalCCNormHigherStd {m : ℕ} (L : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (g : HigherRealHeisenberg m) : ℝ :=
  sInf {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
    (∑ i : Fin m, polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) = ℓ}

/-- Cubical-like polygonal Carnot–Carathéodory norm on `H_{2m+1}(ℝ)`. -/
@[no_expose]
def polygonalCCNormHigherCube {m : ℕ} (L : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (g : HigherRealHeisenberg m) : ℝ :=
  sInf {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
    univMaxNonneg (fun i : Fin m ↦ polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) = ℓ}

lemma polygonalCCNormHigherStd_def {m : ℕ} (L : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (g : HigherRealHeisenberg m) :
    polygonalCCNormHigherStd L g = sInf {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
      (∑ i : Fin m, polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) = ℓ} := rfl

lemma polygonalCCNormHigherCube_eq {m : ℕ} (hm : 0 < m)
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (g : HigherRealHeisenberg m) :
    polygonalCCNormHigherCube L g =
      sInf {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
        (Finset.univ.image (fun i : Fin m ↦
          polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i))).max'
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hm⟩)⟩ = ℓ} := by
  simp only [polygonalCCNormHigherCube, univMaxNonneg, hm, ↓reduceDIte]

private lemma cubeSet_bddBelow {m : ℕ} (L : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (g : HigherRealHeisenberg m) :
    BddBelow {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
      univMaxNonneg (fun i : Fin m ↦
        polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) = ℓ} :=
  ⟨0, fun _ ⟨_, _, hℓ⟩ ↦ hℓ ▸ univMaxNonneg_nonneg fun i ↦ polygonalCCNorm_nonneg (L i) _⟩

private lemma cubeSet_nonempty {m : ℕ} (hm : 0 < m)
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (g : HigherRealHeisenberg m) :
    {ℓ : ℝ | ∃ z : Fin m → ℝ, (∑ i : Fin m, z i) = g.vert ∧
      univMaxNonneg (fun i : Fin m ↦
        polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) = ℓ}.Nonempty := by
  classical
  let z : Fin m → ℝ := fun i ↦ if i.1 = 0 then g.vert else 0
  refine ⟨_, z, ?_, rfl⟩
  exact (Finset.sum_eq_single_of_mem ⟨0, hm⟩ (Finset.mem_univ _) fun b _ hb ↦
    ite_eq_right fun h : b.1 = 0 ↦ hb (Fin.ext h)).trans (ite_eq_left rfl)

theorem polygonalCCNormHigherCube_nonneg {m : ℕ} (hm : 0 < m)
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (g : HigherRealHeisenberg m) :
    0 ≤ polygonalCCNormHigherCube L g :=
  le_csInf (cubeSet_nonempty hm L g) fun _ ⟨_, _, hℓ⟩ ↦
    hℓ ▸ univMaxNonneg_nonneg fun i ↦ polygonalCCNorm_nonneg (L i) _

private theorem polygonalCCNormHigherCube_le_of_sum {m : ℕ}
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (g : HigherRealHeisenberg m)
    {z : Fin m → ℝ} (hz : (∑ i : Fin m, z i) = g.vert) :
    polygonalCCNormHigherCube L g ≤
      univMaxNonneg (fun i : Fin m ↦ polygonalCCNorm (L i) (g.horiz i 0, g.horiz i 1, z i)) :=
  csInf_le (cubeSet_bddBelow L g) ⟨z, hz, rfl⟩

/-- Exact central commutator norm in `(H_{2m+1}(ℝ), ‖·‖_{CC, cubelike})`. -/
theorem polygonalCCNormHigherCube_central {m : ℕ} (hm : 0 < m)
    {L : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ i : Fin m, Convex.IsCenteredSymmetricConvexBody (L i)) (n : ℝ) :
    polygonalCCNormHigherCube L (HigherRealHeisenberg.central m n) =
      Real.sqrt (|n| / ∑ i : Fin m, (polygonalCCNorm (L i) (0, 0, 1))⁻¹ ^ 2) := by
  let z₀ : Fin m → ℝ := fun i ↦ polygonalCCNorm (L i) (0, 0, 1)
  have hz₀_pos : ∀ i, 0 < z₀ i := fun i ↦ polygonalCCNorm_unit_vertical_pos (hL i)
  let α : ℝ := ∑ i : Fin m, (z₀ i)⁻¹ ^ 2
  have hα_pos : 0 < α := Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.mpr (hz₀_pos i)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · let z : Fin m → ℝ := fun i ↦ n * ((z₀ i)⁻¹ ^ 2 / α)
    have hsum : (∑ i : Fin m, z i) = (HigherRealHeisenberg.central m n).vert := by
      simp only [z, HigherRealHeisenberg.central_vert, ← Finset.mul_sum, ← Finset.sum_div, α]
      rw [div_self hα_pos.ne', mul_one]
    refine (polygonalCCNormHigherCube_le_of_sum L _ hsum).trans ?_
    rw [univMaxNonneg_le_iff hm]; intro i
    have hnorm : polygonalCCNorm (L i) (0, 0, z i) = Real.sqrt (|n| / α) := by
      rw [polygonalCCNorm_vertical (hL i) (z i)]
      have habs : |z i| = (|n| / α) * (z₀ i)⁻¹ ^ 2 := by
        simp only [z, abs_mul, abs_div, abs_sq, abs_of_pos hα_pos]; ring
      rw [habs, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.mpr (hz₀_pos i)).le,
        mul_assoc, inv_mul_cancel₀ (hz₀_pos i).ne', mul_one]
    simpa [HigherRealHeisenberg.central_horiz, inv_pow, α, z₀] using hnorm.le
  · refine le_csInf (cubeSet_nonempty hm L _) fun ℓ ⟨z, hsum, hℓ⟩ ↦ ?_; subst hℓ
    let M : ℝ := univMaxNonneg (fun i : Fin m ↦ polygonalCCNorm (L i) (0, 0, z i))
    have hM_nn : 0 ≤ M := univMaxNonneg_nonneg fun i ↦ polygonalCCNorm_nonneg (L i) _
    have hbound : ∀ i : Fin m, |z i| ≤ M ^ 2 * (z₀ i)⁻¹ ^ 2 := fun i ↦ by
      have hi : Real.sqrt |z i| * z₀ i ≤ M := by
        simpa [polygonalCCNorm_vertical (hL i) (z i)] using apply_le_univMaxNonneg
          (fun j : Fin m ↦ polygonalCCNorm (L j) (0, 0, z j)) i
      have hsq : |z i| * (z₀ i) ^ 2 ≤ M ^ 2 := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hz₀_pos i).le) hi 2
        rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
      calc |z i| = (|z i| * (z₀ i) ^ 2) * (z₀ i)⁻¹ ^ 2 := by field_simp [(hz₀_pos i).ne']
        _ ≤ M ^ 2 * (z₀ i)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hsum_abs : |n| ≤ M ^ 2 * α := by
      calc |n| = |∑ i : Fin m, z i| := by
            rw [show n = ∑ i : Fin m, z i from by simpa using hsum.symm]
        _ ≤ ∑ i : Fin m, |z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, M ^ 2 * (z₀ i)⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦ hbound i
        _ = M ^ 2 * α := by rw [← Finset.mul_sum]
    have hsqrt : Real.sqrt (|n| / α) ≤ M := by
      simpa [Real.sqrt_sq hM_nn] using Real.sqrt_le_sqrt ((div_le_iff₀ hα_pos).mpr hsum_abs)
    simpa [HigherRealHeisenberg.central_horiz, inv_pow, α, z₀] using hsqrt

/-- **Higher Heisenberg almost dead ends (`sec3_Heis.tex` Prop. `almost_dead_ends_in_higher`)**. -/
theorem exists_almost_dead_ends_polygonalCCNormHigherCube {m : ℕ} (hm : 0 < m)
    {L : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ i : Fin m, Convex.IsSymmetricConvexPolygon (L i))
    (hBus : ∀ i : Fin m, HasPolygonalBusemannIsoperimetry (L i))
    (hDM : ∀ i : Fin m, HasDuchinMooneyStructure (L i)) :
    ∀ M : ℝ, 0 < M →
      ∃ C D₀ : ℝ, 0 < C ∧ 1 ≤ D₀ ∧
        ∀ D : ℝ, D₀ ≤ D → ∀ n : ℝ, C * D ^ 4 ≤ n →
          ∀ h : HigherRealHeisenberg m, polygonalCCNormHigherCube L h ≤ D →
            polygonalCCNormHigherCube L
                (HigherRealHeisenberg.symmMul (HigherRealHeisenberg.central m n) h) ≤
              polygonalCCNormHigherCube L (HigherRealHeisenberg.central m n) + M := by
  intro M hM; classical
  choose Cᵢ D₀ᵢ hCᵢ_pos hD₀ᵢ_ge hdead_i using
    fun i ↦ exists_almost_dead_ends_polygonalCCNorm (hL i) (hBus i) (hDM i) M hM
  let z₀ : Fin m → ℝ := fun i ↦ polygonalCCNorm (L i) (0, 0, 1)
  have hz₀_pos : ∀ i, 0 < z₀ i := fun i ↦ polygonalCCNorm_unit_vertical_pos (hL i).1
  let α : ℝ := ∑ i : Fin m, (z₀ i)⁻¹ ^ 2
  have hα_pos : 0 < α := Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.mpr (hz₀_pos i)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let D₀ : ℝ := univMaxNonneg D₀ᵢ
  let C : ℝ := 16 * α * univMaxNonneg (fun i : Fin m ↦ Cᵢ i * (z₀ i) ^ 2)
  have hD₀_ge1 : 1 ≤ D₀ := (hD₀ᵢ_ge ⟨0, hm⟩).trans (apply_le_univMaxNonneg D₀ᵢ ⟨0, hm⟩)
  have hC_pos : 0 < C := mul_pos (mul_pos (by norm_num) hα_pos) (lt_of_lt_of_le
    (mul_pos (hCᵢ_pos ⟨0, hm⟩) (sq_pos_of_pos (hz₀_pos ⟨0, hm⟩)))
    (apply_le_univMaxNonneg (fun i : Fin m ↦ Cᵢ i * (z₀ i) ^ 2) ⟨0, hm⟩))
  refine ⟨C, D₀, hC_pos, hD₀_ge1, fun D hD n hn h hhD ↦ ?_⟩
  have hD_ge1 : 1 ≤ D := hD₀_ge1.trans hD; have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  obtain ⟨_, ⟨w, hw_sum, rfl⟩, hℓ_lt⟩ :=
    exists_lt_of_csInf_lt (cubeSet_nonempty hm L h) (lt_of_le_of_lt hhD (lt_add_one D))
  let zStar : Fin m → ℝ := fun i ↦ n * ((z₀ i)⁻¹ ^ 2 / α)
  have hzStar_sum : (∑ i : Fin m, zStar i) = n := by
    simp only [zStar, ← Finset.mul_sum, ← Finset.sum_div, α]; rw [div_self hα_pos.ne', mul_one]
  let g_prod := HigherRealHeisenberg.symmMul (HigherRealHeisenberg.central m n) h
  have hcomb_sum : (∑ i : Fin m, (zStar i + w i)) = g_prod.vert := by
    simp [g_prod, Finset.sum_add_distrib, hzStar_sum, hw_sum]
  refine (polygonalCCNormHigherCube_le_of_sum L g_prod hcomb_sum).trans ?_
  rw [univMaxNonneg_le_iff hm]; intro i
  have hDi : D₀ᵢ i ≤ D + 1 := (apply_le_univMaxNonneg D₀ᵢ i).trans (hD.trans (by linarith))
  have hni : Cᵢ i * (D + 1) ^ 4 ≤ zStar i := by
    have hD_pow : (D + 1) ^ 4 ≤ 16 * D ^ 4 := by
      calc (D + 1) ^ 4 ≤ (2 * D) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 * D ^ 4 := by ring
    have hC_i : α * (Cᵢ i * (z₀ i) ^ 2) * (16 * D ^ 4) ≤ n := by
      have h1 : 16 * α * (Cᵢ i * (z₀ i) ^ 2) ≤ C := mul_le_mul_of_nonneg_left
        (apply_le_univMaxNonneg (fun j : Fin m ↦ Cᵢ j * (z₀ j) ^ 2) i) (by positivity)
      exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hD_pos.le 4)).trans_eq' (by ring)).trans hn
    rw [show zStar i = n / (α * (z₀ i) ^ 2) by
        dsimp [zStar]; field_simp [hα_pos.ne', (hz₀_pos i).ne'],
      le_div_iff₀ (mul_pos hα_pos (sq_pos_of_pos (hz₀_pos i)))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pow (hCᵢ_pos i).le)
      (by positivity)).trans (by linarith only [hC_i])
  have hhi_le : polygonalCCNorm (L i) (h.horiz i 0, h.horiz i 1, w i) ≤ D + 1 :=
    (apply_le_univMaxNonneg (fun j : Fin m ↦
      polygonalCCNorm (L j) (h.horiz j 0, h.horiz j 1, w j)) i).trans hℓ_lt.le
  have hstep := hdead_i i (D + 1) hDi (zStar i) hni (h.horiz i 0, h.horiz i 1, w i) hhi_le
  have hprod_eq : (g_prod.horiz i 0, g_prod.horiz i 1, zStar i + w i) =
      symmMul (0, 0, zStar i) (h.horiz i 0, h.horiz i 1, w i) := by ext <;> simp [g_prod]
  have hzStar_norm : polygonalCCNorm (L i) (0, 0, zStar i) =
      polygonalCCNormHigherCube L (HigherRealHeisenberg.central m n) := by
    rw [polygonalCCNormHigherCube_central hm (fun j ↦ (hL j).1) n,
      polygonalCCNorm_vertical (hL i).1 (zStar i)]
    have habs : |zStar i| = (|n| / α) * (z₀ i)⁻¹ ^ 2 := by
      simp only [zStar, abs_mul, abs_div, abs_sq, abs_of_pos hα_pos]; ring
    rw [habs, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.mpr (hz₀_pos i)).le,
      mul_assoc, inv_mul_cancel₀ (hz₀_pos i).ne', mul_one]
  rw [hprod_eq]
  linarith [hstep, hzStar_norm, gauge_nonneg (s := L i) (horizProj (h.horiz i 0, h.horiz i 1, w i))]

/-- Canonical lattice homomorphism `TauCeti.HeisenbergGroup ℤ →* (ℝ × ℝ × ℝ, symmMul)`. -/
def intToSymmHeisenberg (g : TauCeti.HeisenbergGroup ℤ) : ℝ × ℝ × ℝ :=
  ((g.x : ℝ), (g.y : ℝ), (g.z : ℝ) - (g.x : ℝ) * (g.y : ℝ) / 2)

lemma intToSymmHeisenberg_def (g : TauCeti.HeisenbergGroup ℤ) :
    intToSymmHeisenberg g = ((g.x : ℝ), (g.y : ℝ), (g.z : ℝ) - (g.x : ℝ) * (g.y : ℝ) / 2) := rfl

@[simp, grind =] theorem intToSymmHeisenberg_one :
    intToSymmHeisenberg 1 = 0 := by ext <;> simp [intToSymmHeisenberg_def]

@[simp, grind =] theorem intToSymmHeisenberg_mul (a b : TauCeti.HeisenbergGroup ℤ) :
    intToSymmHeisenberg (a * b) = symmMul (intToSymmHeisenberg a) (intToSymmHeisenberg b) := by
  ext <;> simp [intToSymmHeisenberg_def]; ring

@[simp, grind =] theorem intToSymmHeisenberg_inv (a : TauCeti.HeisenbergGroup ℤ) :
    intToSymmHeisenberg a⁻¹ = symmInv (intToSymmHeisenberg a) := by
  ext <;> simp [intToSymmHeisenberg_def]; ring

@[simp, grind =] theorem intToSymmHeisenberg_zpow_central (n : ℤ) :
    intToSymmHeisenberg ((⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ n) = (0, 0, (n : ℝ)) := by
  have hzpow : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨0, 0, n⟩ := by
    induction n using Int.induction_on with
    | zero => ext <;> simp
    | succ k ih => rw [zpow_add, zpow_one, ih]; ext <;> simp
    | pred k ih => rw [zpow_sub, zpow_one, ih]; ext <;> simp; ring
  rw [hzpow]; ext <;> simp [intToSymmHeisenberg_def]

/-- Limiting symmetric convex polygon `ConvHull(±proj(S)) ⊆ ℝ²` of a generating family `P`. -/
def generatorPolygon {ι : Type*} (P : Group.Generators (TauCeti.HeisenbergGroup ℤ) ι) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range (fun i : ι ↦ horizProj (intToSymmHeisenberg (P.val i))) ∪
    Set.range (fun i : ι ↦ -horizProj (intToSymmHeisenberg (P.val i))))

lemma generatorPolygon_def {ι : Type*} (P : Group.Generators (TauCeti.HeisenbergGroup ℤ) ι) :
    generatorPolygon P =
      convexHull ℝ (Set.range (fun i : ι ↦ horizProj (intToSymmHeisenberg (P.val i))) ∪
        Set.range (fun i : ι ↦ -horizProj (intToSymmHeisenberg (P.val i)))) := rfl

/-- For any finite generating family `P` of `TauCeti.HeisenbergGroup ℤ`, `generatorPolygon P`
is a centrally symmetric convex polygon (`Convex.IsSymmetricConvexPolygon`). -/
theorem isSymmetricConvexPolygon_generatorPolygon {ι : Type*} [Finite ι]
    (P : Group.Generators (TauCeti.HeisenbergGroup ℤ) ι) :
    Convex.IsSymmetricConvexPolygon (generatorPolygon P) := by
  classical
  let G : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range (fun i : ι ↦ horizProj (intToSymmHeisenberg (P.val i))) ∪
      Set.range (fun i : ι ↦ -horizProj (intToSymmHeisenberg (P.val i)))
  let S := ((Set.finite_range fun i : ι ↦ horizProj (intToSymmHeisenberg (P.val i))).union
    (Set.finite_range fun i : ι ↦ -horizProj (intToSymmHeisenberg (P.val i)))).toFinset
  have hpoly : Convex.IsPolytope (generatorPolygon P) := ⟨S, by rw [generatorPolygon_def]; simp [S]⟩
  have hconv : Convex ℝ (generatorPolygon P) := convex_convexHull ℝ _
  have hneg : ∀ x ∈ generatorPolygon P, -x ∈ generatorPolygon P := fun x hx ↦ by
    rw [generatorPolygon_def] at hx ⊢; change x ∈ convexHull ℝ G at hx
    have hmap := LinearMap.image_convexHull
      (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) G
    have h_neg_set :
        ((-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) '' G) = G := by
      ext y; simp only [Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, G, Set.mem_union,
        Set.mem_range]
      exact ⟨by rintro ⟨z, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩; exacts [Or.inr ⟨i, rfl⟩, Or.inl ⟨i, by simp⟩],
        by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts
          [⟨-horizProj (intToSymmHeisenberg (P.val i)), Or.inr ⟨i, rfl⟩, by simp⟩,
           ⟨horizProj (intToSymmHeisenberg (P.val i)), Or.inl ⟨i, rfl⟩, rfl⟩]⟩
    change -x ∈ convexHull ℝ G; rw [← h_neg_set, ← hmap]; exact ⟨x, hx, rfl⟩
  have hmem_of_word : ∀ l : List (ι × Bool), l ≠ [] →
      (l.length : ℝ)⁻¹ • horizProj (intToSymmHeisenberg (P.wordProd l)) ∈ generatorPolygon P := by
    intro l hl; induction l with
    | nil => exact absurd rfl hl
    | cons ib ls ih =>
      rcases ib with ⟨i, b⟩
      have hstep : horizProj (intToSymmHeisenberg (cond b (P.val i) (P.val i)⁻¹)) ∈
          generatorPolygon P := by
        cases b <;> rw [generatorPolygon_def] <;> apply subset_convexHull ℝ _
        · exact Or.inr ⟨i, by simp⟩
        · exact Or.inl ⟨i, rfl⟩
      by_cases hls : ls = []
      · subst hls; simpa [Group.Generators.wordProd_cons] using hstep
      · have hlen_pos : (0 : ℝ) < ls.length :=
          Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hls)
        have hsum1 : (1 : ℝ) / ((ls.length : ℝ) + 1) + (ls.length : ℝ) / ((ls.length : ℝ) + 1) =
            1 := by rw [← add_div, add_comm 1 _, div_self (by positivity)]
        have hcomb := hconv hstep (ih hls)
          (div_nonneg zero_le_one (by positivity)) (div_nonneg hlen_pos.le (by positivity)) hsum1
        have heq : (((((i, b) :: ls).length : ℕ) : ℝ)⁻¹) •
            horizProj (intToSymmHeisenberg (P.wordProd ((i, b) :: ls))) =
            ((1 : ℝ) / ((ls.length : ℝ) + 1)) •
              horizProj (intToSymmHeisenberg (cond b (P.val i) (P.val i)⁻¹)) +
            ((ls.length : ℝ) / ((ls.length : ℝ) + 1)) •
              ((ls.length : ℝ)⁻¹ • horizProj (intToSymmHeisenberg (P.wordProd ls))) := by
          rw [Group.Generators.wordProd_cons, intToSymmHeisenberg_mul, horizProj_symmMul,
            smul_add, smul_smul, List.length_cons, Nat.cast_add, Nat.cast_one]
          congr 1; · rw [one_div]
          · field_simp [hlen_pos.ne']
        exact heq ▸ hcomb
  have haxis : ∀ (j : Fin 2) (g₀ : TauCeti.HeisenbergGroup ℤ),
      horizProj (intToSymmHeisenberg g₀) = EuclideanSpace.single j 1 →
      ∃ r > (0 : ℝ), EuclideanSpace.single j r ∈ generatorPolygon P := fun j g₀ hg₀ ↦ by
    obtain ⟨l, hl⟩ := P.wordProd_surjective g₀
    have hne : l ≠ [] := fun h ↦ by
      subst h; have h0 : horizProj (intToSymmHeisenberg g₀) j = 0 := by simp [← hl]
      simp [hg₀] at h0
    refine ⟨(l.length : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hne)),
      ?_⟩
    convert hmem_of_word l hne using 1; rw [hl, hg₀]; ext k; fin_cases k <;> simp
  obtain ⟨r₀, hr₀, hr₀_mem⟩ := haxis 0 ⟨1, 0, 0⟩
    (by ext j; fin_cases j <;> simp [intToSymmHeisenberg_def])
  obtain ⟨r₁, hr₁, hr₁_mem⟩ := haxis 1 ⟨0, 1, 0⟩
    (by ext j; fin_cases j <;> simp [intToSymmHeisenberg_def])
  have haxis_mem : ∀ (j : Fin 2) (r : ℝ), 0 < r → EuclideanSpace.single j r ∈ generatorPolygon P →
      ∀ c : ℝ, |c| ≤ r / 2 →
      (c / r) • EuclideanSpace.single j r ∈ (1 / 2 : ℝ) • generatorPolygon P :=
    fun j r hr hr_mem c hc ↦ by
      have ht : |c / r| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
      have hcomb := hconv hr_mem (hneg _ hr_mem)
        (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 / 2 + c / r)
        (by linarith [(abs_le.mp ht).2] : 0 ≤ 1 / 2 - c / r) (by ring)
      have hhalf : (1 / 2 + c / r) • EuclideanSpace.single j r +
          (1 / 2 - c / r) • (-EuclideanSpace.single j r) =
          (2 : ℝ) • ((c / r) • EuclideanSpace.single j r) := by
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [hhalf] at hcomb; exact ⟨_, hcomb, by simp [smul_smul]⟩
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (generatorPolygon P) := by
    let δ := min r₀ r₁ / 2; rw [mem_interior]
    refine ⟨ball 0 δ, fun x hx ↦ ?_, isOpen_ball, mem_ball_self (by positivity)⟩
    rw [mem_ball_zero_iff] at hx
    have hx0_le : |x 0| ≤ r₀ / 2 := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans
      (hx.le.trans (by dsimp [δ]; linarith [min_le_left r₀ r₁]))
    have hx1_le : |x 1| ≤ r₁ / 2 := (Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans
      (hx.le.trans (by dsimp [δ]; linarith [min_le_right r₀ r₁]))
    rcases haxis_mem 0 r₀ hr₀ hr₀_mem (x 0) hx0_le with ⟨y₀, hy₀, hdy₀⟩
    rcases haxis_mem 1 r₁ hr₁ hr₁_mem (x 1) hx1_le with ⟨y₁, hy₁, hdy₁⟩
    have hxeq : (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₁ = x := by
      change (1 / 2 : ℝ) • y₀ = _ at hdy₀; change (1 / 2 : ℝ) • y₁ = _ at hdy₁; rw [hdy₀, hdy₁]
      ext j; fin_cases j <;> simp [div_mul_cancel₀ _ hr₀.ne', div_mul_cancel₀ _ hr₁.ne']
    exact hxeq ▸ hconv hy₀ hy₁ (by positivity) (by positivity) (by norm_num)
  exact ⟨⟨hconv, hpoly.isCompact.isClosed, hpoly.isBounded, h0_int, hneg⟩, hpoly⟩

/-- **Krat–Tashiro rough isometry theorem (`sec3_Heis.tex` §3.5)**. -/
def HasKratTashiroRoughIsometry : Prop :=
  ∀ (ι : Type) [Finite ι] (P : Group.Generators (TauCeti.HeisenbergGroup ℤ) ι),
    let L := generatorPolygon P; let hL := (isSymmetricConvexPolygon_generatorPolygon P).1
    ∃ K : ℝ, 0 < K ∧
      (∀ g : TauCeti.HeisenbergGroup ℤ,
        |(P.wordLength g : ℝ) - polygonalCCNorm L (intToSymmHeisenberg g)| ≤ K) ∧
      @Metric.IsQuasiIsometry (TauCeti.HeisenbergGroup ℤ) (WithPolygonalCCMetric L hL)
        P.normedGroup.toPseudoMetricSpace inferInstance 1 K
        (fun g ↦ toPolygonalCC L hL (intToSymmHeisenberg g))

/-- **Higher-rank Krat–Tashiro rough isometry theorem (`sec3_Heis.tex` §3.5)**. -/
def HasHigherKratTashiroRoughIsometry (m : ℕ)
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (wordLen : HigherRealHeisenberg m → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ g : HigherRealHeisenberg m, |wordLen g - polygonalCCNormHigherCube L g| ≤ K

lemma hasKratTashiroRoughIsometry_def :
    HasKratTashiroRoughIsometry =
      (∀ (ι : Type) [Finite ι] (P : Group.Generators (TauCeti.HeisenbergGroup ℤ) ι),
        let L := generatorPolygon P; let hL := (isSymmetricConvexPolygon_generatorPolygon P).1
        ∃ K : ℝ, 0 < K ∧
          (∀ g : TauCeti.HeisenbergGroup ℤ,
            |(P.wordLength g : ℝ) - polygonalCCNorm L (intToSymmHeisenberg g)| ≤ K) ∧
          @Metric.IsQuasiIsometry (TauCeti.HeisenbergGroup ℤ) (WithPolygonalCCMetric L hL)
            P.normedGroup.toPseudoMetricSpace inferInstance 1 K
            (fun g ↦ toPolygonalCC L hL (intToSymmHeisenberg g))) := rfl

lemma hasHigherKratTashiroRoughIsometry_def (m : ℕ)
    (L : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (wordLen : HigherRealHeisenberg m → ℝ) :
    HasHigherKratTashiroRoughIsometry m L wordLen =
      (∃ K : ℝ, 0 < K ∧
        ∀ g : HigherRealHeisenberg m, |wordLen g - polygonalCCNormHigherCube L g| ≤ K) := rfl

end Heisenberg

end
