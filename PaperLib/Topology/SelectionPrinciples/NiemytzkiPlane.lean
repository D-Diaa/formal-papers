module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.NotNormal
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The Niemytzki Plane

The Niemytzki plane (also known as the Moore plane or tangent disk plane) is the closed upper
half-plane $\{(x, y) \in \mathbb{R}^2 : y \ge 0\}$ equipped with the topology in which open
Euclidean balls contained in the open upper half-plane form a neighborhood basis at interior
points, while open tangent disks together with their tangency point on the real axis form a
neighborhood basis at boundary points.

## Main declarations

- `Topology.NiemytzkiPlane`, `Topology.NiemytzkiPlane.boundaryPt`, `Topology.NiemytzkiPlane.axis`,
  `Topology.NiemytzkiPlane.openUpper`, `Topology.NiemytzkiPlane.upperBall`,
  `Topology.NiemytzkiPlane.tangentDisk`: carrier, boundary axis, open upper half-plane, and basic
  open neighborhoods (with `_def` and `@[simp, grind =] mem_*` APIs).
- `Topology.instTopologicalSpaceNiemytzkiPlane`, `Topology.isOpen_niemytzkiPlane_iff`,
  `Topology.isOpen_upperBall`, `Topology.isOpen_tangentDisk`: the Niemytzki topology and openness
  of its basic sets.
- `Topology.isClosed_closedUpperBall`, `Topology.isClosed_closedTangentDisk`,
  `Topology.t2Space_niemytzkiPlane`, `Topology.regularSpace_niemytzkiPlane`: closed neighborhoods,
  Hausdorffness, and regularity.
- `Topology.separableSpace_niemytzkiPlane`, `Topology.isClosed_axis`,
  `Topology.discreteTopology_axis`, `Topology.isOpen_openUpper`, `Topology.dense_openUpper`,
  `Topology.axis_union_openUpper`, `Topology.disjoint_axis_openUpper`: separability and the
  decomposition into the closed discrete boundary axis and dense open upper half-plane.
- `Topology.openUpperHomeomorph`, `Topology.secondCountableTopology_openUpper`,
  `Topology.sigmaCompactSpace_openUpper`: homeomorphism between `NiemytzkiPlane.openUpper` and the
  Euclidean open upper half-plane, yielding second-countability and $\sigma$-compactness.
- `Topology.card_axis_eq_continuum`, `Topology.not_normalSpace_niemytzkiPlane`: continuum
  cardinality of the boundary axis and failure of normality via Jones's lemma.
-/

@[expose] public section

open Filter Function Set TopologicalSpace

namespace Topology

section CarrierAndSets

/-- The underlying set of the Niemytzki (Moore) plane: the closed upper half-plane
$\{(x, y) \in \mathbb{R}^2 : y \ge 0\}$. -/
def NiemytzkiPlane : Type := {p : ℝ × ℝ // 0 ≤ p.2}

namespace NiemytzkiPlane

/-- Construct a point of the Niemytzki plane from coordinates `(x, y)` with `0 ≤ y`. -/
def mk (p : ℝ × ℝ) (hp : 0 ≤ p.2) : NiemytzkiPlane := ⟨p, hp⟩

lemma mk_def (p : ℝ × ℝ) (hp : 0 ≤ p.2) : mk p hp = ⟨p, hp⟩ := rfl

@[simp, grind =] lemma mk_val (p : ℝ × ℝ) (hp : 0 ≤ p.2) : (mk p hp).1 = p := rfl

/-- The boundary point `(x, 0)` on the real axis of the Niemytzki plane. -/
def boundaryPt (x : ℝ) : NiemytzkiPlane := ⟨(x, 0), le_rfl⟩

lemma boundaryPt_def (x : ℝ) : boundaryPt x = ⟨(x, 0), le_rfl⟩ := rfl

@[simp, grind =] lemma boundaryPt_fst (x : ℝ) : (boundaryPt x).1.1 = x := rfl

@[simp, grind =] lemma boundaryPt_snd (x : ℝ) : (boundaryPt x).1.2 = 0 := rfl

@[simp, grind =] lemma boundaryPt_inj {x y : ℝ} : boundaryPt x = boundaryPt y ↔ x = y := by
  constructor
  · intro h
    exact congr_arg (fun p : NiemytzkiPlane ↦ p.1.1) h
  · rintro rfl; rfl

/-- The embedding `x ↦ boundaryPt x` is injective. -/
theorem boundaryPt_injective : Injective boundaryPt := fun _ _ ↦ boundaryPt_inj.mp

/-- Every point of `NiemytzkiPlane` with second coordinate `0` is `boundaryPt p.1.1`. -/
theorem eq_boundaryPt_of_snd_eq_zero {p : NiemytzkiPlane} (hp : p.1.2 = 0) :
    p = boundaryPt p.1.1 := by
  apply Subtype.ext
  ext
  · rfl
  · exact hp

/-- Every point of `NiemytzkiPlane` has either positive second coordinate or lies on the axis. -/
theorem pos_snd_or_eq_boundaryPt (p : NiemytzkiPlane) :
    0 < p.1.2 ∨ p = boundaryPt p.1.1 := by
  rcases lt_or_eq_of_le p.2 with h | h
  · exact Or.inl h
  · exact Or.inr (eq_boundaryPt_of_snd_eq_zero h.symm)

/-- The real axis $\{(x, 0) : x \in \mathbb{R}\}$ inside the Niemytzki plane. -/
def axis : Set NiemytzkiPlane := {p | p.1.2 = 0}

lemma axis_def : axis = {p : NiemytzkiPlane | p.1.2 = 0} := by rfl

@[simp, grind =] theorem mem_axis {p : NiemytzkiPlane} : p ∈ axis ↔ p.1.2 = 0 := Iff.rfl

/-- Every boundary point `boundaryPt x` belongs to `axis`. -/
theorem boundaryPt_mem_axis (x : ℝ) : boundaryPt x ∈ axis := by simp

/-- `axis` is the range of `boundaryPt`. -/
theorem range_boundaryPt : Set.range boundaryPt = axis := by
  ext p
  simp only [Set.mem_range, mem_axis]
  exact ⟨by rintro ⟨x, rfl⟩; rfl, fun hp ↦ ⟨p.1.1, (eq_boundaryPt_of_snd_eq_zero hp).symm⟩⟩

/-- The open upper half-plane $\{(x, y) \in \mathbb{R}^2 : y > 0\}$ inside the Niemytzki plane. -/
def openUpper : Set NiemytzkiPlane := {p | 0 < p.1.2}

lemma openUpper_def : openUpper = {p : NiemytzkiPlane | 0 < p.1.2} := by rfl

@[simp, grind =] theorem mem_openUpper {p : NiemytzkiPlane} : p ∈ openUpper ↔ 0 < p.1.2 := Iff.rfl

/-- The open Euclidean ball of radius `r` around `p` intersected with the open upper half-plane. -/
def upperBall (p : NiemytzkiPlane) (r : ℝ) : Set NiemytzkiPlane :=
  {q | 0 < q.1.2 ∧ (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 < r ^ 2}

lemma upperBall_def (p : NiemytzkiPlane) (r : ℝ) :
    upperBall p r = {q | 0 < q.1.2 ∧ (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 < r ^ 2} := by rfl

@[simp, grind =] theorem mem_upperBall {p q : NiemytzkiPlane} {r : ℝ} :
    q ∈ upperBall p r ↔ 0 < q.1.2 ∧ (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 < r ^ 2 := Iff.rfl

/-- The open tangent disk of radius `r` tangent to the real axis at `(x, 0)`, together with the
tangency point `boundaryPt x`. -/
def tangentDisk (x r : ℝ) : Set NiemytzkiPlane :=
  {p | p = boundaryPt x ∨ (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 < r ^ 2}

lemma tangentDisk_def (x r : ℝ) :
    tangentDisk x r = {p | p = boundaryPt x ∨ (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 < r ^ 2} := by rfl

@[simp, grind =] theorem mem_tangentDisk {p : NiemytzkiPlane} {x r : ℝ} :
    p ∈ tangentDisk x r ↔ p = boundaryPt x ∨ (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 < r ^ 2 := Iff.rfl

/-- The closed Euclidean ball of radius `r` around `p` inside the closed upper half-plane. -/
def closedUpperBall (p : NiemytzkiPlane) (r : ℝ) : Set NiemytzkiPlane :=
  {q | (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 ≤ r ^ 2}

lemma closedUpperBall_def (p : NiemytzkiPlane) (r : ℝ) :
    closedUpperBall p r = {q | (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 ≤ r ^ 2} := by rfl

@[simp, grind =] theorem mem_closedUpperBall {p q : NiemytzkiPlane} {r : ℝ} :
    q ∈ closedUpperBall p r ↔ (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 ≤ r ^ 2 := Iff.rfl

/-- The closed tangent disk of radius `r` tangent to the real axis at `(x, 0)`. -/
def closedTangentDisk (x r : ℝ) : Set NiemytzkiPlane :=
  {p | (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 ≤ r ^ 2}

lemma closedTangentDisk_def (x r : ℝ) :
    closedTangentDisk x r = {p | (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 ≤ r ^ 2} := by rfl

@[simp, grind =] theorem mem_closedTangentDisk {p : NiemytzkiPlane} {x r : ℝ} :
    p ∈ closedTangentDisk x r ↔ (p.1.1 - x) ^ 2 + (p.1.2 - r) ^ 2 ≤ r ^ 2 := Iff.rfl

/-- An interior point `p` with `0 < p.1.2` belongs to `upperBall p r` for every `r > 0`. -/
theorem mem_upperBall_self {p : NiemytzkiPlane} {r : ℝ} (hp : 0 < p.1.2) (hr : 0 < r) :
    p ∈ upperBall p r := by
  simp only [mem_upperBall, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  exact ⟨hp, sq_pos_of_pos hr⟩

/-- The boundary point `boundaryPt x` always belongs to `tangentDisk x r`. -/
theorem boundaryPt_mem_tangentDisk (x r : ℝ) : boundaryPt x ∈ tangentDisk x r :=
  mem_tangentDisk.mpr (Or.inl rfl)

/-- `upperBall p` is monotone in the radius on nonnegative radii. -/
theorem upperBall_mono {p : NiemytzkiPlane} {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    upperBall p s ⊆ upperBall p r := fun _ hq ↦ by
  rw [mem_upperBall] at hq ⊢
  exact ⟨hq.1, hq.2.trans_le (sq_le_sq₀ hs (hs.trans hsr) |>.mpr hsr)⟩

/-- `tangentDisk x` is monotone in the radius for `0 < s ≤ r`. -/
theorem tangentDisk_mono {x s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    tangentDisk x s ⊆ tangentDisk x r := fun q hq ↦ by
  rw [mem_tangentDisk] at hq ⊢
  rcases hq with rfl | hdist
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hq2 : 0 ≤ q.1.2 := q.2
    have hq2_pos : 0 < q.1.2 := by nlinarith [sq_nonneg (q.1.1 - x)]
    nlinarith

/-- Every point of `tangentDisk x r` other than `boundaryPt x` lies in `openUpper` when `0 < r`. -/
theorem pos_snd_of_mem_tangentDisk_ne {p : NiemytzkiPlane} {x r : ℝ} (hr : 0 < r)
    (hp : p ∈ tangentDisk x r) (hne : p ≠ boundaryPt x) : 0 < p.1.2 := by
  rw [mem_tangentDisk] at hp
  rcases hp with rfl | hq
  · exact (hne rfl).elim
  · have h0 : 0 ≤ p.1.2 := p.2
    have hsq : 0 ≤ (p.1.1 - x) ^ 2 := sq_nonneg _
    nlinarith

/-- The only boundary point in `tangentDisk x r` is `boundaryPt x`. -/
theorem tangentDisk_inter_axis (x r : ℝ) :
    tangentDisk x r ∩ axis = {boundaryPt x} := by
  ext p
  simp only [Set.mem_inter_iff, mem_tangentDisk, mem_axis, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | hq, hp0⟩
    · rfl
    · exfalso
      rw [hp0] at hq
      have hsq : 0 ≤ (p.1.1 - x) ^ 2 := sq_nonneg _
      nlinarith
  · rintro rfl
    exact ⟨Or.inl rfl, rfl⟩

/-- `axis` and `openUpper` cover the whole Niemytzki plane. -/
theorem axis_union_openUpper : axis ∪ openUpper = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_axis, mem_openUpper, Set.mem_univ, iff_true]
  rcases eq_or_lt_of_le p.2 with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

/-- `axis` and `openUpper` are disjoint. -/
theorem disjoint_axis_openUpper : Disjoint axis openUpper :=
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ ne_of_gt (mem_openUpper.mp hp2) (mem_axis.mp hp1)

end NiemytzkiPlane

end CarrierAndSets

section TopologyInstance

open NiemytzkiPlane

private lemma exists_upperBall_subset_of_sq_lt {c p : ℝ × ℝ} {r : ℝ}
    (hp2 : 0 < p.2) (hdist : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < r ^ 2) :
    ∃ δ > 0, ∀ q : NiemytzkiPlane, q ∈ upperBall (NiemytzkiPlane.mk p hp2.le) δ →
      (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 < r ^ 2 := by
  set D : ℝ := r ^ 2 - ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) with hD_def
  have hD : 0 < D := sub_pos.mpr hdist
  set M : ℝ := |p.1 - c.1| + |p.2 - c.2| + 1 with hM_def
  have hM : 0 < M := by positivity
  set δ : ℝ := min 1 (D / (4 * M)) with hδ_def
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hD (by positivity))
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [mem_upperBall, mk_val] at hq
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ D / (4 * M) := min_le_right _ _
  have h4M : 4 * M * δ ≤ D := (le_div_iff₀' (by positivity : 0 < 4 * M)).mp hδ2
  have hdx : |q.1.1 - p.1| ≤ δ := by
    have h1 : (q.1.1 - p.1) ^ 2 ≤ δ ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.2 - p.2)]
    rw [← sq_abs (q.1.1 - p.1)] at h1
    exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mp h1
  have hdy : |q.1.2 - p.2| ≤ δ := by
    have h1 : (q.1.2 - p.2) ^ 2 ≤ δ ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.1 - p.1)]
    rw [← sq_abs (q.1.2 - p.2)] at h1
    exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mp h1
  have h1 : (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 - ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) =
      (q.1.1 - p.1) ^ 2 + (q.1.2 - p.2) ^ 2 +
        2 * (q.1.1 - p.1) * (p.1 - c.1) + 2 * (q.1.2 - p.2) * (p.2 - c.2) := by ring
  have hterm1 : (q.1.1 - p.1) * (p.1 - c.1) ≤ δ * |p.1 - c.1| := by
    calc (q.1.1 - p.1) * (p.1 - c.1)
        ≤ |(q.1.1 - p.1) * (p.1 - c.1)| := le_abs_self _
      _ = |q.1.1 - p.1| * |p.1 - c.1| := abs_mul _ _
      _ ≤ δ * |p.1 - c.1| := mul_le_mul_of_nonneg_right hdx (abs_nonneg _)
  have hterm2 : (q.1.2 - p.2) * (p.2 - c.2) ≤ δ * |p.2 - c.2| := by
    calc (q.1.2 - p.2) * (p.2 - c.2)
        ≤ |(q.1.2 - p.2) * (p.2 - c.2)| := le_abs_self _
      _ = |q.1.2 - p.2| * |p.2 - c.2| := abs_mul _ _
      _ ≤ δ * |p.2 - c.2| := mul_le_mul_of_nonneg_right hdy (abs_nonneg _)
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  nlinarith [hq.2]

/-- The Niemytzki plane topology on `NiemytzkiPlane`: a set `U` is open iff every interior point
`p ∈ U` (`p.1.2 > 0`) admits an `upperBall p r ⊆ U` with `r > 0`, and every boundary point
`boundaryPt x ∈ U` admits a `tangentDisk x r ⊆ U` with `r > 0`. -/
instance instTopologicalSpaceNiemytzkiPlane : TopologicalSpace NiemytzkiPlane where
  IsOpen U :=
    (∀ p ∈ U, 0 < p.1.2 → ∃ r > 0, upperBall p r ⊆ U) ∧
      (∀ x : ℝ, boundaryPt x ∈ U → ∃ r > 0, tangentDisk x r ⊆ U)
  isOpen_univ := ⟨fun _ _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun p hp hp2 ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨r₁, hr₁, hsub₁⟩ := hU.1 p hp.1 hp2
      obtain ⟨r₂, hr₂, hsub₂⟩ := hV.1 p hp.2 hp2
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, Set.subset_inter ?_ ?_⟩
      · exact (upperBall_mono (lt_min hr₁ hr₂).le (min_le_left _ _)).trans hsub₁
      · exact (upperBall_mono (lt_min hr₁ hr₂).le (min_le_right _ _)).trans hsub₂
    · obtain ⟨r₁, hr₁, hsub₁⟩ := hU.2 x hx.1
      obtain ⟨r₂, hr₂, hsub₂⟩ := hV.2 x hx.2
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, Set.subset_inter ?_ ?_⟩
      · exact (tangentDisk_mono (lt_min hr₁ hr₂) (min_le_left _ _)).trans hsub₁
      · exact (tangentDisk_mono (lt_min hr₁ hr₂) (min_le_right _ _)).trans hsub₂
  isOpen_sUnion S hS := by
    refine ⟨fun p hp hp2 ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨U, hUS, hpU⟩ := Set.mem_sUnion.mp hp
      obtain ⟨r, hr, hsub⟩ := (hS U hUS).1 p hpU hp2
      exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hUS)⟩
    · obtain ⟨U, hUS, hxU⟩ := Set.mem_sUnion.mp hx
      obtain ⟨r, hr, hsub⟩ := (hS U hUS).2 x hxU
      exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hUS)⟩

/-- Characterization of open sets in the Niemytzki plane. -/
@[grind =] theorem isOpen_niemytzkiPlane_iff {U : Set NiemytzkiPlane} :
    IsOpen U ↔
      (∀ p ∈ U, 0 < p.1.2 → ∃ r > 0, upperBall p r ⊆ U) ∧
        (∀ x : ℝ, boundaryPt x ∈ U → ∃ r > 0, tangentDisk x r ⊆ U) := Iff.rfl

/-- Every `upperBall p r` is open in the Niemytzki plane. -/
theorem isOpen_upperBall (p : NiemytzkiPlane) (r : ℝ) : IsOpen (upperBall p r) := by
  rw [isOpen_niemytzkiPlane_iff]
  refine ⟨fun q hq hq2 ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_upperBall] at hq
    obtain ⟨δ, hδ, hsub⟩ := exists_upperBall_subset_of_sq_lt hq2 hq.2
    exact ⟨δ, hδ, fun z hz ↦ mem_upperBall.mpr ⟨(mem_upperBall.mp hz).1, hsub z hz⟩⟩
  · rw [mem_upperBall] at hx
    exact absurd hx.1 (lt_irrefl 0)

/-- Every `tangentDisk x r` with `r > 0` is open in the Niemytzki plane. -/
theorem isOpen_tangentDisk (x : ℝ) {r : ℝ} (hr : 0 < r) : IsOpen (tangentDisk x r) := by
  rw [isOpen_niemytzkiPlane_iff]
  refine ⟨fun q hq hq2 ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_tangentDisk] at hq
    rcases hq with rfl | hdist
    · exact absurd hq2 (lt_irrefl 0)
    · obtain ⟨δ, hδ, hsub⟩ := exists_upperBall_subset_of_sq_lt (c := (x, r)) hq2 hdist
      exact ⟨δ, hδ, fun z hz ↦ mem_tangentDisk.mpr (Or.inr (hsub z hz))⟩
  · have hyx : y = x := by
      have hmem : boundaryPt y ∈ tangentDisk x r ∩ axis := ⟨hy, boundaryPt_mem_axis y⟩
      rw [tangentDisk_inter_axis x r, Set.mem_singleton_iff, boundaryPt_inj] at hmem
      exact hmem
    subst hyx
    exact ⟨r, hr, Subset.rfl⟩

end TopologyInstance

section SeparationProperties

open NiemytzkiPlane

/-- Two closed tangent disks centered at distinct boundary points `x ≠ y` are disjoint whenever
`4 * r * s < (y - x)^2` (for `r, s > 0`). -/
theorem disjoint_closedTangentDisk_of_four_mul_lt {x y r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hxy : 4 * r * s < (y - x) ^ 2) :
    Disjoint (closedTangentDisk x r) (closedTangentDisk y s) := by
  refine Set.disjoint_left.mpr fun p hpx hpy ↦ ?_
  rw [mem_closedTangentDisk] at hpx hpy
  have hp2 : 0 ≤ p.1.2 := p.2
  have h1 : (p.1.1 - x) ^ 2 + p.1.2 ^ 2 ≤ 2 * r * p.1.2 := by nlinarith
  have h2 : (p.1.1 - y) ^ 2 + p.1.2 ^ 2 ≤ 2 * s * p.1.2 := by nlinarith
  have hcomb : s * (p.1.1 - x) ^ 2 + r * (p.1.1 - y) ^ 2 + (r + s) * p.1.2 ^ 2 ≤
      4 * r * s * p.1.2 := by nlinarith
  have hquad : (r + s) * (s * (p.1.1 - x) ^ 2 + r * (p.1.1 - y) ^ 2) =
      r * s * (y - x) ^ 2 + (s * (p.1.1 - x) + r * (p.1.1 - y)) ^ 2 := by ring
  have hge : r * s * (y - x) ^ 2 ≤
      (r + s) * (s * (p.1.1 - x) ^ 2 + r * (p.1.1 - y) ^ 2) := by
    nlinarith [sq_nonneg (s * (p.1.1 - x) + r * (p.1.1 - y))]
  have hcomb2 : r * s * (y - x) ^ 2 + ((r + s) * p.1.2 - 2 * r * s) ^ 2 ≤ 4 * r ^ 2 * s ^ 2 := by
    nlinarith
  have hrs : 0 < r * s := mul_pos hr hs
  nlinarith [sq_nonneg ((r + s) * p.1.2 - 2 * r * s)]

/-- Every open tangent disk is contained in the corresponding closed tangent disk. -/
theorem tangentDisk_subset_closedTangentDisk (x r : ℝ) :
    tangentDisk x r ⊆ closedTangentDisk x r := fun p hp ↦ by
  rw [mem_tangentDisk] at hp
  rw [mem_closedTangentDisk]
  rcases hp with rfl | hdist
  · simp
  · exact hdist.le

/-- Two open tangent disks centered at distinct boundary points `x ≠ y` are disjoint whenever
`4 * r * s < (y - x)^2` (for `r, s > 0`). -/
theorem disjoint_tangentDisk_of_four_mul_lt {x y r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hxy : 4 * r * s < (y - x) ^ 2) :
    Disjoint (tangentDisk x r) (tangentDisk y s) :=
  (disjoint_closedTangentDisk_of_four_mul_lt hr hs hxy).mono
    (tangentDisk_subset_closedTangentDisk x r) (tangentDisk_subset_closedTangentDisk y s)

/-- Any point outside a Euclidean closed ball centered at `c` admits a small `upperBall` disjoint
from that closed ball. -/
private lemma exists_upperBall_disjoint_closedBall {c p : ℝ × ℝ} {r : ℝ}
    (hp2 : 0 < p.2) (hgt : r ^ 2 < (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) :
    ∃ δ > 0, ∀ q : NiemytzkiPlane, q ∈ upperBall (NiemytzkiPlane.mk p hp2.le) δ →
      r ^ 2 < (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 := by
  set D : ℝ := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - r ^ 2 with hD_def
  have hD : 0 < D := sub_pos.mpr hgt
  set M : ℝ := |p.1 - c.1| + |p.2 - c.2| + 1 with hM_def
  have hM : 0 < M := by positivity
  set δ : ℝ := min 1 (D / (4 * M)) with hδ_def
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hD (by positivity))
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [mem_upperBall, mk_val] at hq
  have hδ2 : δ ≤ D / (4 * M) := min_le_right _ _
  have h4M : 4 * M * δ ≤ D := (le_div_iff₀' (by positivity : 0 < 4 * M)).mp hδ2
  have hdx : |q.1.1 - p.1| ≤ δ := by
    have h1 : (q.1.1 - p.1) ^ 2 ≤ δ ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.2 - p.2)]
    rw [← sq_abs (q.1.1 - p.1)] at h1
    exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mp h1
  have hdy : |q.1.2 - p.2| ≤ δ := by
    have h1 : (q.1.2 - p.2) ^ 2 ≤ δ ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.1 - p.1)]
    rw [← sq_abs (q.1.2 - p.2)] at h1
    exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mp h1
  have hdiff : ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) - ((q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2) =
      -((q.1.1 - p.1) ^ 2 + (q.1.2 - p.2) ^ 2) -
        2 * (q.1.1 - p.1) * (p.1 - c.1) - 2 * (q.1.2 - p.2) * (p.2 - c.2) := by ring
  have hterm1 : -((q.1.1 - p.1) * (p.1 - c.1)) ≤ δ * |p.1 - c.1| := by
    calc -((q.1.1 - p.1) * (p.1 - c.1))
        ≤ |(q.1.1 - p.1) * (p.1 - c.1)| := neg_le_abs _
      _ = |q.1.1 - p.1| * |p.1 - c.1| := abs_mul _ _
      _ ≤ δ * |p.1 - c.1| := mul_le_mul_of_nonneg_right hdx (abs_nonneg _)
  have hterm2 : -((q.1.2 - p.2) * (p.2 - c.2)) ≤ δ * |p.2 - c.2| := by
    calc -((q.1.2 - p.2) * (p.2 - c.2))
        ≤ |(q.1.2 - p.2) * (p.2 - c.2)| := neg_le_abs _
      _ = |q.1.2 - p.2| * |p.2 - c.2| := abs_mul _ _
      _ ≤ δ * |p.2 - c.2| := mul_le_mul_of_nonneg_right hdy (abs_nonneg _)
  nlinarith [hq.2, sq_nonneg (q.1.1 - p.1), sq_nonneg (q.1.2 - p.2)]

/-- A closed tangent disk `closedTangentDisk x r` (with `r > 0`) is closed in `NiemytzkiPlane`. -/
theorem isClosed_closedTangentDisk (x : ℝ) {r : ℝ} (hr : 0 < r) :
    IsClosed (closedTangentDisk x r) := by
  rw [← isOpen_compl_iff, isOpen_niemytzkiPlane_iff]
  refine ⟨fun q hq hq2 ↦ ?_, fun y hy ↦ ?_⟩
  · have hgt : r ^ 2 < (q.1.1 - x) ^ 2 + (q.1.2 - r) ^ 2 :=
      lt_of_not_ge (by simpa [mem_closedTangentDisk] using hq)
    obtain ⟨δ, hδ, hsub⟩ := exists_upperBall_disjoint_closedBall (c := (x, r)) hq2 hgt
    exact ⟨δ, hδ, fun z hz hmem ↦ (hsub z hz).not_ge (mem_closedTangentDisk.mp hmem)⟩
  · have hyx : y ≠ x := by
      rintro rfl
      apply hy
      simp [mem_closedTangentDisk]
    set s : ℝ := (y - x) ^ 2 / (8 * r) with hs_def
    have hs : 0 < s := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hyx)) (by positivity)
    have h4rs : 4 * r * s < (y - x) ^ 2 := by
      have hmul : 4 * r * s = (y - x) ^ 2 / 2 := by rw [hs_def]; field_simp; ring
      rw [hmul]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hyx)]
    exact ⟨s, hs, Set.subset_compl_iff_disjoint_left.mpr
      ((disjoint_closedTangentDisk_of_four_mul_lt hr hs h4rs).mono_right
        (tangentDisk_subset_closedTangentDisk y s))⟩

/-- A closed Euclidean ball `closedUpperBall p r` strictly above the real axis (`0 < r < p.1.2`) is
closed in `NiemytzkiPlane`. -/
theorem isClosed_closedUpperBall {p : NiemytzkiPlane} {r : ℝ} (hr : 0 < r) (hrp : r < p.1.2) :
    IsClosed (closedUpperBall p r) := by
  rw [← isOpen_compl_iff, isOpen_niemytzkiPlane_iff]
  refine ⟨fun q hq hq2 ↦ ?_, fun x _ ↦ ?_⟩
  · have hgt : r ^ 2 < (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 :=
      lt_of_not_ge (by simpa [mem_closedUpperBall] using hq)
    obtain ⟨δ, hδ, hsub⟩ := exists_upperBall_disjoint_closedBall (c := p.1) hq2 hgt
    exact ⟨δ, hδ, fun z hz hmem ↦ (hsub z hz).not_ge (mem_closedUpperBall.mp hmem)⟩
  · set s : ℝ := (p.1.2 - r) / 4 with hs_def
    have hs : 0 < s := by linarith
    refine ⟨s, hs, fun z hz hmem ↦ ?_⟩
    rw [mem_closedUpperBall] at hmem
    rw [mem_tangentDisk] at hz
    have hz2 : z.1.2 ≤ 2 * s := by
      rcases hz with rfl | hzd
      · simp only [boundaryPt_snd]; linarith
      · nlinarith [sq_nonneg (z.1.1 - x)]
    have hdiff : r < p.1.2 - z.1.2 := by linarith
    nlinarith [sq_nonneg (z.1.1 - p.1.1)]

/-- `closedUpperBall p s ⊆ upperBall p r` whenever `0 ≤ s < r` and `s < p.1.2`. -/
theorem closedUpperBall_subset_upperBall {p : NiemytzkiPlane} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hsp : s < p.1.2) :
    closedUpperBall p s ⊆ upperBall p r := fun q hq ↦ by
  rw [mem_closedUpperBall] at hq
  rw [mem_upperBall]
  have hq2 : 0 < q.1.2 := by nlinarith [sq_nonneg (q.1.1 - p.1.1)]
  exact ⟨hq2, lt_of_le_of_lt hq (sq_lt_sq₀ hs (hs.trans hsr.le) |>.mpr hsr)⟩

/-- `closedTangentDisk x s ⊆ tangentDisk x r` whenever `s < r`. -/
theorem closedTangentDisk_subset_tangentDisk {x s r : ℝ} (hsr : s < r) :
    closedTangentDisk x s ⊆ tangentDisk x r := fun q hq ↦ by
  rw [mem_closedTangentDisk] at hq
  rw [mem_tangentDisk]
  rcases eq_or_lt_of_le q.2 with h0 | hpos
  · have hq1 : q.1.1 = x := by
      have hle : (q.1.1 - x) ^ 2 ≤ 0 := by rw [← h0] at hq; nlinarith
      have heq : q.1.1 - x = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      linarith
    refine Or.inl ?_
    apply Subtype.ext
    ext
    · exact hq1
    · exact h0.symm
  · exact Or.inr (by nlinarith)

/-- The Niemytzki plane is Hausdorff (`T2Space`). -/
instance t2Space_niemytzkiPlane : T2Space NiemytzkiPlane := ⟨fun p q hpq ↦ by
  rcases pos_snd_or_eq_boundaryPt p with hp2 | hp0 <;>
    rcases pos_snd_or_eq_boundaryPt q with hq2 | hq0
  · set r : ℝ := (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) / 4 with hr_def
    have hr : 0 < r := by
      have hne : p.1.1 ≠ q.1.1 ∨ p.1.2 ≠ q.1.2 := by
        by_contra hall
        push Not at hall
        exact hpq (Subtype.ext (Prod.ext hall.1 hall.2))
      rcases hne with h1 | h2
      · have : 0 < |p.1.1 - q.1.1| := abs_pos.mpr (sub_ne_zero.mpr h1)
        linarith [abs_nonneg (p.1.2 - q.1.2)]
      · have : 0 < |p.1.2 - q.1.2| := abs_pos.mpr (sub_ne_zero.mpr h2)
        linarith [abs_nonneg (p.1.1 - q.1.1)]
    refine ⟨upperBall p r, upperBall q r, isOpen_upperBall p r, isOpen_upperBall q r,
      mem_upperBall_self hp2 hr, mem_upperBall_self hq2 hr,
      Set.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
    rw [mem_upperBall] at hzp hzq
    have hzx1 : |z.1.1 - p.1.1| < r := by
      have hsq : (z.1.1 - p.1.1) ^ 2 < r ^ 2 := by nlinarith [hzp.2, sq_nonneg (z.1.2 - p.1.2)]
      rw [← sq_abs (z.1.1 - p.1.1)] at hsq
      exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp hsq
    have hzy1 : |z.1.2 - p.1.2| < r := by
      have hsq : (z.1.2 - p.1.2) ^ 2 < r ^ 2 := by nlinarith [hzp.2, sq_nonneg (z.1.1 - p.1.1)]
      rw [← sq_abs (z.1.2 - p.1.2)] at hsq
      exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp hsq
    have hzx2 : |z.1.1 - q.1.1| < r := by
      have hsq : (z.1.1 - q.1.1) ^ 2 < r ^ 2 := by nlinarith [hzq.2, sq_nonneg (z.1.2 - q.1.2)]
      rw [← sq_abs (z.1.1 - q.1.1)] at hsq
      exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp hsq
    have hzy2 : |z.1.2 - q.1.2| < r := by
      have hsq : (z.1.2 - q.1.2) ^ 2 < r ^ 2 := by nlinarith [hzq.2, sq_nonneg (z.1.1 - q.1.1)]
      rw [← sq_abs (z.1.2 - q.1.2)] at hsq
      exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp hsq
    have htri1 : |p.1.1 - q.1.1| ≤ |z.1.1 - p.1.1| + |z.1.1 - q.1.1| := by
      have : p.1.1 - q.1.1 = -(z.1.1 - p.1.1) + (z.1.1 - q.1.1) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have htri2 : |p.1.2 - q.1.2| ≤ |z.1.2 - p.1.2| + |z.1.2 - q.1.2| := by
      have : p.1.2 - q.1.2 = -(z.1.2 - p.1.2) + (z.1.2 - q.1.2) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  · rw [hq0]
    set r : ℝ := p.1.2 / 4 with hr_def
    have hr : 0 < r := by positivity
    refine ⟨upperBall p r, tangentDisk q.1.1 r, isOpen_upperBall p r, isOpen_tangentDisk _ hr,
      mem_upperBall_self hp2 hr, boundaryPt_mem_tangentDisk _ _,
      Set.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
    rw [mem_upperBall] at hzp
    rw [mem_tangentDisk] at hzq
    have hz_hi : p.1.2 - r < z.1.2 := by nlinarith [hzp.2, sq_nonneg (z.1.1 - p.1.1)]
    have hz_lo : z.1.2 ≤ 2 * r := by
      rcases hzq with rfl | hzd
      · simp only [boundaryPt_snd]; linarith
      · nlinarith [sq_nonneg (z.1.1 - q.1.1)]
    linarith
  · rw [hp0]
    set r : ℝ := q.1.2 / 4 with hr_def
    have hr : 0 < r := by positivity
    refine ⟨tangentDisk p.1.1 r, upperBall q r, isOpen_tangentDisk _ hr, isOpen_upperBall q r,
      boundaryPt_mem_tangentDisk _ _, mem_upperBall_self hq2 hr,
      Set.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
    rw [mem_tangentDisk] at hzp
    rw [mem_upperBall] at hzq
    have hz_hi : q.1.2 - r < z.1.2 := by nlinarith [hzq.2, sq_nonneg (z.1.1 - q.1.1)]
    have hz_lo : z.1.2 ≤ 2 * r := by
      rcases hzp with rfl | hzd
      · simp only [boundaryPt_snd]; linarith
      · nlinarith [sq_nonneg (z.1.1 - p.1.1)]
    linarith
  · rw [hp0, hq0] at hpq ⊢
    have hxy : p.1.1 ≠ q.1.1 := fun h ↦ hpq (congr_arg boundaryPt h)
    set r : ℝ := |q.1.1 - p.1.1| / 4 with hr_def
    have hr : 0 < r := div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)) (by norm_num)
    have h4rr : 4 * r * r < (q.1.1 - p.1.1) ^ 2 := by
      have hsq : |q.1.1 - p.1.1| ^ 2 = (q.1.1 - p.1.1) ^ 2 := sq_abs _
      have hpos : 0 < (q.1.1 - p.1.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.symm)
      rw [hr_def]; nlinarith
    exact ⟨tangentDisk p.1.1 r, tangentDisk q.1.1 r, isOpen_tangentDisk _ hr,
      isOpen_tangentDisk _ hr, boundaryPt_mem_tangentDisk _ _, boundaryPt_mem_tangentDisk _ _,
      disjoint_tangentDisk_of_four_mul_lt hr hr h4rr⟩⟩

/-- The Niemytzki plane is regular (`RegularSpace`). -/
instance regularSpace_niemytzkiPlane : RegularSpace NiemytzkiPlane :=
  RegularSpace.of_exists_mem_nhds_isClosed_subset fun p U hU ↦ by
    obtain ⟨W, hWU, hWo, hpW⟩ := mem_nhds_iff.mp hU
    rcases pos_snd_or_eq_boundaryPt p with hp2 | hp0
    · obtain ⟨r, hr, hsub⟩ := (isOpen_niemytzkiPlane_iff.mp hWo).1 p hpW hp2
      set s : ℝ := min (r / 2) (p.1.2 / 2) with hs_def
      have hs : 0 < s := lt_min (half_pos hr) (half_pos hp2)
      have hsr : s < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hsp : s < p.1.2 := (min_le_right _ _).trans_lt (half_lt_self hp2)
      refine ⟨closedUpperBall p s, ?_, isClosed_closedUpperBall hs hsp,
        (closedUpperBall_subset_upperBall hs.le hsr hsp).trans (hsub.trans hWU)⟩
      exact Filter.mem_of_superset ((isOpen_upperBall p s).mem_nhds (mem_upperBall_self hp2 hs))
        fun _ hz ↦ mem_closedUpperBall.mpr (mem_upperBall.mp hz).2.le
    · rw [hp0] at hpW ⊢
      obtain ⟨r, hr, hsub⟩ := (isOpen_niemytzkiPlane_iff.mp hWo).2 p.1.1 hpW
      set s : ℝ := r / 2 with hs_def
      have hs : 0 < s := half_pos hr
      have hsr : s < r := half_lt_self hr
      refine ⟨closedTangentDisk p.1.1 s, ?_, isClosed_closedTangentDisk p.1.1 hs,
        (closedTangentDisk_subset_tangentDisk hsr).trans (hsub.trans hWU)⟩
      exact Filter.mem_of_superset
        ((isOpen_tangentDisk p.1.1 hs).mem_nhds (boundaryPt_mem_tangentDisk _ _))
        (tangentDisk_subset_closedTangentDisk p.1.1 s)

end SeparationProperties

section SubspacesAndSeparability

open NiemytzkiPlane

/-- The open upper half-plane `openUpper` is open in the Niemytzki plane. -/
theorem isOpen_openUpper : IsOpen openUpper := by
  rw [isOpen_niemytzkiPlane_iff]
  refine ⟨fun p _ _ ↦ ⟨1, zero_lt_one, fun _ hq ↦ mem_openUpper.mpr (mem_upperBall.mp hq).1⟩,
    fun x hx ↦ ?_⟩
  rw [mem_openUpper, boundaryPt_snd] at hx
  exact absurd hx (lt_irrefl 0)

/-- The boundary axis `axis` is closed in the Niemytzki plane. -/
theorem isClosed_axis : IsClosed axis := by
  rw [← isOpen_compl_iff]
  convert isOpen_openUpper using 1
  ext p
  simp only [Set.mem_compl_iff, mem_axis, mem_openUpper]
  exact ⟨fun h ↦ lt_of_le_of_ne p.2 (Ne.symm h), fun h ↦ ne_of_gt h⟩

/-- The induced topology on the boundary axis `axis` is discrete. -/
instance discreteTopology_axis : DiscreteTopology ↥axis := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨p, hp⟩
  have hp0 : p = boundaryPt p.1.1 := eq_boundaryPt_of_snd_eq_zero (mem_axis.mp hp)
  rw [isOpen_induced_iff]
  refine ⟨tangentDisk p.1.1 1, isOpen_tangentDisk p.1.1 zero_lt_one, ?_⟩
  ext ⟨q, hq⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
  have hmem : q ∈ tangentDisk p.1.1 1 ↔ q ∈ tangentDisk p.1.1 1 ∩ axis :=
    ⟨fun h ↦ ⟨h, hq⟩, fun h ↦ h.1⟩
  rw [hmem, tangentDisk_inter_axis p.1.1 1, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.trans hp0.symm, fun h ↦ h.trans hp0⟩

/-- Rational interior points of the Niemytzki plane: pairs `(q₁, q₂)` with `q₁, q₂ ∈ ℚ` and
`q₂ > 0`. -/
def rationalUpperSet : Set NiemytzkiPlane :=
  Set.range fun q : ℚ × {r : ℚ // 0 < r} ↦
    NiemytzkiPlane.mk ((q.1 : ℝ), (q.2.1 : ℝ)) (Rat.cast_nonneg.mpr q.2.2.le)

lemma rationalUpperSet_def :
    rationalUpperSet = Set.range fun q : ℚ × {r : ℚ // 0 < r} ↦
      NiemytzkiPlane.mk ((q.1 : ℝ), (q.2.1 : ℝ)) (Rat.cast_nonneg.mpr q.2.2.le) := by rfl

@[simp, grind =] theorem mem_rationalUpperSet {p : NiemytzkiPlane} :
    p ∈ rationalUpperSet ↔
      ∃ (q₁ : ℚ) (q₂ : ℚ) (hq : 0 < q₂),
        NiemytzkiPlane.mk ((q₁ : ℝ), (q₂ : ℝ)) (Rat.cast_nonneg.mpr hq.le) = p := by
  simp only [rationalUpperSet, Set.mem_range, Prod.exists, Subtype.exists]

/-- `rationalUpperSet` is countable. -/
theorem countable_rationalUpperSet : rationalUpperSet.Countable :=
  Set.countable_range _

/-- `rationalUpperSet` is contained in `openUpper`. -/
theorem rationalUpperSet_subset_openUpper : rationalUpperSet ⊆ openUpper := by
  rintro p hp
  rw [mem_rationalUpperSet] at hp
  obtain ⟨q₁, q₂, hq₂, rfl⟩ := hp
  rw [mem_openUpper, mk_val]
  exact Rat.cast_pos.mpr hq₂

private lemma exists_rat_mem_upperBall {p : NiemytzkiPlane} {r : ℝ}
    (hp2 : 0 < p.1.2) (hr : 0 < r) :
    ∃ q ∈ rationalUpperSet, q ∈ upperBall p r := by
  set δ : ℝ := min (r / 2) (p.1.2 / 2) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hp2)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self p.1.1 hδ)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (sub_lt_self p.1.2 hδ)
  have hq₂_pos_real : (0 : ℝ) < (q₂ : ℝ) := by
    have : δ ≤ p.1.2 / 2 := min_le_right _ _
    linarith
  have hq₂_pos : (0 : ℚ) < q₂ := Rat.cast_pos.mp hq₂_pos_real
  refine ⟨NiemytzkiPlane.mk ((q₁ : ℝ), (q₂ : ℝ)) hq₂_pos_real.le,
    mem_rationalUpperSet.mpr ⟨q₁, q₂, hq₂_pos, rfl⟩, ?_⟩
  rw [mem_upperBall, mk_val]
  refine ⟨hq₂_pos_real, ?_⟩
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have h1 : ((q₁ : ℝ) - p.1.1) ^ 2 < δ ^ 2 := by nlinarith
  have h2 : ((q₂ : ℝ) - p.1.2) ^ 2 < δ ^ 2 := by nlinarith
  nlinarith

/-- `rationalUpperSet` is dense in the Niemytzki plane. -/
theorem dense_rationalUpperSet : Dense rationalUpperSet := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨p, hpU⟩
  rcases pos_snd_or_eq_boundaryPt p with hp2 | hp0
  · obtain ⟨r, hr, hsub⟩ := (isOpen_niemytzkiPlane_iff.mp hUo).1 p hpU hp2
    obtain ⟨q, hqR, hqB⟩ := exists_rat_mem_upperBall hp2 hr
    exact ⟨q, hsub hqB, hqR⟩
  · rw [hp0] at hpU
    obtain ⟨r, hr, hsub⟩ := (isOpen_niemytzkiPlane_iff.mp hUo).2 p.1.1 hpU
    let center : NiemytzkiPlane := NiemytzkiPlane.mk (p.1.1, r) hr.le
    obtain ⟨q, hqR, hqB⟩ := exists_rat_mem_upperBall (p := center) hr hr
    exact ⟨q, hsub (mem_tangentDisk.mpr (Or.inr (mem_upperBall.mp hqB).2)), hqR⟩

/-- The Niemytzki plane is separable (`SeparableSpace`). -/
instance separableSpace_niemytzkiPlane : SeparableSpace NiemytzkiPlane :=
  ⟨⟨rationalUpperSet, countable_rationalUpperSet, dense_rationalUpperSet⟩⟩

/-- The open upper half-plane `openUpper` is dense in the Niemytzki plane. -/
theorem dense_openUpper : Dense openUpper :=
  dense_rationalUpperSet.mono rationalUpperSet_subset_openUpper

/-- Homeomorphism between `NiemytzkiPlane.openUpper` (with the Niemytzki subspace topology) and the
Euclidean open upper half-plane `{p : ℝ × ℝ // 0 < p.2}`. -/
def openUpperHomeomorph : ↥openUpper ≃ₜ {p : ℝ × ℝ // 0 < p.2} where
  toFun p := ⟨p.1.1, mem_openUpper.mp p.2⟩
  invFun p := ⟨⟨p.1, p.2.le⟩, mem_openUpper.mpr p.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · rw [continuous_def]
      intro U hU
      rw [isOpen_induced_iff]
      refine ⟨{p : NiemytzkiPlane | p.1.1 ∈ U}, ?_, rfl⟩
      rw [isOpen_niemytzkiPlane_iff]
      refine ⟨fun p hp _ ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p.1.1 hp
        refine ⟨ε, hε, fun q hq ↦ hball ?_⟩
        rw [mem_upperBall] at hq
        rw [Metric.mem_ball, Real.dist_eq]
        have hsq : (q.1.1 - p.1.1) ^ 2 < ε ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.2 - p.1.2)]
        rw [← sq_abs (q.1.1 - p.1.1)] at hsq
        exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
        refine ⟨ε, hε, fun q hq ↦ ?_⟩
        rw [mem_tangentDisk] at hq
        rcases hq with rfl | hdist
        · exact hx
        · apply hball
          rw [Metric.mem_ball, Real.dist_eq]
          have hsq : (q.1.1 - x) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (q.1.2 - ε)]
          rw [← sq_abs (q.1.1 - x)] at hsq
          exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq
    · rw [continuous_def]
      intro U hU
      rw [isOpen_induced_iff]
      refine ⟨{p : NiemytzkiPlane | 0 < p.1.2 ∧ p.1.2 ∈ U}, ?_, ?_⟩
      · rw [isOpen_niemytzkiPlane_iff]
        refine ⟨fun p hp hp2 ↦ ?_, fun x hx ↦ absurd hx.1 (lt_irrefl 0)⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p.1.2 hp.2
        refine ⟨ε, hε, fun q hq ↦ ?_⟩
        rw [mem_upperBall] at hq
        refine ⟨hq.1, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have hsq : (q.1.2 - p.1.2) ^ 2 < ε ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1.1 - p.1.1)]
        rw [← sq_abs (q.1.2 - p.1.2)] at hsq
        exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq
      · ext ⟨p, hp⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_openUpper.mp hp, true_and]
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVo, rfl⟩ := hU
    rw [Metric.isOpen_iff]
    intro ⟨p, hp⟩ hpV
    obtain ⟨r, hr, hsub⟩ := (isOpen_niemytzkiPlane_iff.mp hVo).1 ⟨p, hp.le⟩ hpV hp
    refine ⟨r / 2, half_pos hr, fun ⟨q, hq⟩ hdist ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hdist
    have h1 : |q.1 - p.1| < r / 2 := by simpa [Real.dist_eq] using hdist.1
    have h2 : |q.2 - p.2| < r / 2 := by simpa [Real.dist_eq] using hdist.2
    have hsq1 : (q.1 - p.1) ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs (q.1 - p.1)]
      exact (sq_lt_sq₀ (abs_nonneg _) (half_pos hr).le).mpr h1
    have hsq2 : (q.2 - p.2) ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs (q.2 - p.2)]
      exact (sq_lt_sq₀ (abs_nonneg _) (half_pos hr).le).mpr h2
    exact hsub (mem_upperBall.mpr ⟨hq, by nlinarith⟩)

@[simp] lemma openUpperHomeomorph_apply (p : ↥openUpper) :
    openUpperHomeomorph p = ⟨p.1.1, mem_openUpper.mp p.2⟩ := by rfl

@[simp] lemma openUpperHomeomorph_symm_apply (p : {p : ℝ × ℝ // 0 < p.2}) :
    openUpperHomeomorph.symm p = ⟨⟨p.1, p.2.le⟩, mem_openUpper.mpr p.2⟩ := by rfl

/-- The open upper half-plane `openUpper` is second-countable. -/
instance secondCountableTopology_openUpper : SecondCountableTopology ↥openUpper :=
  openUpperHomeomorph.secondCountableTopology

/-- The open upper half-plane `openUpper` is $\sigma$-compact, covered by the compact rectangles
$[-n, n] \times [(n + 1)^{-1}, n + 1]$. -/
instance sigmaCompactSpace_openUpper : SigmaCompactSpace ↥openUpper := by
  rw [SigmaCompactSpace_iff_exists_compact_covering]
  let box : ℕ → Set (ℝ × ℝ) := fun n ↦
    Set.Icc (-(n : ℝ)) (n : ℝ) ×ˢ Set.Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
  let rect : ℕ → Set {p : ℝ × ℝ // 0 < p.2} := fun n ↦ Subtype.val ⁻¹' box n
  have hcompact_rect : ∀ n : ℕ, IsCompact (rect n) := fun n ↦ by
    have hmap : Continuous (fun q : Set.Icc (-(n : ℝ)) (n : ℝ) ×
        Set.Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ↦
      (⟨(q.1.1, q.2.1), lt_of_lt_of_le (inv_pos.mpr (by positivity)) q.2.2.1⟩ :
        {p : ℝ × ℝ // 0 < p.2})) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    have hrange : Set.range (fun q : Set.Icc (-(n : ℝ)) (n : ℝ) ×
        Set.Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ↦
      (⟨(q.1.1, q.2.1), lt_of_lt_of_le (inv_pos.mpr (by positivity)) q.2.2.1⟩ :
        {p : ℝ × ℝ // 0 < p.2})) = rect n := by
      ext ⟨⟨x, y⟩, hy⟩
      simp only [Set.mem_range, Subtype.mk.injEq, Prod.exists, Subtype.exists, Prod.mk.injEq,
        rect, box, Set.mem_preimage, Set.mem_prod]
      exact ⟨by rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩,
        fun ⟨hx, hyb⟩ ↦ ⟨x, hx, y, hyb, rfl, rfl⟩⟩
    rw [← hrange]
    exact isCompact_range hmap
  refine ⟨fun n ↦ openUpperHomeomorph.symm '' rect n,
    fun n ↦ (hcompact_rect n).image openUpperHomeomorph.symm.continuous, ?_⟩
  ext ⟨p, hp⟩
  have hp2 : 0 < p.1.2 := mem_openUpper.mp hp
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge |p.1.1|
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge p.1.2
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (p.1.2⁻¹)
  let n : ℕ := max n₁ (max n₂ n₃)
  have h1 : |p.1.1| ≤ (n : ℝ) := hn₁.trans (Nat.cast_le.mpr (le_max_left _ _))
  have h2 : p.1.2 ≤ (n : ℝ) :=
    hn₂.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 : p.1.2⁻¹ ≤ (n : ℝ) :=
    hn₃.trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨n, ⟨p.1, hp2⟩, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact abs_le.mp h1
  · have hinv : p.1.2⁻¹ ≤ (n : ℝ) + 1 := by linarith
    calc ((n : ℝ) + 1)⁻¹ ≤ (p.1.2⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hp2) hinv
      _ = p.1.2 := inv_inv _
  · linarith

end SubspacesAndSeparability

section CardinalityAndNonNormality

open NiemytzkiPlane

/-- The boundary axis `NiemytzkiPlane.axis` has cardinality continuum $\mathfrak{c}$. -/
theorem card_axis_eq_continuum : Cardinal.mk NiemytzkiPlane.axis = Cardinal.continuum := by
  let e : ℝ ≃ ↥NiemytzkiPlane.axis :=
    { toFun := fun x ↦ ⟨boundaryPt x, boundaryPt_mem_axis x⟩
      invFun := fun p ↦ p.1.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (eq_boundaryPt_of_snd_eq_zero (mem_axis.mp hp)).symm }
  rw [← Cardinal.mk_congr e, Cardinal.mk_real]

/-- The Niemytzki plane is not normal (`¬ NormalSpace NiemytzkiPlane`), by Jones's lemma applied to
the closed discrete continuum-sized boundary axis. -/
theorem not_normalSpace_niemytzkiPlane : ¬ NormalSpace NiemytzkiPlane :=
  isClosed_axis.not_normal_of_continuum_le_mk card_axis_eq_continuum.ge

end CardinalityAndNonNormality

end Topology
