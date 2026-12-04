module

public import PaperLib.Dynamics.Billiard.CollisionDifferential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Dispersing Billiard Walls, Corner Sectors, Phase Space, and Liouville Measure

This module formalizes dispersing planar billiard boundary walls, interior/endpoint partitions,
unit tangent corner sectors and their four-way angle trichotomy, proper versus improper corner
collisions, cross-section phase space components with grazing and corner singularity sets, and the
normalized Liouville cosine density together with its 1D/iterated/2D Lebesgue normalization and
signed collision-differential Jacobian invariance, following.

## Main declarations

- `Dynamics.wallLength`, `Dynamics.IsRegularWallPoint`, `Dynamics.IsWallCornerEndpoint`,
  `Dynamics.IsDispersingWall`, `Dynamics.Icc_eq_regularWallPoints_union_endpoints`,
  `Dynamics.disjoint_regularWallPoints_endpoints`: boundary wall arclength, regular interior versus
  corner endpoint predicates, dispersing curvature bounds, and disjoint interval partition.
- `Dynamics.IsCornerTangentSector`, `Dynamics.IsCuspCornerSector`,
  `Dynamics.IsCuspFreeCornerSector`, `Dynamics.IsAcuteCornerSector`,
  `Dynamics.IsRegularFlatCornerSector`, `Dynamics.IsObtuseCornerSector`,
  `Dynamics.IsCornerTangentSector.trichotomy`: unit-tangent corner sectors, angle classes, four-way
  trichotomy, pairwise disjointness, and concrete witnesses on `ℝ × ℝ`.
- `Dynamics.IsProperCornerCollision`, `Dynamics.IsImproperCornerCollision`,
  `Dynamics.mem_Ioo_iff_proper_or_improper`: proper and improper incoming corner collision rays,
  exclusive partition of `(0, γ)`, and bisector/obtuse witnesses.
- `Dynamics.wallPhaseComponent`, `Dynamics.wallPhaseInterior`, `Dynamics.wallGrazingSet`,
  `Dynamics.wallCornerSet`, `Dynamics.wallPrimarySingularitySet`,
  `Dynamics.billiardTotalPerimeter`, `Dynamics.liouvilleNormConst`, `Dynamics.liouvilleDensity`:
  cross-section phase space components, singularity decomposition, total perimeter, and normalized
  Liouville cosine density.
- `Dynamics.wallPhaseComponent_eq_interior_union_singularity`,
  `Dynamics.disjoint_wallPhaseInterior_wallPrimarySingularitySet`,
  `Dynamics.intervalIntegral_cos_neg_pi_div_two_to_pi_div_two`,
  `Dynamics.intervalIntegral_liouvilleDensity`,
  `Dynamics.sum_iterated_intervalIntegral_liouvilleDensity_eq_one`,
  `Dynamics.setIntegral_wallPhaseComponent_liouvilleDensity`,
  `Dynamics.sum_setIntegral_wallPhaseComponent_liouvilleDensity_eq_one`,
  `Dynamics.det_billiardDiffSignedMatrix_cos`,
  `Dynamics.liouvilleDensity_mul_det_billiardDiffSignedMatrix`: disjoint phase-space boundary
  decomposition, 1D/iterated/2D product Lebesgue Liouville normalization, and collision Jacobian
  invariance.
-/

@[expose] public section

namespace Dynamics

section DispersingWalls

/-- Arclength $|W| = b - a$ of a boundary wall parameterised on $[a, b] \subset \mathbb{R}$. -/
def wallLength (a b : ℝ) : ℝ :=
  b - a

/-- Definitional expansion of `Dynamics.wallLength`. -/
@[simp, grind =]
lemma wallLength_apply (a b : ℝ) : wallLength a b = b - a := rfl

/-- Zero arclength on a degenerate boundary interval $[a, a]$. -/
lemma wallLength_self (a : ℝ) : wallLength a a = 0 := sub_self a

/-- Predicate for a regular interior boundary point $r \in (a, b)$ of a wall $[a, b]$. -/
def IsRegularWallPoint (a b r : ℝ) : Prop :=
  a < r ∧ r < b

/-- Characterization of `Dynamics.IsRegularWallPoint` as strict interior membership
$a < r < b$. -/
@[simp, grind =]
lemma isRegularWallPoint_iff (a b r : ℝ) :
    IsRegularWallPoint a b r ↔ a < r ∧ r < b :=
  Iff.rfl

/-- Predicate for a corner endpoint $r \in \{a, b\}$ of a wall $[a, b]$. -/
def IsWallCornerEndpoint (a b r : ℝ) : Prop :=
  r = a ∨ r = b

/-- Characterization of `Dynamics.IsWallCornerEndpoint` as endpoint equality $r = a$ or
$r = b$. -/
@[simp, grind =]
lemma isWallCornerEndpoint_iff (a b r : ℝ) :
    IsWallCornerEndpoint a b r ↔ r = a ∨ r = b :=
  Iff.rfl

/-- Predicate characterizing a dispersing boundary wall on $[a, b]$ with outward curvature profile
$\kappa : \mathbb{R} \to \mathbb{R}$ and uniform bounds $0 < \kappa_{\min} \le \kappa(r) \le
\kappa_{\max}$. -/
def IsDispersingWall (a b : ℝ) (κ : ℝ → ℝ) (κMin κMax : ℝ) : Prop :=
  a < b ∧ 0 < κMin ∧ ∀ r ∈ Set.Icc a b, κMin ≤ κ r ∧ κ r ≤ κMax

/-- Characterization of `Dynamics.IsDispersingWall` in terms of wall nondegeneracy and uniform
positive curvature bounds on $[a, b]$. -/
@[simp, grind =]
lemma isDispersingWall_iff (a b : ℝ) (κ : ℝ → ℝ) (κMin κMax : ℝ) :
    IsDispersingWall a b κ κMin κMax ↔
      a < b ∧ 0 < κMin ∧ ∀ r ∈ Set.Icc a b, κMin ≤ κ r ∧ κ r ≤ κMax :=
  Iff.rfl

/-- Decomposition $[a, b] = (a, b) \cup \{a, b\}$ for any $a \le b$. -/
theorem Icc_eq_Ioo_union_pair {a b : ℝ} (hab : a ≤ b) :
    Set.Icc a b = Set.Ioo a b ∪ {a, b} := by
  ext r
  simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨har, hrb⟩
    rcases lt_or_eq_of_le har with hlt1 | rfl
    · rcases lt_or_eq_of_le hrb with hlt2 | rfl
      · exact Or.inl ⟨hlt1, hlt2⟩
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rintro (⟨har, hrb⟩ | rfl | rfl)
    · exact ⟨har.le, hrb.le⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩

/-- Disjointness of the open interior $(a, b)$ and the endpoint pair $\{a, b\}$. -/
theorem disjoint_Ioo_pair (a b : ℝ) :
    Disjoint (Set.Ioo a b) ({a, b} : Set ℝ) := by
  rw [Set.disjoint_iff]
  rintro r ⟨⟨har, hrb⟩, rfl | rfl⟩ <;> linarith

/-- Partition of a boundary wall $[a, b]$ ($a \le b$) into regular interior points and corner
endpoints. -/
theorem Icc_eq_regularWallPoints_union_endpoints {a b : ℝ} (hab : a ≤ b) :
    Set.Icc a b = {r : ℝ | IsRegularWallPoint a b r} ∪ {r : ℝ | IsWallCornerEndpoint a b r} :=
  Icc_eq_Ioo_union_pair hab

/-- Disjointness of regular interior wall points and corner endpoints on $[a, b]$. -/
theorem disjoint_regularWallPoints_endpoints (a b : ℝ) :
    Disjoint {r : ℝ | IsRegularWallPoint a b r} {r : ℝ | IsWallCornerEndpoint a b r} :=
  disjoint_Ioo_pair a b

/-- Non-vacuity witness for `Dynamics.IsRegularWallPoint` on the nontrivial wall $[0, 2]$. -/
theorem exists_isRegularWallPoint : ∃ a b r : ℝ, IsRegularWallPoint a b r :=
  ⟨0, 2, 1, by norm_num, by norm_num⟩

/-- Non-tautology witness for `Dynamics.IsRegularWallPoint` (the left endpoint $r = 0$ of the
nontrivial wall $[0, 1]$ is not an interior point). -/
theorem exists_not_isRegularWallPoint : ∃ a b r : ℝ, ¬ IsRegularWallPoint a b r :=
  ⟨0, 1, 0, by simp⟩

/-- Non-vacuity witness for `Dynamics.IsWallCornerEndpoint` on the nontrivial wall $[0, 1]$. -/
theorem exists_isWallCornerEndpoint : ∃ a b r : ℝ, IsWallCornerEndpoint a b r :=
  ⟨0, 1, 0, Or.inl rfl⟩

/-- Non-tautology witness for `Dynamics.IsWallCornerEndpoint` (the interior midpoint $r = 1$ of the
nontrivial wall $[0, 2]$ is not a corner endpoint). -/
theorem exists_not_isWallCornerEndpoint : ∃ a b r : ℝ, ¬ IsWallCornerEndpoint a b r :=
  ⟨0, 2, 1, by norm_num⟩

/-- Every dispersing boundary wall has strictly positive arclength $|W| = b - a > 0$. -/
theorem IsDispersingWall.wallLength_pos {a b : ℝ} {κ : ℝ → ℝ} {κMin κMax : ℝ}
    (hw : IsDispersingWall a b κ κMin κMax) :
    0 < wallLength a b := by
  rw [wallLength_apply]
  linarith [hw.1]

/-- Every dispersing boundary wall has strictly positive outward curvature $\kappa(r) > 0$ at every
point $r \in [a, b]$. -/
theorem IsDispersingWall.curvature_pos {a b : ℝ} {κ : ℝ → ℝ} {κMin κMax : ℝ}
    (hw : IsDispersingWall a b κ κMin κMax) {r : ℝ} (hr : r ∈ Set.Icc a b) :
    0 < κ r :=
  lt_of_lt_of_le hw.2.1 (hw.2.2 r hr).1

/-- Non-vacuity witness for `Dynamics.IsDispersingWall`. -/
theorem exists_isDispersingWall :
    ∃ (a b : ℝ) (κ : ℝ → ℝ) (κMin κMax : ℝ), IsDispersingWall a b κ κMin κMax :=
  ⟨0, 1, fun _ ↦ 2, 1, 3, by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Non-tautology witness for `Dynamics.IsDispersingWall` (a flat zero-curvature wall fails to be
dispersing). -/
theorem exists_not_isDispersingWall :
    ∃ (a b : ℝ) (κ : ℝ → ℝ) (κMin κMax : ℝ), ¬ IsDispersingWall a b κ κMin κMax := by
  refine ⟨0, 1, fun _ ↦ 0, 1, 1, ?_⟩
  rintro ⟨_, _, hκ⟩
  have h0 := (hκ 0 ⟨le_rfl, by norm_num⟩).1
  linarith

end DispersingWalls

section CornerTangentSectors

/-- Unit boundary tangents $w_-, w_+ \in \mathbb{R}^2$ and interior angle $\gamma \in [0, 2\pi)$
form a corner tangent sector when $\|w_-\|_2^2 = \|w_+\|_2^2 = 1$, $\langle -w_-, w_+ \rangle =
\cos \gamma$, and $\det_2(w_-, w_+) = \sin \gamma$. -/
def IsCornerTangentSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  planarNormSq wMinus = 1 ∧ planarNormSq wPlus = 1 ∧ 0 ≤ γ ∧ γ < 2 * Real.pi ∧
    planarDot (-wMinus) wPlus = Real.cos γ ∧ planarDet wMinus wPlus = Real.sin γ

/-- Characterization of `Dynamics.IsCornerTangentSector` by unit norms, angle range
$[0, 2\pi)$, and inner-product/determinant trigonometric relations. -/
@[simp, grind =]
lemma isCornerTangentSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsCornerTangentSector wMinus wPlus γ ↔
      planarNormSq wMinus = 1 ∧ planarNormSq wPlus = 1 ∧ 0 ≤ γ ∧ γ < 2 * Real.pi ∧
        planarDot (-wMinus) wPlus = Real.cos γ ∧ planarDet wMinus wPlus = Real.sin γ :=
  Iff.rfl

/-- Cusp corner tangent sector ($\gamma = 0$). -/
def IsCuspCornerSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  IsCornerTangentSector wMinus wPlus γ ∧ γ = 0

/-- Characterization of `Dynamics.IsCuspCornerSector` as a corner tangent sector with
$\gamma = 0$. -/
@[simp, grind =]
lemma isCuspCornerSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsCuspCornerSector wMinus wPlus γ ↔ IsCornerTangentSector wMinus wPlus γ ∧ γ = 0 :=
  Iff.rfl

/-- Cusp-free corner tangent sector ($\gamma > 0$). -/
def IsCuspFreeCornerSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  IsCornerTangentSector wMinus wPlus γ ∧ 0 < γ

/-- Characterization of `Dynamics.IsCuspFreeCornerSector` as a corner tangent sector with
$\gamma > 0$. -/
@[simp, grind =]
lemma isCuspFreeCornerSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsCuspFreeCornerSector wMinus wPlus γ ↔ IsCornerTangentSector wMinus wPlus γ ∧ 0 < γ :=
  Iff.rfl

/-- Acute corner tangent sector ($0 < \gamma < \pi$). -/
def IsAcuteCornerSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  IsCornerTangentSector wMinus wPlus γ ∧ 0 < γ ∧ γ < Real.pi

/-- Characterization of `Dynamics.IsAcuteCornerSector` as a corner tangent sector with
$0 < \gamma < \pi$. -/
@[simp, grind =]
lemma isAcuteCornerSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsAcuteCornerSector wMinus wPlus γ ↔
      IsCornerTangentSector wMinus wPlus γ ∧ 0 < γ ∧ γ < Real.pi :=
  Iff.rfl

/-- Regular (flat) boundary tangent sector ($\gamma = \pi$). -/
def IsRegularFlatCornerSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  IsCornerTangentSector wMinus wPlus γ ∧ γ = Real.pi

/-- Characterization of `Dynamics.IsRegularFlatCornerSector` as a corner tangent sector with
$\gamma = \pi$. -/
@[simp, grind =]
lemma isRegularFlatCornerSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsRegularFlatCornerSector wMinus wPlus γ ↔
      IsCornerTangentSector wMinus wPlus γ ∧ γ = Real.pi :=
  Iff.rfl

/-- Obtuse (reflex) corner tangent sector ($\pi < \gamma < 2\pi$). -/
def IsObtuseCornerSector (wMinus wPlus : ℝ × ℝ) (γ : ℝ) : Prop :=
  IsCornerTangentSector wMinus wPlus γ ∧ Real.pi < γ ∧ γ < 2 * Real.pi

/-- Characterization of `Dynamics.IsObtuseCornerSector` as a corner tangent sector with
$\pi < \gamma < 2\pi$. -/
@[simp, grind =]
lemma isObtuseCornerSector_iff (wMinus wPlus : ℝ × ℝ) (γ : ℝ) :
    IsObtuseCornerSector wMinus wPlus γ ↔
      IsCornerTangentSector wMinus wPlus γ ∧ Real.pi < γ ∧ γ < 2 * Real.pi :=
  Iff.rfl

/-- Four-way trichotomy of corner tangent sectors into cusp ($\gamma = 0$), acute
($0 < \gamma < \pi$), regular flat ($\gamma = \pi$), or obtuse ($\pi < \gamma < 2\pi$). -/
theorem IsCornerTangentSector.trichotomy {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (hs : IsCornerTangentSector wMinus wPlus γ) :
    IsCuspCornerSector wMinus wPlus γ ∨
      IsAcuteCornerSector wMinus wPlus γ ∨
      IsRegularFlatCornerSector wMinus wPlus γ ∨
      IsObtuseCornerSector wMinus wPlus γ := by
  rcases eq_or_lt_of_le hs.2.2.1 with rfl | hpos
  · exact Or.inl ⟨hs, rfl⟩
  · rcases lt_trichotomy γ Real.pi with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨hs, hpos, hlt⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hs, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hs, hgt, hs.2.2.2.1⟩))

/-- Three-way trichotomy of cusp-free corner tangent sectors ($\gamma > 0$) into acute, regular
flat, or obtuse. -/
theorem IsCuspFreeCornerSector.trichotomy {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (hs : IsCuspFreeCornerSector wMinus wPlus γ) :
    IsAcuteCornerSector wMinus wPlus γ ∨
      IsRegularFlatCornerSector wMinus wPlus γ ∨
      IsObtuseCornerSector wMinus wPlus γ := by
  rcases hs.1.trichotomy with hcusp | hac | hfl | hobt
  · linarith [hs.2, hcusp.2]
  · exact Or.inl hac
  · exact Or.inr (Or.inl hfl)
  · exact Or.inr (Or.inr hobt)

/-- A cusp corner tangent sector ($\gamma = 0$) is not acute ($0 < \gamma < \pi$). -/
lemma not_isAcuteCornerSector_of_isCuspCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsCuspCornerSector wMinus wPlus γ) :
    ¬ IsAcuteCornerSector wMinus wPlus γ := by
  rintro ⟨_, hpos, _⟩
  linarith [h.2]

/-- A cusp corner tangent sector ($\gamma = 0$) is not regular flat ($\gamma = \pi$). -/
lemma not_isRegularFlatCornerSector_of_isCuspCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsCuspCornerSector wMinus wPlus γ) :
    ¬ IsRegularFlatCornerSector wMinus wPlus γ := by
  rintro ⟨_, hpi⟩
  linarith [h.2, Real.pi_pos]

/-- A cusp corner tangent sector ($\gamma = 0$) is not obtuse ($\pi < \gamma < 2\pi$). -/
lemma not_isObtuseCornerSector_of_isCuspCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsCuspCornerSector wMinus wPlus γ) :
    ¬ IsObtuseCornerSector wMinus wPlus γ := by
  rintro ⟨_, hgt, _⟩
  linarith [h.2, Real.pi_pos]

/-- An acute corner tangent sector ($0 < \gamma < \pi$) is not regular flat ($\gamma = \pi$). -/
lemma not_isRegularFlatCornerSector_of_isAcuteCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsAcuteCornerSector wMinus wPlus γ) :
    ¬ IsRegularFlatCornerSector wMinus wPlus γ := by
  rintro ⟨_, hpi⟩
  linarith [h.2.2]

/-- An acute corner tangent sector ($0 < \gamma < \pi$) is not obtuse ($\pi < \gamma < 2\pi$). -/
lemma not_isObtuseCornerSector_of_isAcuteCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsAcuteCornerSector wMinus wPlus γ) :
    ¬ IsObtuseCornerSector wMinus wPlus γ := by
  rintro ⟨_, hgt, _⟩
  linarith [h.2.2]

/-- A regular flat tangent sector ($\gamma = \pi$) is not obtuse ($\pi < \gamma < 2\pi$). -/
lemma not_isObtuseCornerSector_of_isRegularFlatCornerSector {wMinus wPlus : ℝ × ℝ} {γ : ℝ}
    (h : IsRegularFlatCornerSector wMinus wPlus γ) :
    ¬ IsObtuseCornerSector wMinus wPlus γ := by
  rintro ⟨_, hgt, _⟩
  linarith [h.2]

/-- Concrete cusp corner tangent sector witness on `ℝ × ℝ` ($w_- = (-1, 0)$, $w_+ = (1, 0)$,
$\gamma = 0$). -/
theorem exists_isCuspCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), IsCuspCornerSector wMinus wPlus γ := by
  refine ⟨(-1, 0), (1, 0), 0, ⟨?_, ?_, le_rfl, by positivity, ?_, ?_⟩, rfl⟩ <;>
    simp [planarNormSq_apply, planarDot_apply, planarDet_apply]

/-- Concrete acute corner tangent sector witness on `ℝ × ℝ` ($w_- = (-1, 0)$, $w_+ = (0, -1)$,
$\gamma = \pi / 2$). -/
theorem exists_isAcuteCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), IsAcuteCornerSector wMinus wPlus γ := by
  refine ⟨(-1, 0), (0, -1), Real.pi / 2,
    ⟨?_, ?_, by positivity, by linarith [Real.pi_pos], ?_, ?_⟩,
    by positivity, by linarith [Real.pi_pos]⟩ <;>
    simp [planarNormSq_apply, planarDot_apply, planarDet_apply]

/-- Concrete regular flat tangent sector witness on `ℝ × ℝ` ($w_- = (1, 0)$, $w_+ = (1, 0)$,
$\gamma = \pi$). -/
theorem exists_isRegularFlatCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), IsRegularFlatCornerSector wMinus wPlus γ := by
  refine ⟨(1, 0), (1, 0), Real.pi,
    ⟨?_, ?_, Real.pi_pos.le, by linarith [Real.pi_pos], ?_, ?_⟩, rfl⟩ <;>
    simp [planarNormSq_apply, planarDot_apply, planarDet_apply]

/-- Concrete obtuse corner tangent sector witness on `ℝ × ℝ` ($w_- = (-1, 0)$, $w_+ = (0, 1)$,
$\gamma = 3\pi / 2$). -/
theorem exists_isObtuseCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), IsObtuseCornerSector wMinus wPlus γ := by
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    have heq : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    rw [heq, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    have heq : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    rw [heq, Real.sin_add_pi_div_two, Real.cos_pi]
  refine ⟨(-1, 0), (0, 1), 3 * Real.pi / 2,
    ⟨?_, ?_, by positivity, by linarith [Real.pi_pos], ?_, ?_⟩,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · simp [planarNormSq_apply]
  · simp [planarNormSq_apply]
  · simp [planarDot_apply, hcos]
  · simp [planarDet_apply, hsin]

/-- Non-tautology witness for `Dynamics.IsCuspCornerSector` (an acute corner tangent sector on
`ℝ × ℝ` is not a cusp). -/
theorem exists_not_isCuspCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsCuspCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isAcuteCornerSector
  exact ⟨wMinus, wPlus, γ, fun hc ↦ not_isAcuteCornerSector_of_isCuspCornerSector hc h⟩

/-- Concrete cusp-free corner tangent sector witness on `ℝ × ℝ` (given by an acute corner tangent
sector). -/
theorem exists_isCuspFreeCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), IsCuspFreeCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isAcuteCornerSector
  exact ⟨wMinus, wPlus, γ, h.1, h.2.1⟩

/-- Non-tautology witness for `Dynamics.IsCuspFreeCornerSector` (a cusp corner tangent sector on
`ℝ × ℝ` has $\gamma = 0$ and fails to be cusp-free). -/
theorem exists_not_isCuspFreeCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsCuspFreeCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isCuspCornerSector
  exact ⟨wMinus, wPlus, γ, fun hcf ↦ by linarith [h.2, hcf.2]⟩

/-- Non-tautology witness for `Dynamics.IsAcuteCornerSector` (a cusp corner tangent sector on
`ℝ × ℝ` is not acute). -/
theorem exists_not_isAcuteCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsAcuteCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isCuspCornerSector
  exact ⟨wMinus, wPlus, γ, not_isAcuteCornerSector_of_isCuspCornerSector h⟩

/-- Non-tautology witness for `Dynamics.IsRegularFlatCornerSector` (a cusp corner tangent sector
on `ℝ × ℝ` is not regular flat). -/
theorem exists_not_isRegularFlatCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsRegularFlatCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isCuspCornerSector
  exact ⟨wMinus, wPlus, γ, not_isRegularFlatCornerSector_of_isCuspCornerSector h⟩

/-- Non-tautology witness for `Dynamics.IsObtuseCornerSector` (a cusp corner tangent sector on
`ℝ × ℝ` is not obtuse). -/
theorem exists_not_isObtuseCornerSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsObtuseCornerSector wMinus wPlus γ := by
  obtain ⟨wMinus, wPlus, γ, h⟩ := exists_isCuspCornerSector
  exact ⟨wMinus, wPlus, γ, not_isObtuseCornerSector_of_isCuspCornerSector h⟩

/-- Non-tautology witness for `Dynamics.IsCornerTangentSector` (the zero vector fails the unit-norm
condition). -/
theorem exists_not_isCornerTangentSector :
    ∃ (wMinus wPlus : ℝ × ℝ) (γ : ℝ), ¬ IsCornerTangentSector wMinus wPlus γ := by
  refine ⟨(0, 0), (1, 0), 0, ?_⟩
  rintro ⟨hnorm, _⟩
  simp [planarNormSq_apply] at hnorm

end CornerTangentSectors

section ProperImproperCollisions

/-- An incoming interior ray at angle $\theta \in (0, \gamma)$ (velocity direction $\theta + \pi$)
undergoes a proper corner collision when $\gamma < \theta + \pi < 2\pi$. -/
def IsProperCornerCollision (γ θ : ℝ) : Prop :=
  0 < θ ∧ θ < γ ∧ γ < θ + Real.pi ∧ θ + Real.pi < 2 * Real.pi

/-- Characterization of `Dynamics.IsProperCornerCollision` by angle inequalities
$0 < \theta < \gamma < \theta + \pi < 2\pi$. -/
@[simp, grind =]
lemma isProperCornerCollision_iff (γ θ : ℝ) :
    IsProperCornerCollision γ θ ↔
      0 < θ ∧ θ < γ ∧ γ < θ + Real.pi ∧ θ + Real.pi < 2 * Real.pi :=
  Iff.rfl

/-- An incoming interior ray at angle $\theta \in (0, \gamma)$ undergoes an improper corner
collision when $\theta + \pi \notin (\gamma, 2\pi)$. -/
def IsImproperCornerCollision (γ θ : ℝ) : Prop :=
  0 < θ ∧ θ < γ ∧ ¬ (γ < θ + Real.pi ∧ θ + Real.pi < 2 * Real.pi)

/-- Characterization of `Dynamics.IsImproperCornerCollision` as an interior ray
$0 < \theta < \gamma$ failing $\gamma < \theta + \pi < 2\pi$. -/
@[simp, grind =]
lemma isImproperCornerCollision_iff (γ θ : ℝ) :
    IsImproperCornerCollision γ θ ↔
      0 < θ ∧ θ < γ ∧ ¬ (γ < θ + Real.pi ∧ θ + Real.pi < 2 * Real.pi) :=
  Iff.rfl

/-- Exclusivity of proper and improper corner collisions. -/
theorem not_isImproperCornerCollision_of_isProperCornerCollision {γ θ : ℝ}
    (hp : IsProperCornerCollision γ θ) :
    ¬ IsImproperCornerCollision γ θ := fun hi ↦ hi.2.2 hp.2.2

/-- Partition of incoming interior angles $\theta \in (0, \gamma)$ into proper or improper corner
collisions. -/
theorem mem_Ioo_iff_proper_or_improper (γ θ : ℝ) :
    θ ∈ Set.Ioo 0 γ ↔ IsProperCornerCollision γ θ ∨ IsImproperCornerCollision γ θ := by
  constructor
  · rintro ⟨h0, hγ⟩
    by_cases hprop : γ < θ + Real.pi ∧ θ + Real.pi < 2 * Real.pi
    · exact Or.inl ⟨h0, hγ, hprop⟩
    · exact Or.inr ⟨h0, hγ, hprop⟩
  · rintro (⟨h0, hγ, _⟩ | ⟨h0, hγ, _⟩) <;> exact ⟨h0, hγ⟩

/-- At any non-reflex corner $\gamma \le \pi$, every interior incoming ray $\theta \in (0, \gamma)$
is a proper corner collision. -/
theorem isProperCornerCollision_of_le_pi {γ θ : ℝ} (hγ : γ ≤ Real.pi) (hθ0 : 0 < θ)
    (hθγ : θ < γ) :
    IsProperCornerCollision γ θ :=
  ⟨hθ0, hθγ, by linarith, by linarith⟩

/-- For every cusp-free corner $0 < \gamma < 2\pi$, the bisector ray $\theta = \gamma / 2$ undergoes
a proper corner collision. -/
theorem isProperCornerCollision_half {γ : ℝ} (hγ0 : 0 < γ) (hγ2pi : γ < 2 * Real.pi) :
    IsProperCornerCollision γ (γ / 2) :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At any obtuse (reflex) corner $\pi < \gamma < 2\pi$, the interior ray
$\theta = (\gamma - \pi) / 2$ undergoes an improper corner collision. -/
theorem isImproperCornerCollision_sub_pi_div_two {γ : ℝ} (hγpi : Real.pi < γ)
    (hγ2pi : γ < 2 * Real.pi) :
    IsImproperCornerCollision γ ((γ - Real.pi) / 2) := by
  refine ⟨by linarith, by linarith, ?_⟩
  rintro ⟨hlt, _⟩
  linarith

/-- Non-vacuity witness for `Dynamics.IsProperCornerCollision`. -/
theorem exists_isProperCornerCollision : ∃ γ θ : ℝ, IsProperCornerCollision γ θ :=
  ⟨Real.pi / 2, Real.pi / 4,
    isProperCornerCollision_of_le_pi (by linarith [Real.pi_pos]) (by positivity)
      (by linarith [Real.pi_pos])⟩

/-- Non-vacuity witness for `Dynamics.IsImproperCornerCollision`. -/
theorem exists_isImproperCornerCollision : ∃ γ θ : ℝ, IsImproperCornerCollision γ θ :=
  ⟨3 * Real.pi / 2, Real.pi / 4, by
    have heq : (3 * Real.pi / 2 - Real.pi) / 2 = Real.pi / 4 := by ring
    rw [← heq]
    exact isImproperCornerCollision_sub_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])⟩

/-- Non-tautology witness for `Dynamics.IsProperCornerCollision` (an improper corner collision at
an obtuse corner is not proper). -/
theorem exists_not_isProperCornerCollision : ∃ γ θ : ℝ, ¬ IsProperCornerCollision γ θ := by
  obtain ⟨γ, θ, hi⟩ := exists_isImproperCornerCollision
  exact ⟨γ, θ, fun hp ↦ not_isImproperCornerCollision_of_isProperCornerCollision hp hi⟩

/-- Non-tautology witness for `Dynamics.IsImproperCornerCollision` (a proper corner collision at an
acute corner is not improper). -/
theorem exists_not_isImproperCornerCollision : ∃ γ θ : ℝ, ¬ IsImproperCornerCollision γ θ := by
  obtain ⟨γ, θ, hp⟩ := exists_isProperCornerCollision
  exact ⟨γ, θ, not_isImproperCornerCollision_of_isProperCornerCollision hp⟩

end ProperImproperCollisions

section PhaseSpaceAndLiouville

/-- Cross-section phase space component $\mathcal{M}_i = [a, b] \times [-\pi / 2, \pi / 2]$ over a
wall interval $[a, b]$. -/
noncomputable def wallPhaseComponent (a b : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a b ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Definitional expansion of `Dynamics.wallPhaseComponent`. -/
lemma wallPhaseComponent_def (a b : ℝ) :
    wallPhaseComponent a b = Set.Icc a b ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := rfl

/-- Membership characterization for `Dynamics.wallPhaseComponent`. -/
@[simp, grind =]
lemma mem_wallPhaseComponent_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ wallPhaseComponent a b ↔
      (a ≤ p.1 ∧ p.1 ≤ b) ∧ (-(Real.pi / 2) ≤ p.2 ∧ p.2 ≤ Real.pi / 2) :=
  Iff.rfl

/-- Interior $\mathrm{int}(\mathcal{M}_i) = (a, b) \times (-\pi / 2, \pi / 2)$ of a wall
cross-section component. -/
noncomputable def wallPhaseInterior (a b : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo a b ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- Definitional expansion of `Dynamics.wallPhaseInterior`. -/
lemma wallPhaseInterior_def (a b : ℝ) :
    wallPhaseInterior a b = Set.Ioo a b ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := rfl

/-- Membership characterization for `Dynamics.wallPhaseInterior`. -/
@[simp, grind =]
lemma mem_wallPhaseInterior_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ wallPhaseInterior a b ↔
      (a < p.1 ∧ p.1 < b) ∧ (-(Real.pi / 2) < p.2 ∧ p.2 < Real.pi / 2) :=
  Iff.rfl

/-- Grazing collision set $S_{0,i} = [a, b] \times \{-\pi / 2, \pi / 2\}$ on a wall $[a, b]$. -/
noncomputable def wallGrazingSet (a b : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a b ×ˢ ({-(Real.pi / 2), Real.pi / 2} : Set ℝ)

/-- Definitional expansion of `Dynamics.wallGrazingSet`. -/
lemma wallGrazingSet_def (a b : ℝ) :
    wallGrazingSet a b = Set.Icc a b ×ˢ ({-(Real.pi / 2), Real.pi / 2} : Set ℝ) := rfl

/-- Membership characterization for `Dynamics.wallGrazingSet`. -/
@[simp, grind =]
lemma mem_wallGrazingSet_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ wallGrazingSet a b ↔
      (a ≤ p.1 ∧ p.1 ≤ b) ∧ (p.2 = -(Real.pi / 2) ∨ p.2 = Real.pi / 2) :=
  Iff.rfl

/-- Corner vertical singularity set $V_{0,i} = \{a, b\} \times [-\pi / 2, \pi / 2]$ on a wall
$[a, b]$. -/
noncomputable def wallCornerSet (a b : ℝ) : Set (ℝ × ℝ) :=
  ({a, b} : Set ℝ) ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Definitional expansion of `Dynamics.wallCornerSet`. -/
lemma wallCornerSet_def (a b : ℝ) :
    wallCornerSet a b = ({a, b} : Set ℝ) ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := rfl

/-- Membership characterization for `Dynamics.wallCornerSet`. -/
@[simp, grind =]
lemma mem_wallCornerSet_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ wallCornerSet a b ↔
      (p.1 = a ∨ p.1 = b) ∧ (-(Real.pi / 2) ≤ p.2 ∧ p.2 ≤ Real.pi / 2) :=
  Iff.rfl

/-- Primary singularity set $R_{0,i} = S_{0,i} \cup V_{0,i}$ combining grazing and corner
singularities on a wall $[a, b]$. -/
noncomputable def wallPrimarySingularitySet (a b : ℝ) : Set (ℝ × ℝ) :=
  wallGrazingSet a b ∪ wallCornerSet a b

/-- Definitional expansion of `Dynamics.wallPrimarySingularitySet`. -/
lemma wallPrimarySingularitySet_def (a b : ℝ) :
    wallPrimarySingularitySet a b = wallGrazingSet a b ∪ wallCornerSet a b := rfl

/-- Membership characterization for `Dynamics.wallPrimarySingularitySet`. -/
@[simp, grind =]
lemma mem_wallPrimarySingularitySet_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ wallPrimarySingularitySet a b ↔ p ∈ wallGrazingSet a b ∨ p ∈ wallCornerSet a b :=
  Iff.rfl

/-- Total boundary perimeter $L = \sum_{i \in I} (b_i - a_i)$ of a finite family of billiard
walls. -/
def billiardTotalPerimeter {ι : Type*} (I : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ i ∈ I, (b i - a i)

/-- Definitional expansion of `Dynamics.billiardTotalPerimeter`. -/
@[simp, grind =]
lemma billiardTotalPerimeter_apply {ι : Type*} (I : Finset ι) (a b : ι → ℝ) :
    billiardTotalPerimeter I a b = ∑ i ∈ I, (b i - a i) := rfl

/-- An empty family of billiard walls has zero total boundary perimeter. -/
lemma billiardTotalPerimeter_empty {ι : Type*} (a b : ι → ℝ) :
    billiardTotalPerimeter (∅ : Finset ι) a b = 0 := by
  simp [billiardTotalPerimeter_apply]

/-- Liouville normalization constant $C_\nu = (2 L)^{-1}$ associated to total boundary perimeter
$L \in \mathbb{R}$. -/
noncomputable def liouvilleNormConst (L : ℝ) : ℝ :=
  (2 * L)⁻¹

/-- Definitional expansion of `Dynamics.liouvilleNormConst`. -/
@[simp, grind =]
lemma liouvilleNormConst_apply (L : ℝ) : liouvilleNormConst L = (2 * L)⁻¹ := rfl

/-- Evaluation of `Dynamics.liouvilleNormConst` at degenerate perimeter $L = 0$. -/
lemma liouvilleNormConst_zero : liouvilleNormConst 0 = 0 := by
  simp [liouvilleNormConst_apply]

/-- Normalized Liouville cross-section density $\rho_\nu(\varphi) = C_\nu \cos \varphi =
\cos \varphi / (2 L)$. -/
noncomputable def liouvilleDensity (L φ : ℝ) : ℝ :=
  liouvilleNormConst L * Real.cos φ

/-- Definitional expansion of `Dynamics.liouvilleDensity` in terms of
`Dynamics.liouvilleNormConst`. -/
lemma liouvilleDensity_def (L φ : ℝ) :
    liouvilleDensity L φ = liouvilleNormConst L * Real.cos φ := rfl

/-- Explicit evaluation of `Dynamics.liouvilleDensity` as $(2 L)^{-1} \cos \varphi$. -/
@[simp, grind =]
lemma liouvilleDensity_apply (L φ : ℝ) :
    liouvilleDensity L φ = (2 * L)⁻¹ * Real.cos φ := rfl

/-- Division representation $\rho_\nu(\varphi) = \cos \varphi / (2 L)$ of
`Dynamics.liouvilleDensity`. -/
lemma liouvilleDensity_eq_div (L φ : ℝ) :
    liouvilleDensity L φ = Real.cos φ / (2 * L) := by
  rw [liouvilleDensity_apply, div_eq_inv_mul]

/-- Evaluation of `Dynamics.liouvilleDensity` at degenerate perimeter $L = 0$. -/
lemma liouvilleDensity_zero_left (φ : ℝ) : liouvilleDensity 0 φ = 0 := by
  simp [liouvilleDensity_apply]

/-- Evaluation of `Dynamics.liouvilleDensity` at normal incidence $\varphi = 0$. -/
lemma liouvilleDensity_zero_right (L : ℝ) : liouvilleDensity L 0 = (2 * L)⁻¹ := by
  simp [liouvilleDensity_apply]

/-- Even symmetry of `Dynamics.liouvilleDensity` in the collision angle $\varphi$. -/
lemma liouvilleDensity_neg (L φ : ℝ) : liouvilleDensity L (-φ) = liouvilleDensity L φ := by
  simp [liouvilleDensity_apply]

/-- Exact decomposition $\mathcal{M}_i = \mathrm{int}(\mathcal{M}_i) \cup R_{0,i}$ of a wall
cross-section component into its open interior and primary singularity set for $a \le b$. -/
theorem wallPhaseComponent_eq_interior_union_singularity {a b : ℝ} (hab : a ≤ b) :
    wallPhaseComponent a b = wallPhaseInterior a b ∪ wallPrimarySingularitySet a b := by
  ext ⟨r, φ⟩
  have hpi : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp only [Set.mem_union, mem_wallPhaseComponent_iff, mem_wallPhaseInterior_iff,
    mem_wallPrimarySingularitySet_iff, mem_wallGrazingSet_iff, mem_wallCornerSet_iff]
  constructor
  · rintro ⟨⟨har, hrb⟩, ⟨hlφ, huφ⟩⟩
    rcases lt_or_eq_of_le har with hlt_a | rfl
    · rcases lt_or_eq_of_le hrb with hlt_b | rfl
      · rcases lt_or_eq_of_le hlφ with hlt_l | rfl
        · rcases lt_or_eq_of_le huφ with hlt_u | rfl
          · exact Or.inl ⟨⟨hlt_a, hlt_b⟩, ⟨hlt_l, hlt_u⟩⟩
          · exact Or.inr (Or.inl ⟨⟨hlt_a.le, hlt_b.le⟩, Or.inr rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨hlt_a.le, hlt_b.le⟩, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨Or.inr rfl, ⟨hlφ, huφ⟩⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, ⟨hlφ, huφ⟩⟩)
  · rintro (⟨⟨har, hrb⟩, ⟨hlφ, huφ⟩⟩ | (⟨hr, rfl | rfl⟩ | ⟨rfl | rfl, hφ⟩))
    · exact ⟨⟨har.le, hrb.le⟩, ⟨hlφ.le, huφ.le⟩⟩
    · exact ⟨hr, ⟨le_rfl, hpi⟩⟩
    · exact ⟨hr, ⟨hpi, le_rfl⟩⟩
    · exact ⟨⟨le_rfl, hab⟩, hφ⟩
    · exact ⟨⟨hab, le_rfl⟩, hφ⟩

/-- Disjointness of `Dynamics.wallPhaseInterior` and `Dynamics.wallPrimarySingularitySet`. -/
theorem disjoint_wallPhaseInterior_wallPrimarySingularitySet (a b : ℝ) :
    Disjoint (wallPhaseInterior a b) (wallPrimarySingularitySet a b) := by
  rw [Set.disjoint_iff]
  rintro ⟨r, φ⟩ ⟨⟨⟨har, hrb⟩, ⟨hlφ, huφ⟩⟩, (⟨_, rfl | rfl⟩ | ⟨rfl | rfl, _⟩)⟩ <;> linarith

/-- Angular cosine integral $\int_{-\pi / 2}^{\pi / 2} \cos \varphi \, \mathrm{d}\varphi = 2$. -/
theorem intervalIntegral_cos_neg_pi_div_two_to_pi_div_two :
    (∫ φ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos φ) = 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ Real.hasDerivAt_sin φ)
    (Real.continuous_cos.intervalIntegrable _ _)]
  rw [Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Angular fiber integral $\int_{-\pi / 2}^{\pi / 2} \rho_\nu(\varphi) \, \mathrm{d}\varphi =
L^{-1}$ of `Dynamics.liouvilleDensity`. -/
theorem intervalIntegral_liouvilleDensity (L : ℝ) :
    (∫ φ in (-(Real.pi / 2))..(Real.pi / 2), liouvilleDensity L φ) = L⁻¹ := by
  simp only [liouvilleDensity_apply, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_neg_pi_div_two_to_pi_div_two]
  by_cases hL : L = 0
  · subst hL
    simp
  · field_simp [hL]

/-- Strict positivity of `Dynamics.liouvilleDensity` on $(-\pi / 2, \pi / 2)$ when $L > 0$. -/
theorem liouvilleDensity_pos_of_mem_Ioo {L φ : ℝ} (hL : 0 < L)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < liouvilleDensity L φ := by
  rw [liouvilleDensity_apply]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  positivity

/-- Non-negativity of `Dynamics.liouvilleDensity` on $[-\pi / 2, \pi / 2]$ when $L \ge 0$. -/
theorem liouvilleDensity_nonneg_of_mem_Icc {L φ : ℝ} (hL : 0 ≤ L)
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ liouvilleDensity L φ := by
  rw [liouvilleDensity_apply]
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  positivity

/-- Iterated interval integral of `Dynamics.liouvilleDensity` over a single wall $[a, b]$ equals
$(b - a) L^{-1}$. -/
theorem iterated_intervalIntegral_liouvilleDensity (L a b : ℝ) :
    (∫ _r in a..b, ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), liouvilleDensity L φ) =
      (b - a) * L⁻¹ := by
  rw [intervalIntegral_liouvilleDensity]
  simp

/-- Iterated interval integral normalization across a finite family of billiard walls:
$\sum_{i \in I} \int_{a_i}^{b_i} (\int_{-\pi / 2}^{\pi / 2} \rho_\nu(\varphi) \,
\mathrm{d}\varphi) \, \mathrm{d}r = 1$ whenever the total perimeter $L \ne 0$. -/
theorem sum_iterated_intervalIntegral_liouvilleDensity_eq_one {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ) (hL : billiardTotalPerimeter I a b ≠ 0) :
    (∑ i ∈ I, ∫ _r in (a i)..(b i),
        ∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
          liouvilleDensity (billiardTotalPerimeter I a b) φ) = 1 := by
  simp only [iterated_intervalIntegral_liouvilleDensity, ← Finset.sum_mul]
  rw [← billiardTotalPerimeter_apply]
  exact mul_inv_cancel₀ hL

/-- Two-dimensional product Lebesgue integral of `Dynamics.liouvilleDensity` over the cross-section
phase space component `Dynamics.wallPhaseComponent` equals $(b - a) L^{-1}$ whenever $a \le b$. -/
theorem setIntegral_wallPhaseComponent_liouvilleDensity (L : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ p in wallPhaseComponent a b, liouvilleDensity L p.2) = (b - a) * L⁻¹ := by
  have hpi : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hprod : (∫ p in wallPhaseComponent a b, liouvilleDensity L p.2) =
      (∫ _r in Set.Icc a b, (1 : ℝ)) *
        ∫ φ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2), liouvilleDensity L φ := by
    rw [wallPhaseComponent_def, MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    simpa [one_mul] using (MeasureTheory.setIntegral_prod_mul
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun _ : ℝ ↦ (1 : ℝ)) (fun φ : ℝ ↦ liouvilleDensity L φ)
      (Set.Icc a b) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))
  have hr : (∫ _r in Set.Icc a b, (1 : ℝ)) = b - a := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    simp
  have hφ : (∫ φ in Set.Icc (-(Real.pi / 2)) (Real.pi / 2), liouvilleDensity L φ) = L⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
    exact intervalIntegral_liouvilleDensity L
  rw [hprod, hr, hφ]

/-- Total 2D product Lebesgue Liouville measure across a finite family of walls $[a_i, b_i]$ with
$a_i \le b_i$ and nonzero total perimeter $L \ne 0$ sums to $1$. -/
theorem sum_setIntegral_wallPhaseComponent_liouvilleDensity_eq_one {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ) (hab : ∀ i ∈ I, a i ≤ b i) (hL : billiardTotalPerimeter I a b ≠ 0) :
    (∑ i ∈ I, ∫ p in wallPhaseComponent (a i) (b i),
        liouvilleDensity (billiardTotalPerimeter I a b) p.2) = 1 := by
  have hsum : (∑ i ∈ I, ∫ p in wallPhaseComponent (a i) (b i),
        liouvilleDensity (billiardTotalPerimeter I a b) p.2) =
      ∑ i ∈ I, (b i - a i) * (billiardTotalPerimeter I a b)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact setIntegral_wallPhaseComponent_liouvilleDensity _ (hab i hi)
  rw [hsum, ← Finset.sum_mul, ← billiardTotalPerimeter_apply]
  exact mul_inv_cancel₀ hL

/-- Jacobian determinant of the signed collision differential `Dynamics.billiardDiffSignedMatrix`
at $(\cos\varphi, \cos\varphi')$ when $\cos\varphi' \ne 0$. -/
theorem det_billiardDiffSignedMatrix_cos (τ κ κ' φ φ' : ℝ) (hc' : Real.cos φ' ≠ 0) :
    (billiardDiffSignedMatrix τ κ κ' (Real.cos φ) (Real.cos φ')).det =
      Real.cos φ / Real.cos φ' :=
  det_billiardDiffSignedMatrix τ κ κ' (Real.cos φ) (Real.cos φ') hc'

/-- Infinitesimal Jacobian invariance $\rho_\nu(\varphi') \det D_{\mathrm{signed}} =
\rho_\nu(\varphi)$ of `Dynamics.liouvilleDensity` under `Dynamics.billiardDiffSignedMatrix`
whenever $\cos\varphi' \ne 0$. -/
theorem liouvilleDensity_mul_det_billiardDiffSignedMatrix (L τ κ κ' φ φ' : ℝ)
    (hc' : Real.cos φ' ≠ 0) :
    liouvilleDensity L φ' *
        (billiardDiffSignedMatrix τ κ κ' (Real.cos φ) (Real.cos φ')).det =
      liouvilleDensity L φ := by
  rw [det_billiardDiffSignedMatrix_cos τ κ κ' φ φ' hc', liouvilleDensity_apply,
    liouvilleDensity_apply]
  field_simp [hc']

/-- Concrete two-wall witness on `Fin 2` demonstrating positive perimeter and unit total 2D
Liouville integral. -/
theorem exists_liouville_normalized_wall_family :
    ∃ (a b : Fin 2 → ℝ),
      (∀ i : Fin 2, a i < b i) ∧
      0 < billiardTotalPerimeter Finset.univ a b ∧
      (∑ i : Fin 2, ∫ p in wallPhaseComponent (a i) (b i),
        liouvilleDensity (billiardTotalPerimeter Finset.univ a b) p.2) = 1 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num, ?_, ?_⟩
  · simp [billiardTotalPerimeter_apply]
  · refine sum_setIntegral_wallPhaseComponent_liouvilleDensity_eq_one Finset.univ _ _
      (fun _ _ ↦ by norm_num) ?_
    simp [billiardTotalPerimeter_apply]

end PhaseSpaceAndLiouville

end Dynamics
