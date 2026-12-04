module

public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import TauCeti.LowDimTopology.Handlebody.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Concrete Bordered and Punctured Surfaces, Boundary Dehn Twists, and Conjugation Involutions

This module constructs a concrete geometric model `TopologicalSpace.StandardSurface g b n` of the
compact/punctured oriented surface $\Sigma_{g,n}^b$ of genus $g$, $b$ boundary components, and $n$
punctures on top of the closed handlebody frontier `frontier (TauCeti.handlebody g) ⊆ ℂ × ℝ`,
together with its bordered mapping class group, boundary annular collars and boundary Dehn twists,
and complex-conjugation orientation-reversing involutions.

## Main declarations

- `TopologicalSpace.closedSurface`, `TopologicalSpace.diskRadius`, `TopologicalSpace.diskCenter`,
  `TopologicalSpace.puncturePt`, `TopologicalSpace.standardSurfaceSet`,
  `TopologicalSpace.StandardSurface`, `TopologicalSpace.standardBoundaryComponent`,
  `TopologicalSpace.standardBoundary`, `TopologicalSpace.BorderedMappingClassGroup`,
  `TopologicalSpace.borderedMappingClassGroupZeroMulEquiv`
- `TopologicalSpace.boundaryCollar`, `TopologicalSpace.isAnnularCollar_boundaryCollar`,
  `TopologicalSpace.boundaryTwist`, `TopologicalSpace.commute_boundaryTwist`
- `TopologicalSpace.conjReflClosedHomeo`, `TopologicalSpace.conjReflHomeo`,
  `TopologicalSpace.conjReflBorderedHomeo`, `TopologicalSpace.conjReflPuncturedHomeo`,
  `TopologicalSpace.conjReflBorderedAut`, `TopologicalSpace.conjReflBorderedAut_boundaryTwist`,
  `TopologicalSpace.conjReflPunctured`, `TopologicalSpace.conjReflPunctured_sq`
-/

public section

noncomputable section

open Metric Set Topology

namespace TopologicalSpace

/-! ### 1. Standard Bordered and Punctured Surfaces -/

/-- The standard closed oriented surface of genus `g`, modeled as the frontier
$\partial H_g \subseteq \mathbb{C} \times \mathbb{R}$ of `TauCeti.handlebody g`. -/
abbrev closedSurface (g : ℕ) : Type := ↥(frontier (TauCeti.handlebody g))

/-- The base center `(g + 1 / 2 : ℂ)` inside the flat top disk of `TauCeti.planarSurface g`. -/
private def baseCenter (g : ℕ) : ℂ := (((g : ℝ) + 1 / 2 : ℝ) : ℂ)

/-- Real offset of the `k`-th slot among `m` total slots inside `(-1/8, 1/8)`. -/
private def slotOffset (m k : ℕ) : ℝ := ((2 * (k : ℝ) + 1) / (2 * (m : ℝ)) - 1 / 2) / 4

/-- Center of the `k`-th boundary disk or puncture slot on the real axis. -/
private def slotCenter (g b n k : ℕ) : ℂ :=
  (((g : ℝ) + 1 / 2 + slotOffset (b + n) k : ℝ) : ℂ)

/-- Common radius $r_{b,n} = \frac{1}{16(b + n + 1)}$ of the $b$ boundary disks on
`StandardSurface g b n`. -/
def diskRadius (b n : ℕ) : ℝ := 1 / (16 * (((b + n : ℕ) : ℝ) + 1))

/-- Definitional unfolding of `diskRadius`. -/
theorem diskRadius_def (b n : ℕ) :
    diskRadius b n = 1 / (16 * (((b + n : ℕ) : ℝ) + 1)) := by rfl

/-- `diskRadius b n` is strictly positive for all `b, n : ℕ`. -/
theorem diskRadius_pos (b n : ℕ) : 0 < diskRadius b n := by
  rw [diskRadius_def]; positivity

/-- `diskRadius 1 0 = diskRadius 0 1`. -/
theorem diskRadius_one_zero_eq_zero_one : diskRadius 1 0 = diskRadius 0 1 := by
  simp [diskRadius_def]

/-- Center of the `i`-th removed open boundary disk on the top face `t = 1`. -/
def diskCenter (g b n : ℕ) (i : Fin b) : ℂ := slotCenter g b n i.1

/-- Location of the `j`-th puncture on the top face `t = 1`. -/
def puncturePt (g b n : ℕ) (j : Fin n) : ℂ := slotCenter g b n (b + j.1)

/-- Every boundary disk center lies on the real axis. -/
@[simp] theorem diskCenter_im (g b n : ℕ) (i : Fin b) : (diskCenter g b n i).im = 0 := by
  simp [diskCenter, slotCenter]

/-- Every puncture lies on the real axis. -/
@[simp] theorem puncturePt_im (g b n : ℕ) (j : Fin n) : (puncturePt g b n j).im = 0 := by
  simp [puncturePt, slotCenter]

/-- Complex conjugation fixes every boundary disk center. -/
@[simp] theorem star_diskCenter (g b n : ℕ) (i : Fin b) :
    starRingEnd ℂ (diskCenter g b n i) = diskCenter g b n i := by
  rw [diskCenter, slotCenter, Complex.conj_ofReal]

/-- Complex conjugation fixes every puncture. -/
@[simp] theorem star_puncturePt (g b n : ℕ) (j : Fin n) :
    starRingEnd ℂ (puncturePt g b n j) = puncturePt g b n j := by
  rw [puncturePt, slotCenter, Complex.conj_ofReal]

/-- For `(b, n) = (1, 0)` and `(b, n) = (0, 1)`, the unique boundary disk center coincides with the
unique puncture point. -/
theorem diskCenter_one_zero_eq_puncturePt_zero_one (g : ℕ) :
    diskCenter g 1 0 0 = puncturePt g 0 1 0 := by
  simp [diskCenter, puncturePt, slotCenter, slotOffset]

private lemma handlebody_eq_prod (g : ℕ) :
    TauCeti.handlebody g = TauCeti.planarSurface g ×ˢ Icc (-1) 1 := by
  ext x; exact TauCeti.mem_handlebody

private lemma ball_baseCenter_subset_planarSurface (g : ℕ) :
    Metric.ball (baseCenter g) (1 / 4) ⊆ TauCeti.planarSurface g := by
  intro z hz
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  rw [TauCeti.mem_planarSurface]
  have hre : ((g : ℝ) + 1 / 4) < z.re := by
    have h1 : |z.re - ((g : ℝ) + 1 / 2)| ≤ ‖z - baseCenter g‖ := by
      simpa [baseCenter] using Complex.abs_re_le_norm (z - baseCenter g)
    have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
    linarith
  refine ⟨?_, fun k ↦ ?_⟩
  · have hnorm_base : ‖baseCenter g‖ = (g : ℝ) + 1 / 2 := by
      rw [baseCenter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖z‖ ≤ ‖z - baseCenter g‖ + ‖baseCenter g‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - baseCenter g) (baseCenter g)
    linarith
  · have hk : (k.1 : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast k.2
    have hdiff : 2⁻¹ ≤ z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ)) := by linarith
    have hre_le : |z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ))| ≤
        ‖z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ))
    exact hdiff.trans ((le_abs_self _).trans hre_le)

private lemma ball_baseCenter_subset_interior_planarSurface (g : ℕ) :
    Metric.ball (baseCenter g) (1 / 4) ⊆ interior (TauCeti.planarSurface g) :=
  interior_maximal (ball_baseCenter_subset_planarSurface g) Metric.isOpen_ball

/-- Every point of `TauCeti.planarSurface g` lifted to height `t = 1` lies on the handlebody
frontier `frontier (TauCeti.handlebody g)`. -/
theorem mem_frontier_handlebody_top {g : ℕ} {z : ℂ} (hz : z ∈ TauCeti.planarSurface g) :
    (z, (1 : ℝ)) ∈ frontier (TauCeti.handlebody g) := by
  rw [frontier, (TauCeti.isClosed_handlebody g).closure_eq, handlebody_eq_prod]
  refine ⟨⟨hz, by norm_num, le_rfl⟩, fun h ↦ ?_⟩
  rw [interior_prod_eq, interior_Icc] at h
  exact lt_irrefl (1 : ℝ) h.2.2

private lemma mem_frontier_handlebody_bottom {g : ℕ} {z : ℂ} (hz : z ∈ TauCeti.planarSurface g) :
    (z, (-1 : ℝ)) ∈ frontier (TauCeti.handlebody g) := by
  rw [frontier, (TauCeti.isClosed_handlebody g).closure_eq, handlebody_eq_prod]
  refine ⟨⟨hz, le_rfl, by norm_num⟩, fun h ↦ ?_⟩
  rw [interior_prod_eq, interior_Icc] at h
  exact lt_irrefl (-1 : ℝ) h.2.1

private lemma snd_eq_one_of_mem_interior_planarSurface {g : ℕ} {p : closedSurface g}
    (hz : p.1.1 ∈ interior (TauCeti.planarSurface g)) (ht : 0 ≤ p.1.2) : p.1.2 = 1 := by
  rcases p with ⟨q, hq⟩
  change q.1 ∈ interior (TauCeti.planarSurface g) at hz
  change 0 ≤ q.2 at ht
  have hmem : q ∈ closure (TauCeti.handlebody g) \ interior (TauCeti.handlebody g) := hq
  rw [(TauCeti.isClosed_handlebody g).closure_eq, handlebody_eq_prod,
    interior_prod_eq, interior_Icc] at hmem
  rcases hmem with ⟨⟨_, _, ht_hi⟩, hnot⟩
  by_contra hne
  exact hnot ⟨hz, by linarith, lt_of_le_of_ne ht_hi hne⟩

private lemma abs_slotOffset_lt {m k : ℕ} (hk : k < m) : |slotOffset m k| < 1 / 8 := by
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
  rw [slotOffset, abs_lt]
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) := by positivity
    linarith
  · have hlt : (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith

private lemma closedBall_slotCenter_subset_ball_baseCenter {g b n k : ℕ} (hk : k < b + n) :
    Metric.closedBall (slotCenter g b n k) (2 * diskRadius b n) ⊆
      Metric.ball (baseCenter g) (1 / 4) := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  rw [Metric.mem_ball, Complex.dist_eq]
  have hsub : slotCenter g b n k - baseCenter g = ((slotOffset (b + n) k : ℝ) : ℂ) := by
    simp [slotCenter, baseCenter]
  have hnorm_off : ‖slotCenter g b n k - baseCenter g‖ < 1 / 8 := by
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_slotOffset_lt hk
  have h2r : 2 * diskRadius b n ≤ 1 / 8 := by
    rw [diskRadius_def]
    have hden : (16 : ℝ) ≤ 16 * (((b + n : ℕ) : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) (b + n)]
    have hdiv : 1 / (16 * (((b + n : ℕ) : ℝ) + 1)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith
  have htri : ‖z - baseCenter g‖ ≤
      ‖z - slotCenter g b n k‖ + ‖slotCenter g b n k - baseCenter g‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (z - slotCenter g b n k)
      (slotCenter g b n k - baseCenter g)
  linarith

private lemma dist_slotCenter_gt_four_diskRadius {g b n k₁ k₂ : ℕ}
    (hk₁ : k₁ < b + n) (hne : k₁ ≠ k₂) :
    4 * diskRadius b n < dist (slotCenter g b n k₁) (slotCenter g b n k₂) := by
  have hm : (0 : ℝ) < ((b + n : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk₁)
  have hdiff : slotCenter g b n k₁ - slotCenter g b n k₂ =
      (((slotOffset (b + n) k₁ - slotOffset (b + n) k₂) : ℝ) : ℂ) := by
    simp [slotCenter]
  rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hgap : slotOffset (b + n) k₁ - slotOffset (b + n) k₂ =
      ((k₁ : ℝ) - (k₂ : ℝ)) / (4 * ((b + n : ℕ) : ℝ)) := by
    simp only [slotOffset]; field_simp; ring
  rw [hgap, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((b + n : ℕ) : ℝ))]
  have hk_abs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have h1 : 1 / (4 * ((b + n : ℕ) : ℝ)) ≤
      |(k₁ : ℝ) - (k₂ : ℝ)| / (4 * ((b + n : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hk_abs (by positivity)
  have h2 : 4 * diskRadius b n < 1 / (4 * ((b + n : ℕ) : ℝ)) := by
    rw [diskRadius_def]
    have hEq : 4 * (1 / (16 * (((b + n : ℕ) : ℝ) + 1))) =
        1 / (4 * (((b + n : ℕ) : ℝ) + 1)) := by field_simp; ring
    rw [hEq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact lt_of_lt_of_le h2 h1

private lemma disjoint_closedBall_slotCenter {g b n k₁ k₂ : ℕ}
    (hk₁ : k₁ < b + n) (hne : k₁ ≠ k₂) :
    Disjoint (Metric.closedBall (slotCenter g b n k₁) (2 * diskRadius b n))
      (Metric.closedBall (slotCenter g b n k₂) (2 * diskRadius b n)) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hdist := dist_slotCenter_gt_four_diskRadius (g := g) hk₁ hne
  have htri : dist (slotCenter g b n k₁) (slotCenter g b n k₂) ≤
      dist (slotCenter g b n k₁) z + dist z (slotCenter g b n k₂) := dist_triangle _ z _
  rw [Metric.mem_closedBall, dist_comm] at hz₁
  rw [Metric.mem_closedBall] at hz₂
  linarith

/-- The closed collar ball `closedBall (diskCenter g b n i) (2 * diskRadius b n)` lies inside
`interior (TauCeti.planarSurface g)`. -/
theorem closedBall_diskCenter_subset_interior_planarSurface (g b n : ℕ) (i : Fin b) :
    Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n) ⊆
      interior (TauCeti.planarSurface g) :=
  (closedBall_slotCenter_subset_ball_baseCenter (by omega)).trans
    (ball_baseCenter_subset_interior_planarSurface g)

/-- The closed collar ball `closedBall (puncturePt g b n j) (2 * diskRadius b n)` lies inside
`interior (TauCeti.planarSurface g)`. -/
theorem closedBall_puncturePt_subset_interior_planarSurface (g b n : ℕ) (j : Fin n) :
    Metric.closedBall (puncturePt g b n j) (2 * diskRadius b n) ⊆
      interior (TauCeti.planarSurface g) :=
  (closedBall_slotCenter_subset_ball_baseCenter (by omega)).trans
    (ball_baseCenter_subset_interior_planarSurface g)

/-- Any point of `closedSurface g` with nonnegative height whose complex coordinate lies in
`closedBall (diskCenter g b n i) (2 * diskRadius b n)` lies on the top face `t = 1`. -/
theorem snd_eq_one_of_mem_closedBall_diskCenter {g b n : ℕ} {i : Fin b} {p : closedSurface g}
    (hz : p.1.1 ∈ Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n))
    (ht : 0 ≤ p.1.2) : p.1.2 = 1 :=
  snd_eq_one_of_mem_interior_planarSurface
    (closedBall_diskCenter_subset_interior_planarSurface g b n i hz) ht

/-- Any point of `closedSurface g` with nonnegative height whose complex coordinate lies in
`closedBall (puncturePt g b n j) (2 * diskRadius b n)` lies on the top face `t = 1`. -/
theorem snd_eq_one_of_mem_closedBall_puncturePt {g b n : ℕ} {j : Fin n} {p : closedSurface g}
    (hz : p.1.1 ∈ Metric.closedBall (puncturePt g b n j) (2 * diskRadius b n))
    (ht : 0 ≤ p.1.2) : p.1.2 = 1 :=
  snd_eq_one_of_mem_interior_planarSurface
    (closedBall_puncturePt_subset_interior_planarSurface g b n j hz) ht

/-- Distinct boundary disk closed collar balls are pairwise disjoint. -/
theorem disjoint_closedBall_diskCenter {g b n : ℕ} {i₁ i₂ : Fin b} (hne : i₁ ≠ i₂) :
    Disjoint (Metric.closedBall (diskCenter g b n i₁) (2 * diskRadius b n))
      (Metric.closedBall (diskCenter g b n i₂) (2 * diskRadius b n)) :=
  disjoint_closedBall_slotCenter (by omega) (Fin.val_ne_of_ne hne)

/-- Every boundary disk closed collar ball is disjoint from every puncture closed collar ball. -/
theorem disjoint_closedBall_diskCenter_puncturePt (g b n : ℕ) (i : Fin b) (j : Fin n) :
    Disjoint (Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n))
      (Metric.closedBall (puncturePt g b n j) (2 * diskRadius b n)) :=
  disjoint_closedBall_slotCenter (by omega) (by omega)

/-- The subset of `closedSurface g` obtained by removing `b` pairwise disjoint open disks and `n`
punctures on the top face `t = 1`. -/
def standardSurfaceSet (g b n : ℕ) : Set (closedSurface g) :=
  {p | (∀ i : Fin b, ¬ (p.1.2 = 1 ∧ p.1.1 ∈ Metric.ball (diskCenter g b n i) (diskRadius b n))) ∧
    (∀ j : Fin n, p.1 ≠ (puncturePt g b n j, 1))}

/-- Definitional unfolding of `standardSurfaceSet`. -/
theorem standardSurfaceSet_def (g b n : ℕ) :
    standardSurfaceSet g b n =
      {p | (∀ i : Fin b,
          ¬ (p.1.2 = 1 ∧ p.1.1 ∈ Metric.ball (diskCenter g b n i) (diskRadius b n))) ∧
        (∀ j : Fin n, p.1 ≠ (puncturePt g b n j, 1))} := by rfl

/-- Membership criterion for `standardSurfaceSet`. -/
@[simp, grind =]
theorem mem_standardSurfaceSet_iff (g b n : ℕ) (p : closedSurface g) :
    p ∈ standardSurfaceSet g b n ↔
      (∀ i : Fin b, ¬ (p.1.2 = 1 ∧ p.1.1 ∈ Metric.ball (diskCenter g b n i) (diskRadius b n))) ∧
        (∀ j : Fin n, p.1 ≠ (puncturePt g b n j, 1)) := by rfl

/-- Removing the open disk `ball c₀ r` leaves a subset of the surface with only `c₀` removed. -/
theorem standardSurfaceSet_one_zero_subset_zero_one (g : ℕ) :
    standardSurfaceSet g 1 0 ⊆ standardSurfaceSet g 0 1 := by
  intro p hp
  rw [mem_standardSurfaceSet_iff] at hp ⊢
  refine ⟨fun i ↦ Fin.elim0 i, fun j heq ↦ ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  apply hp.1 0
  refine ⟨congrArg Prod.snd heq, ?_⟩
  rw [congrArg Prod.fst heq, ← diskCenter_one_zero_eq_puncturePt_zero_one]
  exact Metric.mem_ball_self (diskRadius_pos 1 0)

/-- Concrete geometric model of the oriented surface $\Sigma_{g,n}^b$ of genus `g`, `b` boundary
components, and `n` punctures. -/
abbrev StandardSurface (g b n : ℕ) : Type := ↥(standardSurfaceSet g b n)

/-- Every `StandardSurface g b n` is nonempty, witnessed by `(baseCenter g, -1)` on the bottom
face. -/
instance instNonemptyStandardSurface (g b n : ℕ) : Nonempty (StandardSurface g b n) := by
  have hmem : (baseCenter g, (-1 : ℝ)) ∈ frontier (TauCeti.handlebody g) :=
    mem_frontier_handlebody_bottom
      (ball_baseCenter_subset_planarSurface g (Metric.mem_ball_self (by norm_num)))
  refine ⟨⟨⟨(baseCenter g, -1), hmem⟩, ?_, ?_⟩⟩
  · intro _ ⟨h1, _⟩; norm_num at h1
  · intro _ h; have := congrArg Prod.snd h; norm_num at this

/-- The `i`-th boundary circle of `StandardSurface g b n`, lying at `‖z - c_i‖ = r` on `t = 1`. -/
def standardBoundaryComponent (g b n : ℕ) (i : Fin b) : Set (StandardSurface g b n) :=
  {x | x.1.1.2 = 1 ∧ x.1.1.1 ∈ Metric.sphere (diskCenter g b n i) (diskRadius b n)}

/-- Definitional unfolding of `standardBoundaryComponent`. -/
theorem standardBoundaryComponent_def (g b n : ℕ) (i : Fin b) :
    standardBoundaryComponent g b n i =
      {x | x.1.1.2 = 1 ∧ x.1.1.1 ∈ Metric.sphere (diskCenter g b n i) (diskRadius b n)} := by rfl

/-- Membership criterion for `standardBoundaryComponent`. -/
@[simp, grind =]
theorem mem_standardBoundaryComponent_iff (g b n : ℕ) (i : Fin b) (x : StandardSurface g b n) :
    x ∈ standardBoundaryComponent g b n i ↔
      x.1.1.2 = 1 ∧ x.1.1.1 ∈ Metric.sphere (diskCenter g b n i) (diskRadius b n) := by rfl

/-- The union $\partial \Sigma_{g,n}^b$ of all `b` boundary circles of `StandardSurface g b n`. -/
def standardBoundary (g b n : ℕ) : Set (StandardSurface g b n) :=
  ⋃ i : Fin b, standardBoundaryComponent g b n i

/-- Definitional unfolding of `standardBoundary`. -/
theorem standardBoundary_def (g b n : ℕ) :
    standardBoundary g b n = ⋃ i : Fin b, standardBoundaryComponent g b n i := by rfl

/-- Membership criterion for `standardBoundary`. -/
@[simp, grind =]
theorem mem_standardBoundary_iff (g b n : ℕ) (x : StandardSurface g b n) :
    x ∈ standardBoundary g b n ↔
      ∃ i : Fin b, x.1.1.2 = 1 ∧
        x.1.1.1 ∈ Metric.sphere (diskCenter g b n i) (diskRadius b n) := by
  simp [standardBoundary_def]

/-- When `b = 0`, `standardBoundary g 0 n` is empty. -/
@[simp] theorem standardBoundary_zero (g n : ℕ) : standardBoundary g 0 n = ∅ := by
  ext x; simp

/-- The bordered mapping class group $\mathrm{Mod}(\Sigma_{g,n}^b)$, defined as the relative
mapping class group fixing `standardBoundary g b n` pointwise. -/
abbrev BorderedMappingClassGroup (g b n : ℕ) : Type :=
  Homeomorph.RelMappingClassGroup (StandardSurface g b n) (standardBoundary g b n)

/-- When `b = 0`, `BorderedMappingClassGroup g 0 n` is canonically isomorphic to the extended
mapping class group `Homeomorph.MappingClassGroup (StandardSurface g 0 n)`. -/
def borderedMappingClassGroupZeroMulEquiv (g n : ℕ) :
    BorderedMappingClassGroup g 0 n ≃* Homeomorph.MappingClassGroup (StandardSurface g 0 n) :=
  (Homeomorph.RelMappingClassGroup.setCongr (standardBoundary_zero g n)).trans
    (Homeomorph.relMappingClassGroupEmptyMulEquiv (StandardSurface g 0 n))

/-- Evaluation of `borderedMappingClassGroupZeroMulEquiv` on a relative mapping class `mk f`. -/
@[simp, grind =]
theorem borderedMappingClassGroupZeroMulEquiv_apply (g n : ℕ)
    (f : fixingSubgroup (StandardSurface g 0 n ≃ₜ StandardSurface g 0 n)
      (standardBoundary g 0 n)) :
    borderedMappingClassGroupZeroMulEquiv g n (Homeomorph.RelMappingClassGroup.mk f) =
      Homeomorph.MappingClassGroup.mk (f : StandardSurface g 0 n ≃ₜ StandardSurface g 0 n) := by
  rw [borderedMappingClassGroupZeroMulEquiv, MulEquiv.trans_apply,
    Homeomorph.RelMappingClassGroup.setCongr_mk, Homeomorph.relMappingClassGroupEmptyMulEquiv_apply]

/-! ### 2. Boundary Annular Collars and Boundary Dehn Twists -/

private def collarComplex (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) : ℂ :=
  diskCenter g b n i + (((1 + p.2.1) * diskRadius b n : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)

private lemma norm_collarComplex_sub (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) :
    ‖collarComplex g b n i p - diskCenter g b n i‖ = (1 + p.2.1) * diskRadius b n := by
  have hpos : 0 ≤ (1 + p.2.1) * diskRadius b n :=
    mul_nonneg (by linarith [p.2.2.1]) (diskRadius_pos b n).le
  rw [collarComplex, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
    Circle.norm_coe, mul_one]

private lemma collarComplex_mem_closedBall (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) :
    collarComplex g b n i p ∈ Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n) := by
  rw [Metric.mem_closedBall, Complex.dist_eq, norm_collarComplex_sub]
  exact mul_le_mul_of_nonneg_right (by linarith [p.2.2.2]) (diskRadius_pos b n).le

private lemma collarComplex_mem_standardSurfaceSet (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) :
    ⟨(collarComplex g b n i p, 1), mem_frontier_handlebody_top
      (interior_subset (closedBall_diskCenter_subset_interior_planarSurface g b n i
        (collarComplex_mem_closedBall g b n i p)))⟩ ∈ standardSurfaceSet g b n := by
  rw [mem_standardSurfaceSet_iff]
  have hcb := collarComplex_mem_closedBall g b n i p
  refine ⟨fun i' ⟨_, hball⟩ ↦ ?_, fun j heq ↦ ?_⟩
  · by_cases hi : i' = i
    · subst hi
      rw [Metric.mem_ball, Complex.dist_eq, norm_collarComplex_sub] at hball
      have hge : diskRadius b n ≤ (1 + p.2.1) * diskRadius b n :=
        le_mul_of_one_le_left (diskRadius_pos b n).le (by linarith [p.2.2.1])
      linarith
    · exact Set.disjoint_left.mp (disjoint_closedBall_diskCenter (Ne.symm hi)) hcb
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (by linarith [diskRadius_pos b n]) hball))
  · have hz : collarComplex g b n i p = puncturePt g b n j := congrArg Prod.fst heq
    exact Set.disjoint_left.mp (disjoint_closedBall_diskCenter_puncturePt g b n i j) hcb
      (hz ▸ Metric.mem_closedBall_self (by linarith [diskRadius_pos b n]))

/-- Explicit annular collar `CompactAnnulus → StandardSurface g b n` around the `i`-th boundary
component, mapping `(θ, s)` to `(c_i + (1 + s) r e^{2π i θ}, 1)`. -/
def boundaryCollar (g b n : ℕ) (i : Fin b) : C(CompactAnnulus, StandardSurface g b n) where
  toFun p :=
    ⟨⟨(collarComplex g b n i p, 1), mem_frontier_handlebody_top
      (interior_subset (closedBall_diskCenter_subset_interior_planarSurface g b n i
        (collarComplex_mem_closedBall g b n i p)))⟩,
      collarComplex_mem_standardSurfaceSet g b n i p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _) _
    have hrad : Continuous fun p : CompactAnnulus ↦
        (((1 + p.2.1) * diskRadius b n : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
    exact continuous_const.add (hrad.mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)))

/-- Coordinates of `boundaryCollar g b n i p` in `ℂ × ℝ`. -/
@[simp, grind =]
theorem boundaryCollar_val_val (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) :
    ((boundaryCollar g b n i p).1 : ℂ × ℝ) =
      (diskCenter g b n i +
        (((1 + p.2.1) * diskRadius b n : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ), 1) := by rfl

/-- Every point in the image of `boundaryCollar g b n i` lies on the top face `t = 1` inside
`closedBall (diskCenter g b n i) (2 * diskRadius b n)`. -/
theorem boundaryCollar_mem_closedBall (g b n : ℕ) (i : Fin b) (p : CompactAnnulus) :
    (boundaryCollar g b n i p).1.1.1 ∈
      Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n) :=
  collarComplex_mem_closedBall g b n i p

private lemma injective_boundaryCollar (g b n : ℕ) (i : Fin b) :
    Function.Injective (boundaryCollar g b n i) := by
  intro p₁ p₂ heq
  have hz : collarComplex g b n i p₁ = collarComplex g b n i p₂ :=
    congrArg (fun x : StandardSurface g b n ↦ x.1.1.1) heq
  have hr : 0 < diskRadius b n := diskRadius_pos b n
  have hnorm : (1 + p₁.2.1) * diskRadius b n = (1 + p₂.2.1) * diskRadius b n := by
    rw [← norm_collarComplex_sub g b n i p₁, ← norm_collarComplex_sub g b n i p₂, hz]
  have hs : p₁.2 = p₂.2 := Subtype.ext (by nlinarith)
  have hsub : (((1 + p₁.2.1) * diskRadius b n : ℝ) : ℂ) * (AddCircle.toCircle p₁.1 : ℂ) =
      (((1 + p₁.2.1) * diskRadius b n : ℝ) : ℂ) * (AddCircle.toCircle p₂.1 : ℂ) := by
    have h1 := congrArg (· - diskCenter g b n i) hz
    simpa [collarComplex, hs] using h1
  have hcoef_ne : (((1 + p₁.2.1) * diskRadius b n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by linarith [p₁.2.2.1]) hr).ne'
  have hcirc : (AddCircle.toCircle p₁.1 : ℂ) = (AddCircle.toCircle p₂.1 : ℂ) :=
    mul_left_cancel₀ hcoef_ne hsub
  have hθ : p₁.1 = p₂.1 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext hcirc)
  exact Prod.ext hθ hs

private lemma image_boundaryCollar_annulusInterior (g b n : ℕ) (i : Fin b) :
    boundaryCollar g b n i '' annulusInterior =
      {x : StandardSurface g b n |
        diskRadius b n < ‖x.1.1.1 - diskCenter g b n i‖ ∧
        ‖x.1.1.1 - diskCenter g b n i‖ < 2 * diskRadius b n ∧
        0 < x.1.1.2} := by
  ext x
  have hr : 0 < diskRadius b n := diskRadius_pos b n
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_annulusInterior_iff] at hp
    change diskRadius b n < ‖collarComplex g b n i p - diskCenter g b n i‖ ∧
      ‖collarComplex g b n i p - diskCenter g b n i‖ < 2 * diskRadius b n ∧ (0 : ℝ) < 1
    rw [norm_collarComplex_sub]
    exact ⟨by nlinarith, by nlinarith, zero_lt_one⟩
  · rintro ⟨hlo, hhi, ht⟩
    set ρ : ℝ := ‖x.1.1.1 - diskCenter g b n i‖
    have hρ_pos : 0 < ρ := lt_trans hr hlo
    have hcb : x.1.1.1 ∈ Metric.closedBall (diskCenter g b n i) (2 * diskRadius b n) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]; exact hhi.le
    have ht1 : x.1.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter hcb ht.le
    let s : Set.Icc (0 : ℝ) 1 := ⟨ρ / diskRadius b n - 1,
      by rw [sub_nonneg, one_le_div hr]; exact hlo.le,
      by rw [sub_le_iff_le_add, div_le_iff₀ hr]; linarith⟩
    let u : Circle := ⟨((ρ⁻¹ : ℝ) : ℂ) * (x.1.1.1 - diskCenter g b n i), by
      change dist (((ρ⁻¹ : ℝ) : ℂ) * (x.1.1.1 - diskCenter g b n i)) 0 = 1
      rw [dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      exact inv_mul_cancel₀ hρ_pos.ne'⟩
    let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
    refine ⟨(θ, s), ?_, ?_⟩
    · rw [mem_annulusInterior_iff]
      refine ⟨?_, ?_⟩
      · change 0 < ρ / diskRadius b n - 1; rw [sub_pos, one_lt_div hr]; exact hlo
      · change ρ / diskRadius b n - 1 < 1; rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]; linarith
    · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · change diskCenter g b n i +
            (((1 + (ρ / diskRadius b n - 1)) * diskRadius b n : ℝ) : ℂ) *
              (AddCircle.toCircle θ : ℂ) = x.1.1.1
        have hu : AddCircle.toCircle θ = u := by
          rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
          exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u
        have h1s : (1 + (ρ / diskRadius b n - 1)) * diskRadius b n = ρ := by
          field_simp [hr.ne']; ring
        rw [h1s, hu]
        change diskCenter g b n i + ((ρ : ℝ) : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) *
          (x.1.1.1 - diskCenter g b n i)) = x.1.1.1
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne', Complex.ofReal_one,
          one_mul, add_sub_cancel]
      · exact ht1.symm

/-- `boundaryCollar g b n i` is an admissible annular collar in
`(StandardSurface g b n, standardBoundary g b n)`. -/
theorem isAnnularCollar_boundaryCollar (g b n : ℕ) (i : Fin b) :
    IsAnnularCollar (standardBoundary g b n) (boundaryCollar g b n i) := by
  refine IsAnnularCollar.of_injective (injective_boundaryCollar g b n i) ?_ ?_
  · rw [image_boundaryCollar_annulusInterior]
    have hcont_norm : Continuous fun x : StandardSurface g b n ↦
        ‖x.1.1.1 - diskCenter g b n i‖ :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        continuous_const).norm
    have hcont_snd : Continuous fun x : StandardSurface g b n ↦ x.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (isOpen_lt continuous_const hcont_norm).inter
      ((isOpen_lt hcont_norm continuous_const).inter (isOpen_lt continuous_const hcont_snd))
  · rw [image_boundaryCollar_annulusInterior, Set.disjoint_left]
    rintro x ⟨hlo, hhi, _⟩ hxbd
    rw [mem_standardBoundary_iff] at hxbd
    obtain ⟨i', _, hsphere⟩ := hxbd
    by_cases hi : i' = i
    · subst hi
      rw [Metric.mem_sphere, Complex.dist_eq] at hsphere
      linarith
    · exact Set.disjoint_left.mp (disjoint_closedBall_diskCenter (Ne.symm hi))
        (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hhi.le)
        (Metric.closedBall_subset_closedBall (by linarith [diskRadius_pos b n])
          (Metric.sphere_subset_closedBall hsphere))

/-- The boundary Dehn twist around the `i`-th boundary component in
`BorderedMappingClassGroup g b n`. -/
def boundaryTwist (g b n : ℕ) (i : Fin b) : BorderedMappingClassGroup g b n :=
  (isAnnularCollar_boundaryCollar g b n i).dehnTwistClass 1

/-- Definitional unfolding of `boundaryTwist`. -/
theorem boundaryTwist_def (g b n : ℕ) (i : Fin b) :
    boundaryTwist g b n i = (isAnnularCollar_boundaryCollar g b n i).dehnTwistClass 1 := by rfl

/-- Boundary Dehn twists around any two boundary components commute in
`BorderedMappingClassGroup g b n`. -/
theorem commute_boundaryTwist (g b n : ℕ) (i j : Fin b) :
    Commute (boundaryTwist g b n i) (boundaryTwist g b n j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · refine IsAnnularCollar.commute_dehnTwistClass_of_disjoint
      (isAnnularCollar_boundaryCollar g b n i) (isAnnularCollar_boundaryCollar g b n j) ?_ 1 1
    rw [image_boundaryCollar_annulusInterior, image_boundaryCollar_annulusInterior,
      Set.disjoint_left]
    rintro x ⟨_, hhi₁, _⟩ ⟨_, hhi₂, _⟩
    exact Set.disjoint_left.mp (disjoint_closedBall_diskCenter hij)
      (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hhi₁.le)
      (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hhi₂.le)

/-! ### 3. Complex-Conjugation Orientation-Reversing Involutions -/

private def conjProdHomeo : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)

private lemma conjProdHomeo_mem_planarSurface {g : ℕ} {z : ℂ} :
    starRingEnd ℂ z ∈ TauCeti.planarSurface g ↔ z ∈ TauCeti.planarSurface g := by
  simp only [TauCeti.mem_planarSurface, Complex.norm_conj]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have h : ‖starRingEnd ℂ z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ =
      ‖z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ := by
    calc ‖starRingEnd ℂ z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖
        = ‖starRingEnd ℂ (z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ))‖ := by
          rw [map_sub, Complex.conj_ofReal]
      _ = ‖z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ := Complex.norm_conj _
  rw [h]

private lemma image_conjProdHomeo_handlebody (g : ℕ) :
    conjProdHomeo '' TauCeti.handlebody g = TauCeti.handlebody g := by
  ext ⟨z, t⟩
  constructor
  · rintro ⟨⟨w, s⟩, hmem, hEq⟩
    rw [TauCeti.mem_handlebody] at hmem ⊢
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨conjProdHomeo_mem_planarSurface.mpr hmem.1, hmem.2⟩
  · intro hmem
    rw [TauCeti.mem_handlebody] at hmem
    refine ⟨(starRingEnd ℂ z, t), ?_, ?_⟩
    · rw [TauCeti.mem_handlebody]
      exact ⟨conjProdHomeo_mem_planarSurface.mpr hmem.1, hmem.2⟩
    · simp [conjProdHomeo]

private lemma conjProdHomeo_mem_frontier_handlebody {g : ℕ} {p : ℂ × ℝ}
    (hp : p ∈ frontier (TauCeti.handlebody g)) :
    conjProdHomeo p ∈ frontier (TauCeti.handlebody g) := by
  have hfr :
      conjProdHomeo '' frontier (TauCeti.handlebody g) = frontier (TauCeti.handlebody g) := by
    rw [conjProdHomeo.image_frontier, image_conjProdHomeo_handlebody]
  rw [← hfr]
  exact ⟨p, hp, rfl⟩

/-- Complex-conjugation involution `(z, t) ↦ (conj z, t)` on `closedSurface g`. -/
def conjReflClosedHomeo (g : ℕ) : closedSurface g ≃ₜ closedSurface g where
  toFun p := ⟨conjProdHomeo p.1, conjProdHomeo_mem_frontier_handlebody p.2⟩
  invFun p := ⟨conjProdHomeo p.1, conjProdHomeo_mem_frontier_handlebody p.2⟩
  left_inv p := Subtype.ext (by ext <;> simp [conjProdHomeo])
  right_inv p := Subtype.ext (by ext <;> simp [conjProdHomeo])
  continuous_toFun := (conjProdHomeo.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (conjProdHomeo.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coordinates of `conjReflClosedHomeo g p`. -/
@[simp, grind =]
theorem conjReflClosedHomeo_val (g : ℕ) (p : closedSurface g) :
    (conjReflClosedHomeo g p).1 = (starRingEnd ℂ p.1.1, p.1.2) := by rfl

/-- Complex conjugation preserves `standardSurfaceSet g b n`. -/
theorem conjReflClosedHomeo_mem_standardSurfaceSet {g b n : ℕ} {p : closedSurface g}
    (hp : p ∈ standardSurfaceSet g b n) :
    conjReflClosedHomeo g p ∈ standardSurfaceSet g b n := by
  rw [mem_standardSurfaceSet_iff] at hp ⊢
  refine ⟨fun i ⟨ht, hball⟩ ↦ hp.1 i ⟨ht, ?_⟩, fun j heq ↦ hp.2 j ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq] at hball ⊢
    have h : ‖starRingEnd ℂ p.1.1 - diskCenter g b n i‖ = ‖p.1.1 - diskCenter g b n i‖ := by
      calc ‖starRingEnd ℂ p.1.1 - diskCenter g b n i‖
          = ‖starRingEnd ℂ (p.1.1 - diskCenter g b n i)‖ := by
            rw [map_sub, star_diskCenter]
        _ = ‖p.1.1 - diskCenter g b n i‖ := Complex.norm_conj _
    rwa [← h]
  · rcases Prod.mk.inj heq with ⟨hz, ht⟩
    apply Prod.ext
    · have := congrArg (starRingEnd ℂ) hz
      simpa [star_puncturePt] using this
    · exact ht

/-- Complex-conjugation self-homeomorphism `(z, t) ↦ (conj z, t)` on `StandardSurface g b n`. -/
def conjReflHomeo (g b n : ℕ) : StandardSurface g b n ≃ₜ StandardSurface g b n where
  toFun x := ⟨conjReflClosedHomeo g x.1, conjReflClosedHomeo_mem_standardSurfaceSet x.2⟩
  invFun x := ⟨conjReflClosedHomeo g x.1, conjReflClosedHomeo_mem_standardSurfaceSet x.2⟩
  left_inv x := Subtype.ext (Subtype.ext (by ext <;> simp))
  right_inv x := Subtype.ext (Subtype.ext (by ext <;> simp))
  continuous_toFun := ((conjReflClosedHomeo g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((conjReflClosedHomeo g).continuous.comp continuous_subtype_val).subtype_mk _

/-- Coordinates of `conjReflHomeo g b n x`. -/
@[simp, grind =]
theorem conjReflHomeo_val_val (g b n : ℕ) (x : StandardSurface g b n) :
    ((conjReflHomeo g b n x).1 : ℂ × ℝ) = (starRingEnd ℂ x.1.1.1, x.1.1.2) := by rfl

/-- `conjReflHomeo g b n` is an involution (`symm = self`). -/
@[simp] theorem conjReflHomeo_symm (g b n : ℕ) :
    (conjReflHomeo g b n).symm = conjReflHomeo g b n := by rfl

/-- `conjReflHomeo g b n * conjReflHomeo g b n = 1`. -/
@[simp] theorem conjReflHomeo_mul_self (g b n : ℕ) :
    conjReflHomeo g b n * conjReflHomeo g b n = 1 := by
  ext x : 1; exact (conjReflHomeo g b n).left_inv x

/-- Complex-conjugation reflection on the once-bordered surface `StandardSurface g 1 0`. -/
abbrev conjReflBorderedHomeo (g : ℕ) : StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0 :=
  conjReflHomeo g 1 0

/-- Complex-conjugation reflection on the once-punctured surface `StandardSurface g 0 1`. -/
abbrev conjReflPuncturedHomeo (g : ℕ) : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1 :=
  conjReflHomeo g 0 1

/-- Complex-conjugation reflection maps `standardBoundary g b n` onto itself. -/
theorem image_conjReflHomeo_standardBoundary (g b n : ℕ) :
    conjReflHomeo g b n '' standardBoundary g b n = standardBoundary g b n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_standardBoundary_iff] at hy ⊢
    obtain ⟨i, ht, hs⟩ := hy
    refine ⟨i, ht, ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at hs ⊢
    change ‖starRingEnd ℂ y.1.1.1 - diskCenter g b n i‖ = diskRadius b n
    rw [← star_diskCenter g b n i, ← map_sub, Complex.norm_conj]
    exact hs
  · intro hx
    refine ⟨conjReflHomeo g b n x, ?_, (conjReflHomeo g b n).right_inv x⟩
    rw [mem_standardBoundary_iff] at hx ⊢
    obtain ⟨i, ht, hs⟩ := hx
    refine ⟨i, ht, ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at hs ⊢
    change ‖starRingEnd ℂ x.1.1.1 - diskCenter g b n i‖ = diskRadius b n
    rw [← star_diskCenter g b n i, ← map_sub, Complex.norm_conj]
    exact hs

/-- Conjugation by `conjReflBorderedHomeo g` preserves the boundary-fixing subgroup of
`StandardSurface g 1 0`. -/
theorem homeoCongr_conjReflBorderedHomeo_mem_fixingSubgroup (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0)
      (standardBoundary g 1 0)) :
    Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1 ∈
      fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0)
        (standardBoundary g 1 0) := by
  have h := Homeomorph.homeoCongr_mem_fixingSubgroup (conjReflBorderedHomeo g) f
  rwa [image_conjReflHomeo_standardBoundary g 1 0] at h

/-- Conjugation by `conjReflBorderedHomeo g` induces an involutive group automorphism of
`BorderedMappingClassGroup g 1 0`. -/
def conjReflBorderedAut (g : ℕ) :
    BorderedMappingClassGroup g 1 0 ≃* BorderedMappingClassGroup g 1 0 :=
  (Homeomorph.RelMappingClassGroup.congr (conjReflBorderedHomeo g) (standardBoundary g 1 0)).trans
    (Homeomorph.RelMappingClassGroup.setCongr (image_conjReflHomeo_standardBoundary g 1 0))

/-- Evaluation of `conjReflBorderedAut g` on a relative mapping class `mk f`. -/
@[simp, grind =]
theorem conjReflBorderedAut_mk (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0)
      (standardBoundary g 1 0)) :
    conjReflBorderedAut g (Homeomorph.RelMappingClassGroup.mk f) =
      Homeomorph.RelMappingClassGroup.mk
        ⟨Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1,
          homeoCongr_conjReflBorderedHomeo_mem_fixingSubgroup g f⟩ := by
  rw [conjReflBorderedAut, MulEquiv.trans_apply, Homeomorph.RelMappingClassGroup.congr_mk,
    Homeomorph.RelMappingClassGroup.setCongr_mk]

/-- `conjReflBorderedAut g` is an involution. -/
@[simp] theorem conjReflBorderedAut_symm (g : ℕ) :
    (conjReflBorderedAut g).symm = conjReflBorderedAut g := by
  ext x
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective (standardBoundary g 1 0) x
  apply (conjReflBorderedAut g).injective
  rw [MulEquiv.apply_symm_apply, conjReflBorderedAut_mk, conjReflBorderedAut_mk]
  congr 1; apply Subtype.ext; apply Homeomorph.ext; intro y
  simp only [Homeomorph.homeoCongr_apply_apply, conjReflHomeo_symm]
  have hinv : ∀ z : StandardSurface g 1 0, conjReflHomeo g 1 0 (conjReflHomeo g 1 0 z) = z :=
    fun z ↦ (conjReflHomeo g 1 0).left_inv z
  rw [hinv, hinv]

/-- The mapping class of the complex-conjugation reflection on `StandardSurface g 0 1`. -/
def conjReflPunctured (g : ℕ) : Homeomorph.MappingClassGroup (StandardSurface g 0 1) :=
  Homeomorph.MappingClassGroup.mk (conjReflPuncturedHomeo g)

/-- Definitional unfolding of `conjReflPunctured`. -/
theorem conjReflPunctured_def (g : ℕ) :
    conjReflPunctured g = Homeomorph.MappingClassGroup.mk (conjReflPuncturedHomeo g) := by rfl

/-- `conjReflPunctured g` has order dividing `2`. -/
@[simp] theorem conjReflPunctured_sq (g : ℕ) : conjReflPunctured g ^ 2 = 1 := by
  rw [sq, conjReflPunctured_def, ← map_mul, conjReflHomeo_mul_self, map_one]

private lemma star_coe_toCircle (θ : AddCircle (1 : ℝ)) :
    starRingEnd ℂ (AddCircle.toCircle θ : ℂ) = (AddCircle.toCircle (-θ) : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private lemma conjReflBorderedHomeo_boundaryCollar (g : ℕ) (p : CompactAnnulus) :
    conjReflBorderedHomeo g (boundaryCollar g 1 0 0 p) =
      boundaryCollar g 1 0 0 (-p.1, p.2) := by
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · change starRingEnd ℂ (diskCenter g 1 0 0 +
      (((1 + p.2.1) * diskRadius 1 0 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)) =
      diskCenter g 1 0 0 +
        (((1 + p.2.1) * diskRadius 1 0 : ℝ) : ℂ) * (AddCircle.toCircle (-p.1) : ℂ)
    rw [map_add, map_mul, star_diskCenter, Complex.conj_ofReal, star_coe_toCircle]
  · rfl

/-- Conjugating the boundary Dehn twist by complex conjugation inverts it:
`conjReflBorderedAut g (boundaryTwist g 1 0 0) = (boundaryTwist g 1 0 0)⁻¹`. -/
theorem conjReflBorderedAut_boundaryTwist (g : ℕ) :
    conjReflBorderedAut g (boundaryTwist g 1 0 0) = (boundaryTwist g 1 0 0)⁻¹ := by
  have hcol := isAnnularCollar_boundaryCollar g 1 0 0
  rw [boundaryTwist_def, IsAnnularCollar.dehnTwistClass_def, conjReflBorderedAut_mk,
    ← IsAnnularCollar.dehnTwistClass_def, ← IsAnnularCollar.dehnTwistClass_neg,
    IsAnnularCollar.dehnTwistClass_def]
  congr 1; apply Subtype.ext; apply Homeomorph.ext; intro x
  simp only [IsAnnularCollar.coe_relTwist, Homeomorph.homeoCongr_apply_apply, conjReflHomeo_symm]
  by_cases hx : x ∈ Set.range (boundaryCollar g 1 0 0)
  · obtain ⟨p, rfl⟩ := hx
    rw [conjReflBorderedHomeo_boundaryCollar, hcol.twistHomeomorph_apply_collar,
      conjReflBorderedHomeo_boundaryCollar, hcol.twistHomeomorph_apply_collar]
    congr 1
    apply Prod.ext
    · simp only [annulusTwistHomeo_apply, neg_add_rev, neg_neg, Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul]
      rw [← AddCircle.coe_neg, add_comm]
    · rfl
  · have hcx : conjReflBorderedHomeo g x ∉ Set.range (boundaryCollar g 1 0 0) := by
      rintro ⟨p, hp⟩
      apply hx
      refine ⟨(-p.1, p.2), ?_⟩
      rw [← conjReflBorderedHomeo_boundaryCollar, hp]
      exact (conjReflBorderedHomeo g).left_inv x
    rw [hcol.twistHomeomorph_apply_of_notMem_range 1 hcx,
      hcol.twistHomeomorph_apply_of_notMem_range (-1) hx]
    exact (conjReflBorderedHomeo g).left_inv x

end TopologicalSpace

namespace PaperLib.Topology.SurfaceMappingClass

/-- Real coordinate of the `i`-th removed boundary disk center on `StandardSurface g b n`. -/
theorem diskCenter_re (g b n : ℕ) (i : Fin b) :
    (TopologicalSpace.diskCenter g b n i).re =
      (g : ℝ) + 1 / 2 + ((2 * (i.1 : ℝ) + 1) / (2 * ((b + n : ℕ) : ℝ)) - 1 / 2) / 4 := by
  rw [TopologicalSpace.diskCenter, TopologicalSpace.slotCenter, Complex.ofReal_re,
    TopologicalSpace.slotOffset]

/-- Real coordinate of the `j`-th puncture on `StandardSurface g b n`. -/
theorem puncturePt_re (g b n : ℕ) (j : Fin n) :
    (TopologicalSpace.puncturePt g b n j).re =
      (g : ℝ) + 1 / 2 +
        ((2 * ((b + j.1 : ℕ) : ℝ) + 1) / (2 * ((b + n : ℕ) : ℝ)) - 1 / 2) / 4 := by
  rw [TopologicalSpace.puncturePt, TopologicalSpace.slotCenter, Complex.ofReal_re,
    TopologicalSpace.slotOffset]

end PaperLib.Topology.SurfaceMappingClass

