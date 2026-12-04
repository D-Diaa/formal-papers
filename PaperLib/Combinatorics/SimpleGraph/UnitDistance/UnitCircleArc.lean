module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Circle Arc Drawings of Planar Unit-Distance Graphs

This module develops the geometric and combinatorial unit-circle arc drawing machinery underlying
the crossing-number method of Székely (1997) and Ágoston–Pálvölgyi (2022) for finite planar
unit-distance graphs.

Given a finite point set $P \subset \mathbb{C}$, each center $c \in P$ with unit-distance
neighborhood $N_P(c) = \{q \in P : |q - c| = 1\}$ of cardinality at least $3$ determines a cyclic
partition of the unit circle $S^1(c) \setminus N_P(c)$ into $|N_P(c)|$ pairwise disjoint open
circular arcs whose endpoints are distinct points of $P$ and whose open interiors avoid $P$.
Collecting these arcs over all centers in $P$ produces a finite family of simple circular arcs
of parallel multiplicity at most $2$ satisfying the sharp Ágoston–Pálvölgyi crossing bound.

## Main definitions

* `PaperLib.SimpleGraph.euclidPlaneToComplex`: linear isometry equivalence
  `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
* `PaperLib.SimpleGraph.unitCirclePointAt`: point $c + e^{i\theta}$ on the unit circle centered
  at $c$.
* `PaperLib.SimpleGraph.unitCircleArcPath`: continuous injective circular-arc path from
  `unitCirclePointAt c α` to `unitCirclePointAt c β` for $0 < \beta - \alpha < 2\pi$.
* `PaperLib.SimpleGraph.unitNeighbors`: unit-distance neighborhood of a point in a finite set
  `P : Finset ℂ`.
* `PaperLib.SimpleGraph.UnitCircleArc`: structured record representing a proper circular arc on a
  unit circle in `ℂ`.
* `PaperLib.SimpleGraph.centerUnitCircleArcs`: the cyclic family of unit-circle arcs around a
  center of unit-distance degree at least $3$.
* `PaperLib.SimpleGraph.finsetUnitCircleArcs`: the disjoint union of `centerUnitCircleArcs P c`
  over all $c \in P$.
* `PaperLib.SimpleGraph.crossingPairs`: the finite set of unordered pairs of distinct arcs with
  intersecting open interiors.

## Main results

* `PaperLib.SimpleGraph.unitCircleArcPath_injective`,
  `PaperLib.SimpleGraph.mem_unitCircleArcPath_image_Ioo_iff`, and
  `PaperLib.SimpleGraph.disjoint_unitCircleArcPath_image_Ioo`: injectivity, trace, and
  disjointness of open unit-circle arcs.
* `PaperLib.SimpleGraph.ncard_complex_unitCircle_inter_le_two`: two distinct unit circles in `ℂ`
  intersect in at most two points.
* `PaperLib.SimpleGraph.card_centerUnitCircleArcs` and
  `PaperLib.SimpleGraph.card_finsetUnitCircleArcs_of_min_deg_three`: cardinality formulas for the
  unit-circle arc family.
* `PaperLib.SimpleGraph.unitCircleArc_mem_points_notMem_interior` and
  `PaperLib.SimpleGraph.unitCircleArc_disjoint_interior_same_center`: vertex avoidance and
  same-center interior disjointness.
* `PaperLib.SimpleGraph.card_finsetUnitCircleArcs_with_endpoints_le_two`: at most two arcs share
  any unordered pair of endpoints.
* `PaperLib.SimpleGraph.crossingPairs_add_sum_choose_le` and
  `PaperLib.SimpleGraph.crossingPairs_add_sum_choose_le_of_min_deg_three`: the sharp
  Ágoston–Pálvölgyi crossing upper bound.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*,
  Combinatorics, Probability and Computing **6** (1997), no. 3, 353–358.
* P. Ágoston and D. Pálvölgyi, *An improved constant factor for the unit distance problem*,
  Discrete & Computational Geometry **68** (2022), 277–295.
-/

namespace PaperLib.SimpleGraph

public section

/-! ### Identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ` -/

/-- The canonical `ℝ`-linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`
via `x ↦ x 0 + x 1 * I`. -/
noncomputable def euclidPlaneToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.mk
    { toFun := fun x ↦ ⟨x 0, x 1⟩
      invFun := fun z ↦ WithLp.toLp 2 ![z.re, z.im]
      map_add' := fun x y ↦ by
        apply Complex.ext <;> simp
      map_smul' := fun r x ↦ by
        apply Complex.ext <;> simp
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun z ↦ by
        apply Complex.ext <;> rfl }
    (fun x ↦ by
      change ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖
      have h1 : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (⟨x 0, x 1⟩ : ℂ), norm_nonneg x])

@[simp]
theorem euclidPlaneToComplex_apply_re (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidPlaneToComplex x).re = x 0 := by rfl

@[simp]
theorem euclidPlaneToComplex_apply_im (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidPlaneToComplex x).im = x 1 := by rfl

@[simp]
theorem euclidPlaneToComplex_symm_apply_zero (z : ℂ) :
    euclidPlaneToComplex.symm z 0 = z.re := by rfl

@[simp]
theorem euclidPlaneToComplex_symm_apply_one (z : ℂ) :
    euclidPlaneToComplex.symm z 1 = z.im := by rfl

/-! ### Unit-circle parametrization and circular-arc paths -/

/-- The point `c + exp (θ * I)` at angle `θ` on the unit circle centered at `c : ℂ`. -/
@[expose]
noncomputable def unitCirclePointAt (c : ℂ) (θ : ℝ) : ℂ :=
  c + Complex.exp (θ * Complex.I)

@[simp]
theorem dist_unitCirclePointAt (c : ℂ) (θ : ℝ) :
    dist (unitCirclePointAt c θ) c = 1 := by
  simp [unitCirclePointAt, dist_eq_norm, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem unitCirclePointAt_add_two_pi (c : ℂ) (θ : ℝ) :
    unitCirclePointAt c (θ + 2 * Real.pi) = unitCirclePointAt c θ := by
  unfold unitCirclePointAt
  congr 1
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, mul_one]

/-- Every point on the unit circle centered at `c` is recovered from the argument of `z - c`. -/
theorem unitCirclePointAt_eq_of_dist_eq_one {c z : ℂ} (h : dist z c = 1) :
    unitCirclePointAt c (Complex.arg (z - c)) = z := by
  have hnorm : ‖z - c‖ = 1 := by simpa [dist_eq_norm] using h
  have hpol := Complex.norm_mul_exp_arg_mul_I (z - c)
  rw [hnorm, Complex.ofReal_one, one_mul] at hpol
  simp [unitCirclePointAt, hpol]

private theorem exp_ofReal_mul_I_eq_iff {θ₁ θ₂ : ℝ} :
    Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) ↔
      ∃ k : ℤ, θ₁ = θ₂ + k * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : ((θ₁ : ℂ) - ((θ₂ + k * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast
      linear_combination hk
    have h2 : (θ₁ : ℂ) = ((θ₂ + k * (2 * Real.pi) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hI)
    exact Complex.ofReal_injective h2
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private theorem unitCirclePointAt_eq_of_abs_sub_lt_two_pi {c : ℂ} {θ₁ θ₂ : ℝ}
    (hpt : unitCirclePointAt c θ₁ = unitCirclePointAt c θ₂)
    (hdiff : |θ₁ - θ₂| < 2 * Real.pi) : θ₁ = θ₂ := by
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    add_left_cancel hpt
  obtain ⟨k, hk⟩ := exp_ofReal_mul_I_eq_iff.mp hexp
  have hpi : 0 < 2 * Real.pi := by positivity
  have habs : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    have h1 : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by linarith
    rw [h1, abs_mul, abs_of_pos hpi] at hdiff
    exact hdiff
  have hk1 : |(k : ℝ)| < 1 := by nlinarith
  have hk0 : k = 0 := by
    have hbounds : (-1 : ℤ) < k ∧ k < 1 := by
      have := abs_lt.mp hk1
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

/-- The continuous circular-arc path from `unitCirclePointAt c α` to `unitCirclePointAt c β`
along the unit circle centered at `c`, for `α < β` with `β - α < 2 * π`. -/
noncomputable def unitCircleArcPath (c : ℂ) {α β : ℝ} (_hαβ : α < β)
    (_hspan : β - α < 2 * Real.pi) :
    _root_.Path (unitCirclePointAt c α) (unitCirclePointAt c β) where
  toFun t := unitCirclePointAt c ((1 - (t : ℝ)) * α + (t : ℝ) * β)
  continuous_toFun := by
    unfold unitCirclePointAt
    fun_prop
  source' := by simp
  target' := by simp

theorem unitCircleArcPath_apply (c : ℂ) {α β : ℝ} (hαβ : α < β)
    (hspan : β - α < 2 * Real.pi) (t : unitInterval) :
    unitCircleArcPath c hαβ hspan t =
      unitCirclePointAt c ((1 - (t : ℝ)) * α + (t : ℝ) * β) := by rfl

/-- Every point on `unitCircleArcPath` lies at distance `1` from the center `c`. -/
theorem unitCircleArcPath_dist_center (c : ℂ) {α β : ℝ} (hαβ : α < β)
    (hspan : β - α < 2 * Real.pi) (t : unitInterval) :
    dist (unitCircleArcPath c hαβ hspan t) c = 1 :=
  dist_unitCirclePointAt c _

/-- A circular-arc path of angular span strictly less than `2 * π` is injective. -/
theorem unitCircleArcPath_injective (c : ℂ) {α β : ℝ} (hαβ : α < β)
    (hspan : β - α < 2 * Real.pi) :
    Function.Injective (unitCircleArcPath c hαβ hspan) := by
  intro s t hst
  set θs : ℝ := (1 - (s : ℝ)) * α + (s : ℝ) * β
  set θt : ℝ := (1 - (t : ℝ)) * α + (t : ℝ) * β
  have hdiff : θs - θt = ((s : ℝ) - (t : ℝ)) * (β - α) := by
    simp only [θs, θt]
    ring
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have habs_st : |(s : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : |θs - θt| < 2 * Real.pi := by
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hαβ)]
    nlinarith
  have heq : θs = θt := unitCirclePointAt_eq_of_abs_sub_lt_two_pi hst habs
  have hmul : ((s : ℝ) - (t : ℝ)) * (β - α) = 0 := by linarith
  have hval : (s : ℝ) = (t : ℝ) := by
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith
  exact Subtype.ext hval

/-- Characterization of the open interior `unitCircleArcPath '' Set.Ioo 0 1`. -/
theorem mem_unitCircleArcPath_image_Ioo_iff (c : ℂ) {α β : ℝ} (hαβ : α < β)
    (hspan : β - α < 2 * Real.pi) {z : ℂ} :
    z ∈ unitCircleArcPath c hαβ hspan '' Set.Ioo (0 : unitInterval) 1 ↔
      ∃ φ : ℝ, α < φ ∧ φ < β ∧ z = unitCirclePointAt c φ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨(1 - (t : ℝ)) * α + (t : ℝ) * β, ?_, ?_, rfl⟩ <;> nlinarith
  · rintro ⟨φ, hαφ, hφβ, rfl⟩
    have hpos : 0 < β - α := sub_pos.mpr hαβ
    have h0 : 0 < (φ - α) / (β - α) := div_pos (sub_pos.mpr hαφ) hpos
    have h1 : (φ - α) / (β - α) < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨⟨(φ - α) / (β - α), ⟨h0.le, h1.le⟩⟩, ⟨h0, h1⟩, ?_⟩
    rw [unitCircleArcPath_apply]
    congr 1
    field_simp [hpos.ne']
    ring

/-- Non-overlapping circular arcs on the same unit circle within a `2 * π` window have disjoint
open interiors. -/
theorem disjoint_unitCircleArcPath_image_Ioo (c : ℂ) {θ₀ α₁ β₁ α₂ β₂ : ℝ}
    (hθ₀ : θ₀ ≤ α₁) (h₁ : α₁ < β₁) (h₁₂ : β₁ ≤ α₂) (h₂ : α₂ < β₂)
    (hmax : β₂ ≤ θ₀ + 2 * Real.pi) (hspan₁ : β₁ - α₁ < 2 * Real.pi)
    (hspan₂ : β₂ - α₂ < 2 * Real.pi) :
    Disjoint (unitCircleArcPath c h₁ hspan₁ '' Set.Ioo (0 : unitInterval) 1)
      (unitCircleArcPath c h₂ hspan₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_unitCircleArcPath_image_Ioo_iff] at hz₁ hz₂
  obtain ⟨φ₁, hα₁, hβ₁, rfl⟩ := hz₁
  obtain ⟨φ₂, hα₂, hβ₂, heq⟩ := hz₂
  have hlt : φ₁ < φ₂ := by linarith
  have hdiff : |φ₁ - φ₂| < 2 * Real.pi := by
    rw [abs_of_neg (sub_neg.mpr hlt)]
    linarith
  have := unitCirclePointAt_eq_of_abs_sub_lt_two_pi heq hdiff
  linarith

/-! ### Intersection of two distinct unit circles in `ℂ` -/

private theorem subset_pair_complex_unitCircle_inter {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    ∃ z₁ z₂ : ℂ, {z : ℂ | dist z c₁ = 1 ∧ dist z c₂ = 1} ⊆ ({z₁, z₂} : Set ℂ) := by
  set d : ℝ := ‖c₂ - c₁‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hc.symm)
  set u : ℂ := (c₂ - c₁) / (d : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, d, hd.ne']
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have hcu : (d : ℂ) * u = c₂ - c₁ := by
    simp only [u]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  set r : ℝ := Real.sqrt (1 - (d / 2) ^ 2)
  refine ⟨c₁ + u * ⟨d / 2, r⟩, c₁ + u * ⟨d / 2, -r⟩, ?_⟩
  intro z ⟨hz₁, hz₂⟩
  set w : ℂ := (z - c₁) / u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_div, hu_norm, div_one]
    simpa [dist_eq_norm] using hz₁
  have hwd_norm : ‖w - (d : ℂ)‖ = 1 := by
    have hsub : w - (d : ℂ) = (z - c₂) / u := by
      rw [eq_div_iff hu_ne, sub_mul, div_mul_cancel₀ _ hu_ne]
      linear_combination -hcu
    rw [hsub, norm_div, hu_norm, div_one]
    simpa [dist_eq_norm] using hz₂
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hwd_sq : (w.re - d) ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hwd_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at this
    linarith
  have hre : w.re = d / 2 := by
    have hmul : d * (2 * w.re - d) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_left hd.ne'
    linarith
  have him_sq : w.im ^ 2 = 1 - (d / 2) ^ 2 := by
    rw [hre] at hw_sq
    linarith
  have hnonneg : 0 ≤ 1 - (d / 2) ^ 2 := by
    rw [← him_sq]
    positivity
  have hr_sq : r ^ 2 = 1 - (d / 2) ^ 2 := Real.sq_sqrt hnonneg
  have him : w.im = r ∨ w.im = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (him_sq.trans hr_sq.symm)
  have hz_eq : z = c₁ + u * w := by
    simp only [w]
    rw [mul_div_cancel₀ _ hu_ne]
    ring
  rcases him with him | him
  · left
    rw [hz_eq]
    congr 2
    exact Complex.ext hre him
  · right
    rw [hz_eq]
    congr 2
    exact Complex.ext hre him

/-- The intersection of two distinct unit circles in `ℂ` is finite. -/
theorem finite_complex_unitCircle_inter {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    {z : ℂ | dist z c₁ = 1 ∧ dist z c₂ = 1}.Finite := by
  obtain ⟨z₁, z₂, hsub⟩ := subset_pair_complex_unitCircle_inter hc
  exact (Set.toFinite ({z₁, z₂} : Set ℂ)).subset hsub

/-- Two distinct unit circles in `ℂ` intersect in at most two points. -/
theorem ncard_complex_unitCircle_inter_le_two {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    {z : ℂ | dist z c₁ = 1 ∧ dist z c₂ = 1}.ncard ≤ 2 := by
  obtain ⟨z₁, z₂, hsub⟩ := subset_pair_complex_unitCircle_inter hc
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le z₁ {z₂}).trans (by simp)

/-! ### Unit-distance neighborhoods in a finite planar point set -/

/-- The unit-distance neighborhood of `c` inside a finite point set `P : Finset ℂ`. -/
noncomputable def unitNeighbors (P : Finset ℂ) (c : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun q ↦ dist q c = 1) (Classical.decPred _) P

theorem mem_unitNeighbors {P : Finset ℂ} {c q : ℂ} :
    q ∈ unitNeighbors P c ↔ q ∈ P ∧ dist q c = 1 := by
  simp [unitNeighbors]

theorem unitNeighbors_comm {P : Finset ℂ} {c q : ℂ} (hc : c ∈ P) (hq : q ∈ P) :
    q ∈ unitNeighbors P c ↔ c ∈ unitNeighbors P q := by
  simp [mem_unitNeighbors, hc, hq, dist_comm]

theorem unitNeighbors_notMem_self (P : Finset ℂ) (c : ℂ) :
    c ∉ unitNeighbors P c := by
  simp [mem_unitNeighbors]

/-! ### Structured unit-circle arcs -/

/-- A proper circular arc on a unit circle in `ℂ`, determined by its center and strictly ordered
start and end angles of span less than `2 * π`. -/
@[ext]
structure UnitCircleArc where
  /-- The center of the unit circle carrying the arc. -/
  center : ℂ
  /-- The starting angle of the arc. -/
  startAngle : ℝ
  /-- The ending angle of the arc. -/
  endAngle : ℝ
  /-- The arc has strictly positive angular span. -/
  angle_lt : startAngle < endAngle
  /-- The arc has angular span strictly less than `2 * π`. -/
  angle_span_lt : endAngle - startAngle < 2 * Real.pi

namespace UnitCircleArc

/-- The starting endpoint of a `UnitCircleArc`. -/
@[expose]
noncomputable def startPt (a : UnitCircleArc) : ℂ :=
  unitCirclePointAt a.center a.startAngle

/-- The ending endpoint of a `UnitCircleArc`. -/
@[expose]
noncomputable def endPt (a : UnitCircleArc) : ℂ :=
  unitCirclePointAt a.center a.endAngle

/-- The unordered pair of endpoints of a `UnitCircleArc`. -/
@[expose]
noncomputable def endpoints (a : UnitCircleArc) : Sym2 ℂ :=
  s(a.startPt, a.endPt)

/-- The continuous path parametrizing a `UnitCircleArc`. -/
noncomputable def path (a : UnitCircleArc) : _root_.Path a.startPt a.endPt :=
  unitCircleArcPath a.center a.angle_lt a.angle_span_lt

/-- The open interior `a.path '' Set.Ioo 0 1` of a `UnitCircleArc`. -/
@[expose]
noncomputable def interior (a : UnitCircleArc) : Set ℂ :=
  a.path '' Set.Ioo (0 : unitInterval) 1

theorem endpoints_ne (a : UnitCircleArc) : a.startPt ≠ a.endPt := by
  intro h
  have hdiff : |a.startAngle - a.endAngle| < 2 * Real.pi := by
    rw [abs_of_neg (sub_neg.mpr a.angle_lt)]
    linarith [a.angle_span_lt]
  have := unitCirclePointAt_eq_of_abs_sub_lt_two_pi h hdiff
  linarith [a.angle_lt]

theorem path_injective (a : UnitCircleArc) : Function.Injective a.path :=
  unitCircleArcPath_injective a.center a.angle_lt a.angle_span_lt

@[simp]
theorem dist_startPt_center (a : UnitCircleArc) : dist a.startPt a.center = 1 :=
  dist_unitCirclePointAt a.center a.startAngle

@[simp]
theorem dist_endPt_center (a : UnitCircleArc) : dist a.endPt a.center = 1 :=
  dist_unitCirclePointAt a.center a.endAngle

theorem dist_center_of_mem_interior {a : UnitCircleArc} {z : ℂ} (hz : z ∈ a.interior) :
    dist z a.center = 1 := by
  rcases hz with ⟨t, _, rfl⟩
  exact unitCircleArcPath_dist_center a.center a.angle_lt a.angle_span_lt t

theorem mem_interior_iff {a : UnitCircleArc} {z : ℂ} :
    z ∈ a.interior ↔
      ∃ φ : ℝ, a.startAngle < φ ∧ φ < a.endAngle ∧ z = unitCirclePointAt a.center φ :=
  mem_unitCircleArcPath_image_Ioo_iff a.center a.angle_lt a.angle_span_lt

theorem startPt_notMem_interior (a : UnitCircleArc) : a.startPt ∉ a.interior := by
  intro hz
  rcases hz with ⟨t, ht, hpt⟩
  have h0 : a.path 0 = a.startPt := a.path.source
  have ht0 : t = 0 := a.path_injective (hpt.trans h0.symm)
  exact lt_irrefl (0 : unitInterval) (ht0 ▸ ht.1)

theorem endPt_notMem_interior (a : UnitCircleArc) : a.endPt ∉ a.interior := by
  intro hz
  rcases hz with ⟨t, ht, hpt⟩
  have h1 : a.path 1 = a.endPt := a.path.target
  have ht1 : t = 1 := a.path_injective (hpt.trans h1.symm)
  exact lt_irrefl (1 : unitInterval) (ht1 ▸ ht.2)

end UnitCircleArc

/-! ### Cyclic unit-circle arc family of a finite point set -/

private noncomputable def neighborAngles (P : Finset ℂ) (c : ℂ) : Finset ℝ :=
  @Finset.image ℂ ℝ (Classical.decEq ℝ) (fun q ↦ Complex.arg (q - c)) (unitNeighbors P c)

private theorem card_neighborAngles (P : Finset ℂ) (c : ℂ) :
    (neighborAngles P c).card = (unitNeighbors P c).card := by
  classical
  apply Finset.card_image_of_injOn
  intro q₁ hq₁ q₂ hq₂ harg
  dsimp only at harg
  have h1 := unitCirclePointAt_eq_of_dist_eq_one (mem_unitNeighbors.mp hq₁).2
  have h2 := unitCirclePointAt_eq_of_dist_eq_one (mem_unitNeighbors.mp hq₂).2
  rw [← h1, ← h2, harg]

private noncomputable def sortedNeighborAngle (P : Finset ℂ) (c : ℂ) :
    Fin (unitNeighbors P c).card ↪o ℝ :=
  (neighborAngles P c).orderEmbOfFin (card_neighborAngles P c)

private theorem sortedNeighborAngle_mem (P : Finset ℂ) (c : ℂ)
    (i : Fin (unitNeighbors P c).card) :
    sortedNeighborAngle P c i ∈ neighborAngles P c :=
  Finset.orderEmbOfFin_mem (neighborAngles P c) (card_neighborAngles P c) i

private theorem sortedNeighborAngle_bounds (P : Finset ℂ) (c : ℂ)
    (i : Fin (unitNeighbors P c).card) :
    -Real.pi < sortedNeighborAngle P c i ∧ sortedNeighborAngle P c i ≤ Real.pi := by
  classical
  have hmem := sortedNeighborAngle_mem P c i
  rw [neighborAngles, Finset.mem_image] at hmem
  obtain ⟨q, _, hq⟩ := hmem
  rw [← hq]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem unitCirclePointAt_sortedNeighborAngle_mem (P : Finset ℂ) (c : ℂ)
    (i : Fin (unitNeighbors P c).card) :
    unitCirclePointAt c (sortedNeighborAngle P c i) ∈ unitNeighbors P c := by
  classical
  have hmem := sortedNeighborAngle_mem P c i
  rw [neighborAngles, Finset.mem_image] at hmem
  obtain ⟨q, hq, harg⟩ := hmem
  rw [← harg, unitCirclePointAt_eq_of_dist_eq_one (mem_unitNeighbors.mp hq).2]
  exact hq

private theorem unitCirclePointAt_sortedNeighborAngle_injective (P : Finset ℂ) (c : ℂ) :
    Function.Injective (fun i : Fin (unitNeighbors P c).card ↦
      unitCirclePointAt c (sortedNeighborAngle P c i)) := by
  intro i j hij
  have hi := sortedNeighborAngle_bounds P c i
  have hj := sortedNeighborAngle_bounds P c j
  have hdiff : |sortedNeighborAngle P c i - sortedNeighborAngle P c j| < 2 * Real.pi :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (sortedNeighborAngle P c).injective
    (unitCirclePointAt_eq_of_abs_sub_lt_two_pi hij hdiff)

private noncomputable def mkCenterArc (P : Finset ℂ) (c : ℂ)
    (hdeg : 3 ≤ (unitNeighbors P c).card) (j : Fin (unitNeighbors P c).card) :
    UnitCircleArc where
  center := c
  startAngle := sortedNeighborAngle P c j
  endAngle :=
    if hj : j.val + 1 < (unitNeighbors P c).card then
      sortedNeighborAngle P c ⟨j.val + 1, hj⟩
    else
      sortedNeighborAngle P c ⟨0, by omega⟩ + 2 * Real.pi
  angle_lt := by
    split_ifs with hj
    · exact (sortedNeighborAngle P c).strictMono (by exact Nat.lt_succ_self j.val)
    · have h0 := sortedNeighborAngle_bounds P c ⟨0, by omega⟩
      have hj_b := sortedNeighborAngle_bounds P c j
      linarith
  angle_span_lt := by
    split_ifs with hj
    · have hj_b := sortedNeighborAngle_bounds P c j
      have hnext_b := sortedNeighborAngle_bounds P c ⟨j.val + 1, hj⟩
      linarith
    · have h0j : (⟨0, by omega⟩ : Fin (unitNeighbors P c).card) < j := by
        change 0 < j.val
        omega
      have hlt := (sortedNeighborAngle P c).strictMono h0j
      linarith

private theorem mkCenterArc_startPt (P : Finset ℂ) (c : ℂ)
    (hdeg : 3 ≤ (unitNeighbors P c).card) (j : Fin (unitNeighbors P c).card) :
    (mkCenterArc P c hdeg j).startPt =
      unitCirclePointAt c (sortedNeighborAngle P c j) := rfl

private theorem mkCenterArc_endPt (P : Finset ℂ) (c : ℂ)
    (hdeg : 3 ≤ (unitNeighbors P c).card) (j : Fin (unitNeighbors P c).card) :
    (mkCenterArc P c hdeg j).endPt =
      unitCirclePointAt c
        (sortedNeighborAngle P c ⟨(j.val + 1) % (unitNeighbors P c).card,
          Nat.mod_lt _ (by omega)⟩) := by
  simp only [UnitCircleArc.endPt, mkCenterArc]
  split_ifs with hj
  · congr 2
    ext
    exact (Nat.mod_eq_of_lt hj).symm
  · rw [unitCirclePointAt_add_two_pi]
    congr 2
    ext
    have hval : j.val + 1 = (unitNeighbors P c).card := by omega
    simp [hval]

private theorem mkCenterArc_injective (P : Finset ℂ) (c : ℂ)
    (hdeg : 3 ≤ (unitNeighbors P c).card) :
    Function.Injective (mkCenterArc P c hdeg) := by
  intro j₁ j₂ h
  have hstart : (mkCenterArc P c hdeg j₁).startAngle = (mkCenterArc P c hdeg j₂).startAngle :=
    congrArg UnitCircleArc.startAngle h
  exact (sortedNeighborAngle P c).injective hstart

/-- The finite set of cyclic unit-circle arcs centered at `c` determined by `P`, when `c` has at
least `3` unit-distance neighbors in `P` (and `∅` otherwise). -/
noncomputable def centerUnitCircleArcs (P : Finset ℂ) (c : ℂ) : Finset UnitCircleArc :=
  if hdeg : 3 ≤ (unitNeighbors P c).card then
    @Finset.image _ _ (Classical.decEq UnitCircleArc) (mkCenterArc P c hdeg) Finset.univ
  else
    ∅

/-- The union of `centerUnitCircleArcs P c` over all centers `c ∈ P`. -/
noncomputable def finsetUnitCircleArcs (P : Finset ℂ) : Finset UnitCircleArc :=
  @Finset.biUnion ℂ UnitCircleArc (Classical.decEq UnitCircleArc) P (centerUnitCircleArcs P)

theorem center_mem_of_mem_centerUnitCircleArcs {P : Finset ℂ} {c : ℂ} {a : UnitCircleArc}
    (ha : a ∈ centerUnitCircleArcs P c) : a.center = c := by
  classical
  unfold centerUnitCircleArcs at ha
  split_ifs at ha with hdeg
  · rw [Finset.mem_image] at ha
    obtain ⟨j, _, rfl⟩ := ha
    rfl
  · simp at ha

theorem deg_ge_three_of_mem_centerUnitCircleArcs {P : Finset ℂ} {c : ℂ} {a : UnitCircleArc}
    (ha : a ∈ centerUnitCircleArcs P c) : 3 ≤ (unitNeighbors P c).card := by
  unfold centerUnitCircleArcs at ha
  split_ifs at ha with hdeg
  · exact hdeg
  · simp at ha

theorem endpoints_mem_of_mem_centerUnitCircleArcs {P : Finset ℂ} {c : ℂ} {a : UnitCircleArc}
    (ha : a ∈ centerUnitCircleArcs P c) : a.startPt ∈ P ∧ a.endPt ∈ P := by
  classical
  unfold centerUnitCircleArcs at ha
  split_ifs at ha with hdeg
  · rw [Finset.mem_image] at ha
    obtain ⟨j, _, rfl⟩ := ha
    refine ⟨?_, ?_⟩
    · exact (mem_unitNeighbors.mp (unitCirclePointAt_sortedNeighborAngle_mem P c j)).1
    · rw [mkCenterArc_endPt]
      exact (mem_unitNeighbors.mp (unitCirclePointAt_sortedNeighborAngle_mem P c _)).1
  · simp at ha

theorem endpoints_mem_of_mem_finsetUnitCircleArcs {P : Finset ℂ} {a : UnitCircleArc}
    (ha : a ∈ finsetUnitCircleArcs P) : a.startPt ∈ P ∧ a.endPt ∈ P := by
  classical
  obtain ⟨_, _, ha_c⟩ := Finset.mem_biUnion.mp ha
  exact endpoints_mem_of_mem_centerUnitCircleArcs ha_c

/-- When `c` has at least `3` unit-distance neighbors in `P`, `centerUnitCircleArcs P c` has
cardinality equal to `(unitNeighbors P c).card`. -/
theorem card_centerUnitCircleArcs {P : Finset ℂ} {c : ℂ}
    (hc : 3 ≤ (unitNeighbors P c).card) :
    (centerUnitCircleArcs P c).card = (unitNeighbors P c).card := by
  classical
  unfold centerUnitCircleArcs
  split_ifs
  rw [Finset.card_image_of_injective _ (mkCenterArc_injective P c hc), Finset.card_univ,
    Fintype.card_fin]

theorem mem_finsetUnitCircleArcs_iff {P : Finset ℂ} {a : UnitCircleArc} :
    a ∈ finsetUnitCircleArcs P ↔ a.center ∈ P ∧ a ∈ centerUnitCircleArcs P a.center := by
  classical
  simp only [finsetUnitCircleArcs, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, ha⟩
    have hcenter := center_mem_of_mem_centerUnitCircleArcs ha
    subst hcenter
    exact ⟨hc, ha⟩
  · rintro ⟨hc, ha⟩
    exact ⟨a.center, hc, ha⟩

theorem card_finsetUnitCircleArcs (P : Finset ℂ) :
    (finsetUnitCircleArcs P).card = ∑ c ∈ P, (centerUnitCircleArcs P c).card := by
  classical
  unfold finsetUnitCircleArcs
  rw [Finset.card_biUnion]
  intro c₁ _ c₂ _ hne
  change Disjoint (centerUnitCircleArcs P c₁) (centerUnitCircleArcs P c₂)
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  exact hne ((center_mem_of_mem_centerUnitCircleArcs ha₁).symm.trans
    (center_mem_of_mem_centerUnitCircleArcs ha₂))

/-- If every point of `P` has at least `3` unit-distance neighbors in `P`, then the total number
of arcs in `finsetUnitCircleArcs P` equals the sum of unit-distance degrees. -/
theorem card_finsetUnitCircleArcs_of_min_deg_three {P : Finset ℂ}
    (hdeg : ∀ c ∈ P, 3 ≤ (unitNeighbors P c).card) :
    (finsetUnitCircleArcs P).card = ∑ c ∈ P, (unitNeighbors P c).card := by
  rw [card_finsetUnitCircleArcs]
  refine Finset.sum_congr rfl (fun c hc ↦ card_centerUnitCircleArcs (hdeg c hc))

/-- No point of `P` lies in the open interior of any arc in `finsetUnitCircleArcs P`. -/
theorem unitCircleArc_mem_points_notMem_interior {P : Finset ℂ} {a : UnitCircleArc}
    (ha : a ∈ finsetUnitCircleArcs P) {p : ℂ} (hp : p ∈ P) : p ∉ a.interior := by
  classical
  obtain ⟨c, _, ha_center⟩ := Finset.mem_biUnion.mp ha
  unfold centerUnitCircleArcs at ha_center
  split_ifs at ha_center with hdeg
  · rw [Finset.mem_image] at ha_center
    obtain ⟨j, _, rfl⟩ := ha_center
    intro hmem
    have hdist : dist p c = 1 := UnitCircleArc.dist_center_of_mem_interior hmem
    have hpN : p ∈ unitNeighbors P c := mem_unitNeighbors.mpr ⟨hp, hdist⟩
    have harg_mem : Complex.arg (p - c) ∈ neighborAngles P c := by
      rw [neighborAngles, Finset.mem_image]
      exact ⟨p, hpN, rfl⟩
    have hrange := Finset.range_orderEmbOfFin (neighborAngles P c) (card_neighborAngles P c)
    have hmem_range : Complex.arg (p - c) ∈ Set.range (sortedNeighborAngle P c) := by
      rw [sortedNeighborAngle, hrange]
      exact harg_mem
    obtain ⟨k, hk⟩ := hmem_range
    have hp_eq : p = unitCirclePointAt c (sortedNeighborAngle P c k) := by
      rw [hk, unitCirclePointAt_eq_of_dist_eq_one hdist]
    rw [UnitCircleArc.mem_interior_iff] at hmem
    obtain ⟨φ, hαφ, hφβ, hpφ⟩ := hmem
    have hpt : unitCirclePointAt c φ = unitCirclePointAt c (sortedNeighborAngle P c k) :=
      hpφ.symm.trans hp_eq
    have hθk := sortedNeighborAngle_bounds P c k
    have hθj := sortedNeighborAngle_bounds P c j
    simp only [mkCenterArc] at hαφ hφβ
    split_ifs at hφβ with hj
    · have hθj1 := sortedNeighborAngle_bounds P c ⟨j.val + 1, hj⟩
      have hdiff : |φ - sortedNeighborAngle P c k| < 2 * Real.pi :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have hφk : φ = sortedNeighborAngle P c k :=
        unitCirclePointAt_eq_of_abs_sub_lt_two_pi hpt hdiff
      rw [hφk] at hαφ hφβ
      have hjk : j < k := (sortedNeighborAngle P c).lt_iff_lt.mp hαφ
      have hkj1 : k < ⟨j.val + 1, hj⟩ := (sortedNeighborAngle P c).lt_iff_lt.mp hφβ
      change j.val < k.val at hjk
      change k.val < j.val + 1 at hkj1
      omega
    · have h0k : sortedNeighborAngle P c ⟨0, by omega⟩ ≤ sortedNeighborAngle P c k :=
        (sortedNeighborAngle P c).monotone (Nat.zero_le k.val)
      have hkj : sortedNeighborAngle P c k ≤ sortedNeighborAngle P c j :=
        (sortedNeighborAngle P c).monotone (by change k.val ≤ j.val; omega)
      have hdiff : |φ - sortedNeighborAngle P c k| < 2 * Real.pi :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have hφk : φ = sortedNeighborAngle P c k :=
        unitCirclePointAt_eq_of_abs_sub_lt_two_pi hpt hdiff
      linarith
  · simp at ha_center

private theorem disjoint_mkCenterArc_of_lt {P : Finset ℂ} {c : ℂ}
    (hdeg : 3 ≤ (unitNeighbors P c).card) {j₁ j₂ : Fin (unitNeighbors P c).card} (hlt : j₁ < j₂) :
    Disjoint (mkCenterArc P c hdeg j₁).interior (mkCenterArc P c hdeg j₂).interior := by
  have hj₁ : j₁.val + 1 < (unitNeighbors P c).card := by
    change j₁.val < j₂.val at hlt
    omega
  have hθ₀ : sortedNeighborAngle P c ⟨0, by omega⟩ ≤ (mkCenterArc P c hdeg j₁).startAngle :=
    (sortedNeighborAngle P c).monotone (Nat.zero_le j₁.val)
  have h₁₂ : (mkCenterArc P c hdeg j₁).endAngle ≤ (mkCenterArc P c hdeg j₂).startAngle := by
    simp only [mkCenterArc]
    split_ifs
    exact (sortedNeighborAngle P c).monotone (by change j₁.val + 1 ≤ j₂.val; exact hlt)
  have hmax : (mkCenterArc P c hdeg j₂).endAngle ≤
      sortedNeighborAngle P c ⟨0, by omega⟩ + 2 * Real.pi := by
    simp only [mkCenterArc]
    split_ifs with hj₂
    · have h0 := sortedNeighborAngle_bounds P c ⟨0, by omega⟩
      have hnext := sortedNeighborAngle_bounds P c ⟨j₂.val + 1, hj₂⟩
      linarith
    · exact le_rfl
  exact disjoint_unitCircleArcPath_image_Ioo c hθ₀
    (mkCenterArc P c hdeg j₁).angle_lt h₁₂ (mkCenterArc P c hdeg j₂).angle_lt hmax
    (mkCenterArc P c hdeg j₁).angle_span_lt (mkCenterArc P c hdeg j₂).angle_span_lt

/-- Distinct arcs in `centerUnitCircleArcs P c` have disjoint open interiors. -/
theorem unitCircleArc_disjoint_interior_same_center {P : Finset ℂ} {c : ℂ}
    {a₁ a₂ : UnitCircleArc} (h₁ : a₁ ∈ centerUnitCircleArcs P c)
    (h₂ : a₂ ∈ centerUnitCircleArcs P c) (hne : a₁ ≠ a₂) :
    Disjoint a₁.interior a₂.interior := by
  classical
  unfold centerUnitCircleArcs at h₁ h₂
  split_ifs at h₁ h₂ with hdeg
  · rw [Finset.mem_image] at h₁ h₂
    obtain ⟨j₁, _, rfl⟩ := h₁
    obtain ⟨j₂, _, rfl⟩ := h₂
    have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg _ h)
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · exact disjoint_mkCenterArc_of_lt hdeg hlt
    · exact (disjoint_mkCenterArc_of_lt hdeg hgt).symm
  · simp at h₁

private theorem eq_of_same_center_same_endpoints {P : Finset ℂ} {c : ℂ}
    {a₁ a₂ : UnitCircleArc} (h₁ : a₁ ∈ centerUnitCircleArcs P c)
    (h₂ : a₂ ∈ centerUnitCircleArcs P c) (he : a₁.endpoints = a₂.endpoints) :
    a₁ = a₂ := by
  classical
  unfold centerUnitCircleArcs at h₁ h₂
  split_ifs at h₁ h₂ with hdeg
  · rw [Finset.mem_image] at h₁ h₂
    obtain ⟨j₁, _, rfl⟩ := h₁
    obtain ⟨j₂, _, rfl⟩ := h₂
    unfold UnitCircleArc.endpoints at he
    rw [mkCenterArc_startPt, mkCenterArc_startPt, mkCenterArc_endPt, mkCenterArc_endPt] at he
    have hinj := unitCirclePointAt_sortedNeighborAngle_injective P c
    rw [Sym2.eq_iff] at he
    rcases he with ⟨hs, _⟩ | ⟨h12, h21⟩
    · congr 1
      exact hinj hs
    · have ha : j₁.val = (j₂.val + 1) % (unitNeighbors P c).card := congrArg Fin.val (hinj h12)
      have hb : (j₁.val + 1) % (unitNeighbors P c).card = j₂.val := congrArg Fin.val (hinj h21)
      exfalso
      have h1 : j₁.val < (unitNeighbors P c).card := j₁.isLt
      have h2 : j₂.val < (unitNeighbors P c).card := j₂.isLt
      by_cases hj₂ : j₂.val + 1 < (unitNeighbors P c).card
      · rw [Nat.mod_eq_of_lt hj₂] at ha
        by_cases hj₁ : j₁.val + 1 < (unitNeighbors P c).card
        · rw [Nat.mod_eq_of_lt hj₁] at hb
          omega
        · have : j₁.val + 1 = (unitNeighbors P c).card := by omega
          rw [this, Nat.mod_self] at hb
          omega
      · have : j₂.val + 1 = (unitNeighbors P c).card := by omega
        rw [this, Nat.mod_self] at ha
        have hj₁ : j₁.val + 1 < (unitNeighbors P c).card := by omega
        rw [Nat.mod_eq_of_lt hj₁] at hb
        omega
  · simp at h₁

/-- At most two arcs in `finsetUnitCircleArcs P` share any given unordered pair of endpoints. -/
theorem card_finsetUnitCircleArcs_with_endpoints_le_two (P : Finset ℂ) (e : Sym2 ℂ)
    [DecidablePred (fun a : UnitCircleArc ↦ a.endpoints = e)] :
    ((finsetUnitCircleArcs P).filter (fun a ↦ a.endpoints = e)).card ≤ 2 := by
  classical
  set F := (finsetUnitCircleArcs P).filter (fun a ↦ a.endpoints = e)
  by_cases hne : F.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have he₀ : a₀.endpoints = e := (Finset.mem_filter.mp ha₀).2
    set u := a₀.startPt
    set v := a₀.endPt
    have huv : u ≠ v := a₀.endpoints_ne
    have hinj : Set.InjOn UnitCircleArc.center (F : Set UnitCircleArc) := by
      intro a₁ ha₁ a₂ ha₂ hcenter
      have hm₁ := mem_finsetUnitCircleArcs_iff.mp (Finset.mem_filter.mp ha₁).1
      have hm₂ := mem_finsetUnitCircleArcs_iff.mp (Finset.mem_filter.mp ha₂).1
      have he₁ := (Finset.mem_filter.mp ha₁).2
      have he₂ := (Finset.mem_filter.mp ha₂).2
      rw [hcenter] at hm₁
      exact eq_of_same_center_same_endpoints hm₁.2 hm₂.2 (he₁.trans he₂.symm)
    have hsub : (F.image UnitCircleArc.center : Set ℂ) ⊆
        {z : ℂ | dist z u = 1 ∧ dist z v = 1} := by
      intro c hc
      rw [Finset.coe_image, Set.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      have hea : s(a.startPt, a.endPt) = s(u, v) := by
        simpa [UnitCircleArc.endpoints, u, v] using (Finset.mem_filter.mp ha).2.trans he₀.symm
      rw [Sym2.eq_iff] at hea
      rcases hea with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [← h1, dist_comm]; exact a.dist_startPt_center,
          by rw [← h2, dist_comm]; exact a.dist_endPt_center⟩
      · exact ⟨by rw [← h2, dist_comm]; exact a.dist_endPt_center,
          by rw [← h1, dist_comm]; exact a.dist_startPt_center⟩
    calc
      F.card = (F.image UnitCircleArc.center).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ = (F.image UnitCircleArc.center : Set ℂ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ {z : ℂ | dist z u = 1 ∧ dist z v = 1}.ncard :=
        Set.ncard_le_ncard hsub (finite_complex_unitCircle_inter huv)
      _ ≤ 2 := ncard_complex_unitCircle_inter_le_two huv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-! ### Crossing pairs and the sharp Ágoston–Pálvölgyi crossing bound -/

/-- The finite set of unordered pairs of distinct arcs in `A` whose open interiors intersect. -/
noncomputable def crossingPairs (A : Finset UnitCircleArc) : Finset (Sym2 UnitCircleArc) :=
  @Finset.image _ _ (Classical.decEq _) (fun p : UnitCircleArc × UnitCircleArc ↦ s(p.1, p.2))
    (@Finset.filter _ (fun p : UnitCircleArc × UnitCircleArc ↦
        (p.1.interior ∩ p.2.interior).Nonempty)
      (Classical.decPred _) A.offDiag)

theorem mem_crossingPairs_iff {A : Finset UnitCircleArc} {e : Sym2 UnitCircleArc} :
    e ∈ crossingPairs A ↔
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ (a₁.interior ∩ a₂.interior).Nonempty ∧ s(a₁, a₂) = e := by
  classical
  simp only [crossingPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a₁, a₂, ⟨⟨h₁, h₂, hne⟩, hint⟩, rfl⟩
    exact ⟨a₁, h₁, a₂, h₂, hne, hint, rfl⟩
  · rintro ⟨a₁, h₁, a₂, h₂, hne, hint, rfl⟩
    exact ⟨a₁, a₂, ⟨⟨h₁, h₂, hne⟩, hint⟩, rfl⟩

theorem mk_mem_crossingPairs_iff {A : Finset UnitCircleArc} {a₁ a₂ : UnitCircleArc} :
    s(a₁, a₂) ∈ crossingPairs A ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₁ ≠ a₂ ∧ (a₁.interior ∩ a₂.interior).Nonempty := by
  rw [mem_crossingPairs_iff]
  constructor
  · rintro ⟨b₁, hb₁, b₂, hb₂, hne, hint, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hb₁, hb₂, hne, hint⟩
    · exact ⟨hb₂, hb₁, hne.symm, by rwa [Set.inter_comm]⟩
  · rintro ⟨h₁, h₂, hne, hint⟩
    exact ⟨a₁, h₁, a₂, h₂, hne, hint, rfl⟩

private noncomputable def orderedCrossingPairs (A : Finset UnitCircleArc) :
    Finset (UnitCircleArc × UnitCircleArc) :=
  @Finset.filter _ (fun p : UnitCircleArc × UnitCircleArc ↦
      (p.1.interior ∩ p.2.interior).Nonempty)
    (Classical.decPred _) A.offDiag

private theorem card_orderedCrossingPairs_eq_two_mul (A : Finset UnitCircleArc) :
    (orderedCrossingPairs A).card = 2 * (crossingPairs A).card := by
  classical
  set S := orderedCrossingPairs A
  have hfib : S.card =
      ∑ e ∈ S.image (fun p ↦ s(p.1, p.2)),
        (S.filter (fun p ↦ s(p.1, p.2) = e)).card := by
    rw [← Finset.card_eq_sum_card_image (fun p ↦ s(p.1, p.2)) S]
  rw [hfib]
  have hconst : ∀ e ∈ S.image (fun p ↦ s(p.1, p.2)),
      (S.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    have hab_mem := Finset.mem_filter.mp hab
    have hab_off := Finset.mem_offDiag.mp hab_mem.1
    have hba : (b, a) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hab_off.2.1, hab_off.1,
        hab_off.2.2.symm⟩,
        ?_⟩
      simpa [Set.inter_comm] using hab_mem.2
    have hset : S.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    intro heq
    exact hab_off.2.2 (congrArg Prod.fst heq)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hEq : S.image (fun p ↦ s(p.1, p.2)) = crossingPairs A := by
    ext e
    simp [S, orderedCrossingPairs, crossingPairs]
  rw [hEq]

private theorem card_offDiag_eq_two_mul_choose_two {α : Type*} (s : Finset α) :
    s.offDiag.card = 2 * s.card.choose 2 := by
  rw [Finset.offDiag_card, Nat.choose_two_right]
  have heven : 2 ∣ s.card * (s.card - 1) := Nat.even_mul_pred_self s.card |>.two_dvd
  have hmul : 2 * (s.card * (s.card - 1) / 2) = s.card * (s.card - 1) :=
    Nat.mul_div_cancel' heven
  rw [hmul, Nat.mul_sub_left_distrib, mul_one]

private theorem pair_crossing_add_common_le_two (P : Finset ℂ) {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂)
    [DecidablePred (fun p : UnitCircleArc × UnitCircleArc ↦ p.1.center = c₁ ∧ p.2.center = c₂)]
    [DecidablePred (fun p : ℂ ↦ dist c₁ p = 1 ∧ dist c₂ p = 1)] :
    ((orderedCrossingPairs (finsetUnitCircleArcs P)).filter
        (fun p ↦ p.1.center = c₁ ∧ p.2.center = c₂)).card +
      (P.filter (fun p ↦ dist c₁ p = 1 ∧ dist c₂ p = 1)).card ≤ 2 := by
  classical
  set X := (orderedCrossingPairs (finsetUnitCircleArcs P)).filter
    (fun p ↦ p.1.center = c₁ ∧ p.2.center = c₂)
  set C := P.filter (fun p ↦ dist c₁ p = 1 ∧ dist c₂ p = 1)
  let f : UnitCircleArc × UnitCircleArc → ℂ := fun p ↦
    if h : (p.1.interior ∩ p.2.interior).Nonempty then h.choose else 0
  have hf_mem : ∀ p ∈ X, f p ∈ p.1.interior ∩ p.2.interior := by
    intro p hp
    have hint : (p.1.interior ∩ p.2.interior).Nonempty :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    simp only [f]
    split_ifs
    exact hint.choose_spec
  have hf_inj : Set.InjOn f (X : Set (UnitCircleArc × UnitCircleArc)) := by
    intro p hp q hq heq
    have hp_m := Finset.mem_filter.mp hp
    have hq_m := Finset.mem_filter.mp hq
    have hp_off := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp_m.1).1
    have hq_off := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq_m.1).1
    have hp1 : p.1 ∈ centerUnitCircleArcs P c₁ := by
      rw [← hp_m.2.1]; exact (mem_finsetUnitCircleArcs_iff.mp hp_off.1).2
    have hp2 : p.2 ∈ centerUnitCircleArcs P c₂ := by
      rw [← hp_m.2.2]; exact (mem_finsetUnitCircleArcs_iff.mp hp_off.2.1).2
    have hq1 : q.1 ∈ centerUnitCircleArcs P c₁ := by
      rw [← hq_m.2.1]; exact (mem_finsetUnitCircleArcs_iff.mp hq_off.1).2
    have hq2 : q.2 ∈ centerUnitCircleArcs P c₂ := by
      rw [← hq_m.2.2]; exact (mem_finsetUnitCircleArcs_iff.mp hq_off.2.1).2
    have hfp := hf_mem p hp
    have hfq := hf_mem q hq
    have h1 : p.1 = q.1 := by
      by_contra hne1
      exact Set.disjoint_left.mp
        (unitCircleArc_disjoint_interior_same_center hp1 hq1 hne1) hfp.1 (heq ▸ hfq.1)
    have h2 : p.2 = q.2 := by
      by_contra hne2
      exact Set.disjoint_left.mp
        (unitCircleArc_disjoint_interior_same_center hp2 hq2 hne2) hfp.2 (heq ▸ hfq.2)
    exact Prod.ext h1 h2
  have hdisj : Disjoint (X.image f) C := by
    rw [Finset.disjoint_left]
    intro z hzX hzC
    rw [Finset.mem_image] at hzX
    obtain ⟨p, hp, rfl⟩ := hzX
    have hp_arc : p.1 ∈ finsetUnitCircleArcs P :=
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    exact unitCircleArc_mem_points_notMem_interior hp_arc (Finset.mem_filter.mp hzC).1
      (hf_mem p hp).1
  have hsub : ((X.image f ∪ C : Finset ℂ) : Set ℂ) ⊆
      {z : ℂ | dist z c₁ = 1 ∧ dist z c₂ = 1} := by
    intro z hz
    rw [Finset.coe_union, Set.mem_union] at hz
    rcases hz with hz | hz
    · rw [Finset.coe_image, Set.mem_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      have hpc := (Finset.mem_filter.mp hp).2
      have hfp := hf_mem p hp
      exact ⟨hpc.1 ▸ UnitCircleArc.dist_center_of_mem_interior hfp.1,
        hpc.2 ▸ UnitCircleArc.dist_center_of_mem_interior hfp.2⟩
    · have hzm := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      exact ⟨by rw [dist_comm]; exact hzm.2.1, by rw [dist_comm]; exact hzm.2.2⟩
  calc
    X.card + C.card = (X.image f).card + C.card := by
      rw [Finset.card_image_of_injOn hf_inj]
    _ = (X.image f ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((X.image f ∪ C : Finset ℂ) : Set ℂ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {z : ℂ | dist z c₁ = 1 ∧ dist z c₂ = 1}.ncard :=
      Set.ncard_le_ncard hsub (finite_complex_unitCircle_inter hne)
    _ ≤ 2 := ncard_complex_unitCircle_inter_le_two hne

/-- The sharp Ágoston–Pálvölgyi crossing upper bound for the unit-circle arc family of a finite
planar point set `P : Finset ℂ`. -/
theorem crossingPairs_add_sum_choose_le (P : Finset ℂ) :
    (crossingPairs (finsetUnitCircleArcs P)).card +
        ∑ p ∈ P,
          (unitNeighbors (P.filter (fun c ↦ 3 ≤ (unitNeighbors P c).card)) p).card.choose 2 ≤
      2 * (P.filter (fun c ↦ 3 ≤ (unitNeighbors P c).card)).card.choose 2 := by
  classical
  set P3 := P.filter (fun c ↦ 3 ≤ (unitNeighbors P c).card)
  set Xord := orderedCrossingPairs (finsetUnitCircleArcs P)
  have hmaps : ∀ p ∈ Xord, (p.1.center, p.2.center) ∈ P3.offDiag := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hoff := Finset.mem_offDiag.mp hpm.1
    have hm1 := mem_finsetUnitCircleArcs_iff.mp hoff.1
    have hm2 := mem_finsetUnitCircleArcs_iff.mp hoff.2.1
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hm1.1,
      deg_ge_three_of_mem_centerUnitCircleArcs hm1.2⟩,
      Finset.mem_filter.mpr ⟨hm2.1, deg_ge_three_of_mem_centerUnitCircleArcs hm2.2⟩, ?_⟩
    intro hceq
    have hceq' : p.2.center = p.1.center := hceq.symm
    have hdisj := unitCircleArc_disjoint_interior_same_center hm1.2 (hceq' ▸ hm2.2) hoff.2.2
    obtain ⟨z, hz1, hz2⟩ := hpm.2
    exact Set.disjoint_left.mp hdisj hz1 hz2
  have hXord_sum : Xord.card =
      ∑ q ∈ P3.offDiag, (Xord.filter (fun p ↦ p.1.center = q.1 ∧ p.2.center = q.2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun q _ ↦ ?_)
    simp only [Prod.ext_iff]
  have hC_sum :
      ∑ q ∈ P3.offDiag, (P.filter (fun p ↦ dist q.1 p = 1 ∧ dist q.2 p = 1)).card =
        2 * ∑ p ∈ P, (unitNeighbors P3 p).card.choose 2 := by
    calc
      ∑ q ∈ P3.offDiag, (P.filter (fun p ↦ dist q.1 p = 1 ∧ dist q.2 p = 1)).card
          = ∑ q ∈ P3.offDiag, ∑ p ∈ P, if dist q.1 p = 1 ∧ dist q.2 p = 1 then 1 else 0 := by
              refine Finset.sum_congr rfl (fun q _ ↦ ?_)
              rw [Finset.card_filter]
      _ = ∑ p ∈ P, ∑ q ∈ P3.offDiag, if dist q.1 p = 1 ∧ dist q.2 p = 1 then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ P, (P3.offDiag.filter (fun q ↦ dist q.1 p = 1 ∧ dist q.2 p = 1)).card := by
            refine Finset.sum_congr rfl (fun p _ ↦ ?_)
            rw [Finset.card_filter]
      _ = ∑ p ∈ P, (unitNeighbors P3 p).offDiag.card := by
            refine Finset.sum_congr rfl (fun p _ ↦ ?_)
            congr 1
            ext ⟨c₁, c₂⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag, mem_unitNeighbors]
            tauto
      _ = ∑ p ∈ P, 2 * (unitNeighbors P3 p).card.choose 2 := by
            refine Finset.sum_congr rfl (fun p _ ↦ card_offDiag_eq_two_mul_choose_two _)
      _ = 2 * ∑ p ∈ P, (unitNeighbors P3 p).card.choose 2 :=
            (Finset.mul_sum _ _ _).symm
  have hsum_le :
      Xord.card +
          ∑ q ∈ P3.offDiag, (P.filter (fun p ↦ dist q.1 p = 1 ∧ dist q.2 p = 1)).card ≤
        2 * P3.offDiag.card := by
    rw [hXord_sum, ← Finset.sum_add_distrib]
    calc
      ∑ q ∈ P3.offDiag,
          ((Xord.filter (fun p ↦ p.1.center = q.1 ∧ p.2.center = q.2)).card +
            (P.filter (fun p ↦ dist q.1 p = 1 ∧ dist q.2 p = 1)).card)
          ≤ ∑ _q ∈ P3.offDiag, 2 := by
              refine Finset.sum_le_sum (fun q hq ↦ ?_)
              exact pair_crossing_add_common_le_two P (Finset.mem_offDiag.mp hq).2.2
      _ = 2 * P3.offDiag.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [card_orderedCrossingPairs_eq_two_mul, hC_sum, card_offDiag_eq_two_mul_choose_two] at hsum_le
  omega

/-- Specialization of `crossingPairs_add_sum_choose_le` when every point of `P` has at least `3`
unit-distance neighbors in `P`. -/
theorem crossingPairs_add_sum_choose_le_of_min_deg_three {P : Finset ℂ}
    (hdeg : ∀ c ∈ P, 3 ≤ (unitNeighbors P c).card) :
    (crossingPairs (finsetUnitCircleArcs P)).card +
        ∑ p ∈ P, (unitNeighbors P p).card.choose 2 ≤
      P.card ^ 2 - P.card := by
  have hP3 : P.filter (fun c ↦ 3 ≤ (unitNeighbors P c).card) = P :=
    Finset.filter_true_of_mem hdeg
  have hbase := crossingPairs_add_sum_choose_le P
  rw [hP3] at hbase
  have hrhs : 2 * P.card.choose 2 = P.card ^ 2 - P.card := by
    rw [← card_offDiag_eq_two_mul_choose_two, Finset.offDiag_card, sq]
  rw [hrhs] at hbase
  exact hbase

end

private example : ∃ a : UnitCircleArc, a.startPt ≠ a.endPt ∧ dist a.startPt a.center = 1 := by
  refine ⟨⟨0, 0, Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · exact UnitCircleArc.endpoints_ne _
  · exact UnitCircleArc.dist_startPt_center _

end PaperLib.SimpleGraph
