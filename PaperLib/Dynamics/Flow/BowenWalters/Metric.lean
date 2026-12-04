module

public import PaperLib.Dynamics.Flow.BowenWalters.SymmShiftMetric
public import PaperLib.Dynamics.Flow.SpecialSemiflow
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential

/-!
# Bowen–Walters Metric, Barreira–Saussol Equivalence, and Suspension Semiflow Regularity

This module constructs the Bowen–Walters chain metric on suspension spaces over two-sided
topological Markov shifts equipped with `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`, proves the
Barreira–Saussol metric equivalence theorem, establishes Borel compatibility with the ambient
product subspace `σ`-algebra, and proves bounded speed and uniform base-section Lipschitz
regularity of the special suspension semiflow:

1. **Unit-height suspension space and Bowen–Walters chain metric**:
   - `PaperLib.Dynamics.UnitSuspension`, `PaperLib.Dynamics.unitSuspMk`,
     `PaperLib.Dynamics.bwHorizLen`, `PaperLib.Dynamics.BWStep`, `PaperLib.Dynamics.BWChain`,
     and `PaperLib.Dynamics.bwUnitDist`.
2. **General positive roof, Barreira–Saussol comparison distance, and metric equivalence**:
   - `PaperLib.Dynamics.SuspensionSpace`, `PaperLib.Dynamics.toUnitSuspension`,
     `PaperLib.Dynamics.ofUnitSuspension`, `PaperLib.Dynamics.suspensionUnitEquiv`,
     `PaperLib.Dynamics.bwDist`, and `PaperLib.Dynamics.barreiraSaussolDist`.
   - `PaperLib.Dynamics.bwUnitDist_le_two_mul_barreiraSaussolDist`,
     `PaperLib.Dynamics.barreiraSaussolDist_le_eight_mul_bwUnitDist`,
     `PaperLib.Dynamics.barreiraSaussol_equiv_bwDist_of_bounds`, and
     `PaperLib.Dynamics.barreiraSaussol_equiv_bwDist`.
3. **Genuine `MetricSpace` structure and Borel compatibility**:
   - `PaperLib.Dynamics.bwUnitMetricSpace`, `PaperLib.Dynamics.bwMetricSpace`,
     `PaperLib.Dynamics.measurableSet_bwOpen`, `PaperLib.Dynamics.measurableSet_bwBall`,
     `PaperLib.Dynamics.borel_bwMetricSpace_eq`, and
     `PaperLib.Dynamics.borelSpace_bwMetricSpace`.
4. **Suspension semiflow regularity and binary full-shift roof**:
   - `PaperLib.Dynamics.bwDist_specialSemiflowRestrict_le`,
     `PaperLib.Dynamics.exists_bounded_speed_specialSemiflowRestrict`,
     `PaperLib.Dynamics.exists_uniform_lipschitz_base_specialSemiflowRestrict`, and
     `PaperLib.Dynamics.fullFinTwoRoof`.

## Main definitions

- `PaperLib.Dynamics.UnitSuspension`, `PaperLib.Dynamics.unitSuspMk`,
  `PaperLib.Dynamics.bwHorizLen`, `PaperLib.Dynamics.BWStep`, `PaperLib.Dynamics.BWChain`,
  `PaperLib.Dynamics.bwUnitDist`: unit-height suspension space, horizontal step lengths,
  Bowen–Walters chains, and unit-height chain distance.
- `PaperLib.Dynamics.SuspensionSpace`, `PaperLib.Dynamics.toUnitSuspension`,
  `PaperLib.Dynamics.ofUnitSuspension`, `PaperLib.Dynamics.suspensionUnitEquiv`,
  `PaperLib.Dynamics.bwDist`, `PaperLib.Dynamics.barreiraSaussolDist`: positive-roof suspension
  space, height rescaling, Bowen–Walters distance, and Barreira–Saussol comparison distance.
- `PaperLib.Dynamics.bwUnitMetricSpace`, `PaperLib.Dynamics.bwMetricSpace`: genuine metric space
  structures on unit-height and general suspension spaces.
- `PaperLib.Dynamics.fullFinTwoRoof`: non-constant `1`-Lipschitz roof function on the full
  two-sided binary shift.

## Main results

- `PaperLib.Dynamics.bwUnitDist_le_two_mul_barreiraSaussolDist`,
  `PaperLib.Dynamics.barreiraSaussolDist_le_eight_mul_bwUnitDist`,
  `PaperLib.Dynamics.barreiraSaussol_equiv_bwDist_of_bounds`,
  `PaperLib.Dynamics.barreiraSaussol_equiv_bwDist`: bi-Lipschitz equivalence between the
  Bowen–Walters metric and the Barreira–Saussol comparison distance.
- `PaperLib.Dynamics.measurableSet_bwOpen`, `PaperLib.Dynamics.measurableSet_bwBall`,
  `PaperLib.Dynamics.borel_bwMetricSpace_eq`, `PaperLib.Dynamics.borelSpace_bwMetricSpace`:
  coincidence of the Bowen–Walters Borel `σ`-algebra with the ambient subspace Borel `σ`-algebra.
- `PaperLib.Dynamics.bwDist_specialSemiflowRestrict_le`,
  `PaperLib.Dynamics.exists_bounded_speed_specialSemiflowRestrict`,
  `PaperLib.Dynamics.exists_uniform_lipschitz_base_specialSemiflowRestrict`: bounded speed and
  uniform base-section Lipschitz regularity of the special suspension semiflow.

## References

- R. Bowen and P. Walters, *Expansive one-parameter flows*, Journal of Differential Equations
  **12** (1972), no. 1, 180–193, `doi:10.1016/0022-0396(72)90013-7`.
- L. Barreira and B. Saussol, *Multifractal Analysis of Hyperbolic Flows*, Communications in
  Mathematical Physics **214** (2000), no. 2, 339–371, `doi:10.1007/s002200000268`.
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press (1995), `doi:10.1017/9781108899727`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), `doi:10.1017/cbo9780511809187`.
- M. Pollicott, *Lectures on Ergodic Theory and Pesin Theory on Compact Manifolds*, Cambridge
  University Press (1993), `doi:10.1017/cbo9780511752537`.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section UnitSuspensionAndChains

variable {A : Type*}

/-- Unit-height suspension phase space `Λ_1 = {(x, u) | 0 ≤ u < 1}` over
`PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
abbrev UnitSuspension (T : A → A → Prop) : Type _ :=
  SpecialPhaseSubtype (fun _ : SymmTwoSidedMarkovSpace T ↦ (1 : ℝ))

/-- Canonical suspension quotient projection `π_1 : Σ_T × ℝ → UnitSuspension T`, sending
`(x, t) ↦ ((symmShift T ^ ⌊t⌋) x, Int.fract t)`. -/
noncomputable def unitSuspMk [TopologicalSpace A] {T : A → A → Prop}
    (p : SymmTwoSidedMarkovSpace T × ℝ) : UnitSuspension T :=
  ⟨((symmShift T ^ ⌊p.2⌋) p.1, Int.fract p.2), ⟨Int.fract_nonneg p.2, Int.fract_lt_one p.2⟩⟩

lemma unitSuspMk_def [TopologicalSpace A] {T : A → A → Prop}
    (p : SymmTwoSidedMarkovSpace T × ℝ) :
    unitSuspMk p =
      ⟨((symmShift T ^ ⌊p.2⌋) p.1, Int.fract p.2),
        ⟨Int.fract_nonneg p.2, Int.fract_lt_one p.2⟩⟩ := by
  rfl

/-- On `[0, 1)`, `PaperLib.Dynamics.unitSuspMk` acts as the identity inclusion into `UnitSuspension
T`. -/
theorem unitSuspMk_of_mem [TopologicalSpace A] {T : A → A → Prop}
    (x : SymmTwoSidedMarkovSpace T) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    unitSuspMk (x, u) = ⟨(x, u), ⟨hu0, hu1⟩⟩ :=
  Subtype.ext (Prod.ext (by
    dsimp only [unitSuspMk]
    rw [Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩, zpow_zero, Homeomorph.one_apply])
    (Int.fract_eq_self.mpr ⟨hu0, hu1⟩))

@[simp, grind =]
lemma unitSuspMk_coe [TopologicalSpace A] {T : A → A → Prop} (p : UnitSuspension T) :
    unitSuspMk p.1 = p :=
  unitSuspMk_of_mem p.1.1 p.2.1 p.2.2

/-- Integer-translation invariance `unitSuspMk (x, t + n) = unitSuspMk ((symmShift T ^ n) x, t)`. -/
theorem unitSuspMk_add_intCast [TopologicalSpace A] {T : A → A → Prop}
    (x : SymmTwoSidedMarkovSpace T) (t : ℝ) (n : ℤ) :
    unitSuspMk (x, t + (n : ℤ)) = unitSuspMk ((symmShift T ^ n) x, t) :=
  Subtype.ext (Prod.ext (by
    dsimp only [unitSuspMk]
    rw [Int.floor_add_intCast, zpow_add, Homeomorph.mul_apply])
    (Int.fract_add_intCast t n))

/-- Unit-translation identification `unitSuspMk (x, t + 1) = unitSuspMk (symmShift T x, t)`. -/
@[simp, grind =]
theorem unitSuspMk_add_one [TopologicalSpace A] {T : A → A → Prop}
    (x : SymmTwoSidedMarkovSpace T) (t : ℝ) :
    unitSuspMk (x, t + 1) = unitSuspMk (symmShift T x, t) := by
  simpa only [Int.cast_one, zpow_one] using unitSuspMk_add_intCast x t 1

/-- Roof-to-base identification `unitSuspMk (x, 1) = unitSuspMk (symmShift T x, 0)`. -/
@[simp, grind =]
theorem unitSuspMk_one [TopologicalSpace A] {T : A → A → Prop}
    (x : SymmTwoSidedMarkovSpace T) :
    unitSuspMk (x, 1) = unitSuspMk (symmShift T x, 0) := by
  simpa only [zero_add] using unitSuspMk_add_one x 0

/-- Exact quotient fiber characterization for `PaperLib.Dynamics.unitSuspMk`. -/
theorem unitSuspMk_eq_iff [TopologicalSpace A] {T : A → A → Prop}
    (x y : SymmTwoSidedMarkovSpace T) (t s : ℝ) :
    unitSuspMk (x, t) = unitSuspMk (y, s) ↔
      ∃ k : ℤ, x = (symmShift T ^ k) y ∧ t = s - (k : ℝ) := by
  constructor
  · intro h
    have h1 : (symmShift T ^ ⌊t⌋) x = (symmShift T ^ ⌊s⌋) y :=
      congrArg (fun z : UnitSuspension T ↦ z.1.1) h
    have h2 : Int.fract t = Int.fract s := congrArg (fun z : UnitSuspension T ↦ z.1.2) h
    refine ⟨⌊s⌋ - ⌊t⌋, ?_, by rw [Int.fract, Int.fract] at h2; push_cast; linarith⟩
    have h3 := congrArg (fun z ↦ (symmShift T ^ (-⌊t⌋)) z) h1
    simpa only [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply, neg_add_eq_sub] using h3
  · rintro ⟨k, rfl, rfl⟩
    conv_rhs => rw [show s = s - (k : ℝ) + (k : ℤ) by ring]
    exact (unitSuspMk_add_intCast y (s - (k : ℝ)) k).symm

variable [TopologicalSpace A] [DiscreteTopology A] {T : A → A → Prop}

/-- Horizontal Bowen–Walters step length at height `u ∈ [0, 1]`:
`(1 - u) * dist x y + u * dist (symmShift T x) (symmShift T y)`. -/
noncomputable def bwHorizLen (x y : SymmTwoSidedMarkovSpace T) (u : ℝ) : ℝ :=
  (1 - u) * dist x y + u * dist (symmShift T x) (symmShift T y)

lemma bwHorizLen_def (x y : SymmTwoSidedMarkovSpace T) (u : ℝ) :
    bwHorizLen x y u = (1 - u) * dist x y + u * dist (symmShift T x) (symmShift T y) := by rfl

@[simp, grind =]
lemma bwHorizLen_self (x : SymmTwoSidedMarkovSpace T) (u : ℝ) : bwHorizLen x x u = 0 := by
  simp [bwHorizLen_def]

lemma bwHorizLen_comm (x y : SymmTwoSidedMarkovSpace T) (u : ℝ) :
    bwHorizLen x y u = bwHorizLen y x u := by
  rw [bwHorizLen_def, bwHorizLen_def, dist_comm x y, dist_comm (symmShift T x)]

@[simp, grind =]
lemma bwHorizLen_zero (x y : SymmTwoSidedMarkovSpace T) : bwHorizLen x y 0 = dist x y := by
  simp [bwHorizLen_def]

@[simp, grind =]
lemma bwHorizLen_one (x y : SymmTwoSidedMarkovSpace T) :
    bwHorizLen x y 1 = dist (symmShift T x) (symmShift T y) := by
  simp [bwHorizLen_def]

/-- Nonnegativity of `PaperLib.Dynamics.bwHorizLen` for `u ∈ [0, 1]`. -/
theorem bwHorizLen_nonneg (x y : SymmTwoSidedMarkovSpace T) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bwHorizLen x y u := by
  rw [bwHorizLen_def]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) dist_nonneg) (mul_nonneg hu0 dist_nonneg)

/-- Upper bound `bwHorizLen x y u ≤ 2 * dist x y` for `u ∈ [0, 1]`. -/
theorem bwHorizLen_le_two_mul_dist (x y : SymmTwoSidedMarkovSpace T) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    bwHorizLen x y u ≤ 2 * dist x y := by
  rw [bwHorizLen_def]
  have h1 : u * dist (symmShift T x) (symmShift T y) ≤ u * (2 * dist x y) :=
    mul_le_mul_of_nonneg_left (dist_symmShift_le x y) hu0
  have h2 : (1 + u) * dist x y ≤ 2 * dist x y :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  linarith

/-- Lower bound `dist x y ≤ 2 * bwHorizLen x y u` for `u ∈ [0, 1]`. -/
theorem dist_le_two_mul_bwHorizLen (x y : SymmTwoSidedMarkovSpace T) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dist x y ≤ 2 * bwHorizLen x y u := by
  rw [bwHorizLen_def]
  have h1 : (1 - u) * dist x y ≤ (1 - u) * (2 * dist x y) :=
    mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := x) (y := y)]) (sub_nonneg.mpr hu1)
  have h2 : u * dist x y ≤ u * (2 * dist (symmShift T x) (symmShift T y)) :=
    mul_le_mul_of_nonneg_left (dist_le_two_mul_dist_symmShift x y) hu0
  linarith

/-- Shifted lower bound `dist (symmShift T x) (symmShift T y) ≤ 2 * bwHorizLen x y u` for
`u ∈ [0, 1]`. -/
theorem dist_symmShift_le_two_mul_bwHorizLen (x y : SymmTwoSidedMarkovSpace T) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dist (symmShift T x) (symmShift T y) ≤ 2 * bwHorizLen x y u := by
  rw [bwHorizLen_def]
  have h1 : (1 - u) * dist (symmShift T x) (symmShift T y) ≤ (1 - u) * (2 * dist x y) :=
    mul_le_mul_of_nonneg_left (dist_symmShift_le x y) (sub_nonneg.mpr hu1)
  have h2 : u * dist (symmShift T x) (symmShift T y) ≤
      u * (2 * dist (symmShift T x) (symmShift T y)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [dist_nonneg (x := symmShift T x) (y := symmShift T y)]) hu0
  linarith

/-- Admissible single Bowen–Walters step on `PaperLib.Dynamics.UnitSuspension T`: either a
horizontal step at height `u ∈ [0, 1]` of cost `bwHorizLen x y u`, or a vertical step along an orbit
fiber of cost `|t₁ - t₂|`. -/
inductive BWStep : UnitSuspension T → UnitSuspension T → ℝ → Prop
  | horiz (x y : SymmTwoSidedMarkovSpace T) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
      BWStep (unitSuspMk (x, u)) (unitSuspMk (y, u)) (bwHorizLen x y u)
  | vert (x : SymmTwoSidedMarkovSpace T) (t₁ t₂ : ℝ) :
      BWStep (unitSuspMk (x, t₁)) (unitSuspMk (x, t₂)) |t₁ - t₂|

/-- Every `PaperLib.Dynamics.BWStep` has nonnegative cost. -/
theorem BWStep.nonneg {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c) : 0 ≤ c := by
  cases h with
  | horiz x y u hu0 hu1 => exact bwHorizLen_nonneg x y hu0 hu1
  | vert _ _ _ => exact abs_nonneg _

/-- Reversing a `PaperLib.Dynamics.BWStep` preserves its cost. -/
theorem BWStep.symm {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c) : BWStep q p c := by
  cases h with
  | horiz x y u hu0 hu1 => rw [bwHorizLen_comm]; exact BWStep.horiz y x u hu0 hu1
  | vert x t₁ t₂ => rw [abs_sub_comm]; exact BWStep.vert x t₂ t₁

/-- A finite Bowen–Walters chain of admissible horizontal and vertical steps connecting `p` to `q`
in `PaperLib.Dynamics.UnitSuspension T`. -/
inductive BWChain : UnitSuspension T → UnitSuspension T → Type _
  | nil (p : UnitSuspension T) : BWChain p p
  | cons {p q r : UnitSuspension T} {c : ℝ} (h : BWStep p q c) (rest : BWChain q r) : BWChain p r

/-- Total length of a `PaperLib.Dynamics.BWChain`, obtained by summing the costs of its steps. -/
def BWChain.length {p q : UnitSuspension T} : BWChain p q → ℝ
  | .nil _ => 0
  | .cons (c := c) _ rest => c + rest.length

@[simp, grind =]
lemma BWChain.length_nil (p : UnitSuspension T) : (BWChain.nil p).length = 0 := by rfl

@[simp, grind =]
lemma BWChain.length_cons {p q r : UnitSuspension T} {c : ℝ} (h : BWStep p q c)
    (rest : BWChain q r) : (BWChain.cons h rest).length = c + rest.length := by rfl

/-- Every `PaperLib.Dynamics.BWChain` has nonnegative total length. -/
theorem BWChain.length_nonneg {p q : UnitSuspension T} (γ : BWChain p q) : 0 ≤ γ.length := by
  induction γ with
  | nil _ => exact le_rfl
  | cons h _ ih => exact add_nonneg h.nonneg ih

/-- Concatenation of two `PaperLib.Dynamics.BWChain`s. -/
def BWChain.append {p q r : UnitSuspension T} : BWChain p q → BWChain q r → BWChain p r
  | .nil _, γ₂ => γ₂
  | .cons h rest, γ₂ => .cons h (rest.append γ₂)

@[simp, grind =]
lemma BWChain.length_append {p q r : UnitSuspension T} (γ₁ : BWChain p q) (γ₂ : BWChain q r) :
    (γ₁.append γ₂).length = γ₁.length + γ₂.length := by
  induction γ₁ with
  | nil _ => simp [BWChain.append]
  | cons h rest ih => simp only [BWChain.append, BWChain.length_cons, ih, add_assoc]

/-- Single-step `PaperLib.Dynamics.BWChain`. -/
def BWChain.single {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c) : BWChain p q :=
  .cons h (.nil q)

@[simp, grind =]
lemma BWChain.length_single {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c) :
    (BWChain.single h).length = c := by
  simp [BWChain.single]

/-- Reversal of a `PaperLib.Dynamics.BWChain`, preserving its total length. -/
def BWChain.reverse {p q : UnitSuspension T} : BWChain p q → BWChain q p
  | .nil p => .nil p
  | .cons h rest => rest.reverse.append (BWChain.single h.symm)

@[simp, grind =]
lemma BWChain.length_reverse {p q : UnitSuspension T} (γ : BWChain p q) :
    γ.reverse.length = γ.length := by
  induction γ with
  | nil _ => rfl
  | cons h rest ih => simp [BWChain.reverse, ih, add_comm]

/-- Unit-height Bowen–Walters distance `bwUnitDist p q`, defined as the infimum of total lengths
over all finite `PaperLib.Dynamics.BWChain`s from `p` to `q`. -/
noncomputable def bwUnitDist (p q : UnitSuspension T) : ℝ :=
  sInf {L : ℝ | ∃ γ : BWChain p q, γ.length = L}

lemma bwUnitDist_def (p q : UnitSuspension T) :
    bwUnitDist p q = sInf {L : ℝ | ∃ γ : BWChain p q, γ.length = L} := by rfl

private lemma bwUnitDist_set_bddBelow (p q : UnitSuspension T) :
    BddBelow {L : ℝ | ∃ γ : BWChain p q, γ.length = L} :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact γ.length_nonneg⟩

private lemma bwUnitDist_set_nonempty (p q : UnitSuspension T) :
    {L : ℝ | ∃ γ : BWChain p q, γ.length = L}.Nonempty :=
  ⟨_, BWChain.cons
    (by simpa only [unitSuspMk_coe p] using BWStep.horiz p.1.1 q.1.1 p.1.2 p.2.1 p.2.2.le)
    (BWChain.single (by simpa only [unitSuspMk_coe q] using BWStep.vert q.1.1 p.1.2 q.1.2)), rfl⟩

/-- Any `PaperLib.Dynamics.BWChain` from `p` to `q` upper-bounds `PaperLib.Dynamics.bwUnitDist p q`.
-/
theorem bwUnitDist_le_length {p q : UnitSuspension T} (γ : BWChain p q) :
    bwUnitDist p q ≤ γ.length :=
  csInf_le (bwUnitDist_set_bddBelow p q) ⟨γ, rfl⟩

/-- Any single `PaperLib.Dynamics.BWStep` of cost `c` upper-bounds `PaperLib.Dynamics.bwUnitDist p
q`. -/
theorem bwUnitDist_le_of_step {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c) :
    bwUnitDist p q ≤ c := by
  simpa using bwUnitDist_le_length (BWChain.single h)

/-- Nonnegativity of `PaperLib.Dynamics.bwUnitDist`. -/
theorem bwUnitDist_nonneg (p q : UnitSuspension T) : 0 ≤ bwUnitDist p q :=
  le_csInf (bwUnitDist_set_nonempty p q) (by rintro _ ⟨γ, rfl⟩; exact γ.length_nonneg)

@[simp, grind =]
lemma bwUnitDist_self (p : UnitSuspension T) : bwUnitDist p p = 0 :=
  le_antisymm (by simpa using bwUnitDist_le_length (BWChain.nil p)) (bwUnitDist_nonneg p p)

/-- Symmetry of `PaperLib.Dynamics.bwUnitDist`. -/
theorem bwUnitDist_comm (p q : UnitSuspension T) : bwUnitDist p q = bwUnitDist q p := by
  have hset : {L : ℝ | ∃ γ : BWChain p q, γ.length = L} =
      {L : ℝ | ∃ γ : BWChain q p, γ.length = L} := by
    ext L
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ.reverse, by simpa using hγ⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ.reverse, by simpa using hγ⟩⟩
  rw [bwUnitDist_def, bwUnitDist_def, hset]

/-- Triangle inequality for `PaperLib.Dynamics.bwUnitDist`. -/
theorem bwUnitDist_triangle (p q r : UnitSuspension T) :
    bwUnitDist p r ≤ bwUnitDist p q + bwUnitDist q r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L₁, ⟨γ₁, rfl⟩, hL₁⟩ :=
    exists_lt_of_csInf_lt (bwUnitDist_set_nonempty p q) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨L₂, ⟨γ₂, rfl⟩, hL₂⟩ :=
    exists_lt_of_csInf_lt (bwUnitDist_set_nonempty q r) (lt_add_of_pos_right _ (half_pos hε))
  rw [← bwUnitDist_def] at hL₁ hL₂
  have htri := bwUnitDist_le_length (γ₁.append γ₂)
  rw [BWChain.length_append] at htri
  linarith

end UnitSuspensionAndChains

section GeneralRoofAndBarreiraSaussol

variable {A : Type*}

/-- Suspension phase space `Λ_φ = {(x, s) | 0 ≤ s < φ x}` over
`PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` for a roof function `φ`, directly coinciding with
`Dynamics.SpecialPhaseSubtype φ`. -/
abbrev SuspensionSpace (T : A → A → Prop) (φ : SymmTwoSidedMarkovSpace T → ℝ) : Type _ :=
  SpecialPhaseSubtype φ

/-- Canonical vertical height-rescaling map `SuspensionSpace T φ → UnitSuspension T`, sending
`(x, s) ↦ (x, s / φ x)` for a strictly positive roof `φ`. -/
noncomputable def toUnitSuspension {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) : UnitSuspension T :=
  ⟨(p.1.1, p.1.2 / φ p.1.1),
    ⟨div_nonneg p.2.1 (hφ p.1.1).le, (div_lt_one (hφ p.1.1)).mpr p.2.2⟩⟩

lemma toUnitSuspension_def {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) :
    toUnitSuspension hφ p =
      ⟨(p.1.1, p.1.2 / φ p.1.1),
        ⟨div_nonneg p.2.1 (hφ p.1.1).le, (div_lt_one (hφ p.1.1)).mpr p.2.2⟩⟩ := by rfl

@[simp, grind =]
lemma toUnitSuspension_fst {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) : (toUnitSuspension hφ p).1.1 = p.1.1 := by rfl

@[simp, grind =]
lemma toUnitSuspension_snd {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) :
    (toUnitSuspension hφ p).1.2 = p.1.2 / φ p.1.1 := by rfl

/-- Inverse vertical height-rescaling map `UnitSuspension T → SuspensionSpace T φ`, sending
`(x, u) ↦ (x, u * φ x)` for a strictly positive roof `φ`. -/
noncomputable def ofUnitSuspension {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) : SuspensionSpace T φ :=
  ⟨(p.1.1, p.1.2 * φ p.1.1),
    ⟨mul_nonneg p.2.1 (hφ p.1.1).le, (mul_lt_iff_lt_one_left (hφ p.1.1)).mpr p.2.2⟩⟩

lemma ofUnitSuspension_def {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) :
    ofUnitSuspension hφ p =
      ⟨(p.1.1, p.1.2 * φ p.1.1),
        ⟨mul_nonneg p.2.1 (hφ p.1.1).le, (mul_lt_iff_lt_one_left (hφ p.1.1)).mpr p.2.2⟩⟩ := by rfl

@[simp, grind =]
lemma ofUnitSuspension_fst {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) : (ofUnitSuspension hφ p).1.1 = p.1.1 := by rfl

@[simp, grind =]
lemma ofUnitSuspension_snd {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) :
    (ofUnitSuspension hφ p).1.2 = p.1.2 * φ p.1.1 := by rfl

@[simp, grind =]
lemma ofUnitSuspension_toUnitSuspension {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) :
    ofUnitSuspension hφ (toUnitSuspension hφ p) = p :=
  Subtype.ext (Prod.ext rfl (div_mul_cancel₀ p.1.2 (hφ p.1.1).ne'))

@[simp, grind =]
lemma toUnitSuspension_ofUnitSuspension {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) :
    toUnitSuspension hφ (ofUnitSuspension hφ p) = p :=
  Subtype.ext (Prod.ext rfl (mul_div_cancel_right₀ p.1.2 (hφ p.1.1).ne'))

/-- Bundled height-rescaling bijection `SuspensionSpace T φ ≃ UnitSuspension T` for a positive
roof `φ`. -/
noncomputable def suspensionUnitEquiv {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) : SuspensionSpace T φ ≃ UnitSuspension T where
  toFun := toUnitSuspension hφ
  invFun := ofUnitSuspension hφ
  left_inv := ofUnitSuspension_toUnitSuspension hφ
  right_inv := toUnitSuspension_ofUnitSuspension hφ

@[simp, grind =]
lemma suspensionUnitEquiv_apply {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : SuspensionSpace T φ) :
    suspensionUnitEquiv hφ p = toUnitSuspension hφ p := by rfl

@[simp, grind =]
lemma suspensionUnitEquiv_symm_apply {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (p : UnitSuspension T) :
    (suspensionUnitEquiv hφ).symm p = ofUnitSuspension hφ p := by rfl

variable [TopologicalSpace A] [DiscreteTopology A] {T : A → A → Prop}

/-- Bowen–Walters distance on `PaperLib.Dynamics.SuspensionSpace T φ` for a strictly positive roof
`φ`, defined by pulling back `PaperLib.Dynamics.bwUnitDist` along
`PaperLib.Dynamics.toUnitSuspension hφ`. -/
noncomputable def bwDist {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p q : SuspensionSpace T φ) : ℝ :=
  bwUnitDist (toUnitSuspension hφ p) (toUnitSuspension hφ q)

lemma bwDist_def {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p q : SuspensionSpace T φ) :
    bwDist hφ p q = bwUnitDist (toUnitSuspension hφ p) (toUnitSuspension hφ q) := by rfl

/-- Nonnegativity of `PaperLib.Dynamics.bwDist`. -/
theorem bwDist_nonneg {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p q : SuspensionSpace T φ) : 0 ≤ bwDist hφ p q := bwUnitDist_nonneg _ _

@[simp, grind =]
lemma bwDist_self {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p : SuspensionSpace T φ) : bwDist hφ p p = 0 := bwUnitDist_self _

/-- Symmetry of `PaperLib.Dynamics.bwDist`. -/
theorem bwDist_comm {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p q : SuspensionSpace T φ) : bwDist hφ p q = bwDist hφ q p := bwUnitDist_comm _ _

/-- Triangle inequality for `PaperLib.Dynamics.bwDist`. -/
theorem bwDist_triangle {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    (p q r : SuspensionSpace T φ) : bwDist hφ p r ≤ bwDist hφ p q + bwDist hφ q r :=
  bwUnitDist_triangle _ _ _

/-- Barreira–Saussol three-term comparison distance `d_{π, φ}` on `PaperLib.Dynamics.SuspensionSpace
T φ`, combining direct product distance with single-step roof-to-base identifications. -/
noncomputable def barreiraSaussolDist (φ : SymmTwoSidedMarkovSpace T → ℝ)
    (p q : SuspensionSpace T φ) : ℝ :=
  min (dist p.1.1 q.1.1 + |p.1.2 - q.1.2|)
    (min (dist (symmShift T p.1.1) q.1.1 + (φ p.1.1 - p.1.2) + q.1.2)
      (dist p.1.1 (symmShift T q.1.1) + (φ q.1.1 - q.1.2) + p.1.2))

lemma barreiraSaussolDist_def (φ : SymmTwoSidedMarkovSpace T → ℝ)
    (p q : SuspensionSpace T φ) :
    barreiraSaussolDist φ p q =
      min (dist p.1.1 q.1.1 + |p.1.2 - q.1.2|)
        (min (dist (symmShift T p.1.1) q.1.1 + (φ p.1.1 - p.1.2) + q.1.2)
          (dist p.1.1 (symmShift T q.1.1) + (φ q.1.1 - q.1.2) + p.1.2)) := by rfl

/-- Nonnegativity of `PaperLib.Dynamics.barreiraSaussolDist`. -/
theorem barreiraSaussolDist_nonneg (φ : SymmTwoSidedMarkovSpace T → ℝ)
    (p q : SuspensionSpace T φ) : 0 ≤ barreiraSaussolDist φ p q := by
  rw [barreiraSaussolDist_def]
  exact le_min (add_nonneg dist_nonneg (abs_nonneg _))
    (le_min (by linarith [dist_nonneg (x := symmShift T p.1.1) (y := q.1.1), p.2.2, q.2.1])
      (by linarith [dist_nonneg (x := p.1.1) (y := symmShift T q.1.1), q.2.2, p.2.1]))

@[simp, grind =]
lemma barreiraSaussolDist_self (φ : SymmTwoSidedMarkovSpace T → ℝ) (p : SuspensionSpace T φ) :
    barreiraSaussolDist φ p p = 0 :=
  le_antisymm ((by rw [barreiraSaussolDist_def]; exact (min_le_left _ _).trans (by simp)))
    (barreiraSaussolDist_nonneg φ p p)

/-- Symmetry of `PaperLib.Dynamics.barreiraSaussolDist`. -/
theorem barreiraSaussolDist_comm (φ : SymmTwoSidedMarkovSpace T → ℝ)
    (p q : SuspensionSpace T φ) : barreiraSaussolDist φ p q = barreiraSaussolDist φ q p := by
  rw [barreiraSaussolDist_def, barreiraSaussolDist_def, dist_comm p.1.1 q.1.1,
    abs_sub_comm p.1.2 q.1.2, min_comm (dist (symmShift T p.1.1) q.1.1 + _ + _),
    dist_comm p.1.1 (symmShift T q.1.1), dist_comm (symmShift T p.1.1) q.1.1]

/-- Separation property `barreiraSaussolDist φ p q = 0 ↔ p = q`. -/
@[simp, grind =]
theorem barreiraSaussolDist_eq_zero_iff (φ : SymmTwoSidedMarkovSpace T → ℝ)
    {p q : SuspensionSpace T φ} : barreiraSaussolDist φ p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ barreiraSaussolDist_self φ p⟩
  have h2 : 0 < dist (symmShift T p.1.1) q.1.1 + (φ p.1.1 - p.1.2) + q.1.2 := by
    linarith [dist_nonneg (x := symmShift T p.1.1) (y := q.1.1), p.2.2, q.2.1]
  have h3 : 0 < dist p.1.1 (symmShift T q.1.1) + (φ q.1.1 - q.1.2) + p.1.2 := by
    linarith [dist_nonneg (x := p.1.1) (y := symmShift T q.1.1), q.2.2, p.2.1]
  rw [barreiraSaussolDist_def] at h0
  have h1 : dist p.1.1 q.1.1 + |p.1.2 - q.1.2| ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [lt_min hpos (lt_min h2 h3)]
  have hd0 : dist p.1.1 q.1.1 = 0 := by
    linarith [dist_nonneg (x := p.1.1) (y := q.1.1), abs_nonneg (p.1.2 - q.1.2)]
  have hs0 : |p.1.2 - q.1.2| = 0 := by
    linarith [dist_nonneg (x := p.1.1) (y := q.1.1), abs_nonneg (p.1.2 - q.1.2)]
  exact Subtype.ext (Prod.ext (dist_eq_zero.mp hd0) (sub_eq_zero.mp (abs_eq_zero.mp hs0)))

private lemma bwUnitDist_le_direct (p q : UnitSuspension T) :
    bwUnitDist p q ≤ 2 * dist p.1.1 q.1.1 + |p.1.2 - q.1.2| := by
  have h1 : BWStep p (unitSuspMk (q.1.1, p.1.2)) (bwHorizLen p.1.1 q.1.1 p.1.2) := by
    simpa only [unitSuspMk_coe p] using BWStep.horiz p.1.1 q.1.1 p.1.2 p.2.1 p.2.2.le
  have h2 : BWStep (unitSuspMk (q.1.1, p.1.2)) q |p.1.2 - q.1.2| := by
    simpa only [unitSuspMk_coe q] using BWStep.vert q.1.1 p.1.2 q.1.2
  have hle := bwUnitDist_le_length (BWChain.cons h1 (BWChain.single h2))
  simp only [BWChain.length_cons, BWChain.length_single] at hle
  linarith [bwHorizLen_le_two_mul_dist p.1.1 q.1.1 p.2.1 p.2.2.le]

private lemma bwUnitDist_le_roof_to_base (p q : UnitSuspension T) :
    bwUnitDist p q ≤ dist (symmShift T p.1.1) q.1.1 + (1 - p.1.2) + q.1.2 := by
  have h1 : BWStep p (unitSuspMk (symmShift T p.1.1, 0)) |p.1.2 - 1| := by
    have h1' := BWStep.vert p.1.1 p.1.2 1
    rwa [unitSuspMk_coe p, unitSuspMk_one] at h1'
  have h2 := BWStep.horiz (symmShift T p.1.1) q.1.1 0 le_rfl zero_le_one
  have h3 : BWStep (unitSuspMk (q.1.1, 0)) q |0 - q.1.2| := by
    simpa only [unitSuspMk_coe q] using BWStep.vert q.1.1 0 q.1.2
  have hle := bwUnitDist_le_length (BWChain.cons h1 (BWChain.cons h2 (BWChain.single h3)))
  simp only [BWChain.length_cons, BWChain.length_single, bwHorizLen_zero] at hle
  have ha1 : |p.1.2 - 1| = 1 - p.1.2 := by rw [abs_of_neg (by linarith [p.2.2])]; ring
  have ha3 : |(0 : ℝ) - q.1.2| = q.1.2 := by rw [zero_sub, abs_neg, abs_of_nonneg q.2.1]
  linarith

/-- Unit-height Barreira–Saussol upper bound:
`bwUnitDist p q ≤ 2 * barreiraSaussolDist (fun _ ↦ 1) p q`. -/
theorem bwUnitDist_le_two_mul_barreiraSaussolDist (p q : UnitSuspension T) :
    bwUnitDist p q ≤ 2 * barreiraSaussolDist (fun _ ↦ 1) p q := by
  rw [barreiraSaussolDist_def, mul_min_of_nonneg _ _ zero_le_two,
    mul_min_of_nonneg _ _ zero_le_two]
  refine le_min (by linarith [bwUnitDist_le_direct p q, abs_nonneg (p.1.2 - q.1.2)])
    (le_min (by linarith [bwUnitDist_le_roof_to_base p q, bwUnitDist_nonneg p q]) ?_)
  have h := bwUnitDist_le_roof_to_base q p
  rw [bwUnitDist_comm q p, dist_comm (symmShift T q.1.1) p.1.1] at h
  linarith [bwUnitDist_nonneg p q]

private lemma int_eq_neg_one_or_zero_or_one {k : ℤ}
    (hlo : -(5 / 4 : ℝ) < (k : ℝ)) (hhi : (k : ℝ) < 5 / 4) : k = -1 ∨ k = 0 ∨ k = 1 := by
  have h1 : (-2 : ℤ) < k := by
    exact_mod_cast (by push_cast; linarith : ((-2 : ℤ) : ℝ) < (k : ℝ))
  have h2 : k < (2 : ℤ) := by
    exact_mod_cast (by push_cast; linarith : (k : ℝ) < ((2 : ℤ) : ℝ))
  omega

private lemma bwStep_lift {p q : UnitSuspension T} {c : ℝ} (h : BWStep p q c)
    {x₀ : SymmTwoSidedMarkovSpace T} {t₀ : ℝ}
    (hp : unitSuspMk (x₀, t₀) = p) (ht_lo : -(1 / 4 : ℝ) < t₀) (ht_hi : t₀ < 5 / 4) :
    ∃ (x₁ : SymmTwoSidedMarkovSpace T) (t₁ : ℝ),
      unitSuspMk (x₁, t₁) = q ∧ |t₁ - t₀| ≤ c ∧ dist x₀ x₁ + |t₁ - t₀| ≤ 4 * c := by
  cases h with
  | horiz a b u hu0 hu1 =>
    obtain ⟨k, rfl, rfl⟩ := (unitSuspMk_eq_iff x₀ a t₀ u).mp hp
    have hk := int_eq_neg_one_or_zero_or_one (k := k) (by linarith) (by linarith)
    refine ⟨(symmShift T ^ k) b, u - (k : ℝ), (unitSuspMk_eq_iff _ b _ u).mpr ⟨k, rfl, rfl⟩,
      by simp [bwHorizLen_nonneg a b hu0 hu1], ?_⟩
    rw [sub_self, abs_zero, add_zero]
    rcases hk with rfl | rfl | rfl
    · rw [zpow_neg_one, show (symmShift T)⁻¹ = (symmShift T).symm from rfl]
      linarith [dist_symmShift_symm_le a b, dist_le_two_mul_bwHorizLen a b hu0 hu1]
    · rw [zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply]
      linarith [dist_le_two_mul_bwHorizLen a b hu0 hu1, bwHorizLen_nonneg a b hu0 hu1]
    · rw [zpow_one]
      linarith [dist_symmShift_le_two_mul_bwHorizLen a b hu0 hu1, bwHorizLen_nonneg a b hu0 hu1]
  | vert a s₁ s₂ =>
    obtain ⟨k, rfl, rfl⟩ := (unitSuspMk_eq_iff x₀ a t₀ s₁).mp hp
    refine ⟨(symmShift T ^ k) a, s₂ - (k : ℝ), (unitSuspMk_eq_iff _ a _ s₂).mpr ⟨k, rfl, rfl⟩,
      by rw [sub_sub_sub_cancel_right, abs_sub_comm], ?_⟩
    rw [dist_self, zero_add, sub_sub_sub_cancel_right, abs_sub_comm]
    linarith [abs_nonneg (s₁ - s₂)]

private lemma bwChain_lift {p q : UnitSuspension T} (γ : BWChain p q)
    {x₀ : SymmTwoSidedMarkovSpace T} {t₀ tBase : ℝ}
    (hp : unitSuspMk (x₀, t₀) = p) (hb0 : 0 ≤ tBase) (hb1 : tBase < 1)
    (hlen : |t₀ - tBase| + γ.length < 1 / 4) :
    ∃ (x₁ : SymmTwoSidedMarkovSpace T) (t₁ : ℝ),
      unitSuspMk (x₁, t₁) = q ∧ |t₁ - t₀| ≤ γ.length ∧
        dist x₀ x₁ + |t₁ - t₀| ≤ 4 * γ.length := by
  induction γ generalizing x₀ t₀ with
  | nil _ => exact ⟨x₀, t₀, hp, by simp, by simp⟩
  | cons h rest ih =>
    simp only [BWChain.length_cons] at hlen ⊢
    have ht0 := abs_lt.mp (by linarith [h.nonneg, rest.length_nonneg] : |t₀ - tBase| < 1 / 4)
    obtain ⟨xMid, tMid, hMid_mk, hMid_t, hMid_sum⟩ :=
      bwStep_lift h hp (by linarith) (by linarith)
    have htri_b : |tMid - tBase| ≤ |tMid - t₀| + |t₀ - tBase| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (tMid - t₀) (t₀ - tBase)
    obtain ⟨x₁, t₁, hx₁_mk, hx₁_t, hx₁_sum⟩ := ih hMid_mk (by linarith)
    have htri_t : |t₁ - t₀| ≤ |t₁ - tMid| + |tMid - t₀| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (t₁ - tMid) (tMid - t₀)
    exact ⟨x₁, t₁, hx₁_mk, by linarith, by linarith [dist_triangle x₀ xMid x₁]⟩

private lemma barreiraSaussolDist_le_eight_mul_chain_length {p q : UnitSuspension T}
    (γ : BWChain p q) : barreiraSaussolDist (fun _ ↦ 1) p q ≤ 8 * γ.length := by
  by_cases hbig : (1 / 4 : ℝ) ≤ γ.length
  · have hd := dist_symmTwoSidedMarkovSpace_le_one p.1.1 q.1.1
    have ht : |p.1.2 - q.1.2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p.2.1, q.2.2], by linarith [p.2.2, q.2.1]⟩
    rw [barreiraSaussolDist_def]
    exact (min_le_left _ _).trans (by linarith)
  · push Not at hbig
    obtain ⟨x₁, t₁, hx₁_mk, hx₁_t, hx₁_sum⟩ := bwChain_lift γ (unitSuspMk_coe p)
      p.2.1 p.2.2 (by simpa only [sub_self, abs_zero, zero_add] using hbig)
    have ht₁ := abs_lt.mp (hx₁_t.trans_lt hbig)
    have hq_mk : unitSuspMk (x₁, t₁) = unitSuspMk (q.1.1, q.1.2) :=
      hx₁_mk.trans (unitSuspMk_coe q).symm
    obtain ⟨m, rfl, rfl⟩ := (unitSuspMk_eq_iff x₁ q.1.1 t₁ q.1.2).mp hq_mk
    have hm := int_eq_neg_one_or_zero_or_one (k := m)
      (by linarith [p.2.1, p.2.2, q.2.1, q.2.2]) (by linarith [p.2.1, p.2.2, q.2.1, q.2.2])
    rw [barreiraSaussolDist_def]
    rcases hm with rfl | rfl | rfl
    · rw [zpow_neg_one, show (symmShift T)⁻¹ = (symmShift T).symm from rfl] at hx₁_sum
      have hdist : dist (symmShift T p.1.1) q.1.1 ≤ 2 * dist p.1.1 ((symmShift T).symm q.1.1) := by
        simpa only [Homeomorph.apply_symm_apply] using
          dist_symmShift_le p.1.1 ((symmShift T).symm q.1.1)
      have habs : |q.1.2 - ((-1 : ℤ) : ℝ) - p.1.2| = (1 - p.1.2) + q.1.2 := by
        rw [abs_of_nonneg (by push_cast; linarith [p.2.2, q.2.1])]; push_cast; ring
      rw [habs] at hx₁_sum
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (by linarith [dist_nonneg (x := p.1.1) (y := (symmShift T).symm q.1.1), p.2.2, q.2.1])
    · rw [zpow_zero, Homeomorph.one_apply, Int.cast_zero, sub_zero, abs_sub_comm] at hx₁_sum
      exact (min_le_left _ _).trans (by linarith [γ.length_nonneg])
    · rw [zpow_one, Int.cast_one] at hx₁_sum
      have habs : |q.1.2 - 1 - p.1.2| = (1 - q.1.2) + p.1.2 := by
        rw [abs_of_nonpos (by linarith [p.2.1, q.2.2])]; ring
      rw [habs] at hx₁_sum
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [γ.length_nonneg])

/-- Unit-height Barreira–Saussol lower bound:
`barreiraSaussolDist (fun _ ↦ 1) p q ≤ 8 * bwUnitDist p q`. -/
theorem barreiraSaussolDist_le_eight_mul_bwUnitDist (p q : UnitSuspension T) :
    barreiraSaussolDist (fun _ ↦ 1) p q ≤ 8 * bwUnitDist p q := by
  have hdiv : barreiraSaussolDist (fun _ ↦ 1) p q / 8 ≤ bwUnitDist p q :=
    le_csInf (bwUnitDist_set_nonempty p q) fun _ ⟨γ, hγ⟩ ↦ by
      rw [← hγ]; linarith [barreiraSaussolDist_le_eight_mul_chain_length γ]
  linarith

/-- Separation property `bwUnitDist p q = 0 ↔ p = q`. -/
@[simp, grind =]
theorem bwUnitDist_eq_zero_iff {p q : UnitSuspension T} : bwUnitDist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bwUnitDist_self p⟩
  have hle := barreiraSaussolDist_le_eight_mul_bwUnitDist p q
  rw [h0, mul_zero] at hle
  exact (barreiraSaussolDist_eq_zero_iff (fun _ ↦ 1)).mp
    (le_antisymm hle (barreiraSaussolDist_nonneg _ p q))

/-- Separation property `bwDist hφ p q = 0 ↔ p = q`. -/
@[simp, grind =]
theorem bwDist_eq_zero_iff {φ : SymmTwoSidedMarkovSpace T → ℝ} (hφ : ∀ x, 0 < φ x)
    {p q : SuspensionSpace T φ} : bwDist hφ p q = 0 ↔ p = q := by
  rw [bwDist_def, bwUnitDist_eq_zero_iff]
  exact ⟨fun h ↦ (suspensionUnitEquiv hφ).injective h, fun h ↦ h ▸ rfl⟩

private lemma abs_div_sub_div_le {s t a b m L d : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : 0 < b) (ht0 : 0 ≤ t) (htb : t < b)
    (hL : |b - a| ≤ L * d) :
    |s / a - t / b| ≤ m⁻¹ * |s - t| + (m⁻¹ * L) * d := by
  have ha_pos : 0 < a := hm.trans_le ha
  have hsplit : s / a - t / b = (s - t) / a + (t / b) * ((b - a) / a) := by
    field_simp [ha_pos.ne', hb.ne']; ring
  have hinv_le : a⁻¹ ≤ m⁻¹ := inv_anti₀ hm ha
  have h1 : |(s - t) / a| ≤ m⁻¹ * |s - t| := by
    rw [abs_div, abs_of_pos ha_pos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  have h2 : |(t / b) * ((b - a) / a)| ≤ (m⁻¹ * L) * d := by
    rw [abs_mul, abs_of_nonneg (div_nonneg ht0 hb.le), abs_div, abs_of_pos ha_pos]
    have h2a : (t / b) * (|b - a| / a) ≤ 1 * (|b - a| / a) :=
      mul_le_mul_of_nonneg_right ((div_le_one hb).mpr htb.le)
        (div_nonneg (abs_nonneg _) ha_pos.le)
    have h2b : |b - a| / a ≤ m⁻¹ * (L * d) := by
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr ha_pos.le)).trans
        (mul_le_mul_of_nonneg_right hinv_le (by linarith [abs_nonneg (b - a)]))
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma branch_unit_le {φ : SymmTwoSidedMarkovSpace T → ℝ} {m A₁ : ℝ}
    (hm : 0 < m) (hφ_lo : ∀ x, m ≤ φ x) (hA₁1 : 1 ≤ A₁) (hA₁m : m⁻¹ ≤ A₁)
    (p q : SuspensionSpace T φ) :
    dist (symmShift T p.1.1) q.1.1 + (1 - p.1.2 / φ p.1.1) + q.1.2 / φ q.1.1 ≤
      A₁ * (dist (symmShift T p.1.1) q.1.1 + (φ p.1.1 - p.1.2) + q.1.2) := by
  have hφ : ∀ x, 0 < φ x := fun x ↦ hm.trans_le (hφ_lo x)
  have h1u : 1 - p.1.2 / φ p.1.1 ≤ m⁻¹ * (φ p.1.1 - p.1.2) := by
    rw [show 1 - p.1.2 / φ p.1.1 = (φ p.1.1 - p.1.2) / φ p.1.1 by field_simp [(hφ p.1.1).ne'],
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (hφ_lo p.1.1)) (by linarith [p.2.2])
  have hv : q.1.2 / φ q.1.1 ≤ m⁻¹ * q.1.2 := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (hφ_lo q.1.1)) q.2.1
  have h_d := le_mul_of_one_le_left (dist_nonneg (x := symmShift T p.1.1) (y := q.1.1)) hA₁1
  have h_fs := mul_le_mul_of_nonneg_right hA₁m (by linarith [p.2.2] : 0 ≤ φ p.1.1 - p.1.2)
  have h_t := mul_le_mul_of_nonneg_right hA₁m q.2.1
  linarith

private lemma branch_phi_le {φ : SymmTwoSidedMarkovSpace T → ℝ} {M' A₂ : ℝ}
    (hφ : ∀ x, 0 < φ x) (hφ_hi : ∀ x, φ x ≤ M') (hA₂1 : 1 ≤ A₂) (hA₂M : M' ≤ A₂)
    (p q : SuspensionSpace T φ) :
    dist (symmShift T p.1.1) q.1.1 + (φ p.1.1 - p.1.2) + q.1.2 ≤
      A₂ * (dist (symmShift T p.1.1) q.1.1 + (1 - p.1.2 / φ p.1.1) + q.1.2 / φ q.1.1) := by
  have h1u_nn : 0 ≤ 1 - p.1.2 / φ p.1.1 := by linarith [(div_lt_one (hφ p.1.1)).mpr p.2.2]
  have hv_nn : 0 ≤ q.1.2 / φ q.1.1 := div_nonneg q.2.1 (hφ q.1.1).le
  have hfs : φ p.1.1 - p.1.2 ≤ A₂ * (1 - p.1.2 / φ p.1.1) := by
    rw [show φ p.1.1 - p.1.2 = φ p.1.1 * (1 - p.1.2 / φ p.1.1) by field_simp [(hφ p.1.1).ne']]
    exact mul_le_mul_of_nonneg_right ((hφ_hi p.1.1).trans hA₂M) h1u_nn
  have ht : q.1.2 ≤ A₂ * (q.1.2 / φ q.1.1) :=
    calc q.1.2 = φ q.1.1 * (q.1.2 / φ q.1.1) := by field_simp [(hφ q.1.1).ne']
      _ ≤ A₂ * (q.1.2 / φ q.1.1) := mul_le_mul_of_nonneg_right ((hφ_hi q.1.1).trans hA₂M) hv_nn
  have h_d := le_mul_of_one_le_left (dist_nonneg (x := symmShift T p.1.1) (y := q.1.1)) hA₂1
  linarith

/-- **Barreira–Saussol metric equivalence from explicit roof bounds**: for any `L`-Lipschitz roof
`φ` satisfying `0 < m ≤ φ x ≤ M` for all `x`, the Bowen–Walters distance `PaperLib.Dynamics.bwDist`
and the Barreira–Saussol comparison distance `PaperLib.Dynamics.barreiraSaussolDist` are
bi-Lipschitz equivalent on `PaperLib.Dynamics.SuspensionSpace T φ`. -/
theorem barreiraSaussol_equiv_bwDist_of_bounds {φ : SymmTwoSidedMarkovSpace T → ℝ}
    {m M : ℝ} {L : NNReal} (hm : 0 < m) (hφ_lo : ∀ x, m ≤ φ x) (hφ_hi : ∀ x, φ x ≤ M)
    (hφ_lip : LipschitzWith L φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : SuspensionSpace T φ,
      c⁻¹ * barreiraSaussolDist φ p q ≤ bwDist (fun x ↦ hm.trans_le (hφ_lo x)) p q ∧
      bwDist (fun x ↦ hm.trans_le (hφ_lo x)) p q ≤ c * barreiraSaussolDist φ p q := by
  let hφ : ∀ x, 0 < φ x := fun x ↦ hm.trans_le (hφ_lo x)
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hφ_hi' : ∀ x, φ x ≤ M' := fun x ↦ (hφ_hi x).trans (le_max_left M 0)
  let A₁ : ℝ := 1 + m⁻¹ * (L : ℝ) + m⁻¹
  let A₂ : ℝ := 1 + (L : ℝ) + M'
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hA₁1 : 1 ≤ A₁ := by
    dsimp [A₁]; linarith [mul_nonneg (inv_nonneg.mpr hm.le) L.coe_nonneg, inv_pos.mpr hm]
  have hA₁m : m⁻¹ ≤ A₁ := by dsimp [A₁]; linarith [mul_nonneg (inv_nonneg.mpr hm.le) L.coe_nonneg]
  have hA₂1 : 1 ≤ A₂ := by dsimp [A₂]; linarith [L.coe_nonneg, hM'_nn]
  have hA₂M : M' ≤ A₂ := by dsimp [A₂]; linarith [L.coe_nonneg]
  let c : ℝ := max (2 * A₁) (8 * A₂)
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity : 0 < 2 * A₁) (le_max_left _ _)
  refine ⟨c, hc_pos, fun p q ↦ ?_⟩
  have hlip_xy : |φ p.1.1 - φ q.1.1| ≤ (L : ℝ) * dist p.1.1 q.1.1 := by
    simpa only [Real.dist_eq] using hφ_lip.dist_le_mul p.1.1 q.1.1
  have h1_u : dist p.1.1 q.1.1 + |p.1.2 / φ p.1.1 - q.1.2 / φ q.1.1| ≤
      A₁ * (dist p.1.1 q.1.1 + |p.1.2 - q.1.2|) := by
    have huv := abs_div_sub_div_le (s := p.1.2) hm (hφ_lo p.1.1) (hφ q.1.1) q.2.1 q.2.2
      (by rwa [abs_sub_comm])
    have h_d := mul_le_mul_of_nonneg_right (by dsimp [A₁]; linarith [inv_pos.mpr hm] :
      1 + m⁻¹ * (L : ℝ) ≤ A₁) (dist_nonneg (x := p.1.1) (y := q.1.1))
    have h_s := mul_le_mul_of_nonneg_right hA₁m (abs_nonneg (p.1.2 - q.1.2))
    linarith
  have hd1_le : barreiraSaussolDist (fun _ ↦ 1) (toUnitSuspension hφ p) (toUnitSuspension hφ q) ≤
      A₁ * barreiraSaussolDist φ p q := by
    rw [barreiraSaussolDist_def, barreiraSaussolDist_def,
      mul_min_of_nonneg _ _ hA₁_pos.le, mul_min_of_nonneg _ _ hA₁_pos.le]
    have h3_u := branch_unit_le hm hφ_lo hA₁1 hA₁m q p
    rw [dist_comm (symmShift T q.1.1) p.1.1] at h3_u
    exact min_le_min h1_u (min_le_min (branch_unit_le hm hφ_lo hA₁1 hA₁m p q) h3_u)
  have h1_phi : dist p.1.1 q.1.1 + |p.1.2 - q.1.2| ≤
      A₂ * (dist p.1.1 q.1.1 + |p.1.2 / φ p.1.1 - q.1.2 / φ q.1.1|) := by
    set u := p.1.2 / φ p.1.1; set v := q.1.2 / φ q.1.1
    have hst : p.1.2 - q.1.2 = (u - v) * φ p.1.1 + v * (φ p.1.1 - φ q.1.1) := by
      dsimp [u, v]; field_simp [(hφ p.1.1).ne', (hφ q.1.1).ne']; ring
    have hv_nn : 0 ≤ v := div_nonneg q.2.1 (hφ q.1.1).le
    have hst_le : |p.1.2 - q.1.2| ≤ M' * |u - v| + (L : ℝ) * dist p.1.1 q.1.1 := by
      calc |p.1.2 - q.1.2|
          ≤ |(u - v) * φ p.1.1| + |v * (φ p.1.1 - φ q.1.1)| := hst ▸ abs_add_le _ _
        _ = |u - v| * φ p.1.1 + v * |φ p.1.1 - φ q.1.1| := by
            rw [abs_mul, abs_of_pos (hφ p.1.1), abs_mul, abs_of_nonneg hv_nn]
        _ ≤ |u - v| * M' + 1 * ((L : ℝ) * dist p.1.1 q.1.1) :=
            add_le_add (mul_le_mul_of_nonneg_left (hφ_hi' p.1.1) (abs_nonneg _))
              ((mul_le_mul_of_nonneg_left hlip_xy hv_nn).trans
                (mul_le_mul_of_nonneg_right ((div_le_one (hφ q.1.1)).mpr q.2.2.le) (by positivity)))
        _ = M' * |u - v| + (L : ℝ) * dist p.1.1 q.1.1 := by ring
    have h_d := mul_le_mul_of_nonneg_right (by dsimp [A₂]; linarith : 1 + (L : ℝ) ≤ A₂)
      (dist_nonneg (x := p.1.1) (y := q.1.1))
    have h_uv := mul_le_mul_of_nonneg_right hA₂M (abs_nonneg (u - v))
    linarith
  have hdphi_le : barreiraSaussolDist φ p q ≤
      A₂ * barreiraSaussolDist (fun _ ↦ 1) (toUnitSuspension hφ p) (toUnitSuspension hφ q) := by
    rw [barreiraSaussolDist_def, barreiraSaussolDist_def,
      mul_min_of_nonneg _ _ hA₂_pos.le, mul_min_of_nonneg _ _ hA₂_pos.le]
    have h3_phi := branch_phi_le hφ hφ_hi' hA₂1 hA₂M q p
    rw [dist_comm (symmShift T q.1.1) p.1.1] at h3_phi
    exact min_le_min h1_phi (min_le_min (branch_phi_le hφ hφ_hi' hA₂1 hA₂M p q) h3_phi)
  refine ⟨?_, ?_⟩
  · have h3 : barreiraSaussolDist φ p q ≤ c * bwDist hφ p q :=
      hdphi_le.trans ((mul_le_mul_of_nonneg_left
        (barreiraSaussolDist_le_eight_mul_bwUnitDist _ _) hA₂_pos.le).trans
        (by rw [← mul_assoc, mul_comm A₂ 8]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (bwDist_nonneg hφ p q)))
    calc c⁻¹ * barreiraSaussolDist φ p q
        ≤ c⁻¹ * (c * bwDist hφ p q) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc_pos.le)
      _ = bwDist hφ p q := by field_simp [hc_pos.ne']
  · exact (bwUnitDist_le_two_mul_barreiraSaussolDist _ _).trans
      ((mul_le_mul_of_nonneg_left hd1_le zero_le_two).trans
        (by rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (barreiraSaussolDist_nonneg φ p q)))

/-- **Barreira–Saussol metric equivalence** (Proposition 17): over a finite discrete alphabet `A`,
for any strictly positive Lipschitz roof `φ : SymmTwoSidedMarkovSpace T → ℝ`, there exists `c > 0`
such that `c⁻¹ * barreiraSaussolDist φ p q ≤ bwDist hφ p q ≤ c * barreiraSaussolDist φ p q` for
all `p, q : SuspensionSpace T φ`. -/
theorem barreiraSaussol_equiv_bwDist [Finite A] {φ : SymmTwoSidedMarkovSpace T → ℝ} {L : NNReal}
    (hφ_pos : ∀ x, 0 < φ x) (hφ_lip : LipschitzWith L φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : SuspensionSpace T φ,
      c⁻¹ * barreiraSaussolDist φ p q ≤ bwDist hφ_pos p q ∧
      bwDist hφ_pos p q ≤ c * barreiraSaussolDist φ p q := by
  by_cases hne : Nonempty (SymmTwoSidedMarkovSpace T)
  · obtain ⟨xMin, -, hxMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      hφ_lip.continuous.continuousOn
    obtain ⟨xMax, -, hxMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hφ_lip.continuous.continuousOn
    exact barreiraSaussol_equiv_bwDist_of_bounds (hφ_pos xMin) (fun x ↦ hxMin (Set.mem_univ x))
      (fun x ↦ hxMax (Set.mem_univ x)) hφ_lip
  · exact ⟨1, zero_lt_one, fun p _ ↦ False.elim (hne ⟨p.1.1⟩)⟩

end GeneralRoofAndBarreiraSaussol

section MetricSpaceAndBorel

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Genuine Bowen–Walters `MetricSpace` on `PaperLib.Dynamics.UnitSuspension T`. -/
@[instance_reducible]
noncomputable def bwUnitMetricSpace (T : A → A → Prop) : MetricSpace (UnitSuspension T) where
  dist := bwUnitDist
  dist_self := bwUnitDist_self
  dist_comm := bwUnitDist_comm
  dist_triangle := bwUnitDist_triangle
  eq_of_dist_eq_zero h := bwUnitDist_eq_zero_iff.mp h

/-- Genuine Bowen–Walters `MetricSpace` on `PaperLib.Dynamics.SuspensionSpace T φ` for a strictly
positive roof `φ`. -/
@[instance_reducible]
noncomputable def bwMetricSpace {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) : MetricSpace (SuspensionSpace T φ) where
  dist := bwDist hφ
  dist_self := bwDist_self hφ
  dist_comm := bwDist_comm hφ
  dist_triangle := bwDist_triangle hφ
  eq_of_dist_eq_zero h := (bwDist_eq_zero_iff hφ).mp h

private lemma direct_lt_of_bwUnitDist_lt {T : A → A → Prop} {u v : UnitSuspension T} {δ : ℝ}
    (hbw : bwUnitDist v u < δ / 8)
    (hb2 : δ ≤ dist (symmShift T u.1.1) v.1.1 + (1 - u.1.2) + v.1.2)
    (hb3 : δ ≤ dist u.1.1 (symmShift T v.1.1) + (1 - v.1.2) + u.1.2) :
    dist u.1.1 v.1.1 + |u.1.2 - v.1.2| < δ := by
  have hd_lt : barreiraSaussolDist (fun _ ↦ 1) u v < δ := by
    rw [bwUnitDist_comm] at hbw
    linarith [barreiraSaussolDist_le_eight_mul_bwUnitDist u v]
  rw [barreiraSaussolDist_def] at hd_lt
  by_contra hge; push Not at hge
  linarith [le_min hge (le_min hb2 hb3)]

private lemma measurable_val_from_bwUnitMetricSpace (T : A → A → Prop) :
    @Measurable (UnitSuspension T) (SymmTwoSidedMarkovSpace T × ℝ)
      (@borel (UnitSuspension T) (bwUnitMetricSpace T).toUniformSpace.toTopologicalSpace)
      inferInstance Subtype.val := by
  let mBW1 : MetricSpace (UnitSuspension T) := bwUnitMetricSpace T
  let tBW1 : TopologicalSpace (UnitSuspension T) := mBW1.toUniformSpace.toTopologicalSpace
  have hBorelProd : BorelSpace (SymmTwoSidedMarkovSpace T × ℝ) := inferInstance
  rw [hBorelProd.measurable_eq]
  refine @measurable_generateFrom _ _ (@borel _ tBW1) _ Subtype.val fun U hU ↦ ?_
  let A₀ : Set (UnitSuspension T) := {u | u.1.2 = 0}
  let Apos : Set (UnitSuspension T) := {u | 0 < u.1.2}
  have hApos_open : @IsOpen _ tBW1 Apos := by
    rw [@Metric.isOpen_iff _ mBW1.toPseudoMetricSpace]
    intro u hu
    let δ : ℝ := min u.1.2 (1 - u.1.2)
    have hδ : 0 < δ := lt_min hu (by linarith [u.2.2])
    refine ⟨δ / 8, by positivity, fun v hv ↦ ?_⟩
    have hdir := direct_lt_of_bwUnitDist_lt hv
      (by linarith [min_le_right u.1.2 (1 - u.1.2),
        dist_nonneg (x := symmShift T u.1.1) (y := v.1.1), v.2.1])
      (by linarith [min_le_left u.1.2 (1 - u.1.2),
        dist_nonneg (x := u.1.1) (y := symmShift T v.1.1), v.2.2])
    have habs : |u.1.2 - v.1.2| < u.1.2 := by
      linarith [min_le_left u.1.2 (1 - u.1.2), dist_nonneg (x := u.1.1) (y := v.1.1)]
    change 0 < v.1.2; linarith [(abs_lt.mp habs).2]
  have hA₀_meas : @MeasurableSet _ (@borel _ tBW1) A₀ := by
    have hA₀_eq : A₀ = Aposᶜ := by
      ext u; simp only [A₀, Apos, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      exact ⟨le_of_eq, fun h ↦ le_antisymm h u.2.1⟩
    rw [hA₀_eq]
    exact (MeasurableSpace.measurableSet_generateFrom hApos_open).compl
  have hU_pos_open : @IsOpen _ tBW1 (Subtype.val ⁻¹' U ∩ Apos) := by
    rw [@Metric.isOpen_iff _ mBW1.toPseudoMetricSpace]
    intro u ⟨huU, huPos⟩
    obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU u.1 huU
    let δ : ℝ := min (min u.1.2 (1 - u.1.2)) ε
    have hδ : 0 < δ := lt_min (lt_min huPos (by linarith [u.2.2])) hε
    refine ⟨δ / 8, by positivity, fun v hv ↦ ?_⟩
    have hδ1 : δ ≤ u.1.2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ 1 - u.1.2 := (min_le_left _ _).trans (min_le_right _ _)
    have hdir := direct_lt_of_bwUnitDist_lt hv
      (by linarith [dist_nonneg (x := symmShift T u.1.1) (y := v.1.1), v.2.1])
      (by linarith [dist_nonneg (x := u.1.1) (y := symmShift T v.1.1), v.2.2])
    have h1 : dist v.1.1 u.1.1 < ε := by
      rw [dist_comm]; linarith [min_le_right (min u.1.2 (1 - u.1.2)) ε, abs_nonneg (u.1.2 - v.1.2)]
    have h2 : dist v.1.2 u.1.2 < ε := by
      rw [Real.dist_eq, abs_sub_comm]
      linarith [min_le_right (min u.1.2 (1 - u.1.2)) ε, dist_nonneg (x := u.1.1) (y := v.1.1)]
    have h3 : 0 < v.1.2 := by
      linarith [(abs_lt.mp (by linarith [dist_nonneg (x := u.1.1) (y := v.1.1)] :
        |u.1.2 - v.1.2| < u.1.2)).2]
    exact ⟨hballU (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h1 h2), h3⟩
  have hU_zero_meas : @MeasurableSet _ (@borel _ tBW1) (Subtype.val ⁻¹' U ∩ A₀) := by
    have hball_exists : ∀ u ∈ Subtype.val ⁻¹' U ∩ A₀,
        ∃ r > 0, ∀ v ∈ A₀, bwUnitDist v u < r → v.1 ∈ U := by
      intro u ⟨huU, hu0⟩
      obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU u.1 huU
      let δ : ℝ := min 1 ε
      have hδ : 0 < δ := lt_min zero_lt_one hε
      refine ⟨δ / 8, div_pos hδ (by norm_num), fun v hv0 hv_lt ↦ ?_⟩
      have hu_eq : u.1.2 = 0 := hu0
      have hv_eq : v.1.2 = 0 := hv0
      have hdir := direct_lt_of_bwUnitDist_lt hv_lt
        (by rw [hu_eq, hv_eq]; linarith [min_le_left (1 : ℝ) ε,
          dist_nonneg (x := symmShift T u.1.1) (y := v.1.1)])
        (by rw [hu_eq, hv_eq]; linarith [min_le_left (1 : ℝ) ε,
          dist_nonneg (x := u.1.1) (y := symmShift T v.1.1)])
      have h1 : dist v.1.1 u.1.1 < ε := by
        rw [dist_comm]; linarith [min_le_right (1 : ℝ) ε, abs_nonneg (u.1.2 - v.1.2)]
      have h2 : dist v.1.2 u.1.2 < ε := by rw [hu_eq, hv_eq, dist_self]; exact hε
      exact hballU (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h1 h2)
    choose r hr_pos hr_sub using hball_exists
    let V : Set (UnitSuspension T) :=
      ⋃ u : UnitSuspension T, ⋃ hu : u ∈ Subtype.val ⁻¹' U ∩ A₀,
        @Metric.ball _ mBW1.toPseudoMetricSpace u (r u hu)
    have hV_open : @IsOpen _ tBW1 V :=
      @isOpen_iUnion _ _ tBW1 _ fun _ ↦
        @isOpen_iUnion _ _ tBW1 _ fun _ ↦ @Metric.isOpen_ball _ mBW1.toPseudoMetricSpace _ _
    have hEq : Subtype.val ⁻¹' U ∩ A₀ = V ∩ A₀ := by
      ext v; constructor
      · intro hv
        refine ⟨?_, hv.2⟩
        simp only [V, Set.mem_iUnion]
        exact ⟨v, hv, by change bwUnitDist v v < r v hv; rw [bwUnitDist_self]; exact hr_pos v hv⟩
      · rintro ⟨hvV, hv0⟩
        simp only [V, Set.mem_iUnion] at hvV
        obtain ⟨u, hu, hvu⟩ := hvV; exact ⟨hr_sub u hu v hv0 hvu, hv0⟩
    rw [hEq]
    exact (MeasurableSpace.measurableSet_generateFrom hV_open).inter hA₀_meas
  have hunion : Subtype.val ⁻¹' U = (Subtype.val ⁻¹' U ∩ Apos) ∪ (Subtype.val ⁻¹' U ∩ A₀) := by
    ext u
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Apos, A₀, Set.mem_ofPred_eq]
    exact ⟨fun hu ↦
        (lt_or_eq_of_le u.2.1).elim (fun h ↦ Or.inl ⟨hu, h⟩) (fun h ↦ Or.inr ⟨hu, h.symm⟩),
      by rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu⟩
  rw [hunion]
  exact (MeasurableSpace.measurableSet_generateFrom hU_pos_open).union hU_zero_meas

/-- For any continuous strictly positive roof `φ`, every open set of
`PaperLib.Dynamics.bwMetricSpace hφ` is measurable in the ambient product subspace `σ`-algebra on
`PaperLib.Dynamics.SuspensionSpace T φ`. -/
theorem measurableSet_bwOpen {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (hφ_cont : Continuous φ) {U : Set (SuspensionSpace T φ)}
    (hU : @IsOpen _ (bwMetricSpace hφ).toUniformSpace.toTopologicalSpace U) :
    MeasurableSet U := by
  have hU_sub : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨ε, hε, hball⟩ :=
      (@Metric.isOpen_iff _ (bwMetricSpace hφ).toPseudoMetricSpace).mp hU p hp
    have hcont_fst : Continuous (fun q : SuspensionSpace T φ ↦ q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hcont_u : Continuous (fun q : SuspensionSpace T φ ↦ q.1.2 / φ q.1.1) :=
      (continuous_snd.comp continuous_subtype_val).div (hφ_cont.comp hcont_fst)
        fun q ↦ (hφ q.1.1).ne'
    have h1 : ∀ᶠ q : SuspensionSpace T φ in nhds p, dist q.1.1 p.1.1 < ε / 4 :=
      hcont_fst.continuousAt.tendsto.eventually (Metric.ball_mem_nhds p.1.1 (by positivity))
    have h2 : ∀ᶠ q : SuspensionSpace T φ in nhds p,
        |q.1.2 / φ q.1.1 - p.1.2 / φ p.1.1| < ε / 4 := by
      filter_upwards [hcont_u.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (p.1.2 / φ p.1.1) (by positivity : 0 < ε / 4))] with q hq
      simpa only [Metric.mem_ball, Real.dist_eq] using hq
    filter_upwards [h1, h2] with q hq1 hq2
    refine hball (show bwDist hφ q p < ε from ?_)
    have hle := bwUnitDist_le_direct (toUnitSuspension hφ q) (toUnitSuspension hφ p)
    change bwDist hφ q p ≤ 2 * dist q.1.1 p.1.1 + |q.1.2 / φ q.1.1 - p.1.2 / φ p.1.1| at hle
    linarith
  exact hU_sub.measurableSet

/-- Every open ball of `PaperLib.Dynamics.bwMetricSpace hφ` is measurable in the ambient subspace
`σ`-algebra on `PaperLib.Dynamics.SuspensionSpace T φ`. -/
theorem measurableSet_bwBall {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (hφ_cont : Continuous φ) (p : SuspensionSpace T φ) (r : ℝ) :
    MeasurableSet (@Metric.ball _ (bwMetricSpace hφ).toPseudoMetricSpace p r) :=
  measurableSet_bwOpen hφ hφ_cont (@Metric.isOpen_ball _ (bwMetricSpace hφ).toPseudoMetricSpace p r)

/-- **Borel `σ`-algebra coincidence**: for any continuous strictly positive roof `φ`, the Borel
`σ`-algebra of `PaperLib.Dynamics.bwMetricSpace hφ` equals the ambient product subspace `σ`-algebra
`Subtype.instMeasurableSpace` on `PaperLib.Dynamics.SuspensionSpace T φ`. -/
theorem borel_bwMetricSpace_eq {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (hφ_cont : Continuous φ) :
    @borel (SuspensionSpace T φ) (bwMetricSpace hφ).toUniformSpace.toTopologicalSpace =
      (inferInstance : MeasurableSpace (SuspensionSpace T φ)) := by
  let tBW := (bwMetricSpace hφ).toUniformSpace.toTopologicalSpace
  let tBW1 := (bwUnitMetricSpace T).toUniformSpace.toTopologicalSpace
  refine le_antisymm ?_ ?_
  · exact MeasurableSpace.generateFrom_le fun U hU ↦ measurableSet_bwOpen hφ hφ_cont hU
  · change MeasurableSpace.comap Subtype.val inferInstance ≤ @borel _ tBW
    rw [MeasurableSpace.comap_le_iff_le_map]
    change @Measurable (SuspensionSpace T φ) (SymmTwoSidedMarkovSpace T × ℝ)
      (@borel _ tBW) inferInstance Subtype.val
    have hcont_toUnit : @Continuous (SuspensionSpace T φ) (UnitSuspension T) tBW tBW1
        (toUnitSuspension hφ) :=
      (@Metric.continuous_iff _ _ (bwMetricSpace hφ).toPseudoMetricSpace
        (bwUnitMetricSpace T).toPseudoMetricSpace).mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hq ↦ hq⟩
    have hmeas_toUnit : @Measurable (SuspensionSpace T φ) (UnitSuspension T)
        (@borel _ tBW) (@borel _ tBW1) (toUnitSuspension hφ) :=
      @measurable_generateFrom _ _ (@borel _ tBW) _ (toUnitSuspension hφ) fun _ hU ↦
        MeasurableSpace.measurableSet_generateFrom (hU.preimage hcont_toUnit)
    have hcont_scale : Continuous
        (fun z : SymmTwoSidedMarkovSpace T × ℝ ↦ (z.1, z.2 * φ z.1)) :=
      continuous_fst.prodMk (continuous_snd.mul (hφ_cont.comp continuous_fst))
    have hcomp : (Subtype.val : SuspensionSpace T φ → SymmTwoSidedMarkovSpace T × ℝ) =
        (fun z : SymmTwoSidedMarkovSpace T × ℝ ↦ (z.1, z.2 * φ z.1)) ∘
          Subtype.val ∘ toUnitSuspension hφ := by
      ext p <;> simp [div_mul_cancel₀ _ (hφ p.1.1).ne']
    rw [hcomp]
    exact hcont_scale.measurable.comp ((measurable_val_from_bwUnitMetricSpace T).comp hmeas_toUnit)

/-- `BorelSpace` witness pairing the Bowen–Walters metric topology `(bwMetricSpace hφ)` with the
ambient subspace measurable space on `PaperLib.Dynamics.SuspensionSpace T φ`. -/
theorem borelSpace_bwMetricSpace {T : A → A → Prop} {φ : SymmTwoSidedMarkovSpace T → ℝ}
    (hφ : ∀ x, 0 < φ x) (hφ_cont : Continuous φ) :
    @BorelSpace (SuspensionSpace T φ) (bwMetricSpace hφ).toUniformSpace.toTopologicalSpace
      inferInstance :=
  @BorelSpace.mk (SuspensionSpace T φ) (bwMetricSpace hφ).toUniformSpace.toTopologicalSpace
    inferInstance (borel_bwMetricSpace_eq hφ hφ_cont).symm

end MetricSpaceAndBorel

section SuspensionSemiflowRegularity

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {T : A → A → Prop}

private lemma bwDist_specialSemiflowRestrict_zero_le {φ : SymmTwoSidedMarkovSpace T → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hφ_lo : ∀ x, ε ≤ φ x)
    (q : SuspensionSpace T φ) {t : ℝ} (ht : 0 ≤ t) :
    bwDist (fun x ↦ hε.trans_le (hφ_lo x)) q
      (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht q) ≤ ε⁻¹ * t := by
  let hφ : ∀ x, 0 < φ x := fun x ↦ hε.trans_le (hφ_lo x)
  set x := q.1.1; set s₀ := q.1.2
  set m := lapCount ⇑(symmShift T) φ x (s₀ + t)
  set q' := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht q
  have hq'_fst : q'.1.1 = (⇑(symmShift T))^[m] x := by rfl
  have hq'_snd : q'.1.2 = s₀ + t - birkhoffSum ⇑(symmShift T) φ m x := by rfl
  set r : ℝ := q'.1.2 / φ q'.1.1
  have hr0 : 0 ≤ r := div_nonneg q'.2.1 (hφ q'.1.1).le
  have hstep : BWStep (toUnitSuspension hφ q) (toUnitSuspension hφ q')
      |s₀ / φ x - ((m : ℝ) + r)| := by
    have hq'_mk : unitSuspMk (x, (m : ℝ) + r) = toUnitSuspension hφ q' := by
      rw [show (m : ℝ) + r = r + ((m : ℤ) : ℝ) by push_cast; ring, unitSuspMk_add_intCast,
        homeomorph_zpow_natCast_eq_iterate, ← hq'_fst]
      exact unitSuspMk_coe (toUnitSuspension hφ q')
    have hq_mk : unitSuspMk (x, s₀ / φ x) = toUnitSuspension hφ q :=
      unitSuspMk_coe (toUnitSuspension hφ q)
    simpa only [hq_mk, hq'_mk] using BWStep.vert x (s₀ / φ x) ((m : ℝ) + r)
  have hbw : bwDist hφ q q' ≤ |s₀ / φ x - ((m : ℝ) + r)| := bwUnitDist_le_of_step hstep
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hq'_s : q'.1.2 = s₀ + t := by rw [hq'_snd, hm0, birkhoffSum_zero_apply, sub_zero]
    have hq'_x : q'.1.1 = x := by rw [hq'_fst, hm0, Function.iterate_zero_apply]
    have hdiff : |s₀ / φ x - ((m : ℝ) + r)| = t / φ x := by
      rw [hm0, Nat.cast_zero, zero_add]; dsimp [r]
      rw [hq'_s, hq'_x, ← sub_div, sub_add_cancel_left, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg ht (hφ x).le)]
    rw [hdiff, div_eq_inv_mul] at hbw
    exact hbw.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hε (hφ_lo x)) ht)
  · have hs₀_lt1 : s₀ / φ x < 1 := (div_lt_one (hφ x)).mpr q.2.2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hdiff : |s₀ / φ x - ((m : ℝ) + r)| = (1 - s₀ / φ x) + ((m - 1 : ℕ) : ℝ) + r := by
      rw [abs_of_neg (by linarith), Nat.cast_sub hm_pos, Nat.cast_one]; ring
    have hpart1 : 1 - s₀ / φ x ≤ ε⁻¹ * (φ x - s₀) := by
      rw [show 1 - s₀ / φ x = (φ x - s₀) / φ x by field_simp [(hφ x).ne'], div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hφ_lo x)) (by linarith [q.2.2])
    have hpart2 : ((m - 1 : ℕ) : ℝ) ≤ ε⁻¹ * (birkhoffSum ⇑(symmShift T) φ m x - φ x) := by
      have hbirk : birkhoffSum ⇑(symmShift T) φ m x =
          φ x + birkhoffSum ⇑(symmShift T) φ (m - 1) (symmShift T x) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, birkhoffSum, Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, birkhoffSum, add_comm]
      have hmul : ((m - 1 : ℕ) : ℝ) * ε ≤ birkhoffSum ⇑(symmShift T) φ m x - φ x := by
        linarith [nsmul_le_birkhoffSum_of_pos ⇑(symmShift T) hφ_lo (m - 1) (symmShift T x)]
      calc ((m - 1 : ℕ) : ℝ) = ε⁻¹ * (((m - 1 : ℕ) : ℝ) * ε) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (birkhoffSum ⇑(symmShift T) φ m x - φ x) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
    have hpart3 : r ≤ ε⁻¹ * (s₀ + t - birkhoffSum ⇑(symmShift T) φ m x) := by
      dsimp [r]; rw [div_eq_inv_mul, ← hq'_snd]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hφ_lo q'.1.1)) q'.2.1
    linarith

/-- **Bounded speed of the suspension semiflow** (quantitative form): if `φ x ≥ ε > 0` for all
`x`, then `bwDist _ (Φ_φ^s p) (Φ_φ^{s + t} p) ≤ ε⁻¹ * t` for all `p : SuspensionSpace T φ` and
all `0 ≤ s`, `0 ≤ t`. -/
theorem bwDist_specialSemiflowRestrict_le {φ : SymmTwoSidedMarkovSpace T → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hφ_lo : ∀ x, ε ≤ φ x)
    (p : SuspensionSpace T φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bwDist (fun x ↦ hε.trans_le (hφ_lo x))
      (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo hs p)
      (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo (add_nonneg hs ht) p) ≤ ε⁻¹ * t := by
  rw [specialSemiflowRestrict_add ⇑(symmShift T) hε hφ_lo hs ht p]
  exact bwDist_specialSemiflowRestrict_zero_le hε hφ_lo _ ht

/-- **Bounded speed of the suspension semiflow**: if `φ x ≥ ε > 0` for all `x`, there exists
`K > 0` such that `bwDist _ (Φ_φ^s p) (Φ_φ^{s + t} p) ≤ K * t` for all `p : SuspensionSpace T φ`,
`0 ≤ s`, and `0 < t`. -/
theorem exists_bounded_speed_specialSemiflowRestrict {φ : SymmTwoSidedMarkovSpace T → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hφ_lo : ∀ x, ε ≤ φ x) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : SuspensionSpace T φ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t),
      bwDist (fun x ↦ hε.trans_le (hφ_lo x))
        (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo hs p)
        (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo (add_nonneg hs ht.le) p) ≤ K * t :=
  ⟨ε⁻¹, inv_pos.mpr hε, fun p _ _ hs ht ↦
    bwDist_specialSemiflowRestrict_le hε hφ_lo p hs ht.le⟩

private lemma abs_birkhoffSum_sub_le {φ : SymmTwoSidedMarkovSpace T → ℝ} {L : NNReal}
    (hφ_lip : LipschitzWith L φ) (k : ℕ) (x y : SymmTwoSidedMarkovSpace T) :
    |birkhoffSum ⇑(symmShift T) φ k x - birkhoffSum ⇑(symmShift T) φ k y| ≤
      (L : ℝ) * ((2 : ℝ) ^ k - 1) * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply]
    have hsplit : (birkhoffSum ⇑(symmShift T) φ k x + φ ((⇑(symmShift T))^[k] x)) -
        (birkhoffSum ⇑(symmShift T) φ k y + φ ((⇑(symmShift T))^[k] y)) =
        (birkhoffSum ⇑(symmShift T) φ k x - birkhoffSum ⇑(symmShift T) φ k y) +
          (φ ((⇑(symmShift T))^[k] x) - φ ((⇑(symmShift T))^[k] y)) := by ring
    have hterm : |φ ((⇑(symmShift T))^[k] x) - φ ((⇑(symmShift T))^[k] y)| ≤
        (L : ℝ) * (2 : ℝ) ^ k * dist x y := by
      have h1 : |φ ((⇑(symmShift T))^[k] x) - φ ((⇑(symmShift T))^[k] y)| ≤
          (L : ℝ) * dist ((⇑(symmShift T))^[k] x) ((⇑(symmShift T))^[k] y) := by
        simpa only [Real.dist_eq] using
          hφ_lip.dist_le_mul ((⇑(symmShift T))^[k] x) ((⇑(symmShift T))^[k] y)
      calc |φ ((⇑(symmShift T))^[k] x) - φ ((⇑(symmShift T))^[k] y)|
          ≤ (L : ℝ) * ((2 : ℝ) ^ k * dist x y) :=
            h1.trans (mul_le_mul_of_nonneg_left (dist_symmShift_iterate_le k x y) L.coe_nonneg)
        _ = (L : ℝ) * (2 : ℝ) ^ k * dist x y := by ring
    rw [hsplit, pow_succ]
    linarith [abs_add_le (birkhoffSum ⇑(symmShift T) φ k x - birkhoffSum ⇑(symmShift T) φ k y)
      (φ ((⇑(symmShift T))^[k] x) - φ ((⇑(symmShift T))^[k] y))]

private lemma bwDist_base_of_lapCount_lt {φ : SymmTwoSidedMarkovSpace T → ℝ}
    {ε : ℝ} {L : NNReal} (hε : 0 < ε) (hφ_lo : ∀ x, ε ≤ φ x) (hφ_lip : LipschitzWith L φ)
    {t : ℝ} (ht : 0 ≤ t) {x y : SymmTwoSidedMarkovSpace T} {N : ℕ}
    (hlt : lapCount ⇑(symmShift T) φ x t < lapCount ⇑(symmShift T) φ y t)
    (hnN : lapCount ⇑(symmShift T) φ y t ≤ N) :
    bwDist (fun z ↦ hε.trans_le (hφ_lo z))
      (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht
        ⟨(x, 0), ⟨le_rfl, hε.trans_le (hφ_lo x)⟩⟩)
      (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht
        ⟨(y, 0), ⟨le_rfl, hε.trans_le (hφ_lo y)⟩⟩) ≤
      (2 + 2 * ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ N * dist x y := by
  let hφ : ∀ z, 0 < φ z := fun z ↦ hε.trans_le (hφ_lo z)
  have hφ₀ : ∀ z, 0 ≤ φ z := fun z ↦ (hφ z).le
  set m := lapCount ⇑(symmShift T) φ x t; set n := lapCount ⇑(symmShift T) φ y t
  have hm1_le_n : m + 1 ≤ n := Nat.succ_le_of_lt hlt
  have hx_b := (lapCount_eq_iff_birkhoffSum_bounds ⇑(symmShift T) hε hφ_lo x ht m).mp rfl
  have hy_b := (lapCount_eq_iff_birkhoffSum_bounds ⇑(symmShift T) hε hφ_lo y ht n).mp rfl
  have hSy_le_t : birkhoffSum ⇑(symmShift T) φ (m + 1) y ≤ t :=
    (monotone_birkhoffSum_of_nonneg ⇑(symmShift T) hφ₀ y hm1_le_n).trans hy_b.1
  have hSy_nn : 0 ≤ birkhoffSum ⇑(symmShift T) φ (m + 1) y := Finset.sum_nonneg fun _ _ ↦ hφ₀ _
  let p₀ : SuspensionSpace T φ := ⟨(x, 0), ⟨le_rfl, hφ x⟩⟩
  let q₀ : SuspensionSpace T φ := ⟨(y, 0), ⟨le_rfl, hφ y⟩⟩
  let p := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht p₀
  let q := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht q₀
  let w := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo
    (add_nonneg ht (sub_nonneg.mpr hx_b.2.le)) p₀
  let z := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo hSy_nn q₀
  have hpw := bwDist_specialSemiflowRestrict_le hε hφ_lo p₀ ht (sub_nonneg.mpr hx_b.2.le)
  have hzq : bwDist hφ z q ≤ ε⁻¹ * (t - birkhoffSum ⇑(symmShift T) φ (m + 1) y) := by
    have hq_eq : q = specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo
        (add_nonneg hSy_nn (sub_nonneg.mpr hSy_le_t)) q₀ :=
      Subtype.ext (by simp only [q, coe_specialSemiflowRestrict, add_sub_cancel])
    rw [hq_eq]
    exact bwDist_specialSemiflowRestrict_le hε hφ_lo q₀ hSy_nn (sub_nonneg.mpr hSy_le_t)
  have hw_eq : w = ⟨((⇑(symmShift T))^[m + 1] x, 0), ⟨le_rfl, hφ _⟩⟩ :=
    Subtype.ext (by
      simp only [w, p₀, coe_specialSemiflowRestrict, add_sub_cancel]
      exact specialSemiflow_birkhoffSum ⇑(symmShift T) hφ (m + 1) x)
  have hz_eq : z = ⟨((⇑(symmShift T))^[m + 1] y, 0), ⟨le_rfl, hφ _⟩⟩ :=
    Subtype.ext (by
      simp only [z, q₀, coe_specialSemiflowRestrict]
      exact specialSemiflow_birkhoffSum ⇑(symmShift T) hφ (m + 1) y)
  have hwz : bwDist hφ w z ≤ (2 : ℝ) ^ (m + 1) * dist x y := by
    have hw_u : toUnitSuspension hφ w = unitSuspMk ((⇑(symmShift T))^[m + 1] x, 0) := by
      rw [hw_eq, unitSuspMk_of_mem _ le_rfl zero_lt_one]
      exact Subtype.ext (Prod.ext rfl (by simp [toUnitSuspension_snd]))
    have hz_u : toUnitSuspension hφ z = unitSuspMk ((⇑(symmShift T))^[m + 1] y, 0) := by
      rw [hz_eq, unitSuspMk_of_mem _ le_rfl zero_lt_one]
      exact Subtype.ext (Prod.ext rfl (by simp [toUnitSuspension_snd]))
    have h1 := bwUnitDist_le_of_step
      (hw_u ▸ hz_u ▸ BWStep.horiz ((⇑(symmShift T))^[m + 1] x) ((⇑(symmShift T))^[m + 1] y)
        0 le_rfl zero_le_one)
    rw [bwHorizLen_zero] at h1
    exact h1.trans (dist_symmShift_iterate_le (m + 1) x y)
  have hSdiff : birkhoffSum ⇑(symmShift T) φ (m + 1) x - birkhoffSum ⇑(symmShift T) φ (m + 1) y ≤
      (L : ℝ) * (2 : ℝ) ^ (m + 1) * dist x y := by
    have hab := (le_abs_self _).trans (abs_birkhoffSum_sub_le hφ_lip (m + 1) x y)
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ^ (m + 1) - 1 ≤ (2 : ℝ) ^ (m + 1))
        L.coe_nonneg) (dist_nonneg (x := x) (y := y))
    exact hab.trans hle
  have htri : bwDist hφ p q ≤ bwDist hφ p w + bwDist hφ w z + bwDist hφ z q := by
    linarith [bwDist_triangle hφ p z q, bwDist_triangle hφ p w z]
  have hsum : bwDist hφ p q ≤ (1 + ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ (m + 1) * dist x y := by
    have hmul := mul_le_mul_of_nonneg_left hSdiff (inv_nonneg.mpr hε.le)
    linarith
  have hcoef : (1 + ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ (m + 1) ≤ (2 + 2 * ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ N :=
    mul_le_mul (by linarith [mul_nonneg (inv_nonneg.mpr hε.le) L.coe_nonneg])
      (pow_le_pow_right₀ (by norm_num) (hm1_le_n.trans hnN)) (by positivity) (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)

/-- **Uniform Lipschitz bound on the base section**: for any `L`-Lipschitz roof `φ` bounded below
by `ε > 0` and any time horizon `T₁ > 0`, there exists `C_f > 0` such that
`bwDist _ (Φ_φ^t (x, 0)) (Φ_φ^t (y, 0)) ≤ C_f * dist x y` for all `t ∈ Set.Ioc 0 T₁` and all
`x, y : SymmTwoSidedMarkovSpace T`. -/
theorem exists_uniform_lipschitz_base_specialSemiflowRestrict
    {φ : SymmTwoSidedMarkovSpace T → ℝ} {ε : ℝ} {L : NNReal}
    (hε : 0 < ε) (hφ_lo : ∀ x, ε ≤ φ x) (hφ_lip : LipschitzWith L φ)
    {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ t (ht : t ∈ Set.Ioc 0 T₁), ∀ x y : SymmTwoSidedMarkovSpace T,
      bwDist (fun z ↦ hε.trans_le (hφ_lo z))
        (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht.1.le
          ⟨(x, 0), ⟨le_rfl, hε.trans_le (hφ_lo x)⟩⟩)
        (specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht.1.le
          ⟨(y, 0), ⟨le_rfl, hε.trans_le (hφ_lo y)⟩⟩) ≤ C_f * dist x y := by
  let hφ : ∀ z, 0 < φ z := fun z ↦ hε.trans_le (hφ_lo z)
  let N : ℕ := Nat.floor (T₁ / ε)
  let C_f : ℝ := (2 + 2 * ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ N
  refine ⟨C_f, by positivity, fun t ht x y ↦ ?_⟩
  have hlap_le : ∀ z : SymmTwoSidedMarkovSpace T, lapCount ⇑(symmShift T) φ z t ≤ N := fun z ↦ by
    have hb := (lapCount_eq_iff_birkhoffSum_bounds ⇑(symmShift T) hε hφ_lo z ht.1.le _).mp rfl
    have hns := nsmul_le_birkhoffSum_of_pos ⇑(symmShift T) hφ_lo
      (lapCount ⇑(symmShift T) φ z t) z
    exact (Nat.le_floor_iff (div_nonneg hT₁.le hε.le)).mpr
      ((le_div_iff₀ hε).mpr (hns.trans (hb.1.trans ht.2)))
  set m := lapCount ⇑(symmShift T) φ x t; set n := lapCount ⇑(symmShift T) φ y t
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact bwDist_base_of_lapCount_lt hε hφ_lo hφ_lip ht.1.le hlt (hlap_le y)
  · set p := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht.1.le ⟨(x, 0), ⟨le_rfl, hφ x⟩⟩
    set q := specialSemiflowRestrict ⇑(symmShift T) hε hφ_lo ht.1.le ⟨(y, 0), ⟨le_rfl, hφ y⟩⟩
    have hp_fst : p.1.1 = (⇑(symmShift T))^[m] x := by simp [p, m]
    have hq_fst : q.1.1 = (⇑(symmShift T))^[m] y := by
      dsimp [q]; rw [zero_add]; exact congrArg (fun k ↦ (⇑(symmShift T))^[k] y) heq.symm
    have hp_snd : p.1.2 = t - birkhoffSum ⇑(symmShift T) φ m x := by simp [p, m]
    have hq_snd : q.1.2 = t - birkhoffSum ⇑(symmShift T) φ m y := by
      dsimp [q]; rw [zero_add]
      exact congrArg (fun k ↦ t - birkhoffSum ⇑(symmShift T) φ k y) heq.symm
    have hdir := bwUnitDist_le_direct (toUnitSuspension hφ p) (toUnitSuspension hφ q)
    change bwDist hφ p q ≤ 2 * dist p.1.1 q.1.1 + |p.1.2 / φ p.1.1 - q.1.2 / φ q.1.1| at hdir
    have hd_it : dist p.1.1 q.1.1 ≤ (2 : ℝ) ^ m * dist x y := by
      rw [hp_fst, hq_fst]; exact dist_symmShift_iterate_le m x y
    have hφ_diff : |φ q.1.1 - φ p.1.1| ≤ (L : ℝ) * dist p.1.1 q.1.1 := by
      rw [abs_sub_comm]; simpa only [Real.dist_eq] using hφ_lip.dist_le_mul p.1.1 q.1.1
    have hdiv := abs_div_sub_div_le (s := p.1.2) hε (hφ_lo p.1.1) (hφ q.1.1) q.2.1 q.2.2 hφ_diff
    have hs_diff : |p.1.2 - q.1.2| ≤ (L : ℝ) * (2 : ℝ) ^ m * dist x y := by
      rw [hp_snd, hq_snd,
        show t - birkhoffSum ⇑(symmShift T) φ m x - (t - birkhoffSum ⇑(symmShift T) φ m y) =
          -(birkhoffSum ⇑(symmShift T) φ m x - birkhoffSum ⇑(symmShift T) φ m y) by ring, abs_neg]
      exact (abs_birkhoffSum_sub_le hφ_lip m x y).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ m) L.coe_nonneg)
          dist_nonneg)
    have h1 := mul_le_mul_of_nonneg_left hs_diff (inv_nonneg.mpr hε.le)
    have h2 := mul_le_mul_of_nonneg_left hd_it (by positivity : 0 ≤ ε⁻¹ * (L : ℝ))
    have h3 : bwDist hφ p q ≤ (2 + 2 * ε⁻¹ * (L : ℝ)) * (2 : ℝ) ^ m * dist x y := by linarith
    have hmN : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (hlap_le x)
    exact h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmN (by positivity)) dist_nonneg)
  · rw [bwDist_comm, dist_comm x y]
    exact bwDist_base_of_lapCount_lt hε hφ_lo hφ_lip ht.1.le hgt (hlap_le x)

end SuspensionSemiflowRegularity

section Witness

/-- Concrete non-constant roof function on the full two-sided binary shift
`SymmTwoSidedMarkovSpace (FullRel (Fin 2))`, taking value `1` when the `0`-th symbol is `0` and
`2` when the `0`-th symbol is `1`. -/
def fullFinTwoRoof (x : SymmTwoSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
  1 + if x.toMarkov.1 0 = 0 then 0 else 1

lemma fullFinTwoRoof_def (x : SymmTwoSidedMarkovSpace (FullRel (Fin 2))) :
    fullFinTwoRoof x = 1 + if x.toMarkov.1 0 = 0 then 0 else 1 := by rfl

/-- Uniform lower bound `1 ≤ fullFinTwoRoof x`. -/
theorem one_le_fullFinTwoRoof (x : SymmTwoSidedMarkovSpace (FullRel (Fin 2))) :
    (1 : ℝ) ≤ fullFinTwoRoof x := by
  rw [fullFinTwoRoof_def]; split_ifs <;> norm_num

/-- Strict positivity `0 < fullFinTwoRoof x`. -/
theorem fullFinTwoRoof_pos (x : SymmTwoSidedMarkovSpace (FullRel (Fin 2))) :
    0 < fullFinTwoRoof x :=
  lt_of_lt_of_le zero_lt_one (one_le_fullFinTwoRoof x)

/-- Uniform upper bound `fullFinTwoRoof x ≤ 2`. -/
theorem fullFinTwoRoof_le_two (x : SymmTwoSidedMarkovSpace (FullRel (Fin 2))) :
    fullFinTwoRoof x ≤ 2 := by
  rw [fullFinTwoRoof_def]; split_ifs <;> norm_num

/-- `PaperLib.Dynamics.fullFinTwoRoof` is `1`-Lipschitz on `SymmTwoSidedMarkovSpace (FullRel (Fin
2))`. -/
theorem lipschitzWith_fullFinTwoRoof : LipschitzWith 1 fullFinTwoRoof := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, fullFinTwoRoof_def, fullFinTwoRoof_def]
  by_cases h0 : x.toMarkov.1 0 = y.toMarkov.1 0
  · rw [h0, sub_self, abs_zero]; exact dist_nonneg
  · have hne : x ≠ y := fun h ↦
      h0 (congrArg (fun z : SymmTwoSidedMarkovSpace _ ↦ z.toMarkov.1 0) h)
    have hag : symmAgreeLen x y = 0 := Nat.eq_zero_of_le_zero (symmAgreeLen_le_natAbs_of_ne h0)
    rw [dist_symmTwoSidedMarkovSpace_of_ne hne, hag, pow_zero]
    split_ifs <;> norm_num

/-- `PaperLib.Dynamics.fullFinTwoRoof` is non-constant (attaining `1` and `2` on the constant
sequences). -/
theorem exists_fullFinTwoRoof_ne :
    ∃ x y : SymmTwoSidedMarkovSpace (FullRel (Fin 2)), fullFinTwoRoof x ≠ fullFinTwoRoof y := by
  refine ⟨⟨constTwoSidedFull (0 : Fin 2)⟩, ⟨constTwoSidedFull (1 : Fin 2)⟩, ?_⟩
  rw [fullFinTwoRoof_def, fullFinTwoRoof_def]
  simp only [constTwoSidedFull_val_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
  norm_num

/- Concrete non-degenerate Bowen–Walters suspension example on `FullRel (Fin 2)` with the
non-constant `1`-Lipschitz roof `PaperLib.Dynamics.fullFinTwoRoof`, exhibiting Barreira–Saussol
metric equivalence, Borel `σ`-algebra coincidence, bounded speed, uniform base-section Lipschitz
regularity, and strictly positive Bowen–Walters distance between distinct base points. -/
example :
    (∃ x y, fullFinTwoRoof x ≠ fullFinTwoRoof y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ p q : SuspensionSpace (FullRel (Fin 2)) fullFinTwoRoof,
      c⁻¹ * barreiraSaussolDist fullFinTwoRoof p q ≤ bwDist fullFinTwoRoof_pos p q ∧
      bwDist fullFinTwoRoof_pos p q ≤ c * barreiraSaussolDist fullFinTwoRoof p q) ∧
    (@borel (SuspensionSpace (FullRel (Fin 2)) fullFinTwoRoof)
        (bwMetricSpace fullFinTwoRoof_pos).toUniformSpace.toTopologicalSpace =
      (inferInstance : MeasurableSpace (SuspensionSpace (FullRel (Fin 2)) fullFinTwoRoof))) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (p : SuspensionSpace (FullRel (Fin 2)) fullFinTwoRoof) (s t : ℝ)
      (hs : 0 ≤ s) (ht : 0 < t),
      bwDist fullFinTwoRoof_pos
        (specialSemiflowRestrict ⇑(symmShift (FullRel (Fin 2))) zero_lt_one
          one_le_fullFinTwoRoof hs p)
        (specialSemiflowRestrict ⇑(symmShift (FullRel (Fin 2))) zero_lt_one
          one_le_fullFinTwoRoof (add_nonneg hs ht.le) p) ≤ K * t) ∧
    (∃ C_f : ℝ, 0 < C_f ∧ ∀ t (ht : t ∈ Set.Ioc (0 : ℝ) 1),
      ∀ x y : SymmTwoSidedMarkovSpace (FullRel (Fin 2)),
        bwDist fullFinTwoRoof_pos
          (specialSemiflowRestrict ⇑(symmShift (FullRel (Fin 2))) zero_lt_one
            one_le_fullFinTwoRoof ht.1.le ⟨(x, 0), ⟨le_rfl, fullFinTwoRoof_pos x⟩⟩)
          (specialSemiflowRestrict ⇑(symmShift (FullRel (Fin 2))) zero_lt_one
            one_le_fullFinTwoRoof ht.1.le ⟨(y, 0), ⟨le_rfl, fullFinTwoRoof_pos y⟩⟩) ≤
          C_f * dist x y) ∧
    0 < bwDist fullFinTwoRoof_pos
      ⟨(⟨constTwoSidedFull (0 : Fin 2)⟩, 0), ⟨le_rfl, fullFinTwoRoof_pos _⟩⟩
      ⟨(⟨constTwoSidedFull (1 : Fin 2)⟩, 0), ⟨le_rfl, fullFinTwoRoof_pos _⟩⟩ := by
  refine ⟨exists_fullFinTwoRoof_ne,
    barreiraSaussol_equiv_bwDist fullFinTwoRoof_pos lipschitzWith_fullFinTwoRoof,
    borel_bwMetricSpace_eq fullFinTwoRoof_pos lipschitzWith_fullFinTwoRoof.continuous,
    exists_bounded_speed_specialSemiflowRestrict zero_lt_one one_le_fullFinTwoRoof,
    exists_uniform_lipschitz_base_specialSemiflowRestrict zero_lt_one one_le_fullFinTwoRoof
      lipschitzWith_fullFinTwoRoof zero_lt_one, ?_⟩
  refine lt_of_le_of_ne (bwDist_nonneg fullFinTwoRoof_pos _ _) (Ne.symm fun h0 ↦ ?_)
  have hcoord : (constTwoSidedFull (0 : Fin 2)).1 0 = (constTwoSidedFull (1 : Fin 2)).1 0 :=
    congrArg (fun p : SuspensionSpace (FullRel (Fin 2)) fullFinTwoRoof ↦ p.1.1.toMarkov.1 0)
      ((bwDist_eq_zero_iff fullFinTwoRoof_pos).mp h0)
  simp only [constTwoSidedFull_val_apply] at hcoord
  exact Fin.zero_ne_one hcoord

end Witness

end PaperLib.Dynamics
