module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lorentzian Pre-Length Spaces

This module formalizes Lorentzian pre-length spaces `(X, d, ≪, ≤, τ)` on general metric spaces,
establishing chronological and causal futures, pasts, and diamonds, the push-up principles,
openness of chronological relations and chronological cones, causal closedness and local causal
closedness, and concrete two-dimensional Minkowski witnesses under standard Lean axioms.

## Main declarations

* `Lorentzian.PreLengthSpace`: a metric space equipped with causal and chronological relations and
  a lower semicontinuous time separation function satisfying positivity and the reverse triangle
  inequality.
* `Lorentzian.PreLengthSpace.chronologicalFuture`, `Lorentzian.PreLengthSpace.chronologicalPast`,
  `Lorentzian.PreLengthSpace.causalFuture`, `Lorentzian.PreLengthSpace.causalPast`,
  `Lorentzian.PreLengthSpace.causalDiamond`: future/past cones and causal diamonds.
* `Lorentzian.PreLengthSpace.timelikeRel_of_causalRel_of_timelikeRel`,
  `Lorentzian.PreLengthSpace.timelikeRel_of_timelikeRel_of_causalRel`: push-up principles.
* `Lorentzian.PreLengthSpace.isOpen_timelikeRel_prod`,
  `Lorentzian.PreLengthSpace.isOpen_chronologicalFuture`,
  `Lorentzian.PreLengthSpace.isOpen_chronologicalPast`: openness of the chronological relation and
  chronological cones.
* `Lorentzian.PreLengthSpace.IsCausallyClosed`,
  `Lorentzian.PreLengthSpace.IsLocallyCausallyClosed`,
  `Lorentzian.PreLengthSpace.IsCausallyClosed.isLocallyCausallyClosed`: causal closedness and
  local causal closedness.
* `Lorentzian.minkowskiPreLengthSpace2`,
  `Lorentzian.isCausallyClosed_minkowskiPreLengthSpace2`,
  `Lorentzian.isLocallyCausallyClosed_minkowskiPreLengthSpace2`: the standard two-dimensional
  Minkowski pre-length space and its global and local causal closedness.
* `Lorentzian.halfNullMinkowskiPreLengthSpace2`,
  `Lorentzian.not_isLocallyCausallyClosed_halfNullMinkowskiPreLengthSpace2`: two-dimensional
  Minkowski space with one null ray omitted, a genuine Lorentzian pre-length space that fails to
  be locally causally closed.

## References

* M. Kunzinger and C. Sämann, *Lorentzian length spaces*, Ann. Global Anal. Geom. 54 (2018),
  399–447.
* L. A. Hau, A. J. Cabrera Pacheco, and D. A. Solis, *On the causal hierarchy of Lorentzian
  length spaces*, Class. Quantum Grav. 37 (2020), 215013.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Topology

namespace Lorentzian

/-- A **Lorentzian pre-length space** `(X, d, ≪, ≤, τ)` in the sense of Kunzinger and Sämann:
a metric space `X` equipped with a reflexive and transitive causal relation `causalRel` (`≤`), a
transitive chronological relation `timelikeRel` (`≪`) contained in `causalRel`, and a lower
semicontinuous time separation map `timeSep : X → X → ℝ≥0∞` satisfying `timeSep x y = 0` when
`¬ causalRel x y`, `0 < timeSep x y ↔ timelikeRel x y`, and the reverse triangle inequality
`timeSep x y + timeSep y z ≤ timeSep x z` whenever `causalRel x y` and `causalRel y z`. -/
@[ext]
structure PreLengthSpace (X : Type*) [MetricSpace X] where
  /-- The causal relation `≤` on `X`. -/
  causalRel : X → X → Prop
  /-- The chronological (timelike) relation `≪` on `X`. -/
  timelikeRel : X → X → Prop
  /-- The time separation (Lorentzian distance) map `τ : X → X → ℝ≥0∞`. -/
  timeSep : X → X → ℝ≥0∞
  /-- Reflexivity of the causal relation `≤`. -/
  causalRel_refl : ∀ x : X, causalRel x x
  /-- Transitivity of the causal relation `≤`. -/
  causalRel_trans : ∀ {x y z : X}, causalRel x y → causalRel y z → causalRel x z
  /-- Transitivity of the chronological relation `≪`. -/
  timelikeRel_trans : ∀ {x y z : X}, timelikeRel x y → timelikeRel y z → timelikeRel x z
  /-- Inclusion of the chronological relation `≪` in the causal relation `≤`. -/
  timelikeRel_imp_causalRel : ∀ {x y : X}, timelikeRel x y → causalRel x y
  /-- Lower semicontinuity of `timeSep` on `X × X`. -/
  lowerSemicontinuous_timeSep : LowerSemicontinuous (fun p : X × X ↦ timeSep p.1 p.2)
  /-- Vanishing of `timeSep x y` when `¬ causalRel x y`. -/
  timeSep_eq_zero_of_not_causalRel : ∀ {x y : X}, ¬ causalRel x y → timeSep x y = 0
  /-- Positivity characterization `0 < timeSep x y ↔ timelikeRel x y`. -/
  timeSep_pos_iff : ∀ {x y : X}, 0 < timeSep x y ↔ timelikeRel x y
  /-- Reverse triangle inequality `timeSep x y + timeSep y z ≤ timeSep x z` for causally ordered
  triples. -/
  reverse_triangle : ∀ {x y z : X}, causalRel x y → causalRel y z →
    timeSep x y + timeSep y z ≤ timeSep x z

namespace PreLengthSpace

section General

variable {X : Type*} [MetricSpace X]

/-- Vanishing of time separation characterizes the negation of the chronological relation. -/
theorem timeSep_eq_zero_iff (L : PreLengthSpace X) {x y : X} :
    L.timeSep x y = 0 ↔ ¬ L.timelikeRel x y := by
  rw [← L.timeSep_pos_iff, pos_iff_ne_zero, not_not]

/-- The chronological future `I⁺(x) = {y ∈ X | x ≪ y}` of a point `x` in `L`. -/
def chronologicalFuture (L : PreLengthSpace X) (x : X) : Set X :=
  {y | L.timelikeRel x y}

theorem chronologicalFuture_def (L : PreLengthSpace X) (x : X) :
    L.chronologicalFuture x = {y | L.timelikeRel x y} :=
  (rfl)

@[simp, grind =]
theorem mem_chronologicalFuture_iff {L : PreLengthSpace X} {x y : X} :
    y ∈ L.chronologicalFuture x ↔ L.timelikeRel x y :=
  Iff.rfl

/-- The chronological past `I⁻(x) = {y ∈ X | y ≪ x}` of a point `x` in `L`. -/
def chronologicalPast (L : PreLengthSpace X) (x : X) : Set X :=
  {y | L.timelikeRel y x}

theorem chronologicalPast_def (L : PreLengthSpace X) (x : X) :
    L.chronologicalPast x = {y | L.timelikeRel y x} :=
  (rfl)

@[simp, grind =]
theorem mem_chronologicalPast_iff {L : PreLengthSpace X} {x y : X} :
    y ∈ L.chronologicalPast x ↔ L.timelikeRel y x :=
  Iff.rfl

/-- The causal future `J⁺(x) = {y ∈ X | x ≤ y}` of a point `x` in `L`. -/
def causalFuture (L : PreLengthSpace X) (x : X) : Set X :=
  {y | L.causalRel x y}

theorem causalFuture_def (L : PreLengthSpace X) (x : X) :
    L.causalFuture x = {y | L.causalRel x y} :=
  (rfl)

@[simp, grind =]
theorem mem_causalFuture_iff {L : PreLengthSpace X} {x y : X} :
    y ∈ L.causalFuture x ↔ L.causalRel x y :=
  Iff.rfl

/-- The causal past `J⁻(x) = {y ∈ X | y ≤ x}` of a point `x` in `L`. -/
def causalPast (L : PreLengthSpace X) (x : X) : Set X :=
  {y | L.causalRel y x}

theorem causalPast_def (L : PreLengthSpace X) (x : X) :
    L.causalPast x = {y | L.causalRel y x} :=
  (rfl)

@[simp, grind =]
theorem mem_causalPast_iff {L : PreLengthSpace X} {x y : X} :
    y ∈ L.causalPast x ↔ L.causalRel y x :=
  Iff.rfl

/-- The causal diamond `J(x, y) = J⁺(x) ∩ J⁻(y)` between `x` and `y` in `L`. -/
def causalDiamond (L : PreLengthSpace X) (x y : X) : Set X :=
  L.causalFuture x ∩ L.causalPast y

theorem causalDiamond_def (L : PreLengthSpace X) (x y : X) :
    L.causalDiamond x y = L.causalFuture x ∩ L.causalPast y :=
  (rfl)

@[simp, grind =]
theorem mem_causalDiamond_iff {L : PreLengthSpace X} {x y z : X} :
    z ∈ L.causalDiamond x y ↔ L.causalRel x z ∧ L.causalRel z y :=
  Iff.rfl

/-- Every chronological future is contained in the corresponding causal future. -/
theorem chronologicalFuture_subset_causalFuture (L : PreLengthSpace X) (x : X) :
    L.chronologicalFuture x ⊆ L.causalFuture x :=
  fun _ hy ↦ L.timelikeRel_imp_causalRel hy

/-- Every chronological past is contained in the corresponding causal past. -/
theorem chronologicalPast_subset_causalPast (L : PreLengthSpace X) (x : X) :
    L.chronologicalPast x ⊆ L.causalPast x :=
  fun _ hy ↦ L.timelikeRel_imp_causalRel hy

/-- Every point belongs to its own causal future. -/
theorem self_mem_causalFuture (L : PreLengthSpace X) (x : X) :
    x ∈ L.causalFuture x :=
  L.causalRel_refl x

/-- Every point belongs to its own causal past. -/
theorem self_mem_causalPast (L : PreLengthSpace X) (x : X) :
    x ∈ L.causalPast x :=
  L.causalRel_refl x

/-- Left push-up principle: if `x ≤ y` and `y ≪ z`, then `x ≪ z`. -/
theorem timelikeRel_of_causalRel_of_timelikeRel {L : PreLengthSpace X} {x y z : X}
    (hxy : L.causalRel x y) (hyz : L.timelikeRel y z) :
    L.timelikeRel x z := by
  have hyz_pos : 0 < L.timeSep y z := L.timeSep_pos_iff.mpr hyz
  have hle : L.timeSep y z ≤ L.timeSep x z :=
    le_add_self.trans (L.reverse_triangle hxy (L.timelikeRel_imp_causalRel hyz))
  exact L.timeSep_pos_iff.mp (hyz_pos.trans_le hle)

/-- Right push-up principle: if `x ≪ y` and `y ≤ z`, then `x ≪ z`. -/
theorem timelikeRel_of_timelikeRel_of_causalRel {L : PreLengthSpace X} {x y z : X}
    (hxy : L.timelikeRel x y) (hyz : L.causalRel y z) :
    L.timelikeRel x z := by
  have hxy_pos : 0 < L.timeSep x y := L.timeSep_pos_iff.mpr hxy
  have hle : L.timeSep x y ≤ L.timeSep x z :=
    le_self_add.trans (L.reverse_triangle (L.timelikeRel_imp_causalRel hxy) hyz)
  exact L.timeSep_pos_iff.mp (hxy_pos.trans_le hle)

/-- The chronological relation `{(x, y) | x ≪ y}` is open in the product space `X × X`. -/
theorem isOpen_timelikeRel_prod (L : PreLengthSpace X) :
    IsOpen {p : X × X | L.timelikeRel p.1 p.2} := by
  have hpre : {p : X × X | L.timelikeRel p.1 p.2} =
      (fun p : X × X ↦ L.timeSep p.1 p.2) ⁻¹' Ioi 0 :=
    Set.ext fun _ ↦ L.timeSep_pos_iff.symm
  rw [hpre]
  exact lowerSemicontinuous_iff_isOpen_preimage.mp L.lowerSemicontinuous_timeSep 0

/-- For every `x : X`, the chronological future `I⁺(x)` is open in `X`. -/
theorem isOpen_chronologicalFuture (L : PreLengthSpace X) (x : X) :
    IsOpen (L.chronologicalFuture x) :=
  L.isOpen_timelikeRel_prod.preimage (continuous_const.prodMk continuous_id)

/-- For every `x : X`, the chronological past `I⁻(x)` is open in `X`. -/
theorem isOpen_chronologicalPast (L : PreLengthSpace X) (x : X) :
    IsOpen (L.chronologicalPast x) :=
  L.isOpen_timelikeRel_prod.preimage (continuous_id.prodMk continuous_const)

/-- A Lorentzian pre-length space is **causally closed** if the graph `{(x, y) | x ≤ y}` of its
causal relation is closed in `X × X`. -/
def IsCausallyClosed (L : PreLengthSpace X) : Prop :=
  IsClosed {p : X × X | L.causalRel p.1 p.2}

theorem isCausallyClosed_def (L : PreLengthSpace X) :
    L.IsCausallyClosed = IsClosed {p : X × X | L.causalRel p.1 p.2} :=
  (rfl)

@[simp, grind =]
theorem isCausallyClosed_iff {L : PreLengthSpace X} :
    L.IsCausallyClosed ↔ IsClosed {p : X × X | L.causalRel p.1 p.2} :=
  Iff.rfl

/-- A Lorentzian pre-length space is **locally causally closed** if every point `x : X` admits a
neighborhood `U ∈ 𝓝 x` in which limits in `closure U` of causally related sequences in `U` remain
causally related. -/
def IsLocallyCausallyClosed (L : PreLengthSpace X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ (p_seq q_seq : ℕ → X) (p q : X),
    (∀ n, p_seq n ∈ U) → (∀ n, q_seq n ∈ U) →
    Tendsto p_seq atTop (𝓝 p) → Tendsto q_seq atTop (𝓝 q) →
    p ∈ closure U → q ∈ closure U →
    (∀ n, L.causalRel (p_seq n) (q_seq n)) → L.causalRel p q

theorem isLocallyCausallyClosed_def (L : PreLengthSpace X) :
    L.IsLocallyCausallyClosed =
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ (p_seq q_seq : ℕ → X) (p q : X),
        (∀ n, p_seq n ∈ U) → (∀ n, q_seq n ∈ U) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto q_seq atTop (𝓝 q) →
        p ∈ closure U → q ∈ closure U →
        (∀ n, L.causalRel (p_seq n) (q_seq n)) → L.causalRel p q :=
  (rfl)

@[simp, grind =]
theorem isLocallyCausallyClosed_iff {L : PreLengthSpace X} :
    L.IsLocallyCausallyClosed ↔
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ (p_seq q_seq : ℕ → X) (p q : X),
        (∀ n, p_seq n ∈ U) → (∀ n, q_seq n ∈ U) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto q_seq atTop (𝓝 q) →
        p ∈ closure U → q ∈ closure U →
        (∀ n, L.causalRel (p_seq n) (q_seq n)) → L.causalRel p q :=
  Iff.rfl

/-- Every causally closed Lorentzian pre-length space is locally causally closed. -/
theorem IsCausallyClosed.isLocallyCausallyClosed {L : PreLengthSpace X}
    (h : L.IsCausallyClosed) :
    L.IsLocallyCausallyClosed := by
  intro x
  refine ⟨Set.univ, univ_mem, fun p_seq q_seq p q _ _ hp hq _ _ hrel ↦ ?_⟩
  exact h.mem_of_tendsto (hp.prodMk_nhds hq) (Filter.Eventually.of_forall hrel)

/-- In a causally closed Lorentzian pre-length space, every causal future `J⁺(x)` is closed. -/
theorem IsCausallyClosed.isClosed_causalFuture {L : PreLengthSpace X}
    (h : L.IsCausallyClosed) (x : X) :
    IsClosed (L.causalFuture x) :=
  h.preimage (continuous_const.prodMk continuous_id)

/-- In a causally closed Lorentzian pre-length space, every causal past `J⁻(x)` is closed. -/
theorem IsCausallyClosed.isClosed_causalPast {L : PreLengthSpace X}
    (h : L.IsCausallyClosed) (x : X) :
    IsClosed (L.causalPast x) :=
  h.preimage (continuous_id.prodMk continuous_const)

/-- In a causally closed Lorentzian pre-length space, every causal diamond `J(x, y)` is closed. -/
theorem IsCausallyClosed.isClosed_causalDiamond {L : PreLengthSpace X}
    (h : L.IsCausallyClosed) (x y : X) :
    IsClosed (L.causalDiamond x y) :=
  (h.isClosed_causalFuture x).inter (h.isClosed_causalPast y)

end General

end PreLengthSpace

/-! ### Two-Dimensional Minkowski Space and Half-Null Sharpness Counterexample -/

section Minkowski2

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def minkowskiCausalRel2 (p q : E2) : Prop :=
  p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0)

private def minkowskiTimelikeRel2 (p q : E2) : Prop :=
  p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0

private def minkowskiTimeSep2 (p q : E2) : ℝ≥0∞ :=
  if p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 then
    ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2))
  else
    0

private theorem minkowskiCausalRel2_iff_le {p q : E2} :
    minkowskiCausalRel2 p q ↔ p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 := by
  constructor
  · rintro (rfl | ⟨h0, h1⟩)
    · simp
    · exact ⟨h0.le, h1⟩
  · rintro ⟨h0, h1⟩
    rcases lt_or_eq_of_le h0 with hlt | heq
    · exact Or.inr ⟨hlt, h1⟩
    · left
      have h1_eq : p 1 = q 1 := by
        have habs : |q 1 - p 1| ≤ 0 := by linarith
        have hsub : q 1 - p 1 = 0 := abs_nonpos_iff.mp habs
        linarith
      ext i
      fin_cases i
      · exact heq
      · exact h1_eq

private theorem minkowskiTimeSep2_eq_continuous_form (p q : E2) :
    minkowskiTimeSep2 p q =
      ENNReal.ofReal
        (Real.sqrt (max (q 0 - p 0 - |q 1 - p 1|) 0 * max (q 0 - p 0 + |q 1 - p 1|) 0)) := by
  unfold minkowskiTimeSep2
  split_ifs with h
  · rcases h with ⟨h0, h1⟩
    have h_abs_nonneg : 0 ≤ |q 1 - p 1| := abs_nonneg _
    have hm1 : max (q 0 - p 0 - |q 1 - p 1|) 0 = q 0 - p 0 - |q 1 - p 1| :=
      max_eq_left (by linarith)
    have hm2 : max (q 0 - p 0 + |q 1 - p 1|) 0 = q 0 - p 0 + |q 1 - p 1| :=
      max_eq_left (by linarith)
    rw [hm1, hm2]
    congr 2
    have hsq : |q 1 - p 1| ^ 2 = (q 1 - p 1) ^ 2 := sq_abs (q 1 - p 1)
    linarith
  · have hlt : q 0 - p 0 - |q 1 - p 1| < 0 := by
      by_contra hge
      push Not at hge
      have h_abs_nonneg : 0 ≤ |q 1 - p 1| := abs_nonneg _
      exact h ⟨by linarith, by linarith⟩
    have hm1 : max (q 0 - p 0 - |q 1 - p 1|) 0 = 0 := max_eq_right hlt.le
    simp [hm1]

private theorem lowerSemicontinuous_minkowskiTimeSep2 :
    LowerSemicontinuous (fun r : E2 × E2 ↦ minkowskiTimeSep2 r.1 r.2) := by
  have hcont : Continuous (fun r : E2 × E2 ↦ minkowskiTimeSep2 r.1 r.2) := by
    have heq : (fun r : E2 × E2 ↦ minkowskiTimeSep2 r.1 r.2) = fun r : E2 × E2 ↦
        ENNReal.ofReal (Real.sqrt
          (max (r.2 0 - r.1 0 - |r.2 1 - r.1 1|) 0 *
            max (r.2 0 - r.1 0 + |r.2 1 - r.1 1|) 0)) :=
      funext fun r ↦ minkowskiTimeSep2_eq_continuous_form r.1 r.2
    rw [heq]
    have hc01 : Continuous (fun r : E2 × E2 ↦ r.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hc02 : Continuous (fun r : E2 × E2 ↦ r.2 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    have hc11 : Continuous (fun r : E2 × E2 ↦ r.1 1) :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_fst
    have hc12 : Continuous (fun r : E2 × E2 ↦ r.2 1) :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_snd
    have hdt : Continuous (fun r : E2 × E2 ↦ r.2 0 - r.1 0) := hc02.sub hc01
    have hdx : Continuous (fun r : E2 × E2 ↦ |r.2 1 - r.1 1|) := (hc12.sub hc11).abs
    exact ENNReal.continuous_ofReal.comp <| Real.continuous_sqrt.comp <|
      ((hdt.sub hdx).max continuous_const).mul ((hdt.add hdx).max continuous_const)
  exact hcont.lowerSemicontinuous

private theorem minkowskiTimeSep2_pos_iff {p q : E2} :
    0 < minkowskiTimeSep2 p q ↔ minkowskiTimelikeRel2 p q := by
  unfold minkowskiTimeSep2 minkowskiTimelikeRel2
  split_ifs with h
  · rw [ENNReal.ofReal_pos, Real.sqrt_pos]
    rcases h with ⟨h0, h1⟩
    have hsq : |q 1 - p 1| ^ 2 = (q 1 - p 1) ^ 2 := sq_abs (q 1 - p 1)
    have h_abs_nonneg : 0 ≤ |q 1 - p 1| := abs_nonneg _
    constructor
    · intro hpos
      have hlt : |q 1 - p 1| < q 0 - p 0 := by nlinarith
      exact ⟨by linarith, hlt⟩
    · rintro ⟨_, hlt⟩
      nlinarith
  · simp only [lt_irrefl, false_iff]
    rintro ⟨h0, h1⟩
    exact h ⟨h0.le, h1.le⟩

private theorem minkowskiTimelikeRel2_trans {p q r : E2}
    (hpq : minkowskiTimelikeRel2 p q) (hqr : minkowskiTimelikeRel2 q r) :
    minkowskiTimelikeRel2 p r := by
  refine ⟨hpq.1.trans hqr.1, ?_⟩
  have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
  linarith [hpq.2, hqr.2]

private theorem minkowskiTimeSep2_of_le {p q : E2}
    (h0 : p 0 ≤ q 0) (h1 : |q 1 - p 1| ≤ q 0 - p 0) :
    minkowskiTimeSep2 p q =
      ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2)) := by
  unfold minkowskiTimeSep2
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨h0, h1⟩).elim

private theorem minkowskiTimeSep2_reverse_triangle {p q r : E2}
    (hpq : minkowskiCausalRel2 p q) (hqr : minkowskiCausalRel2 q r) :
    minkowskiTimeSep2 p q + minkowskiTimeSep2 q r ≤ minkowskiTimeSep2 p r := by
  obtain ⟨ha0, ha1⟩ := minkowskiCausalRel2_iff_le.mp hpq
  obtain ⟨hb0, hb1⟩ := minkowskiCausalRel2_iff_le.mp hqr
  have hpr0 : p 0 ≤ r 0 := by linarith
  have hpr1 : |r 1 - p 1| ≤ r 0 - p 0 := by
    have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
    linarith
  rw [minkowskiTimeSep2_of_le ha0 ha1, minkowskiTimeSep2_of_le hb0 hb1,
    minkowskiTimeSep2_of_le hpr0 hpr1]
  set a0 : ℝ := q 0 - p 0
  set a1 : ℝ := q 1 - p 1
  set b0 : ℝ := r 0 - q 0
  set b1 : ℝ := r 1 - q 1
  have hc0 : r 0 - p 0 = a0 + b0 := by simp [a0, b0]
  have hc1 : r 1 - p 1 = a1 + b1 := by simp [a1, b1]
  rw [hc0, hc1]
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp ha1
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb1
  have ha_sq : 0 ≤ a0 ^ 2 - a1 ^ 2 := by nlinarith
  have hb_sq : 0 ≤ b0 ^ 2 - b1 ^ 2 := by nlinarith
  set s1 : ℝ := Real.sqrt (a0 ^ 2 - a1 ^ 2)
  set s2 : ℝ := Real.sqrt (b0 ^ 2 - b1 ^ 2)
  have hs1_nonneg : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2_nonneg : 0 ≤ s2 := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_add hs1_nonneg hs2_nonneg]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  have hs1_sq : s1 ^ 2 = a0 ^ 2 - a1 ^ 2 := Real.sq_sqrt ha_sq
  have hs2_sq : s2 ^ 2 = b0 ^ 2 - b1 ^ 2 := Real.sq_sqrt hb_sq
  have hinner_nonneg : 0 ≤ a0 * b0 - a1 * b1 := by nlinarith
  have hprod_nonneg : 0 ≤ s1 * s2 := mul_nonneg hs1_nonneg hs2_nonneg
  have hprod_sq_le : (s1 * s2) ^ 2 ≤ (a0 * b0 - a1 * b1) ^ 2 := by
    have hid : (a0 * b0 - a1 * b1) ^ 2 - s1 ^ 2 * s2 ^ 2 = (a0 * b1 - a1 * b0) ^ 2 := by
      rw [hs1_sq, hs2_sq]
      ring
    have hsq_nonneg : 0 ≤ (a0 * b1 - a1 * b0) ^ 2 := sq_nonneg _
    nlinarith
  have hprod_le : s1 * s2 ≤ a0 * b0 - a1 * b1 := by nlinarith
  nlinarith

/-- Standard two-dimensional Minkowski space `ℝ^{1,1}` realized on `EuclideanSpace ℝ (Fin 2)`
with time coordinate `p 0`, spatial coordinate `p 1`, standard causal cone, chronological cone,
and Lorentzian time separation. -/
def minkowskiPreLengthSpace2 : PreLengthSpace (EuclideanSpace ℝ (Fin 2)) where
  causalRel p q := p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0)
  timelikeRel p q := p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0
  timeSep p q :=
    if p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 then
      ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2))
    else
      0
  causalRel_refl _ := Or.inl rfl
  causalRel_trans {p q r} hpq hqr := by
    obtain ⟨ha0, ha1⟩ := minkowskiCausalRel2_iff_le.mp hpq
    obtain ⟨hb0, hb1⟩ := minkowskiCausalRel2_iff_le.mp hqr
    refine minkowskiCausalRel2_iff_le.mpr ⟨by linarith, ?_⟩
    have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
    linarith
  timelikeRel_trans hpq hqr := minkowskiTimelikeRel2_trans hpq hqr
  timelikeRel_imp_causalRel h := Or.inr ⟨h.1, h.2.le⟩
  lowerSemicontinuous_timeSep := lowerSemicontinuous_minkowskiTimeSep2
  timeSep_eq_zero_of_not_causalRel {p q} hnot := by
    have hcond : ¬ (p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0) :=
      fun h ↦ hnot (minkowskiCausalRel2_iff_le.mpr h)
    exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
  timeSep_pos_iff := minkowskiTimeSep2_pos_iff
  reverse_triangle hpq hqr := minkowskiTimeSep2_reverse_triangle hpq hqr

@[simp, grind =]
theorem minkowskiPreLengthSpace2_causalRel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    minkowskiPreLengthSpace2.causalRel p q ↔
      p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0) :=
  Iff.rfl

@[simp, grind =]
theorem minkowskiPreLengthSpace2_timelikeRel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    minkowskiPreLengthSpace2.timelikeRel p q ↔
      p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0 :=
  Iff.rfl

@[simp, grind =]
theorem minkowskiPreLengthSpace2_timeSep_apply (p q : EuclideanSpace ℝ (Fin 2)) :
    minkowskiPreLengthSpace2.timeSep p q =
      if p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 then
        ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2))
      else
        0 :=
  (rfl)

/-- Standard two-dimensional Minkowski space is causally closed. -/
theorem isCausallyClosed_minkowskiPreLengthSpace2 :
    minkowskiPreLengthSpace2.IsCausallyClosed := by
  rw [PreLengthSpace.isCausallyClosed_iff]
  have heq : {r : E2 × E2 | minkowskiPreLengthSpace2.causalRel r.1 r.2} =
      {r : E2 × E2 | r.1 0 ≤ r.2 0} ∩ {r : E2 × E2 | |r.2 1 - r.1 1| ≤ r.2 0 - r.1 0} :=
    Set.ext fun r ↦ minkowskiCausalRel2_iff_le
  rw [heq]
  have hc01 : Continuous (fun r : E2 × E2 ↦ r.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have hc02 : Continuous (fun r : E2 × E2 ↦ r.2 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  have hc11 : Continuous (fun r : E2 × E2 ↦ r.1 1) :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_fst
  have hc12 : Continuous (fun r : E2 × E2 ↦ r.2 1) :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_snd
  exact (isClosed_le hc01 hc02).inter (isClosed_le (hc12.sub hc11).abs (hc02.sub hc01))

/-- Standard two-dimensional Minkowski space is locally causally closed. -/
theorem isLocallyCausallyClosed_minkowskiPreLengthSpace2 :
    minkowskiPreLengthSpace2.IsLocallyCausallyClosed :=
  isCausallyClosed_minkowskiPreLengthSpace2.isLocallyCausallyClosed

private def halfNullCausalRel2 (p q : E2) : Prop :=
  p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0) ∨ (p 0 < q 0 ∧ q 1 - p 1 = -(q 0 - p 0))

private theorem halfNullCausalRel2_imp_minkowskiCausalRel2 {p q : E2}
    (h : halfNullCausalRel2 p q) :
    minkowskiCausalRel2 p q := by
  rcases h with rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h0, h1.le⟩
  · refine Or.inr ⟨h0, ?_⟩
    rw [h1, abs_neg, abs_of_pos (sub_pos.mpr h0)]

private theorem halfNullCausalRel2_trans {p q r : E2}
    (hpq : halfNullCausalRel2 p q) (hqr : halfNullCausalRel2 q r) :
    halfNullCausalRel2 p r := by
  rcases hpq with rfl | ⟨hpq0, hpq1⟩ | ⟨hpq0, hpq1⟩
  · exact hqr
  · rcases hqr with rfl | ⟨hqr0, hqr1⟩ | ⟨hqr0, hqr1⟩
    · exact Or.inr (Or.inl ⟨hpq0, hpq1⟩)
    · refine Or.inr (Or.inl ⟨hpq0.trans hqr0, ?_⟩)
      have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
      linarith
    · refine Or.inr (Or.inl ⟨hpq0.trans hqr0, ?_⟩)
      have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
      have hqr_abs : |r 1 - q 1| = r 0 - q 0 := by
        rw [hqr1, abs_neg, abs_of_pos (sub_pos.mpr hqr0)]
      linarith
  · rcases hqr with rfl | ⟨hqr0, hqr1⟩ | ⟨hqr0, hqr1⟩
    · exact Or.inr (Or.inr ⟨hpq0, hpq1⟩)
    · refine Or.inr (Or.inl ⟨hpq0.trans hqr0, ?_⟩)
      have htri : |r 1 - p 1| ≤ |r 1 - q 1| + |q 1 - p 1| := abs_sub_le (r 1) (q 1) (p 1)
      have hpq_abs : |q 1 - p 1| = q 0 - p 0 := by
        rw [hpq1, abs_neg, abs_of_pos (sub_pos.mpr hpq0)]
      linarith
    · exact Or.inr (Or.inr ⟨hpq0.trans hqr0, by linarith⟩)

/-- Two-dimensional Minkowski space on `EuclideanSpace ℝ (Fin 2)` with the right future null ray
omitted from the causal relation while retaining the left future null ray, the chronological cone,
and the standard Minkowski time separation. -/
def halfNullMinkowskiPreLengthSpace2 : PreLengthSpace (EuclideanSpace ℝ (Fin 2)) where
  causalRel p q :=
    p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0) ∨ (p 0 < q 0 ∧ q 1 - p 1 = -(q 0 - p 0))
  timelikeRel p q := p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0
  timeSep p q :=
    if p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 then
      ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2))
    else
      0
  causalRel_refl _ := Or.inl rfl
  causalRel_trans hpq hqr := halfNullCausalRel2_trans hpq hqr
  timelikeRel_trans hpq hqr := minkowskiTimelikeRel2_trans hpq hqr
  timelikeRel_imp_causalRel h := Or.inr (Or.inl h)
  lowerSemicontinuous_timeSep := lowerSemicontinuous_minkowskiTimeSep2
  timeSep_eq_zero_of_not_causalRel {p q} hnot := by
    split_ifs with h
    · rcases h with ⟨_, h1⟩
      rcases lt_or_eq_of_le h1 with hlt | heq
      · have h0 : p 0 < q 0 := by
          have habs : 0 ≤ |q 1 - p 1| := abs_nonneg _
          linarith
        exact (hnot (Or.inr (Or.inl ⟨h0, hlt⟩))).elim
      · have hzero : (q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2 = 0 := by
          have hsq : |q 1 - p 1| ^ 2 = (q 1 - p 1) ^ 2 := sq_abs (q 1 - p 1)
          rw [heq] at hsq
          linarith
        simp [hzero]
    · rfl
  timeSep_pos_iff := minkowskiTimeSep2_pos_iff
  reverse_triangle hpq hqr :=
    minkowskiTimeSep2_reverse_triangle
      (halfNullCausalRel2_imp_minkowskiCausalRel2 hpq)
      (halfNullCausalRel2_imp_minkowskiCausalRel2 hqr)

@[simp, grind =]
theorem halfNullMinkowskiPreLengthSpace2_causalRel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    halfNullMinkowskiPreLengthSpace2.causalRel p q ↔
      p = q ∨ (p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0) ∨
        (p 0 < q 0 ∧ q 1 - p 1 = -(q 0 - p 0)) :=
  Iff.rfl

@[simp, grind =]
theorem halfNullMinkowskiPreLengthSpace2_timelikeRel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    halfNullMinkowskiPreLengthSpace2.timelikeRel p q ↔
      p 0 < q 0 ∧ |q 1 - p 1| < q 0 - p 0 :=
  Iff.rfl

@[simp, grind =]
theorem halfNullMinkowskiPreLengthSpace2_timeSep_apply (p q : EuclideanSpace ℝ (Fin 2)) :
    halfNullMinkowskiPreLengthSpace2.timeSep p q =
      if p 0 ≤ q 0 ∧ |q 1 - p 1| ≤ q 0 - p 0 then
        ENNReal.ofReal (Real.sqrt ((q 0 - p 0) ^ 2 - (q 1 - p 1) ^ 2))
      else
        0 :=
  (rfl)

/-- `halfNullMinkowskiPreLengthSpace2` fails to be locally causally closed: in every neighborhood
of the origin `0`, a sequence of strictly timelike pairs `(p_n, q_n)` converges to a pair `(0, q)`
lying on the omitted right future null ray. -/
theorem not_isLocallyCausallyClosed_halfNullMinkowskiPreLengthSpace2 :
    ¬ halfNullMinkowskiPreLengthSpace2.IsLocallyCausallyClosed := by
  intro hloc
  obtain ⟨U, hU, hseq⟩ := hloc 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.single, PiLp.norm_single]
  let p_seq : ℕ → E2 := fun n ↦ (-(r / ((n + 2 : ℕ) : ℝ))) • e0
  let q : E2 := (r / 2) • (e0 + e1)
  let q_seq : ℕ → E2 := fun _ ↦ q
  have hp_mem : ∀ n, p_seq n ∈ U := by
    intro n
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
    have hcoeff : |-(r / ((n + 2 : ℕ) : ℝ))| ≤ r / 2 := by
      rw [abs_neg, abs_of_pos (div_pos hr hn_pos)]
      exact div_le_div_of_nonneg_left hr.le (by norm_num) hn2
    calc
      ‖p_seq n‖ = |-(r / ((n + 2 : ℕ) : ℝ))| * ‖e0‖ := by
        dsimp only [p_seq]
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r / 2 * 1 := by rw [he0_norm]; linarith
      _ < ε := by simp [r]; linarith
  have hq_in_U : q ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hsum : ‖e0 + e1‖ ≤ 2 := by
      calc
        ‖e0 + e1‖ ≤ ‖e0‖ + ‖e1‖ := norm_add_le e0 e1
        _ = 2 := by rw [he0_norm, he1_norm]; norm_num
    calc
      ‖q‖ = |r / 2| * ‖e0 + e1‖ := by
        dsimp only [q]
        rw [norm_smul, Real.norm_eq_abs]
      _ = r / 2 * ‖e0 + e1‖ := by rw [abs_of_pos (half_pos hr)]
      _ ≤ r / 2 * 2 := mul_le_mul_of_nonneg_left hsum (half_pos hr).le
      _ < ε := by simp [r]; linarith
  have h0_in_U : (0 : E2) ∈ U := hball (Metric.mem_ball_self hε)
  have hp_tendsto : Tendsto p_seq atTop (𝓝 (0 : E2)) := by
    have hsc : Tendsto (fun n : ℕ ↦ -(r / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 2)).neg
    simpa [p_seq] using hsc.smul_const e0
  have hq_tendsto : Tendsto q_seq atTop (𝓝 q) := tendsto_const_nhds
  have hpq_rel : ∀ n, halfNullMinkowskiPreLengthSpace2.causalRel (p_seq n) (q_seq n) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hp0 : p_seq n 0 = -(r / ((n + 2 : ℕ) : ℝ)) := by
      simp [p_seq, e0, EuclideanSpace.single]
    have hp1 : p_seq n 1 = 0 := by
      simp [p_seq, e0, EuclideanSpace.single]
    have hq0 : q_seq n 0 = r / 2 := by
      simp [q_seq, q, e0, e1, EuclideanSpace.single]
    have hq1 : q_seq n 1 = r / 2 := by
      simp [q_seq, q, e0, e1, EuclideanSpace.single]
    have hdiv_pos : 0 < r / ((n + 2 : ℕ) : ℝ) := div_pos hr hn_pos
    rw [halfNullMinkowskiPreLengthSpace2_causalRel_iff]
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [hp0, hq0]
      linarith
    · rw [hp0, hp1, hq0, hq1, sub_zero, abs_of_pos (half_pos hr)]
      linarith
  have hlim := hseq p_seq q_seq 0 q hp_mem (fun _ ↦ hq_in_U) hp_tendsto hq_tendsto
    (subset_closure h0_in_U) (subset_closure hq_in_U) hpq_rel
  rw [halfNullMinkowskiPreLengthSpace2_causalRel_iff] at hlim
  have hq0 : q 0 = r / 2 := by simp [q, e0, e1, EuclideanSpace.single]
  have hq1 : q 1 = r / 2 := by simp [q, e0, e1, EuclideanSpace.single]
  have h00 : (0 : E2) 0 = 0 := rfl
  have h01 : (0 : E2) 1 = 0 := rfl
  rcases hlim with heq | ⟨_, hlt⟩ | ⟨_, hneg⟩
  · have hq0_zero : q 0 = 0 := by rw [← heq]; rfl
    linarith
  · rw [hq0, hq1, h00, h01, sub_zero, abs_of_pos (half_pos hr)] at hlt
    linarith
  · rw [hq0, hq1, h00, h01, sub_zero] at hneg
    linarith

/-- `halfNullMinkowskiPreLengthSpace2` is not causally closed. -/
theorem not_isCausallyClosed_halfNullMinkowskiPreLengthSpace2 :
    ¬ halfNullMinkowskiPreLengthSpace2.IsCausallyClosed :=
  fun h ↦ not_isLocallyCausallyClosed_halfNullMinkowskiPreLengthSpace2 h.isLocallyCausallyClosed

end Minkowski2

end Lorentzian
