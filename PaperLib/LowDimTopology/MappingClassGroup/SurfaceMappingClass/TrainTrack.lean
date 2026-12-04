module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Combinatorial Smooth Train Tracks, Transverse Weight Cones, and Elementary Splits

Combinatorial smooth train tracks, transverse weight cones $\mathcal{W}(\tau)$, and elementary
splits under standard Lean axioms (`namespace PaperLib.LowDimTopology`):

- **Train tracks and smoothness**: `PaperLib.LowDimTopology.TrainTrack` on switch type `V` and
  branch type `B`, non-degenerate smoothness `PaperLib.LowDimTopology.TrainTrack.IsSmooth`, and
  elementary splits `PaperLib.LowDimTopology.TrainTrack.split` with induced weight map
  `PaperLib.LowDimTopology.TrainTrack.splitWeightLinearMap`.
- **Switch conservation and pointed weight cones**:
  `PaperLib.LowDimTopology.TrainTrack.switchBalanceLinearMap`,
  `PaperLib.LowDimTopology.TrainTrack.switchSubspace`, pointed transverse weight cone
  `PaperLib.LowDimTopology.TrainTrack.weightCone` (convexity `convex_weightCone`, closedness
  `isClosed_weightCone`, salience `eq_zero_of_mem_weightCone_of_neg_mem`), strictly positive weights
  `PaperLib.LowDimTopology.TrainTrack.IsPositiveWeight`, recurrence
  `PaperLib.LowDimTopology.TrainTrack.IsRecurrent`, and split conservation
  `PaperLib.LowDimTopology.TrainTrack.switchBalanceLinearMap_split`,
  `PaperLib.LowDimTopology.TrainTrack.splitWeightLinearMap_mem_weightCone`.
- **Canonical recurrence dichotomy examples**: smooth recurrent
  `PaperLib.LowDimTopology.figureEightTrainTrack` (`isSmooth_figureEightTrainTrack`,
  `finrank_switchSubspace_figureEightTrainTrack`, `isRecurrent_figureEightTrainTrack`) and smooth
  non-recurrent `PaperLib.LowDimTopology.tadpoleTrainTrack` (`isSmooth_tadpoleTrainTrack`,
  `not_isRecurrent_tadpoleTrainTrack`).

## Main definitions

- `PaperLib.LowDimTopology.TrainTrack`, `PaperLib.LowDimTopology.TrainTrack.IsSmooth`,
  `PaperLib.LowDimTopology.TrainTrack.split`,
  `PaperLib.LowDimTopology.TrainTrack.splitWeightLinearMap`,
  `PaperLib.LowDimTopology.TrainTrack.incomingWeight`,
  `PaperLib.LowDimTopology.TrainTrack.outgoingWeight`,
  `PaperLib.LowDimTopology.TrainTrack.switchBalanceLinearMap`,
  `PaperLib.LowDimTopology.TrainTrack.switchSubspace`,
  `PaperLib.LowDimTopology.TrainTrack.weightCone`,
  `PaperLib.LowDimTopology.TrainTrack.IsPositiveWeight`,
  `PaperLib.LowDimTopology.TrainTrack.IsRecurrent`
- `PaperLib.LowDimTopology.figureEightTrainTrack`,
  `PaperLib.LowDimTopology.tadpoleTrainTrack`

## Main results

- `PaperLib.LowDimTopology.TrainTrack.convex_weightCone`,
  `PaperLib.LowDimTopology.TrainTrack.isClosed_weightCone`,
  `PaperLib.LowDimTopology.TrainTrack.eq_zero_of_mem_weightCone_of_neg_mem`,
  `PaperLib.LowDimTopology.TrainTrack.switchBalanceLinearMap_split`,
  `PaperLib.LowDimTopology.TrainTrack.splitWeightLinearMap_mem_weightCone`
- `PaperLib.LowDimTopology.isSmooth_figureEightTrainTrack`,
  `PaperLib.LowDimTopology.finrank_switchSubspace_figureEightTrainTrack`,
  `PaperLib.LowDimTopology.isRecurrent_figureEightTrainTrack`,
  `PaperLib.LowDimTopology.isSmooth_tadpoleTrainTrack`,
  `PaperLib.LowDimTopology.not_isRecurrent_tadpoleTrainTrack`

## References

- R. C. Penner with J. L. Harer, *Combinatorics of Train Tracks*, Annals of Mathematics Studies 125,
  Princeton University Press, 1992, Chapters 1–2.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, Chapters 13–15.
- W. P. Thurston, *On the geometry and dynamics of diffeomorphisms of surfaces*, Bull. Amer. Math.
  Soc. (N.S.) 19(2), 417–431, 1988.
-/

public section

namespace PaperLib.LowDimTopology

/-- Combinatorial train-track incidence structure on switch type `V` and branch type `B`. -/
@[ext] structure TrainTrack (V B : Type*) where
  /-- Endpoint switch attached to half-branch `(b, ε)`. -/
  endPt : B → Bool → V
  /-- Tangent-side orientation (`false` = incoming, `true` = outgoing) of `(b, ε)`. -/
  side : B → Bool → Bool

namespace TrainTrack

section General

variable {V B : Type*}

instance [Inhabited V] : Inhabited (TrainTrack V B) :=
  ⟨⟨fun _ _ ↦ default, fun _ _ ↦ false⟩⟩

instance [Nonempty V] : Nonempty (TrainTrack V B) :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨⟨fun _ _ ↦ v, fun _ _ ↦ false⟩⟩

/-- Smoothness and non-degeneracy of `τ : TrainTrack V B` at every switch. -/
def IsSmooth (τ : TrainTrack V B) : Prop :=
  Nonempty V ∧ Nonempty B ∧ ∀ v : V, (∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = false) ∧
    (∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = true)

/-- Logical characterization of `TrainTrack.IsSmooth`. -/
@[grind =] theorem isSmooth_iff {τ : TrainTrack V B} : τ.IsSmooth ↔ Nonempty V ∧ Nonempty B ∧
    ∀ v : V, (∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = false) ∧
      (∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = true) := by rfl

/-- A smooth train track has a nonempty switch type. -/
theorem IsSmooth.nonempty_switches {τ : TrainTrack V B} (hτ : τ.IsSmooth) : Nonempty V :=
  hτ.1

/-- A smooth train track has a nonempty branch type. -/
theorem IsSmooth.nonempty_branches {τ : TrainTrack V B} (hτ : τ.IsSmooth) : Nonempty B :=
  hτ.2.1

/-- Every switch of a smooth train track has an incoming half-branch. -/
theorem IsSmooth.exists_incoming {τ : TrainTrack V B} (hτ : τ.IsSmooth) (v : V) :
    ∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = false :=
  (hτ.2.2 v).1

/-- Every switch of a smooth train track has an outgoing half-branch. -/
theorem IsSmooth.exists_outgoing {τ : TrainTrack V B} (hτ : τ.IsSmooth) (v : V) :
    ∃ b ε, τ.endPt b ε = v ∧ τ.side b ε = true :=
  (hτ.2.2 v).2

/-- Elementary split of `τ` peeling `(b_s, ε_s)` across `b₀` onto `τ.endPt b₀ false`. -/
def split [DecidableEq B] (τ : TrainTrack V B) (b₀ b_s : B) (ε_s : Bool) : TrainTrack V B where
  endPt b ε := if b = b_s ∧ ε = ε_s then τ.endPt b₀ false else τ.endPt b ε
  side := τ.side

/-- Endpoint evaluation for an elementary train-track split `τ.split b₀ b_s ε_s`. -/
@[simp, grind =] theorem split_endPt [DecidableEq B] (τ : TrainTrack V B) (b₀ b_s : B)
    (ε_s : Bool) (b : B) (ε : Bool) :
    (τ.split b₀ b_s ε_s).endPt b ε =
      if b = b_s ∧ ε = ε_s then τ.endPt b₀ false else τ.endPt b ε := by rfl

/-- Tangent-side invariance under an elementary train-track split `τ.split b₀ b_s ε_s`. -/
@[simp, grind =] theorem split_side [DecidableEq B] (τ : TrainTrack V B) (b₀ b_s : B)
    (ε_s : Bool) : (τ.split b₀ b_s ε_s).side = τ.side := by rfl

/-- Elementary split weight linear map `(B → ℝ) →ₗ[ℝ] (B → ℝ)`. -/
def splitWeightLinearMap [DecidableEq B] (b₀ b_s : B) : (B → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun w b := if b = b₀ then w b₀ - w b_s else w b
  map_add' w₁ w₂ := funext fun b ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c w := funext fun b ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Pointwise evaluation of `TrainTrack.splitWeightLinearMap`. -/
@[simp, grind =] theorem splitWeightLinearMap_apply [DecidableEq B] (b₀ b_s : B) (w : B → ℝ)
    (b : B) : splitWeightLinearMap b₀ b_s w b = if b = b₀ then w b₀ - w b_s else w b := by rfl

/-- Value of `splitWeightLinearMap b₀ b_s w` on the large branch `b₀`. -/
theorem splitWeightLinearMap_apply_self [DecidableEq B] (b₀ b_s : B) (w : B → ℝ) :
    splitWeightLinearMap b₀ b_s w b₀ = w b₀ - w b_s := by
  simp

/-- Value of `splitWeightLinearMap b₀ b_s w` on any branch `b ≠ b₀`. -/
theorem splitWeightLinearMap_apply_ne [DecidableEq B] (b₀ b_s : B) (w : B → ℝ) {b : B}
    (hb : b ≠ b₀) : splitWeightLinearMap b₀ b_s w b = w b := by
  simp [hb]

/-- Continuity of `splitWeightLinearMap b₀ b_s` on `B → ℝ`. -/
@[fun_prop] theorem continuous_splitWeightLinearMap [DecidableEq B] (b₀ b_s : B) :
    Continuous (splitWeightLinearMap b₀ b_s : (B → ℝ) → (B → ℝ)) := by
  refine continuous_pi fun b ↦ ?_
  by_cases hb : b = b₀
  · have hsub : (fun w : B → ℝ ↦ splitWeightLinearMap b₀ b_s w b) =
        fun w ↦ w b₀ - w b_s := funext fun w ↦ by simp [hb]
    rw [hsub]
    exact (continuous_apply b₀).sub (continuous_apply b_s)
  · have hid : (fun w : B → ℝ ↦ splitWeightLinearMap b₀ b_s w b) = fun w ↦ w b :=
      funext fun w ↦ by simp [hb]
    rw [hid]
    exact continuous_apply b

section Weights

variable [Fintype B] [DecidableEq V]

private lemma sum_ite_weight_add (P : B × Bool → Prop) [DecidablePred P] (w₁ w₂ : B → ℝ) :
    (∑ p : B × Bool, if P p then (w₁ + w₂) p.1 else 0) =
      (∑ p : B × Bool, if P p then w₁ p.1 else 0) +
        (∑ p : B × Bool, if P p then w₂ p.1 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : P p <;> simp [hp]

private lemma sum_ite_weight_smul (P : B × Bool → Prop) [DecidablePred P] (c : ℝ) (w : B → ℝ) :
    (∑ p : B × Bool, if P p then (c • w) p.1 else 0) =
      c * ∑ p : B × Bool, if P p then w p.1 else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : P p <;> simp [hp]

private lemma sum_ite_weight_nonneg (P : B × Bool → Prop) [DecidablePred P] {w : B → ℝ}
    (hw : ∀ b : B, 0 ≤ w b) : 0 ≤ ∑ p : B × Bool, if P p then w p.1 else 0 :=
  Finset.sum_nonneg fun p _ ↦ by by_cases hp : P p <;> simp [hp, hw p.1]

private lemma sum_ite_weight_mono (P : B × Bool → Prop) [DecidablePred P] {w₁ w₂ : B → ℝ}
    (hw : ∀ b : B, w₁ b ≤ w₂ b) :
    (∑ p : B × Bool, if P p then w₁ p.1 else 0) ≤
      ∑ p : B × Bool, if P p then w₂ p.1 else 0 :=
  Finset.sum_le_sum fun p _ ↦ by by_cases hp : P p <;> simp [hp, hw p.1]

private lemma continuous_sum_ite_weight (P : B × Bool → Prop) [DecidablePred P] :
    Continuous (fun w : B → ℝ ↦ ∑ p : B × Bool, if P p then w p.1 else 0) := by
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun p s hp ih ↦ ?_
  have hstep : (fun w : B → ℝ ↦ ∑ q ∈ insert p s, if P q then w q.1 else 0) =
      fun w ↦ (if P p then w p.1 else 0) + ∑ q ∈ s, if P q then w q.1 else 0 :=
    funext fun _ ↦ Finset.sum_insert hp
  rw [hstep]
  exact Continuous.add (by split_ifs; exacts [continuous_apply p.1, continuous_const]) ih

/-- Total incoming branch weight at switch `v`. -/
def incomingWeight (τ : TrainTrack V B) (w : B → ℝ) (v : V) : ℝ :=
  ∑ p : B × Bool, if τ.endPt p.1 p.2 = v ∧ τ.side p.1 p.2 = false then w p.1 else 0

/-- Sum formula for `TrainTrack.incomingWeight`. -/
theorem incomingWeight_eq_sum (τ : TrainTrack V B) (w : B → ℝ) (v : V) :
    τ.incomingWeight w v =
      ∑ p : B × Bool,
        if τ.endPt p.1 p.2 = v ∧ τ.side p.1 p.2 = false then w p.1 else 0 := by rfl

/-- Total incoming weight vanishes on the zero weight vector. -/
@[simp] theorem incomingWeight_zero (τ : TrainTrack V B) (v : V) :
    τ.incomingWeight 0 v = 0 := by
  simp [incomingWeight]

/-- Additivity of `TrainTrack.incomingWeight` in the branch weight vector. -/
theorem incomingWeight_add (τ : TrainTrack V B) (w₁ w₂ : B → ℝ) (v : V) :
    τ.incomingWeight (w₁ + w₂) v = τ.incomingWeight w₁ v + τ.incomingWeight w₂ v :=
  sum_ite_weight_add _ w₁ w₂

/-- Scalar homogeneity of `TrainTrack.incomingWeight`. -/
theorem incomingWeight_smul (τ : TrainTrack V B) (c : ℝ) (w : B → ℝ) (v : V) :
    τ.incomingWeight (c • w) v = c * τ.incomingWeight w v :=
  sum_ite_weight_smul _ c w

/-- Nonnegativity of `TrainTrack.incomingWeight` for nonnegative weights. -/
theorem incomingWeight_nonneg (τ : TrainTrack V B) {w : B → ℝ} (hw : ∀ b : B, 0 ≤ w b) (v : V) :
    0 ≤ τ.incomingWeight w v :=
  sum_ite_weight_nonneg _ hw

/-- Monotonicity of `TrainTrack.incomingWeight` in the weight vector. -/
@[gcongr] theorem incomingWeight_mono (τ : TrainTrack V B) {w₁ w₂ : B → ℝ}
    (hw : ∀ b : B, w₁ b ≤ w₂ b) (v : V) :
    τ.incomingWeight w₁ v ≤ τ.incomingWeight w₂ v :=
  sum_ite_weight_mono _ hw

/-- Continuity of `w ↦ τ.incomingWeight w v`. -/
@[fun_prop] theorem continuous_incomingWeight (τ : TrainTrack V B) (v : V) :
    Continuous (fun w : B → ℝ ↦ τ.incomingWeight w v) :=
  continuous_sum_ite_weight _

/-- Total outgoing branch weight at switch `v`. -/
def outgoingWeight (τ : TrainTrack V B) (w : B → ℝ) (v : V) : ℝ :=
  ∑ p : B × Bool, if τ.endPt p.1 p.2 = v ∧ τ.side p.1 p.2 = true then w p.1 else 0

/-- Sum formula for `TrainTrack.outgoingWeight`. -/
theorem outgoingWeight_eq_sum (τ : TrainTrack V B) (w : B → ℝ) (v : V) :
    τ.outgoingWeight w v =
      ∑ p : B × Bool,
        if τ.endPt p.1 p.2 = v ∧ τ.side p.1 p.2 = true then w p.1 else 0 := by rfl

/-- Total outgoing weight vanishes on the zero weight vector. -/
@[simp] theorem outgoingWeight_zero (τ : TrainTrack V B) (v : V) :
    τ.outgoingWeight 0 v = 0 := by
  simp [outgoingWeight]

/-- Additivity of `TrainTrack.outgoingWeight` in the branch weight vector. -/
theorem outgoingWeight_add (τ : TrainTrack V B) (w₁ w₂ : B → ℝ) (v : V) :
    τ.outgoingWeight (w₁ + w₂) v = τ.outgoingWeight w₁ v + τ.outgoingWeight w₂ v :=
  sum_ite_weight_add _ w₁ w₂

/-- Scalar homogeneity of `TrainTrack.outgoingWeight`. -/
theorem outgoingWeight_smul (τ : TrainTrack V B) (c : ℝ) (w : B → ℝ) (v : V) :
    τ.outgoingWeight (c • w) v = c * τ.outgoingWeight w v :=
  sum_ite_weight_smul _ c w

/-- Nonnegativity of `TrainTrack.outgoingWeight` for nonnegative weights. -/
theorem outgoingWeight_nonneg (τ : TrainTrack V B) {w : B → ℝ} (hw : ∀ b : B, 0 ≤ w b) (v : V) :
    0 ≤ τ.outgoingWeight w v :=
  sum_ite_weight_nonneg _ hw

/-- Monotonicity of `TrainTrack.outgoingWeight` in the weight vector. -/
@[gcongr] theorem outgoingWeight_mono (τ : TrainTrack V B) {w₁ w₂ : B → ℝ}
    (hw : ∀ b : B, w₁ b ≤ w₂ b) (v : V) :
    τ.outgoingWeight w₁ v ≤ τ.outgoingWeight w₂ v :=
  sum_ite_weight_mono _ hw

/-- Continuity of `w ↦ τ.outgoingWeight w v`. -/
@[fun_prop] theorem continuous_outgoingWeight (τ : TrainTrack V B) (v : V) :
    Continuous (fun w : B → ℝ ↦ τ.outgoingWeight w v) :=
  continuous_sum_ite_weight _

/-- Switch net-balance linear map `(B → ℝ) →ₗ[ℝ] (V → ℝ)`. -/
def switchBalanceLinearMap (τ : TrainTrack V B) : (B → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w v := τ.incomingWeight w v - τ.outgoingWeight w v
  map_add' w₁ w₂ := funext fun v ↦ by
    simp only [Pi.add_apply, τ.incomingWeight_add, τ.outgoingWeight_add]; ring
  map_smul' c w := funext fun v ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, τ.incomingWeight_smul,
      τ.outgoingWeight_smul]; ring

/-- Pointwise evaluation of `switchBalanceLinearMap`. -/
@[simp, grind =] theorem switchBalanceLinearMap_apply (τ : TrainTrack V B) (w : B → ℝ) (v : V) :
    τ.switchBalanceLinearMap w v = τ.incomingWeight w v - τ.outgoingWeight w v := by rfl

/-- Continuity of `τ.switchBalanceLinearMap`. -/
@[fun_prop] theorem continuous_switchBalanceLinearMap (τ : TrainTrack V B) :
    Continuous (τ.switchBalanceLinearMap : (B → ℝ) → (V → ℝ)) :=
  continuous_pi fun v ↦ (τ.continuous_incomingWeight v).sub (τ.continuous_outgoingWeight v)

/-- Switch-equity linear subspace $\mathcal{Z}(\tau) = \ker(\mathrm{switchBalanceLinearMap})$. -/
def switchSubspace (τ : TrainTrack V B) : Submodule ℝ (B → ℝ) :=
  LinearMap.ker τ.switchBalanceLinearMap

/-- Membership in `switchSubspace τ` iff `switchBalanceLinearMap τ w = 0`. -/
theorem mem_switchSubspace_iff_switchBalanceLinearMap {τ : TrainTrack V B} {w : B → ℝ} :
    w ∈ τ.switchSubspace ↔ τ.switchBalanceLinearMap w = 0 := Iff.rfl

/-- Membership in `switchSubspace τ` iff incoming and outgoing weights agree at every switch. -/
@[grind =] theorem mem_switchSubspace_iff {τ : TrainTrack V B} {w : B → ℝ} :
    w ∈ τ.switchSubspace ↔ ∀ v : V, τ.incomingWeight w v = τ.outgoingWeight w v := by
  rw [switchSubspace, LinearMap.mem_ker, funext_iff]; exact forall_congr' fun _ ↦ sub_eq_zero

/-- Switch conservation at switch `v` for `w ∈ τ.switchSubspace`. -/
theorem mem_switchSubspace_apply {τ : TrainTrack V B} {w : B → ℝ} (hw : w ∈ τ.switchSubspace)
    (v : V) : τ.incomingWeight w v = τ.outgoingWeight w v :=
  mem_switchSubspace_iff.mp hw v

/-- Pointed cone $\mathcal{W}(\tau) \subseteq \mathbb{R}^B$ of nonnegative transverse weights. -/
def weightCone (τ : TrainTrack V B) : PointedCone ℝ (B → ℝ) :=
  PointedCone.positive ℝ (B → ℝ) ⊓ PointedCone.ofSubmodule τ.switchSubspace

/-- Membership characterization for `TrainTrack.weightCone`. -/
@[grind =] theorem mem_weightCone_iff {τ : TrainTrack V B} {w : B → ℝ} :
    w ∈ τ.weightCone ↔ (∀ b : B, 0 ≤ w b) ∧ w ∈ τ.switchSubspace := by rfl

/-- Introduction rule for membership in `TrainTrack.weightCone`. -/
theorem mem_weightCone_of {τ : TrainTrack V B} {w : B → ℝ} (hnonneg : ∀ b : B, 0 ≤ w b)
    (hsub : w ∈ τ.switchSubspace) : w ∈ τ.weightCone :=
  ⟨hnonneg, hsub⟩

/-- Nonnegativity of branch weights in `TrainTrack.weightCone`. -/
theorem nonneg_of_mem_weightCone {τ : TrainTrack V B} {w : B → ℝ} (hw : w ∈ τ.weightCone)
    (b : B) : 0 ≤ w b :=
  hw.1 b

/-- Every weight in `τ.weightCone` belongs to `τ.switchSubspace`. -/
theorem mem_switchSubspace_of_mem_weightCone {τ : TrainTrack V B} {w : B → ℝ}
    (hw : w ∈ τ.weightCone) : w ∈ τ.switchSubspace :=
  hw.2

/-- `τ.weightCone` is convex over `ℝ`. -/
theorem convex_weightCone (τ : TrainTrack V B) : Convex ℝ (τ.weightCone : Set (B → ℝ)) :=
  τ.weightCone.convex

/-- `τ.weightCone` is a closed subset of `B → ℝ`. -/
theorem isClosed_weightCone (τ : TrainTrack V B) : IsClosed (τ.weightCone : Set (B → ℝ)) := by
  have heq : (τ.weightCone : Set (B → ℝ)) =
      (⋂ b : B, {w : B → ℝ | 0 ≤ w b}) ∩
        ⋂ v : V, {w : B → ℝ | τ.switchBalanceLinearMap w v = 0} := by
    ext w
    simp only [SetLike.mem_coe, mem_weightCone_iff, mem_switchSubspace_iff,
      switchBalanceLinearMap_apply, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      sub_eq_zero]
  rw [heq]
  exact (isClosed_iInter fun b ↦ isClosed_le continuous_const (continuous_apply b)).inter
    (isClosed_iInter fun v ↦ isClosed_eq
      ((continuous_apply v).comp τ.continuous_switchBalanceLinearMap) continuous_const)

/-- `τ.weightCone` is salient (line-free). -/
theorem eq_zero_of_mem_weightCone_of_neg_mem {τ : TrainTrack V B} {w : B → ℝ}
    (hw : w ∈ τ.weightCone) (hneg : -w ∈ τ.weightCone) : w = 0 :=
  funext fun b ↦ le_antisymm (neg_nonneg.mp (nonneg_of_mem_weightCone hneg b))
    (nonneg_of_mem_weightCone hw b)

/-- Strictly positive transverse branch weight `w ∈ 𝒲_{>0}(τ)`. -/
def IsPositiveWeight (τ : TrainTrack V B) (w : B → ℝ) : Prop :=
  (∀ b : B, 0 < w b) ∧ w ∈ τ.switchSubspace

/-- Logical characterization of `TrainTrack.IsPositiveWeight`. -/
@[grind =] theorem isPositiveWeight_iff {τ : TrainTrack V B} {w : B → ℝ} :
    τ.IsPositiveWeight w ↔ (∀ b : B, 0 < w b) ∧ w ∈ τ.switchSubspace := by rfl

/-- Strict branch-wise positivity of a positive transverse weight. -/
theorem IsPositiveWeight.pos {τ : TrainTrack V B} {w : B → ℝ} (hw : τ.IsPositiveWeight w)
    (b : B) : 0 < w b :=
  hw.1 b

/-- Nonnegativity of a positive transverse weight. -/
theorem IsPositiveWeight.nonneg {τ : TrainTrack V B} {w : B → ℝ} (hw : τ.IsPositiveWeight w)
    (b : B) : 0 ≤ w b :=
  (hw.pos b).le

/-- A positive transverse weight satisfies the switch equations. -/
theorem IsPositiveWeight.mem_switchSubspace {τ : TrainTrack V B} {w : B → ℝ}
    (hw : τ.IsPositiveWeight w) : w ∈ τ.switchSubspace :=
  hw.2

/-- Every positive transverse weight lies in `τ.weightCone`. -/
theorem IsPositiveWeight.mem_weightCone {τ : TrainTrack V B} {w : B → ℝ}
    (hw : τ.IsPositiveWeight w) : w ∈ τ.weightCone :=
  ⟨hw.nonneg, hw.mem_switchSubspace⟩

/-- A train track `τ` is *recurrent* if it admits a strictly positive transverse weight. -/
def IsRecurrent (τ : TrainTrack V B) : Prop := ∃ w : B → ℝ, τ.IsPositiveWeight w

/-- Logical characterization of `TrainTrack.IsRecurrent`. -/
@[grind =] theorem isRecurrent_iff {τ : TrainTrack V B} :
    τ.IsRecurrent ↔ ∃ w : B → ℝ, τ.IsPositiveWeight w := by rfl

/-- Any positive transverse weight witnesses recurrence of `τ`. -/
theorem IsPositiveWeight.isRecurrent {τ : TrainTrack V B} {w : B → ℝ}
    (hw : τ.IsPositiveWeight w) : τ.IsRecurrent :=
  ⟨w, hw⟩

/-- A recurrent train track has a strictly positive weight in `τ.weightCone`. -/
theorem IsRecurrent.exists_pos_mem_weightCone {τ : TrainTrack V B} (hτ : τ.IsRecurrent) :
    ∃ w ∈ τ.weightCone, ∀ b : B, 0 < w b :=
  let ⟨w, hw⟩ := hτ
  ⟨w, hw.mem_weightCone, hw.pos⟩

private lemma balance_eq_sum_signed (τ : TrainTrack V B) (w : B → ℝ) (v : V) :
    τ.switchBalanceLinearMap w v =
      ∑ p : B × Bool,
        if τ.endPt p.1 p.2 = v then (if τ.side p.1 p.2 = false then 1 else -1) * w p.1 else 0 := by
  rw [switchBalanceLinearMap_apply, incomingWeight, outgoingWeight, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ⟨b, ε⟩ _ ↦ ?_
  by_cases hv : τ.endPt b ε = v
  · cases τ.side b ε <;> simp [hv]
  · simp [hv]

/-- Switch-balance invariance under elementary train-track splits. -/
theorem switchBalanceLinearMap_split [DecidableEq B] (τ : TrainTrack V B) {b₀ b_s : B} {ε_s : Bool}
    (hne : b₀ ≠ b_s) (hb₀_side : τ.side b₀ true = !τ.side b₀ false)
    (hbs_end : τ.endPt b_s ε_s = τ.endPt b₀ true) (hbs_side : τ.side b_s ε_s = τ.side b₀ false)
    (w : B → ℝ) :
    (τ.split b₀ b_s ε_s).switchBalanceLinearMap (splitWeightLinearMap b₀ b_s w) =
      τ.switchBalanceLinearMap w := by
  ext v
  rw [balance_eq_sum_signed, balance_eq_sum_signed]
  -- Step 1: Isolate the three modified half-branches `S₃ = {(b₀, false), (b₀, true), (b_s, ε_s)}`.
  let S₃ : Finset (B × Bool) := {(b₀, false), (b₀, true), (b_s, ε_s)}
  rw [← Finset.sum_sdiff (Finset.subset_univ S₃), ← Finset.sum_sdiff (Finset.subset_univ S₃)]
  -- Step 2: All half-branches outside `S₃` preserve their endpoints, sides, and weights.
  have hrest : ∑ p ∈ Finset.univ \ S₃,
      (if (τ.split b₀ b_s ε_s).endPt p.1 p.2 = v then
        (if (τ.split b₀ b_s ε_s).side p.1 p.2 = false then 1 else -1) *
          splitWeightLinearMap b₀ b_s w p.1 else 0) =
      ∑ p ∈ Finset.univ \ S₃, (if τ.endPt p.1 p.2 = v then
        (if τ.side p.1 p.2 = false then 1 else -1) * w p.1 else 0) := by
    refine Finset.sum_congr rfl fun ⟨b, ε⟩ hp ↦ ?_
    have hnot : (b, ε) ∉ S₃ := (Finset.mem_sdiff.mp hp).2
    have hb0 : b ≠ b₀ := fun hb ↦ by subst hb; cases ε <;> exact hnot (by simp [S₃])
    have hbs : ¬ (b = b_s ∧ ε = ε_s) := fun ⟨hb, hε⟩ ↦ hnot (by simp [S₃, hb, hε])
    simp only [split, splitWeightLinearMap_apply, hb0, hbs, ↓reduceIte]; rfl
  rw [hrest]
  congr 1
  -- Step 3: Verify exact cancellation across the three half-branches in `S₃`.
  have h12 : (b₀, false) ≠ (b₀, true) := fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
  have h13 : (b₀, false) ≠ (b_s, ε_s) := fun h ↦ hne (congrArg Prod.fst h)
  have h23 : (b₀, true) ≠ (b_s, ε_s) := fun h ↦ hne (congrArg Prod.fst h)
  have h1_not : (b₀, false) ∉ ({(b₀, true), (b_s, ε_s)} : Finset (B × Bool)) := by
    simp [h12, h13]
  have h2_not : (b₀, true) ∉ ({(b_s, ε_s)} : Finset (B × Bool)) := by simp [h23]
  dsimp only [S₃]
  rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton,
    Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton]
  simp only [split, splitWeightLinearMap_apply, hne, hne.symm, false_and, and_self, ↓reduceIte,
    hbs_end, hbs_side, hb₀_side]
  by_cases hv0 : τ.endPt b₀ false = v <;> by_cases hv1 : τ.endPt b₀ true = v <;>
    rcases Bool.dichotomy (τ.side b₀ false) with hside | hside <;> simp [hv0, hv1, hside] <;> ring

/-- Elementary splitting maps dominated weights `w ∈ τ.weightCone` (`w b_s ≤ w b₀`) into
`(τ.split b₀ b_s ε_s).weightCone`. -/
theorem splitWeightLinearMap_mem_weightCone [DecidableEq B] {τ : TrainTrack V B} {b₀ b_s : B}
    {ε_s : Bool} (hne : b₀ ≠ b_s) (hb₀_side : τ.side b₀ true = !τ.side b₀ false)
    (hbs_end : τ.endPt b_s ε_s = τ.endPt b₀ true) (hbs_side : τ.side b_s ε_s = τ.side b₀ false)
    {w : B → ℝ} (hw : w ∈ τ.weightCone) (hdom : w b_s ≤ w b₀) :
    splitWeightLinearMap b₀ b_s w ∈ (τ.split b₀ b_s ε_s).weightCone := by
  refine mem_weightCone_of (fun b ↦ ?_) ?_
  · rw [splitWeightLinearMap_apply]; split_ifs
    exacts [sub_nonneg.mpr hdom, nonneg_of_mem_weightCone hw b]
  · rw [mem_switchSubspace_iff_switchBalanceLinearMap,
      switchBalanceLinearMap_split τ hne hb₀_side hbs_end hbs_side]
    exact (mem_switchSubspace_iff_switchBalanceLinearMap).mp
      (mem_switchSubspace_of_mem_weightCone hw)

end Weights

end General

end TrainTrack

section Examples

/-- Figure-eight bouquet train track on one switch (`Unit`) and two loop branches (`Bool`). -/
def figureEightTrainTrack : TrainTrack Unit Bool where
  endPt _ _ := ()
  side _ ε := ε

/-- Endpoint evaluation for `figureEightTrainTrack`. -/
@[simp, grind =] theorem figureEightTrainTrack_endPt (b : Bool) (ε : Bool) :
    figureEightTrainTrack.endPt b ε = () := by rfl

/-- Tangent-side evaluation for `figureEightTrainTrack`. -/
@[simp, grind =] theorem figureEightTrainTrack_side (b : Bool) (ε : Bool) :
    figureEightTrainTrack.side b ε = ε := by rfl

/-- `figureEightTrainTrack` is smooth and non-degenerate. -/
theorem isSmooth_figureEightTrainTrack : figureEightTrainTrack.IsSmooth :=
  ⟨⟨()⟩, ⟨false⟩, fun () ↦ ⟨⟨false, false, rfl, rfl⟩, ⟨false, true, rfl, rfl⟩⟩⟩

/-- Every weight vector `w : Bool → ℝ` satisfies the switch equation on `figureEightTrainTrack`. -/
@[simp] theorem switchSubspace_figureEightTrainTrack_eq_top :
    figureEightTrainTrack.switchSubspace = ⊤ := by
  ext w; simp only [Submodule.mem_top, iff_true, TrainTrack.mem_switchSubspace_iff]; intro ⟨⟩
  simp [TrainTrack.incomingWeight_eq_sum, TrainTrack.outgoingWeight_eq_sum,
    Fintype.sum_prod_type]

/-- The switch subspace of `figureEightTrainTrack` has dimension `2` over `ℝ`. -/
theorem finrank_switchSubspace_figureEightTrainTrack :
    Module.finrank ℝ figureEightTrainTrack.switchSubspace = 2 := by
  rw [switchSubspace_figureEightTrainTrack_eq_top, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- `figureEightTrainTrack` is recurrent, witnessed by `(1, 1) ∈ ℝ_{>0}^2`. -/
theorem isRecurrent_figureEightTrainTrack : figureEightTrainTrack.IsRecurrent :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩

/-- Smooth tadpole train track on two switches (`Bool`) and three branches (`Fin 3`). -/
def tadpoleTrainTrack : TrainTrack Bool (Fin 3) where
  endPt b ε := match b, ε with
    | 0, _ => false | 1, false => false | 1, true => true | 2, _ => true
  side b ε := match b, ε with
    | 0, _ => false | 1, false => true | 1, true => false | 2, false => false | 2, true => true

/-- Endpoint evaluation for `tadpoleTrainTrack`. -/
@[simp, grind =] theorem tadpoleTrainTrack_endPt (b : Fin 3) (ε : Bool) :
    tadpoleTrainTrack.endPt b ε = match b, ε with
      | 0, _ => false | 1, false => false | 1, true => true | 2, _ => true := by rfl

/-- Tangent-side evaluation for `tadpoleTrainTrack`. -/
@[simp, grind =] theorem tadpoleTrainTrack_side (b : Fin 3) (ε : Bool) :
    tadpoleTrainTrack.side b ε = match b, ε with
      | 0, _ => false | 1, false => true | 1, true => false | 2, false => false | 2, true => true :=
  by rfl

/-- `tadpoleTrainTrack` is smooth and non-degenerate at every switch. -/
theorem isSmooth_tadpoleTrainTrack : tadpoleTrainTrack.IsSmooth :=
  ⟨⟨false⟩, ⟨0⟩, fun v ↦ by
    cases v
    · exact ⟨⟨0, false, rfl, rfl⟩, ⟨1, false, rfl, rfl⟩⟩
    · exact ⟨⟨1, true, rfl, rfl⟩, ⟨2, true, rfl, rfl⟩⟩⟩

/-- Negative recurrence example: `tadpoleTrainTrack` is smooth and non-degenerate, yet admits no
strictly positive transverse weight because switch conservation at `true` forces `w 1 = 0`. -/
theorem not_isRecurrent_tadpoleTrainTrack : ¬ tadpoleTrainTrack.IsRecurrent := by
  rintro ⟨w, hpos, hsw⟩
  have htrue := TrainTrack.mem_switchSubspace_apply hsw true
  rw [TrainTrack.incomingWeight_eq_sum, TrainTrack.outgoingWeight_eq_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    at htrue
  simp only [Fintype.sum_bool, tadpoleTrainTrack_endPt, tadpoleTrainTrack_side] at htrue
  norm_num at htrue
  linarith [hpos 1]

example : TrainTrack.splitWeightLinearMap (false : Bool) true
    (fun b : Bool ↦ if b then (1 : ℝ) else 2) ∈
    (figureEightTrainTrack.split false true false).weightCone := by
  refine TrainTrack.splitWeightLinearMap_mem_weightCone Bool.false_ne_true rfl rfl rfl ?_
    (by norm_num)
  exact TrainTrack.mem_weightCone_of (fun b ↦ by cases b <;> norm_num) (by simp)

end Examples

end PaperLib.LowDimTopology
