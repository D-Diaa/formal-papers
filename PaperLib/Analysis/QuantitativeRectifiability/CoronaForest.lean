module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaGradient
public import Mathlib.Topology.Instances.ENat

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Corona Stopping-Time Forest and Carleson Packing

This module constructs the corona stopping-time forest for an $L$-Lipschitz map
$g : \mathbb{R}^n \to \mathbb{R}^{n+1}$ ($n \ge 1$) inside a dyadic cube $Q_0$:

* Hyperplane rotations `MeasureTheory.hyperplaneRot` and $\frac{1}{4}$-slope cone test
  `MeasureTheory.angleOK`.
* Recursive stopping-time roots `MeasureTheory.treeRoot`, tree roots `MeasureTheory.isTreeRoot`,
  angle stops `MeasureTheory.isAngleStop`, transitions `MeasureTheory.isTransition`, and depth
  counts `MeasureTheory.transCount` and `MeasureTheory.localDepth`.
* Frobenius separation at angle stops (`MeasureTheory.frobDistSq_ge_of_isAngleStop`), Pythagorean
  variance telescoping (`MeasureTheory.sum_angleStops_le_gradVariance`), and full Carleson packing
  of $\mathcal{B}_1 \cup \mathcal{R}$ (`MeasureTheory.corona_forest_packing_tsum`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 3: Stopping-time forest, variance telescoping, and Carleson packing -/

section CoronaForest

variable {n : ℕ}

/-- Existence of a unit vector orthogonal to the range of a linear map
$\mathbb{R}^n \to \mathbb{R}^{n+1}$. -/
theorem exists_unit_normal (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 ∧ ∀ v, ⟪T v, ν⟫ = 0 := by
  have hlt : Module.finrank ℝ (LinearMap.range T.toLinearMap) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    have h1 := LinearMap.finrank_range_le T.toLinearMap
    rw [finrank_euclideanSpace_fin] at h1
    rw [finrank_euclideanSpace_fin]; omega
  have hne : (LinearMap.range T.toLinearMap)ᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range T.toLinearMap)
    rw [hbot, finrank_bot, add_zero] at hsum; omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, fun v ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  · rw [inner_smul_right, hw_mem (T v) ⟨v, rfl⟩, mul_zero]

/-- Linear isometry $\Phi_R \in \mathrm{O}(n + 1)$ sending a unit normal of
$\mathrm{range}(T_R)$ to $e_n$, so that $\Phi_R(T_R v)_n = 0$ for all $v \in \mathbb{R}^n$. -/
noncomputable def hyperplaneRot
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (R : DyadicCube n) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ℝ ∙ ((exists_unit_normal (chosenAffineLin g ε R)).choose -
    EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection

/-- `hyperplaneRot g ε R` maps the image of `chosenAffineLin g ε R` into the horizontal
hyperplane $\{x : x_n = 0\}$. -/
theorem hyperplaneRot_chosenAffineLin_last
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (R : DyadicCube n) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRot g ε R (chosenAffineLin g ε R v) (Fin.last n) = 0 := by
  let ν := (exists_unit_normal (chosenAffineLin g ε R)).choose
  have hν_norm : ‖ν‖ = 1 := (exists_unit_normal (chosenAffineLin g ε R)).choose_spec.1
  have hν_orth : ∀ w, ⟪chosenAffineLin g ε R w, ν⟫ = 0 :=
    (exists_unit_normal (chosenAffineLin g ε R)).choose_spec.2
  let eLast : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have he_norm : ‖eLast‖ = 1 := EuclideanSpace.orthonormal_single.1 (Fin.last n)
  have hrot : hyperplaneRot g ε R ν = eLast :=
    Submodule.reflection_sub (hν_norm.trans he_norm.symm)
  have hcoord : hyperplaneRot g ε R (chosenAffineLin g ε R v) (Fin.last n) =
      ⟪hyperplaneRot g ε R (chosenAffineLin g ε R v), eLast⟫ := by
    simp [eLast, EuclideanSpace.inner_single_right]
  rw [hcoord, ← hrot, LinearIsometryEquiv.inner_map_map, hν_orth v]

/-- Angle-consistency predicate between root $R$ and cube $Q$: the linear map $T_Q$ stays inside
the $\frac{1}{4}$-slope cone around the horizontal hyperplane $\Phi_R(\mathrm{range}\,T_R)$. -/
def angleOK (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (R Q : DyadicCube n) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n),
    |(hyperplaneRot g ε R (chosenAffineLin g ε Q v)) (Fin.last n)| ≤
      (1 / 4 : ℝ) * ‖(hyperplaneRot g ε R (chosenAffineLin g ε Q v)).initCoords‖

/-- Reflexivity of `MeasureTheory.angleOK`: every cube $R$ satisfies `angleOK g ε R R`. -/
@[simp] theorem angleOK_refl (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (R : DyadicCube n) : angleOK g ε R R := fun v ↦ by
  rw [hyperplaneRot_chosenAffineLin_last, abs_zero]; positivity

/-- Structural recursion helper for `MeasureTheory.treeRoot`. -/
noncomputable def treeRootAux
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : ℕ → Option (DyadicCube n)
  | 0 => by classical exact if badApprox g ε Q ∨ isCollapsed g ε δ Q then none else some Q
  | d + 1 => by
      classical
      exact if badApprox g ε Q ∨ isCollapsed g ε δ Q then none
      else match treeRootAux g ε δ Q.parent d with
        | some R => if angleOK g ε R Q then some R else some Q
        | none => some Q

/-- Stopping-time tree root of a dyadic subcube $Q \subseteq Q_0$ (`none` on bad or collapsed
cubes, `some R` for the ancestor tree root $R \supseteq Q$ otherwise). -/
noncomputable def treeRoot (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : Option (DyadicCube n) :=
  treeRootAux g ε δ Q (Q₀.level - Q.level).toNat

/-- A dyadic cube $R \subseteq Q_0$ is a corona tree root ($R \in \mathcal{R}$) if it is alive
and `treeRoot Q₀ g ε δ R = some R`. -/
def isTreeRoot (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (R : DyadicCube n) : Prop :=
  isAlive Q₀ g ε δ R ∧ treeRoot Q₀ g ε δ R = some R

/-- Definitional characterization of `MeasureTheory.isTreeRoot`. -/
@[simp] theorem isTreeRoot_iff {Q₀ R : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} :
    isTreeRoot Q₀ g ε δ R ↔ isAlive Q₀ g ε δ R ∧ treeRoot Q₀ g ε δ R = some R := Iff.rfl

/-- A dyadic cube $S \subsetneq Q_0$ is an angle-stopping cube of $R$ if $S$ is alive, good,
has parent in $R$'s tree, and violates `angleOK g ε R S`. -/
def isAngleStop (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (R S : DyadicCube n) : Prop :=
  isAlive Q₀ g ε δ S ∧ S.level < Q₀.level ∧ ¬ badApprox g ε S ∧
    treeRoot Q₀ g ε δ S.parent = some R ∧ ¬ angleOK g ε R S

/-- A dyadic cube $Q \subseteq Q_0$ is a corona transition cube ($Q \in \mathcal{B}_1 \cup
\mathcal{R}$) if $Q$ is alive and either `badApprox g ε Q` or `treeRoot Q₀ g ε δ Q = some Q`. -/
def isTransition (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (Q : DyadicCube n) : Prop :=
  isAlive Q₀ g ε δ Q ∧ (badApprox g ε Q ∨ treeRoot Q₀ g ε δ Q = some Q)

/-- Definitional characterization of `MeasureTheory.isTransition`. -/
@[simp] theorem isTransition_iff {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} :
    isTransition Q₀ g ε δ Q ↔
      isAlive Q₀ g ε δ Q ∧ (badApprox g ε Q ∨ treeRoot Q₀ g ε δ Q = some Q) := Iff.rfl

/-- Number (in `ℕ∞`) of corona transition cubes $Q \subseteq W$ containing $u$. -/
noncomputable def transCount (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (u : EuclideanSpace ℝ (Fin n)) : ℕ∞ :=
  ∑' d : ℕ, by classical
    exact if isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - d) u) then (1 : ℕ∞) else 0

/-- Local transition depth `N_le(W, u)` for an alive cube $W \subseteq Q_0$: equals
`transCount W u` plus $1$ when $W$ is a non-root cube inside an active tree. -/
noncomputable def localDepth (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (u : EuclideanSpace ℝ (Fin n)) : ℕ∞ :=
  transCount Q₀ g ε δ W u + by classical
    exact if ¬ badApprox g ε W ∧ treeRoot Q₀ g ε δ W ≠ some W then (1 : ℕ∞) else 0

/-- Definitional formula for `MeasureTheory.localDepth`. -/
theorem localDepth_def (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (u : EuclideanSpace ℝ (Fin n)) :
    localDepth Q₀ g ε δ W u = transCount Q₀ g ε δ W u + by classical
      exact if ¬ badApprox g ε W ∧ treeRoot Q₀ g ε δ W ≠ some W then (1 : ℕ∞) else 0 := rfl

/-- Recursion equation for `treeRoot` on a strict subcube $Q \subsetneq Q_0$
(`Q.level < Q₀.level`). -/
theorem treeRoot_of_lt {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hlt : Q.level < Q₀.level) :
    treeRoot Q₀ g ε δ Q = by classical
      exact if badApprox g ε Q ∨ isCollapsed g ε δ Q then none
      else match treeRoot Q₀ g ε δ Q.parent with
        | some R => if angleOK g ε R Q then some R else some Q
        | none => some Q := by
  have hd : (Q₀.level - Q.level).toNat = (Q₀.level - Q.parent.level).toNat + 1 := by
    rw [DyadicCube.parent_level]; omega
  unfold treeRoot
  rw [hd]; rfl

/-- Evaluation of `treeRoot` at the top cube $Q_0$. -/
theorem treeRoot_self (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ) :
    treeRoot Q₀ g ε δ Q₀ = by classical
      exact if badApprox g ε Q₀ ∨ isCollapsed g ε δ Q₀ then none else some Q₀ := by
  unfold treeRoot; simp [treeRootAux]

/-- Structural properties of `treeRoot Q₀ g ε δ Q = some R`: for any alive cube $Q \subseteq Q_0$,
$R$ is an alive ancestor of $Q$ inside $Q_0$, `treeRoot R = some R`, `angleOK R Q`, and every
intermediate ancestor $A$ between $Q$ and $R$ satisfies `treeRoot A = some R`. -/
theorem treeRoot_eq_some_spec {Q₀ Q R : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ Q) (hroot : treeRoot Q₀ g ε δ Q = some R) :
    ¬ badApprox g ε Q ∧ isTreeRoot Q₀ g ε δ R ∧ Q.level ≤ R.level ∧ Q.toSet ⊆ R.toSet ∧
      angleOK g ε R Q ∧
      ∀ d ≤ (R.level - Q.level).toNat, treeRoot Q₀ g ε δ (Q.ancestor d) = some R := by
  generalize hk : (Q₀.level - Q.level).toNat = k
  induction k generalizing Q with
  | zero =>
    have hQeq : Q = Q₀ := by
      have hlev : Q.level = Q₀.level := by have := hal.1; omega
      exact DyadicCube.eq_of_level_eq_of_inter_nonempty hlev
        ⟨Q.center, Q.center_mem_toSet, hal.2.1 Q.center_mem_toSet⟩
    subst hQeq
    rw [treeRoot_self] at hroot
    have hgood : ¬ badApprox g ε Q ∧ ¬ isCollapsed g ε δ Q := by
      by_contra h; rw [not_and_or, not_not, not_not] at h
      simp only [h, ↓reduceIte] at hroot; cases hroot
    have hReq : R = Q := by
      simp only [hgood.1, hgood.2, or_self, ↓reduceIte] at hroot
      exact (Option.some.inj hroot).symm
    subst R
    refine ⟨hgood.1, ⟨hal, by
      rw [treeRoot_self]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte]⟩,
      le_rfl, Subset.rfl, angleOK_refl g ε Q, fun d hd ↦ ?_⟩
    have hd0 : d = 0 := by omega
    subst hd0; change treeRoot Q g ε δ Q = some Q
    rw [treeRoot_self]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte]
  | succ k ih =>
    have hlt : Q.level < Q₀.level := by have := hal.1; omega
    have hrec := treeRoot_of_lt (Q₀ := Q₀) (g := g) (ε := ε) (δ := δ) hlt
    rw [hrec] at hroot
    have hgood : ¬ badApprox g ε Q ∧ ¬ isCollapsed g ε δ Q := by
      by_contra h; rw [not_and_or, not_not, not_not] at h
      simp only [h, ↓reduceIte] at hroot; cases hroot
    simp only [hgood.1, hgood.2, or_self, ↓reduceIte] at hroot
    cases hp : treeRoot Q₀ g ε δ Q.parent with
    | none =>
      simp only [hp] at hroot
      have hReq : R = Q := (Option.some.inj hroot).symm
      subst R
      refine ⟨hgood.1, ⟨hal, by
        rw [hrec]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte, hp]⟩,
        le_rfl, Subset.rfl, angleOK_refl g ε Q, fun d hd ↦ ?_⟩
      have hd0 : d = 0 := by omega
      subst hd0; change treeRoot Q₀ g ε δ Q = some Q
      rw [hrec]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte, hp]
    | some R' =>
      simp only [hp] at hroot
      by_cases hang : angleOK g ε R' Q
      · simp only [hang, ↓reduceIte] at hroot
        have hReq : R = R' := (Option.some.inj hroot).symm
        subst R
        have hpal := isAlive_parent hal hlt
        have hp_k : (Q₀.level - Q.parent.level).toNat = k := by
          rw [DyadicCube.parent_level]; omega
        obtain ⟨_, hR'root, hplev, hpsub, _, hpath⟩ := ih hpal hp hp_k
        refine ⟨hgood.1, hR'root, ?_, Q.subset_parent.trans hpsub, hang, fun d hd ↦ ?_⟩
        · rw [DyadicCube.parent_level] at hplev; omega
        · cases d with
          | zero =>
            change treeRoot Q₀ g ε δ Q = some R'
            rw [hrec]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte, hp, hang]
          | succ d' =>
            have hanc_eq : ∀ m : ℕ, Q.ancestor (m + 1) = Q.parent.ancestor m := fun m ↦ by
              induction m with
              | zero => rfl
              | succ m ihm =>
                change (Q.ancestor (m + 1)).parent = (Q.parent.ancestor m).parent
                rw [ihm]
            rw [hanc_eq d']
            refine hpath d' ?_
            rw [DyadicCube.parent_level]; omega
      · simp only [hang, ↓reduceIte] at hroot
        have hReq : R = Q := (Option.some.inj hroot).symm
        subst R
        refine ⟨hgood.1, ⟨hal, by
          rw [hrec]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte, hp, hang]⟩,
          le_rfl, Subset.rfl, angleOK_refl g ε Q, fun d hd ↦ ?_⟩
        have hd0 : d = 0 := by omega
        subst hd0; change treeRoot Q₀ g ε δ Q = some Q
        rw [hrec]; simp only [hgood.1, hgood.2, or_self, ↓reduceIte, hp, hang]

/-- On an alive cube, `treeRoot Q₀ g ε δ Q = none` iff `badApprox g ε Q`. -/
theorem treeRoot_eq_none_iff {Q₀ Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ Q) : treeRoot Q₀ g ε δ Q = none ↔ badApprox g ε Q := by
  have hnc : ¬ isCollapsed g ε δ Q := hal.2.2 0 (Nat.zero_le _)
  by_cases hlt : Q.level < Q₀.level
  · rw [treeRoot_of_lt hlt]
    by_cases hb : badApprox g ε Q
    · simp only [hb, true_or, ↓reduceIte]
    · simp only [hb, hnc, or_self, ↓reduceIte, iff_false]
      intro h
      cases hp : treeRoot Q₀ g ε δ Q.parent with
      | none => simp only [hp] at h; cases h
      | some R =>
        simp only [hp] at h
        by_cases hang : angleOK g ε R Q
        · simp only [hang, ↓reduceIte] at h; cases h
        · simp only [hang, ↓reduceIte] at h; cases h
  · have hQeq : Q = Q₀ :=
      DyadicCube.eq_of_level_eq_of_inter_nonempty (le_antisymm hal.1 (not_lt.mp hlt))
        ⟨Q.center, Q.center_mem_toSet, hal.2.1 Q.center_mem_toSet⟩
    subst hQeq
    rw [treeRoot_self]
    by_cases hb : badApprox g ε Q
    · simp only [hb, true_or, ↓reduceIte]
    · simp only [hb, hnc, or_self, ↓reduceIte, iff_false]
      intro h; cases h

/-- Every alive cube $Q \subseteq Q_0$ has `localDepth Q₀ g ε δ Q u ≥ 1` for every $u \in Q$. -/
theorem one_le_localDepth {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ W) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ W.toSet) :
    (1 : ℕ∞) ≤ localDepth Q₀ g ε δ W u := by
  have hterm0 : (isTransition Q₀ g ε δ W) → (1 : ℕ∞) ≤ transCount Q₀ g ε δ W u := fun htr ↦ by
    let f : ℕ → ℕ∞ := fun d ↦ by classical
      exact if isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - d) u) then (1 : ℕ∞) else 0
    have h0 : f 0 ≤ ∑' d : ℕ, f d := by
      rw [tsum_eq_iSup_sum]
      exact le_trans (by simp) (le_iSup (fun s : Finset ℕ ↦ ∑ d ∈ s, f d) {0})
    have hcube0 : DyadicCube.cubeAt (W.level - (0 : ℕ)) u = W :=
      (DyadicCube.eq_cubeAt_of_mem (by simp) hu).symm
    have hf0 : f 0 = 1 := by
      simp only [f, hcube0, htr, ↓reduceIte]
    have htc : transCount Q₀ g ε δ W u = ∑' d : ℕ, f d := by
      unfold transCount
      refine tsum_congr fun d ↦ ?_
      by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - d) u) <;>
        simp only [f, h, ↓reduceIte]
    rw [htc, ← hf0]; exact h0
  by_cases hb : badApprox g ε W
  · exact (hterm0 ⟨hal, Or.inl hb⟩).trans le_self_add
  · by_cases hself : treeRoot Q₀ g ε δ W = some W
    · exact (hterm0 ⟨hal, Or.inr hself⟩).trans le_self_add
    · unfold localDepth
      simp only [hb, not_false_eq_true, ne_eq, hself, and_self, ↓reduceIte]
      exact le_add_self

/-- At the top cube $Q_0$, `localDepth` coincides with `transCount`. -/
theorem localDepth_top_eq_transCount {Q₀ : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hal : isAlive Q₀ g ε δ Q₀) (u : EuclideanSpace ℝ (Fin n)) :
    localDepth Q₀ g ε δ Q₀ u = transCount Q₀ g ε δ Q₀ u := by
  have hnc : ¬ isCollapsed g ε δ Q₀ := hal.2.2 0 (Nat.zero_le _)
  unfold localDepth
  by_cases hb : badApprox g ε Q₀
  · simp only [hb, not_true_eq_false, false_and, ↓reduceIte, add_zero]
  · have hrt : treeRoot Q₀ g ε δ Q₀ = some Q₀ := by
      rw [treeRoot_self]; simp only [hb, hnc, or_self, ↓reduceIte]
    simp only [hrt, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]

/-- Monotonicity of `transCount` under subcube inclusion. -/
theorem transCount_subcube_le {Q₀ W S : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hlev : S.level ≤ W.level) {u : EuclideanSpace ℝ (Fin n)} (_huS : u ∈ S.toSet) :
    transCount Q₀ g ε δ S u ≤ transCount Q₀ g ε δ W u := by
  let k : ℕ := (W.level - S.level).toNat
  let f : ℕ → ℕ∞ := fun m ↦ by classical
    exact if isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - (m : ℤ)) u) then (1 : ℕ∞) else 0
  have hshift : transCount Q₀ g ε δ S u = ∑' d : ℕ, f (k + d) := by
    unfold transCount
    refine tsum_congr fun d ↦ ?_
    have hlv : S.level - (d : ℤ) = W.level - ((k + d : ℕ) : ℤ) := by push_cast; omega
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - ((k + d : ℕ) : ℤ)) u) <;>
      simp only [f, hlv, h, ↓reduceIte]
  have hW : transCount Q₀ g ε δ W u = ∑' m : ℕ, f m := by
    unfold transCount
    refine tsum_congr fun m ↦ ?_
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - (m : ℤ)) u) <;>
      simp only [f, h, ↓reduceIte]
  rw [hshift, hW, tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  refine le_trans ?_ (le_iSup (fun t : Finset ℕ ↦ ∑ m ∈ t, f m) (s.image (k + ·)))
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]

/-- Strict increase of `transCount` across an intermediate transition cube. -/
theorem transCount_add_one_le_of_transition_between {Q₀ W M S : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hSM : S.level < M.level) (hMW : M.level ≤ W.level)
    {u : EuclideanSpace ℝ (Fin n)} (_huS : u ∈ S.toSet) (huM : u ∈ M.toSet)
    (hMtr : isTransition Q₀ g ε δ M) :
    transCount Q₀ g ε δ S u + 1 ≤ transCount Q₀ g ε δ W u := by
  let k : ℕ := (W.level - S.level).toNat
  let m₀ : ℕ := (W.level - M.level).toNat
  have hm₀_lt : m₀ < k := by omega
  let f : ℕ → ℕ∞ := fun m ↦ by classical
    exact if isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - (m : ℤ)) u) then (1 : ℕ∞) else 0
  have hfm₀ : f m₀ = 1 := by
    have hcube : DyadicCube.cubeAt (W.level - (m₀ : ℤ)) u = M :=
      (DyadicCube.eq_cubeAt_of_mem (by omega) huM).symm
    simp only [f, hcube, hMtr, ↓reduceIte]
  have hshift : transCount Q₀ g ε δ S u = ∑' d : ℕ, f (k + d) := by
    unfold transCount
    refine tsum_congr fun d ↦ ?_
    have hlv : S.level - (d : ℤ) = W.level - ((k + d : ℕ) : ℤ) := by push_cast; omega
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - ((k + d : ℕ) : ℤ)) u) <;>
      simp only [f, hlv, h, ↓reduceIte]
  have hW : transCount Q₀ g ε δ W u = ∑' m : ℕ, f m := by
    unfold transCount
    refine tsum_congr fun m ↦ ?_
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (W.level - (m : ℤ)) u) <;>
      simp only [f, h, ↓reduceIte]
  rw [hshift, hW, ← hfm₀, add_comm]
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENat.add_iSup]
  refine iSup_le fun s ↦ ?_
  let s' : Finset ℕ := insert m₀ (s.image (k + ·))
  refine le_trans ?_ (le_iSup (fun t : Finset ℕ ↦ ∑ m ∈ t, f m) s')
  have hm₀_nmem : m₀ ∉ s.image (k + ·) := fun h ↦ by
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h; omega
  rw [Finset.sum_insert hm₀_nmem, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]

/-- Strict drop of `localDepth` from a bad alive cube $W$ to any alive child
$C \in W.\mathrm{children}$. -/
theorem localDepth_add_one_le_of_bad_child {Q₀ W C : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (hbadW : badApprox g ε W)
    (hCmem : C ∈ W.children) (halC : isAlive Q₀ g ε δ C)
    {u : EuclideanSpace ℝ (Fin n)} (huC : u ∈ C.toSet) :
    localDepth Q₀ g ε δ C u + 1 ≤ localDepth Q₀ g ε δ W u := by
  have hCpar : C.parent = W := (DyadicCube.mem_children_iff).mp hCmem
  have hClt : C.level < W.level := by rw [← hCpar, DyadicCube.parent_level]; omega
  have huW : u ∈ W.toSet := hCpar ▸ C.subset_parent huC
  have htrW : isTransition Q₀ g ε δ W := ⟨halW, Or.inl hbadW⟩
  have htc := transCount_add_one_le_of_transition_between hClt le_rfl huC huW htrW
  have hC_eq : localDepth Q₀ g ε δ C u = transCount Q₀ g ε δ C u := by
    rw [localDepth_def]
    by_cases hbC : badApprox g ε C
    · simp only [hbC, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    · have hC_lt_Q₀ : C.level < Q₀.level := lt_of_lt_of_le hClt halW.1
      have hp_none : treeRoot Q₀ g ε δ C.parent = none :=
        hCpar.symm ▸ (treeRoot_eq_none_iff halW).mpr hbadW
      have hncC : ¬ isCollapsed g ε δ C := halC.2.2 0 (Nat.zero_le _)
      have hC_self : treeRoot Q₀ g ε δ C = some C := by
        rw [treeRoot_of_lt hC_lt_Q₀]; simp only [hbC, hncC, or_self, ↓reduceIte, hp_none]
      simp only [hC_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
  have hW_eq : localDepth Q₀ g ε δ W u = transCount Q₀ g ε δ W u := by
    rw [localDepth_def]
    simp only [hbadW, not_true_eq_false, false_and, ↓reduceIte, add_zero]
  rw [hC_eq, hW_eq]
  exact htc

/-- Frobenius lower bound at an angle-stopping cube: if `ε ≤ δ / (40 * √n)`, then every
angle-stop $S$ of $R$ satisfies `frobDistSq (avgGradVec g S) (avgGradVec g R) ≥ (δ / 10) ^ 2`. -/
theorem frobDistSq_ge_of_isAngleStop (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (40 * Real.sqrt n))
    {Q₀ R S : DyadicCube n} (hR : isTreeRoot Q₀ g ε δ R) (hS : isAngleStop Q₀ g ε δ R S) :
    (δ / 10) ^ 2 ≤ frobDistSq (avgGradVec g S) (avgGradVec g R) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hR_good : ¬ badApprox g ε R := (treeRoot_eq_some_spec hR.1 hR.2).1
  have hS_good : ¬ badApprox g ε S := hS.2.2.1
  have hS_nc : ¬ isCollapsed g ε δ S := hS.1.2.2 0 (Nat.zero_le _)
  have hnot_ang : ¬ angleOK g ε R S := hS.2.2.2.2
  unfold angleOK at hnot_ang; push Not at hnot_ang
  obtain ⟨v, hv_gt⟩ := hnot_ang
  have hv0 : v ≠ 0 := fun h0 ↦ by
    subst h0; simp only [map_zero, PiLp.zero_apply, abs_zero] at hv_gt
    have : ‖(0 : EuclideanSpace ℝ (Fin (n + 1))).initCoords‖ = 0 := by
      rw [norm_eq_zero]; ext i; rfl
    rw [this, mul_zero] at hv_gt; exact lt_irrefl 0 hv_gt
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  let y : EuclideanSpace ℝ (Fin (n + 1)) := hyperplaneRot g ε R (chosenAffineLin g ε S u)
  have hy_gt : (1 / 4 : ℝ) * ‖y.initCoords‖ < |y (Fin.last n)| := by
    have h1 : y = ‖v‖⁻¹ • hyperplaneRot g ε R (chosenAffineLin g ε S v) := by
      simp [y, u, map_smul]
    rw [h1, EuclideanSpace.initCoords_smul, norm_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)]
    have hmul := mul_lt_mul_of_pos_left hv_gt (inv_pos.mpr hvn)
    linarith
  have hy_norm : δ ≤ ‖y‖ := by
    rw [show ‖y‖ = ‖chosenAffineLin g ε S u‖ from (hyperplaneRot g ε R).norm_map _]
    simpa [hu1] using mul_norm_le_chosenAffineLin hS_good hS_nc u
  have hy_last : δ / 5 < |y (Fin.last n)| := by
    have hpyth : ‖y‖ ^ 2 = ‖y.initCoords‖ ^ 2 + (y (Fin.last n)) ^ 2 := by
      conv_lhs => rw [← EuclideanSpace.snocCoords_initCoords_last y]
      exact EuclideanSpace.norm_sq_snocCoords y.initCoords (y (Fin.last n))
    have h1 : ‖y.initCoords‖ < 4 * |y (Fin.last n)| := by linarith
    have h2 : ‖y.initCoords‖ ^ 2 < 16 * (y (Fin.last n)) ^ 2 := by
      have hsq := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      rw [mul_pow, sq_abs] at hsq; linarith
    have h3 : δ ^ 2 < 25 * (y (Fin.last n)) ^ 2 := by
      have h4 : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ0.le hy_norm 2
      nlinarith [sq_nonneg (y (Fin.last n))]
    have h5 : (δ / 5) ^ 2 < |y (Fin.last n)| ^ 2 := by rw [sq_abs]; linarith
    exact (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp h5
  have hTdiff : δ / 5 ≤ ‖chosenAffineLin g ε S u - chosenAffineLin g ε R u‖ := by
    have hrot_eq : ‖chosenAffineLin g ε S u - chosenAffineLin g ε R u‖ =
        ‖y - hyperplaneRot g ε R (chosenAffineLin g ε R u)‖ := by
      rw [← map_sub, (hyperplaneRot g ε R).norm_map]
    rw [hrot_eq]
    have hlast := PiLp.norm_apply_le
      (y - hyperplaneRot g ε R (chosenAffineLin g ε R u)) (Fin.last n)
    rw [PiLp.sub_apply, hyperplaneRot_chosenAffineLin_last, sub_zero, Real.norm_eq_abs] at hlast
    exact hy_last.le.trans hlast
  let aS : Fin n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ chosenAffineLin g ε S (EuclideanSpace.single i 1)
  let aR : Fin n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ chosenAffineLin g ε R (EuclideanSpace.single i 1)
  have hfrob_T : δ / 5 ≤ Real.sqrt (frobDistSq aS aR) := by
    have hexpand : chosenAffineLin g ε S u - chosenAffineLin g ε R u =
        ∑ i : Fin n, u i • (aS i - aR i) := by
      have hu_sum : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hu_sum, _root_.map_sum, _root_.map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_sub]
    have hcs : ‖∑ i : Fin n, u i • (aS i - aR i)‖ ≤
        Real.sqrt (∑ i : Fin n, u i ^ 2) * Real.sqrt (frobDistSq aS aR) := by
      have h1 : ‖∑ i : Fin n, u i • (aS i - aR i)‖ ≤ ∑ i : Fin n, |u i| * ‖aS i - aR i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |u i|)
        (fun i ↦ ‖aS i - aR i‖)
      simpa [sq_abs, frobDistSq_def] using h1.trans h2
    have hu_sq : Real.sqrt (∑ i : Fin n, u i ^ 2) = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hu1, one_pow, Real.sqrt_one]
    rw [hexpand] at hTdiff
    rw [hu_sq, one_mul] at hcs
    exact hTdiff.trans hcs
  have htri : ∀ p q r : Fin n → EuclideanSpace ℝ (Fin (n + 1)),
      Real.sqrt (frobDistSq p r) ≤ Real.sqrt (frobDistSq p q) + Real.sqrt (frobDistSq q r) :=
    fun p q r ↦ by
      have hsq : frobDistSq p r ≤
          (Real.sqrt (frobDistSq p q) + Real.sqrt (frobDistSq q r)) ^ 2 := by
        have h1 : frobDistSq p r ≤ ∑ i : Fin n, (‖p i - q i‖ + ‖q i - r i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
            simpa using norm_sub_le_norm_sub_add_norm_sub (p i) (q i) (r i)) 2
        have h2 : ∑ i : Fin n, (‖p i - q i‖ + ‖q i - r i‖) ^ 2 =
            frobDistSq p q + 2 * (∑ i : Fin n, ‖p i - q i‖ * ‖q i - r i‖) + frobDistSq q r := by
          simp only [add_sq, Finset.sum_add_distrib, frobDistSq_def]
          have hmul : ∑ i : Fin n, 2 * ‖p i - q i‖ * ‖q i - r i‖ =
              2 * ∑ i : Fin n, ‖p i - q i‖ * ‖q i - r i‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i ↦ ‖p i - q i‖) (fun i ↦ ‖q i - r i‖)
        have hfnn1 : 0 ≤ frobDistSq p q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hfnn2 : 0 ≤ frobDistSq q r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [add_sq, Real.sq_sqrt hfnn1, Real.sq_sqrt hfnn2]
        rw [← frobDistSq_def, ← frobDistSq_def] at hcs
        linarith [h1, h2, hcs]
      exact (Real.sqrt_le_left (by positivity)).mpr hsq
  have hS_err : Real.sqrt (frobDistSq (avgGradVec g S) aS) ≤ 2 * Real.sqrt n * ε := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    calc frobDistSq (avgGradVec g S) aS
        ≤ ∑ _i : Fin n, (2 * ε) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_avgGradVec_sub_chosenAffineLin_le hn hg hS_good i) 2
      _ = (2 * Real.sqrt n * ε) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hR_err : Real.sqrt (frobDistSq aR (avgGradVec g R)) ≤ 2 * Real.sqrt n * ε := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    calc frobDistSq aR (avgGradVec g R)
        ≤ ∑ _i : Fin n, (2 * ε) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_sub_rev]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_avgGradVec_sub_chosenAffineLin_le hn hg hR_good i) 2
      _ = (2 * Real.sqrt n * ε) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have htri1 := htri aS (avgGradVec g S) aR
  have htri2 := htri (avgGradVec g S) (avgGradVec g R) aR
  have hsym1 : frobDistSq aS (avgGradVec g S) = frobDistSq (avgGradVec g S) aS :=
    Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  have hsym2 : frobDistSq (avgGradVec g R) aR = frobDistSq aR (avgGradVec g R) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  have h4ε : 4 * Real.sqrt n * ε ≤ δ / 10 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 40 * Real.sqrt n)).mp hεδ
    linarith
  have hge : δ / 10 ≤ Real.sqrt (frobDistSq (avgGradVec g S) (avgGradVec g R)) := by
    rw [hsym1] at htri1; rw [hsym2] at htri2; linarith
  have hsq := pow_le_pow_left₀ (by positivity) hge 2
  have hfnn : 0 ≤ frobDistSq (avgGradVec g S) (avgGradVec g R) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rwa [Real.sq_sqrt hfnn] at hsq

/-- Finite set of all dyadic subcubes of $Q$ of depth at most $D$. -/
def subcubesUpTo (Q : DyadicCube n) (D : ℕ) : Finset (DyadicCube n) :=
  (Finset.range (D + 1)).biUnion (Q.subcubesAtDepth)

/-- Membership characterization for `MeasureTheory.subcubesUpTo`. -/
theorem mem_subcubesUpTo_iff {Q S : DyadicCube n} {D : ℕ} :
    S ∈ subcubesUpTo Q D ↔
      S.level ≤ Q.level ∧ S.toSet ⊆ Q.toSet ∧ (Q.level - S.level).toNat ≤ D := by
  simp only [subcubesUpTo, Finset.mem_biUnion, Finset.mem_range,
    DyadicCube.mem_subcubesAtDepth_iff]
  constructor
  · rintro ⟨d, hd, hlev, hsub⟩
    exact ⟨by omega, hsub, by omega⟩
  · rintro ⟨hlev, hsub, hdep⟩
    exact ⟨(Q.level - S.level).toNat, Nat.lt_succ_of_le hdep, by omega, hsub⟩

private lemma sum_union_side_le (A B : Finset (DyadicCube n)) :
    ∑ Q ∈ A ∪ B, Q.side ^ n ≤ (∑ Q ∈ A, Q.side ^ n) + ∑ Q ∈ B, Q.side ^ n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) fun Q _ ↦ pow_nonneg Q.side_nonneg n]

private lemma sum_biUnion_side_le {ι : Type*} (s : Finset ι)
    (t : ι → Finset (DyadicCube n)) :
    ∑ Q ∈ s.biUnion t, Q.side ^ n ≤ ∑ i ∈ s, ∑ Q ∈ t i, Q.side ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    exact (sum_union_side_le _ _).trans (add_le_add le_rfl ih)

/-- Telescoping variance bound for all angle-stopping cubes up to depth $D$ inside $Q_0$:
$$(\delta / 10)^2 \sum_{S \in \mathrm{AllStops}_{\le D}} \ell(S)^n \le
  \mathrm{gradVariance}\,g\,Q_0.$$ -/
theorem sum_angleStops_le_gradVariance (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (40 * Real.sqrt n))
    (Q₀ : DyadicCube n) (D : ℕ) :
    let allStops : Finset (DyadicCube n) := by
      classical
      exact (subcubesUpTo Q₀ D).filter fun S ↦
        ∃ R, isTreeRoot Q₀ g ε δ R ∧ isAngleStop Q₀ g ε δ R S
    (δ / 10) ^ 2 * ∑ S ∈ allStops, S.side ^ n ≤ gradVariance g Q₀ := by
  intro allStops
  classical
  let stopsIn : DyadicCube n → Finset (DyadicCube n) := fun Q ↦
    allStops.filter fun S ↦
      S.level < Q.level ∧ S.toSet ⊆ Q.toSet ∧
        ∃ R, isTreeRoot Q₀ g ε δ R ∧ R.level ≤ Q.level ∧ R.toSet ⊆ Q.toSet ∧
          isAngleStop Q₀ g ε δ R S
  have hmain : ∀ m : ℕ, ∀ Q : DyadicCube n, Q ∈ subcubesUpTo Q₀ D →
      D - (Q₀.level - Q.level).toNat ≤ m → isAlive Q₀ g ε δ Q →
      (δ / 10) ^ 2 * ∑ S ∈ stopsIn Q, S.side ^ n ≤ gradVariance g Q := by
    intro m
    induction m with
    | zero =>
      intro Q hQ hrem _
      have hemp : stopsIn Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
        rcases Finset.mem_filter.mp hS with ⟨hSall, hSlt, _, _⟩
        have hSmem := mem_subcubesUpTo_iff.mp (Finset.mem_filter.mp hSall).1
        have hQmem := mem_subcubesUpTo_iff.mp hQ
        omega
      simp [hemp, gradVariance_nonneg]
    | succ m ih =>
      intro Q hQ hrem halQ
      have hQmem := mem_subcubesUpTo_iff.mp hQ
      by_cases htop : D ≤ (Q₀.level - Q.level).toNat
      · have hemp : stopsIn Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
          rcases Finset.mem_filter.mp hS with ⟨hSall, hSlt, _, _⟩
          have hSmem := mem_subcubesUpTo_iff.mp (Finset.mem_filter.mp hSall).1
          omega
        simp [hemp, gradVariance_nonneg]
      · by_cases hrootQ : treeRoot Q₀ g ε δ Q = some Q
        · let exitSet : Finset (DyadicCube n) :=
            (subcubesUpTo Q₀ D).filter (fun M ↦ by classical
              exact M.level < Q.level ∧ M.toSet ⊆ Q.toSet ∧ isAlive Q₀ g ε δ M ∧
                treeRoot Q₀ g ε δ M.parent = some Q ∧ treeRoot Q₀ g ε δ M ≠ some Q)
          have hexit_disj : (exitSet : Set (DyadicCube n)).PairwiseDisjoint DyadicCube.toSet := by
            intro M₁ h₁ M₂ h₂ hne
            rcases Finset.mem_filter.mp h₁ with ⟨_, h₁lt, _, h₁al, h₁par, h₁ne⟩
            rcases Finset.mem_filter.mp h₂ with ⟨_, h₂lt, _, h₂al, h₂par, h₂ne⟩
            by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
            have hcontra : ∀ A B : DyadicCube n, A.level < Q.level → B.level < Q.level →
                isAlive Q₀ g ε δ A → treeRoot Q₀ g ε δ A.parent = some Q →
                treeRoot Q₀ g ε δ B ≠ some Q → A.level < B.level →
                (A.toSet ∩ B.toSet).Nonempty → False :=
              fun A B hAlt hBlt hAal hApar hBne hAB hinter ↦ by
              have hAplev : A.parent.level ≤ B.level := by rw [DyadicCube.parent_level]; omega
              have hAp_sub : A.parent.toSet ⊆ B.toSet :=
                (DyadicCube.nesting_or_disjoint hAplev).resolve_right
                  (Set.not_disjoint_iff_nonempty_inter.mpr (by
                    obtain ⟨x, hxA, hxB⟩ := hinter
                    exact ⟨x, A.subset_parent hxA, hxB⟩))
              let d : ℕ := (B.level - A.parent.level).toNat
              have hanc : A.parent.ancestor d = B :=
                DyadicCube.eq_of_level_eq_of_inter_nonempty
                  (by rw [DyadicCube.ancestor_level]; omega)
                  ⟨A.center, A.parent.subset_ancestor d (A.subset_parent A.center_mem_toSet),
                    hAp_sub (A.subset_parent A.center_mem_toSet)⟩
              have hspec :=
                treeRoot_eq_some_spec (isAlive_parent hAal (lt_of_lt_of_le hAlt hQmem.1)) hApar
              have hdle : d ≤ (Q.level - A.parent.level).toNat := by omega
              exact hBne (hanc ▸ hspec.2.2.2.2.2 d hdle)
            rcases lt_trichotomy M₁.level M₂.level with hlt | heq | hgt
            · exact hcontra M₁ M₂ h₁lt h₂lt h₁al h₁par h₂ne hlt hnd
            · exact hne (DyadicCube.eq_of_level_eq_of_inter_nonempty heq hnd)
            · exact hcontra M₂ M₁ h₂lt h₁lt h₂al h₂par h₁ne hgt (Set.inter_comm _ _ ▸ hnd)
          let angSet : Finset (DyadicCube n) :=
            exitSet.filter (fun M ↦ by classical exact ¬ badApprox g ε M)
          have hang_spec : ∀ M ∈ angSet, isAngleStop Q₀ g ε δ Q M := fun M hM ↦ by
            rcases Finset.mem_filter.mp hM with ⟨hMex, hgoodM⟩
            rcases Finset.mem_filter.mp hMex with ⟨_, hMlt, _, hMal, hMpar, hMne⟩
            refine ⟨hMal, lt_of_lt_of_le hMlt hQmem.1, hgoodM, hMpar, fun hang ↦ ?_⟩
            have hncM : ¬ isCollapsed g ε δ M := hMal.2.2 0 (Nat.zero_le _)
            have hMeq : treeRoot Q₀ g ε δ M = some Q := by
              rw [treeRoot_of_lt (lt_of_lt_of_le hMlt hQmem.1)]
              simp only [hgoodM, hncM, or_self, ↓reduceIte, hMpar, hang]
            exact hMne hMeq
          have hsub_union : stopsIn Q ⊆ angSet ∪ exitSet.biUnion stopsIn := fun S hS ↦ by
            rcases Finset.mem_filter.mp hS with ⟨hSall, hSlt, hSsub, R, hRroot, hRlev, hRsub, hSang⟩
            have hSmem := mem_subcubesUpTo_iff.mp (Finset.mem_filter.mp hSall).1
            by_cases hRQ : R = Q
            · subst hRQ
              refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hSall).1, hSlt, hSsub, hSang.1, hSang.2.2.2.1, ?_⟩,
                hSang.2.2.1⟩)
              intro hSq
              exact hSang.2.2.2.2 (treeRoot_eq_some_spec hSang.1 hSq).2.2.2.2.1
            · have hRlt : R.level < Q.level := by
                rcases eq_or_lt_of_le hRlev with heq | hlt
                · exfalso
                  exact hRQ (DyadicCube.eq_of_level_eq_of_inter_nonempty heq
                    ⟨R.center, R.center_mem_toSet, hRsub R.center_mem_toSet⟩)
                · exact hlt
              have hex_exit : ∃ d : ℕ, d ≤ (Q.level - R.level).toNat ∧
                  treeRoot Q₀ g ε δ (R.ancestor d) = some Q :=
                ⟨(Q.level - R.level).toNat, le_rfl, by
                  have hanc : R.ancestor (Q.level - R.level).toNat = Q :=
                    DyadicCube.eq_of_level_eq_of_inter_nonempty
                      (by rw [DyadicCube.ancestor_level]; omega)
                      ⟨R.center, R.subset_ancestor _ R.center_mem_toSet, hRsub R.center_mem_toSet⟩
                  rw [hanc, hrootQ]⟩
              classical
              let d₀ : ℕ := Nat.find hex_exit
              have hd₀_spec := Nat.find_spec hex_exit
              have hd₀_pos : 0 < d₀ := by
                by_contra h0; push Not at h0
                have h0' : d₀ = 0 := Nat.eq_zero_of_le_zero h0
                have hRq : treeRoot Q₀ g ε δ R = some Q := by
                  have h2 : treeRoot Q₀ g ε δ (R.ancestor d₀) = some Q := hd₀_spec.2
                  rw [h0'] at h2; exact h2
                rw [hRroot.2, Option.some.injEq] at hRq
                exact hRQ hRq
              let M := R.ancestor (d₀ - 1)
              have hMpar : M.parent = R.ancestor d₀ := by
                have hd_eq : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel hd₀_pos).symm
                conv_rhs => rw [hd_eq]
                rfl
              have hM_ne : treeRoot Q₀ g ε δ M ≠ some Q := fun hMq ↦
                Nat.find_min hex_exit (Nat.sub_lt hd₀_pos zero_lt_one)
                  ⟨(Nat.sub_le d₀ 1).trans hd₀_spec.1, hMq⟩
              have hM_lt : M.level < Q.level := by
                have h1 : M.level ≤ Q.level := by
                  simp only [M, DyadicCube.ancestor_level]; omega
                rcases eq_or_lt_of_le h1 with heq | hlt
                · exfalso
                  have hMeqQ : M = Q := DyadicCube.eq_of_level_eq_of_inter_nonempty heq
                    ⟨R.center, R.subset_ancestor _ R.center_mem_toSet, hRsub R.center_mem_toSet⟩
                  exact hM_ne (hMeqQ ▸ hrootQ)
                · exact hlt
              have hM_sub : M.toSet ⊆ Q.toSet :=
                (DyadicCube.nesting_or_disjoint hM_lt.le).resolve_right
                  (Set.not_disjoint_iff_nonempty_inter.mpr
                    ⟨R.center, R.subset_ancestor _ R.center_mem_toSet, hRsub R.center_mem_toSet⟩)
              have hM_al : isAlive Q₀ g ε δ M :=
                isAlive_ancestor hRroot.1 (by have := hQmem.1; omega)
              have hM_in : M ∈ exitSet := Finset.mem_filter.mpr
                ⟨mem_subcubesUpTo_iff.mpr ⟨hM_al.1, hM_al.2.1, by
                  have hRmem := mem_subcubesUpTo_iff.mp (Finset.mem_filter.mp hSall).1
                  have hSR : S.level < R.level := by
                    have hp := (treeRoot_eq_some_spec (isAlive_parent hSang.1 hSang.2.1)
                      hSang.2.2.2.1).2.2.1
                    rw [DyadicCube.parent_level] at hp; omega
                  simp only [M, DyadicCube.ancestor_level]; omega⟩,
                  hM_lt, hM_sub, hM_al, hMpar.symm ▸ hd₀_spec.2, hM_ne⟩
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M, hM_in, ?_⟩)
              have hS_sub_R : S.toSet ⊆ R.toSet :=
                S.subset_parent.trans (treeRoot_eq_some_spec
                  (isAlive_parent hSang.1 hSang.2.1) hSang.2.2.2.1).2.2.2.1
              have hSR : S.level < R.level := by
                have hp := (treeRoot_eq_some_spec (isAlive_parent hSang.1 hSang.2.1)
                  hSang.2.2.2.1).2.2.1
                rw [DyadicCube.parent_level] at hp; omega
              have hRM_lev : R.level ≤ M.level := by simp [M]
              exact Finset.mem_filter.mpr ⟨hSall, lt_of_lt_of_le hSR hRM_lev,
                hS_sub_R.trans (R.subset_ancestor _), R, hRroot, hRM_lev, R.subset_ancestor _,
                hSang⟩
          have hsum_le : ∑ S ∈ stopsIn Q, S.side ^ n ≤
              (∑ M ∈ angSet, M.side ^ n) + ∑ M ∈ exitSet, ∑ S ∈ stopsIn M, S.side ^ n := by
            calc ∑ S ∈ stopsIn Q, S.side ^ n
                ≤ ∑ S ∈ angSet ∪ exitSet.biUnion stopsIn, S.side ^ n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun Q' _ _ ↦
                    pow_nonneg Q'.side_nonneg n
              _ ≤ (∑ M ∈ angSet, M.side ^ n) + ∑ S ∈ exitSet.biUnion stopsIn, S.side ^ n :=
                  sum_union_side_le _ _
              _ ≤ (∑ M ∈ angSet, M.side ^ n) + ∑ M ∈ exitSet, ∑ S ∈ stopsIn M, S.side ^ n :=
                  add_le_add le_rfl (sum_biUnion_side_le _ _)
          have hpyth := sum_gradVariance_add_frobDistSq_le hg
            (Q := Q) (𝓢 := exitSet) (fun M hM ↦ (Finset.mem_filter.mp hM).2.2.1) hexit_disj
          have hIH_M : ∀ M ∈ exitSet,
              (δ / 10) ^ 2 * ∑ S ∈ stopsIn M, S.side ^ n ≤ gradVariance g M := fun M hM ↦ by
            rcases Finset.mem_filter.mp hM with ⟨hMup, hMlt, _, hMal, _, _⟩
            exact ih M hMup (by omega) hMal
          have hang_frob : (δ / 10) ^ 2 * ∑ M ∈ angSet, M.side ^ n ≤
              ∑ M ∈ exitSet, M.side ^ n * frobDistSq (avgGradVec g M) (avgGradVec g Q) := by
            rw [Finset.mul_sum]
            calc ∑ M ∈ angSet, (δ / 10) ^ 2 * M.side ^ n
                ≤ ∑ M ∈ angSet, M.side ^ n * frobDistSq (avgGradVec g M) (avgGradVec g Q) :=
                  Finset.sum_le_sum fun M hM ↦ by
                    rw [mul_comm]
                    exact mul_le_mul_of_nonneg_left
                      (frobDistSq_ge_of_isAngleStop hn hg hδ0 hε0 hεδ ⟨halQ, hrootQ⟩
                        (hang_spec M hM)) (pow_nonneg M.side_nonneg n)
              _ ≤ ∑ M ∈ exitSet, M.side ^ n * frobDistSq (avgGradVec g M) (avgGradVec g Q) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun M _ _ ↦ mul_nonneg (pow_nonneg M.side_nonneg n)
                      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          calc (δ / 10) ^ 2 * ∑ S ∈ stopsIn Q, S.side ^ n
              ≤ (δ / 10) ^ 2 * ∑ M ∈ angSet, M.side ^ n +
                  ∑ M ∈ exitSet, (δ / 10) ^ 2 * ∑ S ∈ stopsIn M, S.side ^ n := by
                rw [← Finset.mul_sum, ← mul_add]
                exact mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
            _ ≤ (∑ M ∈ exitSet, M.side ^ n * frobDistSq (avgGradVec g M) (avgGradVec g Q)) +
                  ∑ M ∈ exitSet, gradVariance g M :=
                add_le_add hang_frob (Finset.sum_le_sum hIH_M)
            _ = ∑ M ∈ exitSet, (gradVariance g M +
                  M.side ^ n * frobDistSq (avgGradVec g M) (avgGradVec g Q)) := by
                rw [add_comm, ← Finset.sum_add_distrib]
            _ ≤ gradVariance g Q := hpyth
        · let aliveKids : Finset (DyadicCube n) :=
            Q.children.filter (fun C ↦ by classical exact isAlive Q₀ g ε δ C)
          have hsub_kids : stopsIn Q ⊆ aliveKids.biUnion stopsIn := fun S hS ↦ by
            rcases Finset.mem_filter.mp hS with ⟨hSall, hSlt, hSsub, R, hRroot, hRlev, hRsub, hSang⟩
            have hRQ : R ≠ Q := fun h ↦ hrootQ (h ▸ hRroot.2)
            have hRlt : R.level < Q.level := by
              rcases eq_or_lt_of_le hRlev with heq | hlt
              · exact (hRQ (DyadicCube.eq_of_level_eq_of_inter_nonempty heq
                  ⟨R.center, R.center_mem_toSet, hRsub R.center_mem_toSet⟩)).elim
              · exact hlt
            obtain ⟨C, hCmem, hRC⟩ : ∃ C ∈ Q.children, R.center ∈ C.toSet := by
              have hmemQ : R.center ∈ Q.toSet := hRsub R.center_mem_toSet
              rw [Q.toSet_eq_biUnion_children] at hmemQ
              obtain ⟨C, hCmem, hRC⟩ := Set.mem_iUnion₂.mp hmemQ
              exact ⟨C, hCmem, hRC⟩
            have hCpar : C.parent = Q := (DyadicCube.mem_children_iff).mp hCmem
            have hClev : C.level = Q.level - 1 := by rw [← hCpar, DyadicCube.parent_level]; omega
            have hRC_lev : R.level ≤ C.level := by omega
            have hRC_sub : R.toSet ⊆ C.toSet :=
              DyadicCube.subset_of_level_le_of_mem hRC_lev R.center_mem_toSet hRC
            have hSR_lev : S.level < R.level := by
              have hp := (treeRoot_eq_some_spec (isAlive_parent hSang.1 hSang.2.1)
                hSang.2.2.2.1).2.2.1
              rw [DyadicCube.parent_level] at hp; omega
            have hS_sub_R : S.toSet ⊆ R.toSet :=
              S.subset_parent.trans (treeRoot_eq_some_spec
                (isAlive_parent hSang.1 hSang.2.1) hSang.2.2.2.1).2.2.2.1
            have hCal : isAlive Q₀ g ε δ C := by
              let d : ℕ := (C.level - R.level).toNat
              have hanc : R.ancestor d = C :=
                DyadicCube.eq_of_level_eq_of_inter_nonempty
                  (by rw [DyadicCube.ancestor_level]; omega)
                  ⟨R.center, R.subset_ancestor d R.center_mem_toSet, hRC⟩
              exact hanc ▸ isAlive_ancestor hRroot.1 (by have := hQmem.1; omega)
            refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCmem, hCal⟩,
              Finset.mem_filter.mpr ⟨hSall, lt_of_lt_of_le hSR_lev hRC_lev,
                hS_sub_R.trans hRC_sub, R, hRroot, hRC_lev, hRC_sub, hSang⟩⟩
          have hpyth := sum_gradVariance_add_frobDistSq_le hg (Q := Q) (𝓢 := aliveKids)
            (fun C hC ↦ (DyadicCube.mem_children_iff.mp (Finset.mem_filter.mp hC).1) ▸
              C.subset_parent)
            (Q.pairwiseDisjoint_children.subset (Finset.filter_subset _ _))
          calc (δ / 10) ^ 2 * ∑ S ∈ stopsIn Q, S.side ^ n
              ≤ (δ / 10) ^ 2 * ∑ C ∈ aliveKids, ∑ S ∈ stopsIn C, S.side ^ n := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_kids fun Q' _ _ ↦
                  pow_nonneg Q'.side_nonneg n).trans (sum_biUnion_side_le _ _)
            _ = ∑ C ∈ aliveKids, (δ / 10) ^ 2 * ∑ S ∈ stopsIn C, S.side ^ n := Finset.mul_sum _ _ _
            _ ≤ ∑ C ∈ aliveKids, gradVariance g C := Finset.sum_le_sum fun C hC ↦ by
                rcases Finset.mem_filter.mp hC with ⟨hCmem, hCal⟩
                have hCpar : C.parent = Q := (DyadicCube.mem_children_iff).mp hCmem
                have hClev : C.level = Q.level - 1 := by
                  rw [← hCpar, DyadicCube.parent_level]; omega
                exact ih C (mem_subcubesUpTo_iff.mpr ⟨hCal.1, hCal.2.1, by omega⟩) (by omega) hCal
            _ ≤ ∑ C ∈ aliveKids, (gradVariance g C +
                  C.side ^ n * frobDistSq (avgGradVec g C) (avgGradVec g Q)) :=
                Finset.sum_le_sum fun C _ ↦ le_add_of_nonneg_right
                  (mul_nonneg (pow_nonneg C.side_nonneg n)
                    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            _ ≤ gradVariance g Q := hpyth
  by_cases hal0 : isAlive Q₀ g ε δ Q₀
  · have heq : allStops = stopsIn Q₀ := by
      ext S
      simp only [stopsIn, Finset.mem_filter]
      refine ⟨fun hS ↦ ⟨hS, ?_⟩, fun h ↦ h.1⟩
      rcases Finset.mem_filter.mp hS with ⟨hSup, R, hRroot, hSang⟩
      have hSmem := mem_subcubesUpTo_iff.mp hSup
      exact ⟨hSang.2.1, hSmem.2.1, R, hRroot, hRroot.1.1, hRroot.1.2.1, hSang⟩
    rw [heq]
    exact hmain D Q₀ (mem_subcubesUpTo_iff.mpr ⟨le_rfl, Subset.rfl, by simp⟩) (by simp) hal0
  · have hemp : allStops = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨_, _, _, hSang⟩
      have hanc : S.ancestor (Q₀.level - S.level).toNat = Q₀ :=
        DyadicCube.eq_of_level_eq_of_inter_nonempty
          (by rw [DyadicCube.ancestor_level]; have := hSang.1.1; omega)
          ⟨S.center, S.subset_ancestor _ S.center_mem_toSet, hSang.1.2.1 S.center_mem_toSet⟩
      have h1 := isAlive_ancestor hSang.1 le_rfl
      rw [hanc] at h1
      exact hal0 h1
    simp [hemp, gradVariance_nonneg]

/-- Full Carleson packing theorem for corona transition cubes ($\mathcal{B}_1 \cup \mathcal{R}$):
for $n \ge 1$, $L \ge 0$, $\delta > 0$, and $0 < \varepsilon \le \delta / (40 \sqrt{n})$, there
exists $C_{\mathrm{pack}} = C_{\mathrm{pack}}(n, L, \delta, \varepsilon) > 0$ such that for
every $L$-Lipschitz map $g : \mathbb{R}^n \to \mathbb{R}^{n+1}$ and every $Q_0$,
$$\sum'_{Q \subseteq Q_0,\, Q \in \mathcal{B}_1 \cup \mathcal{R}} \ell(Q)^n \le
  C_{\mathrm{pack}} \cdot \ell(Q_0)^n.$$ -/
theorem corona_forest_packing_tsum (hn : 1 ≤ n) (L : ℝ≥0) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (40 * Real.sqrt n)) :
    ∃ C_pack : ℝ, 0 < C_pack ∧
      ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
        LipschitzWith L g →
        ∀ (Q₀ : DyadicCube n),
          ∑' (Q : {Q : DyadicCube n // isTransition Q₀ g ε δ Q}),
              ENNReal.ofReal (Q.1.side ^ n) ≤
            ENNReal.ofReal (C_pack * Q₀.side ^ n) := by
  obtain ⟨C_dor, hC_dor0, hC_dor⟩ := dorronsoro_bad_cube_packing n (n + 1) L hε0
  let C_pack : ℝ := 1 + 2 * C_dor + (100 * (n : ℝ) * (L : ℝ) ^ 2) / δ ^ 2
  refine ⟨C_pack, by positivity, fun g hg Q₀ ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let 𝓕 : Finset (DyadicCube n) := s.image Subtype.val
  have hsum_eq : ∑ Q ∈ s, ENNReal.ofReal (Q.1.side ^ n) =
      ENNReal.ofReal (∑ Q ∈ 𝓕, Q.side ^ n) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
      ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ pow_nonneg Q.1.side_nonneg n]
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  let D : ℕ := 𝓕.sup (fun Q ↦ (Q₀.level - Q.level).toNat)
  have h𝓕_sub : ∀ Q ∈ 𝓕, Q ∈ subcubesUpTo Q₀ D := fun Q hQ ↦ by
    obtain ⟨⟨Q, htr⟩, _, rfl⟩ := Finset.mem_image.mp hQ
    exact mem_subcubesUpTo_iff.mpr ⟨htr.1.1, htr.1.2.1,
      Finset.le_sup (f := fun Q : DyadicCube n ↦ (Q₀.level - Q.level).toNat) hQ⟩
  classical
  let B₁ : Finset (DyadicCube n) := (subcubesUpTo Q₀ D).filter fun Q ↦ badApprox g ε Q
  let R_top : Finset (DyadicCube n) := {Q₀}
  let R_kids : Finset (DyadicCube n) := B₁.biUnion DyadicCube.children
  let allStops : Finset (DyadicCube n) :=
    (subcubesUpTo Q₀ D).filter fun S ↦ ∃ R, isTreeRoot Q₀ g ε δ R ∧ isAngleStop Q₀ g ε δ R S
  have hcover : 𝓕 ⊆ B₁ ∪ (R_top ∪ (R_kids ∪ allStops)) := fun Q hQ ↦ by
    obtain ⟨⟨Q, htr⟩, _, rfl⟩ := Finset.mem_image.mp hQ
    have hQup := h𝓕_sub Q hQ
    rcases htr with ⟨halQ, hbadQ | hrootQ⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQup, hbadQ⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases hQ0 : Q = Q₀
      · exact Finset.mem_union_left _ (by simp [R_top, hQ0])
      · refine Finset.mem_union_right _ ?_
        have hlt : Q.level < Q₀.level := by
          rcases eq_or_lt_of_le halQ.1 with heq | hlt
          · exact (hQ0 (DyadicCube.eq_of_level_eq_of_inter_nonempty heq
              ⟨Q.center, Q.center_mem_toSet, halQ.2.1 Q.center_mem_toSet⟩)).elim
          · exact hlt
        have hpal := isAlive_parent halQ hlt
        have hPup : Q.parent ∈ subcubesUpTo Q₀ D := by
          have hQmem := mem_subcubesUpTo_iff.mp hQup
          refine mem_subcubesUpTo_iff.mpr ⟨hpal.1, hpal.2.1, ?_⟩
          rw [DyadicCube.parent_level]; omega
        by_cases hbadP : badApprox g ε Q.parent
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨Q.parent, Finset.mem_filter.mpr ⟨hPup, hbadP⟩, (DyadicCube.mem_children_iff).mpr rfl⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQup, ?_⟩)
          have hPne : treeRoot Q₀ g ε δ Q.parent ≠ none :=
            mt (treeRoot_eq_none_iff hpal).mp hbadP
          obtain ⟨R, hPR⟩ := Option.ne_none_iff_exists'.mp hPne
          have hRroot := (treeRoot_eq_some_spec hpal hPR).2.1
          have hgoodQ : ¬ badApprox g ε Q := (treeRoot_eq_some_spec halQ hrootQ).1
          have hncQ : ¬ isCollapsed g ε δ Q := halQ.2.2 0 (Nat.zero_le _)
          have hnot_ang : ¬ angleOK g ε R Q := fun hang ↦ by
            have hQeq : treeRoot Q₀ g ε δ Q = some R := by
              rw [treeRoot_of_lt hlt]
              simp only [hgoodQ, hncQ, or_self, ↓reduceIte, hPR, hang]
            rw [hrootQ, Option.some.injEq] at hQeq
            have hRlev : Q.parent.level ≤ R.level := (treeRoot_eq_some_spec hpal hPR).2.2.1
            rw [← hQeq, DyadicCube.parent_level] at hRlev; omega
          exact ⟨R, hRroot, halQ, hlt, hgoodQ, hPR, hnot_ang⟩
  have hB₁_le : ∑ Q ∈ B₁, Q.side ^ n ≤ C_dor * Q₀.side ^ n :=
    hC_dor g hg Q₀ B₁ fun Q hQ ↦ by
      rcases Finset.mem_filter.mp hQ with ⟨hQup, hbadQ⟩
      rcases mem_subcubesUpTo_iff.mp hQup with ⟨hlev, hsub, _⟩
      exact ⟨hlev, hsub, hbadQ⟩
  have hnn : ∀ Q : DyadicCube n, 0 ≤ Q.side ^ n := fun Q ↦ pow_nonneg Q.side_nonneg n
  have hkids_le : ∑ Q ∈ R_kids, Q.side ^ n ≤ ∑ P ∈ B₁, P.side ^ n := by
    refine (sum_biUnion_side_le B₁ DyadicCube.children).trans (Finset.sum_le_sum fun P _ ↦ ?_)
    have hkid_side : ∀ C ∈ P.children, C.side ^ n = (P.side / 2) ^ n := fun C hC ↦ by
      have hpar : C.parent = P := (DyadicCube.mem_children_iff).mp hC
      rw [← hpar, DyadicCube.parent_side]; ring
    rw [Finset.sum_congr rfl hkid_side, Finset.sum_const, P.card_children, nsmul_eq_mul, div_pow]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast; rw [mul_div_cancel₀ _ hpow]
  have hstops_le : ∑ S ∈ allStops, S.side ^ n ≤
      (100 * (n : ℝ) * (L : ℝ) ^ 2) / δ ^ 2 * Q₀.side ^ n := by
    have h1 := (sum_angleStops_le_gradVariance hn hg hδ0 hε0 hεδ Q₀ D).trans (gradVariance_le hg Q₀)
    have hpos : 0 < (δ / 10) ^ 2 := by positivity
    have h2 := (le_div_iff₀' hpos).mpr h1
    refine h2.trans_eq ?_; field_simp [hδ0.ne']; ring
  calc ∑ Q ∈ 𝓕, Q.side ^ n
      ≤ ∑ Q ∈ B₁ ∪ (R_top ∪ (R_kids ∪ allStops)), Q.side ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun Q _ _ ↦ hnn Q
    _ ≤ (∑ Q ∈ B₁, Q.side ^ n) + (∑ Q ∈ R_top, Q.side ^ n) +
          (∑ Q ∈ R_kids, Q.side ^ n) + (∑ S ∈ allStops, S.side ^ n) := by
        have h1 := sum_union_side_le B₁ (R_top ∪ (R_kids ∪ allStops))
        have h2 := sum_union_side_le R_top (R_kids ∪ allStops)
        have h3 := sum_union_side_le R_kids allStops
        linarith
    _ ≤ C_dor * Q₀.side ^ n + Q₀.side ^ n + C_dor * Q₀.side ^ n +
          (100 * (n : ℝ) * (L : ℝ) ^ 2) / δ ^ 2 * Q₀.side ^ n := by
        have htop : ∑ Q ∈ R_top, Q.side ^ n = Q₀.side ^ n := by simp [R_top]
        linarith
    _ = C_pack * Q₀.side ^ n := by simp only [C_pack]; ring

end CoronaForest

end MeasureTheory
