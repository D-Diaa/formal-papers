/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.RelativisticTwoSpecies

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Half-Space Kinetic Phase Boundaries, Perfect-Conductor Images, and Grazing Weights

This module develops general three-dimensional upper half-space electrodynamics, phase-space
boundary decompositions, characteristic exit-time hitting theory, and grazing kinetic weights for
relativistic kinetic boundary-value problems, proved under standard Lean axioms:

1. **Three-dimensional upper half-space geometry and horizontal-vertical splitting**:
   `upperHalfSpace3` $\Omega = \{x \in \mathbb{R}^3 : x_3 > 0\}$, `closedUpperHalfSpace3`,
   `boundaryPlane3` $\partial\Omega = \{x_3 = 0\}$, `outwardNormalHalfSpace3`
   $n = (0, 0, -1)^\top$, continuous horizontal projection `horizProj3`, boundary/slab lift
   `horizLift3`, and Pythagorean norm decomposition
   $\lVert x\rVert^2 = \lVert x_\parallel\rVert^2 + x_3^2$.
2. **Method-of-images linear isometries and perfect-conductor boundary electrodynamics**:
   `halfSpaceMirror3` $\mathcal{M}(x_1, x_2, x_3) = (x_1, x_2, -x_3)$, `tangentialFlip3`
   $\mathcal{R}(V_1, V_2, V_3) = (-V_1, -V_2, V_3)$, cross-product equivariance, the boundary
   curl-image cancellation identity $\hat{e}_3 \times \mathcal{R} J + \hat{e}_3 \times J = 0$,
   `IsPerfectConductorAt` / `IsPerfectConductorBoundary`, equivalence with $E \times n = 0 \land
   \langle B, n\rangle = 0$, vanishing of the normal Poynting flux $\langle B \times E, n\rangle =
   0$, and `imageCurrentExt`.
3. **Phase-space boundary sets and characteristic exit-time hitting theory**:
   `phaseBoundary3` $\gamma$, `incomingPhaseBoundary3` $\gamma_-$, `outgoingPhaseBoundary3`
   $\gamma_+$, `grazingPhaseBoundary3` $\gamma_0$, pairwise disjointness and trichotomy partition,
   `forwardExitTimeSet`, `backwardExitTimeSet`, `forwardExitTime`, `backwardExitTime`, positive
   interior exit times, exact boundary hitting $X(t - t_{\mathbf{b}}) \in \partial\Omega$ and
   incoming/grazing momentum $(X(t - t_{\mathbf{b}}), V(t - t_{\mathbf{b}})) \in \gamma_- \cup
   \gamma_0$ whenever `backwardExitTimeSet` is bounded above, and unconditional `BddAbove` plus
   explicit $t_{\mathbf{b}} + t_{\mathbf{f}}$ bounds under gravitational confinement.
4. **Grazing kinetic weights and Velocity-Lemma quotient differentiation**:
   `kineticGrazingWeightSq`, `kineticGrazingWeight` $\alpha$, `normalizedGrazingWeight`
   $\tilde{\alpha} = \sqrt{\alpha^2 / (1 + \alpha^2)}$, boundary identity
   $\alpha(0, v) = |(\hat{v}_m(v))_3|$, grazing vanishing, uniform bound $\tilde{\alpha} < 1$, and
   the normalized quotient derivative identity $\frac{d}{ds}\frac{u(s)}{1 + u(s)} =
   \frac{u'(s)}{(1 + u(s))^2}$.

## Main declarations

* `KineticTransport.upperHalfSpace3`, `KineticTransport.closedUpperHalfSpace3`,
  `KineticTransport.boundaryPlane3`, `KineticTransport.outwardNormalHalfSpace3`,
  `KineticTransport.horizProj3`, `KineticTransport.horizLift3`
* `KineticTransport.halfSpaceMirror3`, `KineticTransport.tangentialFlip3`,
  `KineticTransport.euclidCross3_e3Vec_tangentialFlip3_add_self`,
  `KineticTransport.IsPerfectConductorAt`, `KineticTransport.IsPerfectConductorBoundary`,
  `KineticTransport.isPerfectConductorAt_iff_cross_and_inner`,
  `KineticTransport.inner_poynting_outwardNormal_eq_zero`, `KineticTransport.imageCurrentExt`
* `KineticTransport.phaseBoundary3`, `KineticTransport.incomingPhaseBoundary3`,
  `KineticTransport.outgoingPhaseBoundary3`, `KineticTransport.grazingPhaseBoundary3`,
  `KineticTransport.forwardExitTimeSet`, `KineticTransport.backwardExitTimeSet`,
  `KineticTransport.forwardExitTime`, `KineticTransport.backwardExitTime`,
  `KineticTransport.backwardExitTime_pos_of_mem_upperHalfSpace3`,
  `KineticTransport.backwardExit_mem_boundaryPlane3`,
  `KineticTransport.backwardExit_mem_incoming_or_grazing`,
  `KineticTransport.bddAbove_exitTimeSets_and_sum_le`
* `KineticTransport.kineticGrazingWeightSq`, `KineticTransport.kineticGrazingWeight`,
  `KineticTransport.normalizedGrazingWeight`,
  `KineticTransport.hasDerivWithinAt_normalizedSq_of_hasDerivWithinAt`
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Three-Dimensional Upper Half-Space Geometry and Horizontal Splitting -/

section HalfSpaceGeometry

/-- Open three-dimensional upper half-space $\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 : x_3 > 0\}$. -/
def upperHalfSpace3 : Set Ed3 := {x | 0 < x 2}

/-- Definitional unfolding of `upperHalfSpace3`. -/
lemma upperHalfSpace3_def : upperHalfSpace3 = {x : Ed3 | 0 < x 2} := rfl

@[simp, grind =]
lemma mem_upperHalfSpace3_iff {x : Ed3} : x ∈ upperHalfSpace3 ↔ 0 < x 2 := Iff.rfl

/-- Closed three-dimensional upper half-space $\overline{\mathbb{R}^3_+} = \{x \in \mathbb{R}^3 :
x_3 \ge 0\}$. -/
def closedUpperHalfSpace3 : Set Ed3 := {x | 0 ≤ x 2}

/-- Definitional unfolding of `closedUpperHalfSpace3`. -/
lemma closedUpperHalfSpace3_def : closedUpperHalfSpace3 = {x : Ed3 | 0 ≤ x 2} := rfl

@[simp, grind =]
lemma mem_closedUpperHalfSpace3_iff {x : Ed3} : x ∈ closedUpperHalfSpace3 ↔ 0 ≤ x 2 := Iff.rfl

/-- Horizontal boundary plane $\partial\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 : x_3 = 0\}$. -/
def boundaryPlane3 : Set Ed3 := {x | x 2 = 0}

/-- Definitional unfolding of `boundaryPlane3`. -/
lemma boundaryPlane3_def : boundaryPlane3 = {x : Ed3 | x 2 = 0} := rfl

@[simp, grind =]
lemma mem_boundaryPlane3_iff {x : Ed3} : x ∈ boundaryPlane3 ↔ x 2 = 0 := Iff.rfl

/-- Openness of `upperHalfSpace3`. -/
theorem isOpen_upperHalfSpace3 : IsOpen upperHalfSpace3 :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

/-- Closedness of `closedUpperHalfSpace3`. -/
theorem isClosed_closedUpperHalfSpace3 : IsClosed closedUpperHalfSpace3 :=
  isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

/-- Closedness of `boundaryPlane3`. -/
theorem isClosed_boundaryPlane3 : IsClosed boundaryPlane3 :=
  isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const

/-- Outward unit normal $n = (0, 0, -1)^\top = -\hat{e}_3$ to $\mathbb{R}^3_+$ along $x_3 = 0$. -/
def outwardNormalHalfSpace3 : Ed3 := -e3Vec

/-- Definitional unfolding of `outwardNormalHalfSpace3`. -/
lemma outwardNormalHalfSpace3_def : outwardNormalHalfSpace3 = -e3Vec := rfl

@[simp, grind =]
lemma outwardNormalHalfSpace3_zero : outwardNormalHalfSpace3 0 = 0 := by
  simp [outwardNormalHalfSpace3_def]

@[simp, grind =]
lemma outwardNormalHalfSpace3_one : outwardNormalHalfSpace3 1 = 0 := by
  simp [outwardNormalHalfSpace3_def]

@[simp, grind =]
lemma outwardNormalHalfSpace3_two : outwardNormalHalfSpace3 2 = -1 := by
  simp [outwardNormalHalfSpace3_def]

@[simp]
lemma norm_outwardNormalHalfSpace3 : ‖outwardNormalHalfSpace3‖ = 1 := by
  simp [outwardNormalHalfSpace3_def]

@[simp, grind =]
lemma inner_outwardNormalHalfSpace3_right (u : Ed3) :
    inner ℝ u outwardNormalHalfSpace3 = -u 2 := by
  simp [outwardNormalHalfSpace3_def]

@[simp, grind =]
lemma inner_outwardNormalHalfSpace3_left (u : Ed3) :
    inner ℝ outwardNormalHalfSpace3 u = -u 2 := by
  simp [outwardNormalHalfSpace3_def]

/-- Continuous linear horizontal projection $x \mapsto x_\parallel = (x_1, x_2)$ on
$\mathbb{R}^3$. -/
def horizProj3 : Ed3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =]
lemma horizProj3_apply_zero (x : Ed3) : horizProj3 x 0 = x 0 := rfl

@[simp, grind =]
lemma horizProj3_apply_one (x : Ed3) : horizProj3 x 1 = x 1 := rfl

/-- Explicit Euclidean norm formula $\lVert x_\parallel\rVert = \sqrt{x_1^2 + x_2^2}$. -/
theorem norm_horizProj3_eq_sqrt (x : Ed3) :
    ‖horizProj3 x‖ = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (horizProj3 x)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pythagorean norm identity $\lVert x\rVert^2 = \lVert x_\parallel\rVert^2 + x_3^2$ on
$\mathbb{R}^3$. -/
theorem norm_sq_eq_horizProj3_sq_add_sq (x : Ed3) :
    ‖x‖ ^ 2 = ‖horizProj3 x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, horizProj3_apply_zero, horizProj3_apply_one]

/-- Contractive bound $\lVert x_\parallel\rVert \le \lVert x\rVert$. -/
theorem norm_horizProj3_le (x : Ed3) : ‖horizProj3 x‖ ≤ ‖x‖ := by
  have hsq : ‖horizProj3 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_horizProj3_sq_add_sq]
    linarith [sq_nonneg (x 2)]
  nlinarith [norm_nonneg (horizProj3 x), norm_nonneg x]

/-- Horizontal-vertical coordinate lift $(x_\parallel, x_3) \mapsto (x_{\parallel, 1},
x_{\parallel, 2}, x_3) \in \mathbb{R}^3$. -/
def horizLift3 (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) : Ed3 :=
  WithLp.toLp 2 ![x_par 0, x_par 1, x₃]

/-- Definitional unfolding of `horizLift3`. -/
lemma horizLift3_def (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    horizLift3 x_par x₃ = WithLp.toLp 2 ![x_par 0, x_par 1, x₃] := rfl

@[simp, grind =]
lemma horizLift3_zero (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    horizLift3 x_par x₃ 0 = x_par 0 := rfl

@[simp, grind =]
lemma horizLift3_one (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    horizLift3 x_par x₃ 1 = x_par 1 := rfl

@[simp, grind =]
lemma horizLift3_two (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    horizLift3 x_par x₃ 2 = x₃ := rfl

@[simp, grind =]
lemma horizProj3_horizLift3 (x_par : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    horizProj3 (horizLift3 x_par x₃) = x_par := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma horizLift3_horizProj3 (x : Ed3) :
    horizLift3 (horizProj3 x) (x 2) = x := by
  ext i; fin_cases i <;> rfl

/-- Zero-height horizontal lift lies on `boundaryPlane3`. -/
lemma horizLift3_zero_mem_boundaryPlane3 (x_par : EuclideanSpace ℝ (Fin 2)) :
    horizLift3 x_par 0 ∈ boundaryPlane3 := by
  simp

/-- Membership of `horizLift3 x_par x₃` in `upperHalfSpace3` reduces to `0 < x₃`. -/
@[grind =]
lemma horizLift3_mem_upperHalfSpace3_iff {x_par : EuclideanSpace ℝ (Fin 2)} {x₃ : ℝ} :
    horizLift3 x_par x₃ ∈ upperHalfSpace3 ↔ 0 < x₃ := Iff.rfl

end HalfSpaceGeometry

/-! ### 2. Method-of-Images Reflections and Perfect-Conductor Boundary Electrodynamics -/

section MethodOfImagesAndConductor

/-- Normal coordinate mirror $\mathcal{M}(x_1, x_2, x_3) = (x_1, x_2, -x_3)$ as a linear isometric
equivalence on $\mathbb{R}^3$. -/
def halfSpaceMirror3 : Ed3 ≃ₗᵢ[ℝ] Ed3 where
  toFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  invFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

@[simp, grind =]
lemma halfSpaceMirror3_zero (x : Ed3) : halfSpaceMirror3 x 0 = x 0 := rfl

@[simp, grind =]
lemma halfSpaceMirror3_one (x : Ed3) : halfSpaceMirror3 x 1 = x 1 := rfl

@[simp, grind =]
lemma halfSpaceMirror3_two (x : Ed3) : halfSpaceMirror3 x 2 = -x 2 := rfl

@[simp]
lemma halfSpaceMirror3_symm : halfSpaceMirror3.symm = halfSpaceMirror3 := rfl

@[simp, grind =]
lemma halfSpaceMirror3_apply_self (x : Ed3) :
    halfSpaceMirror3 (halfSpaceMirror3 x) = x :=
  halfSpaceMirror3.left_inv x

/-- Fixed points of `halfSpaceMirror3` are precisely points on `boundaryPlane3`. -/
theorem halfSpaceMirror3_eq_self_iff {x : Ed3} :
    halfSpaceMirror3 x = x ↔ x ∈ boundaryPlane3 := by
  constructor
  · intro h
    have h2 := congrArg (fun u : Ed3 ↦ u 2) h
    simp only [halfSpaceMirror3_two] at h2
    rw [mem_boundaryPlane3_iff]
    linarith
  · intro hx
    rw [mem_boundaryPlane3_iff] at hx
    ext i; fin_cases i <;> simp [hx]

/-- Tangential sign-flip (image-current reflection) $\mathcal{R}(V_1, V_2, V_3) =
(-V_1, -V_2, V_3)$ as a linear isometric equivalence on $\mathbb{R}^3$. -/
def tangentialFlip3 : Ed3 ≃ₗᵢ[ℝ] Ed3 where
  toFun v := WithLp.toLp 2 ![-v 0, -v 1, v 2]
  invFun v := WithLp.toLp 2 ![-v 0, -v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

@[simp, grind =]
lemma tangentialFlip3_zero (v : Ed3) : tangentialFlip3 v 0 = -v 0 := rfl

@[simp, grind =]
lemma tangentialFlip3_one (v : Ed3) : tangentialFlip3 v 1 = -v 1 := rfl

@[simp, grind =]
lemma tangentialFlip3_two (v : Ed3) : tangentialFlip3 v 2 = v 2 := rfl

@[simp]
lemma tangentialFlip3_symm : tangentialFlip3.symm = tangentialFlip3 := rfl

@[simp, grind =]
lemma tangentialFlip3_apply_self (v : Ed3) :
    tangentialFlip3 (tangentialFlip3 v) = v :=
  tangentialFlip3.left_inv v

/-- Algebraic relation $\mathcal{R} V = -\mathcal{M} V$ between `tangentialFlip3` and
`halfSpaceMirror3`. -/
theorem tangentialFlip3_eq_neg_halfSpaceMirror3 (v : Ed3) :
    tangentialFlip3 v = -halfSpaceMirror3 v := by
  ext i; fin_cases i <;> simp

/-- Cross-product equivariance $(\mathcal{M} u) \times (\mathcal{M} v) = \mathcal{R}(u \times v)$
under normal reflection. -/
theorem euclidCross3_halfSpaceMirror3 (u v : Ed3) :
    euclidCross3 (halfSpaceMirror3 u) (halfSpaceMirror3 v) =
      tangentialFlip3 (euclidCross3 u v) := by
  ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring

/-- **Boundary curl-image cancellation identity**: $\hat{e}_3 \times \mathcal{R} J +
\hat{e}_3 \times J = 0$ for every $J \in \mathbb{R}^3$, eliminating boundary surface terms in the
half-space Coulomb-gauge magnetic representation. -/
theorem euclidCross3_e3Vec_tangentialFlip3_add_self (J : Ed3) :
    euclidCross3 e3Vec (tangentialFlip3 J) + euclidCross3 e3Vec J = 0 := by
  ext i; fin_cases i <;> simp [euclidCross3_def]

/-- Pointwise perfect-conductor condition $E_1 = 0$, $E_2 = 0$, $B_3 = 0$ on a horizontal plane. -/
def IsPerfectConductorAt (E B : Ed3) : Prop :=
  E 0 = 0 ∧ E 1 = 0 ∧ B 2 = 0

@[simp, grind =]
lemma isPerfectConductorAt_iff {E B : Ed3} :
    IsPerfectConductorAt E B ↔ E 0 = 0 ∧ E 1 = 0 ∧ B 2 = 0 := Iff.rfl

/-- Perfect-conductor boundary condition $E_1|_{\partial\Omega} = E_2|_{\partial\Omega} =
B_3|_{\partial\Omega} = 0$ on $\partial\mathbb{R}^3_+$. -/
def IsPerfectConductorBoundary (E B : Ed3 → Ed3) : Prop :=
  ∀ x ∈ boundaryPlane3, IsPerfectConductorAt (E x) (B x)

@[simp, grind =]
lemma isPerfectConductorBoundary_iff {E B : Ed3 → Ed3} :
    IsPerfectConductorBoundary E B ↔
      ∀ x ∈ boundaryPlane3, IsPerfectConductorAt (E x) (B x) := Iff.rfl

/-- Geometric characterization: `IsPerfectConductorAt E B` holds if and only if the tangential
electric field $E \times n$ and normal magnetic component $\langle B, n\rangle$ vanish. -/
theorem isPerfectConductorAt_iff_cross_and_inner {E B : Ed3} :
    IsPerfectConductorAt E B ↔
      euclidCross3 E outwardNormalHalfSpace3 = 0 ∧ inner ℝ B outwardNormalHalfSpace3 = 0 := by
  rw [isPerfectConductorAt_iff, inner_outwardNormalHalfSpace3_right]
  constructor
  · rintro ⟨hE0, hE1, hB2⟩
    refine ⟨?_, by linarith⟩
    ext i; fin_cases i <;> simp [euclidCross3_def, hE0, hE1]
  · rintro ⟨hcross, hB⟩
    have hc0 := congrArg (fun u : Ed3 ↦ u 0) hcross
    have hc1 := congrArg (fun u : Ed3 ↦ u 1) hcross
    simp only [euclidCross3_def, outwardNormalHalfSpace3_zero, outwardNormalHalfSpace3_one,
      outwardNormalHalfSpace3_two, PiLp.toLp_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at hc0 hc1
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Vanishing of normal Poynting flux on a perfect conductor**: whenever `IsPerfectConductorAt E
B` holds, $\langle B \times E, n\rangle = 0$ and $\langle E \times B, n\rangle = 0$. -/
theorem inner_poynting_outwardNormal_eq_zero {E B : Ed3} (hpc : IsPerfectConductorAt E B) :
    inner ℝ (euclidCross3 B E) outwardNormalHalfSpace3 = 0 ∧
      inner ℝ (euclidCross3 E B) outwardNormalHalfSpace3 = 0 := by
  obtain ⟨hE0, hE1, _⟩ := hpc
  simp [euclidCross3_def, hE0, hE1]

/-- Whole-space method-of-images extension $J^{\mathrm{ext}}$ of a half-space current field $J$,
equal to $J(x)$ on $x_3 \ge 0$ and $\mathcal{R} J(\mathcal{M} x)$ on $x_3 < 0$. -/
def imageCurrentExt (J : Ed3 → Ed3) (x : Ed3) : Ed3 :=
  if 0 ≤ x 2 then J x else tangentialFlip3 (J (halfSpaceMirror3 x))

/-- Definitional unfolding of `imageCurrentExt`. -/
lemma imageCurrentExt_def (J : Ed3 → Ed3) (x : Ed3) :
    imageCurrentExt J x =
      if 0 ≤ x 2 then J x else tangentialFlip3 (J (halfSpaceMirror3 x)) := rfl

@[simp, grind =]
lemma imageCurrentExt_of_nonneg (J : Ed3 → Ed3) {x : Ed3} (hx : 0 ≤ x 2) :
    imageCurrentExt J x = J x := by
  simp [imageCurrentExt_def, hx]

@[simp, grind =]
lemma imageCurrentExt_of_neg (J : Ed3 → Ed3) {x : Ed3} (hx : x 2 < 0) :
    imageCurrentExt J x = tangentialFlip3 (J (halfSpaceMirror3 x)) := by
  simp [imageCurrentExt_def, not_le.mpr hx]

end MethodOfImagesAndConductor

/-! ### 3. Phase-Space Boundary Sets and Characteristic Exit-Time Hitting Theory -/

section PhaseBoundaryAndExitTimes

/-- Full phase-space boundary $\gamma = \partial\mathbb{R}^3_+ \times \mathbb{R}^3 =
\{(x, v) : x_3 = 0\}$. -/
def phaseBoundary3 : Set (Ed3 × Ed3) := {z | z.1 2 = 0}

/-- Incoming phase-space boundary $\gamma_- = \{(x, v) : x_3 = 0 \land v_3 > 0\}$ (where
$\langle v, n\rangle < 0$). -/
def incomingPhaseBoundary3 : Set (Ed3 × Ed3) := {z | z.1 2 = 0 ∧ 0 < z.2 2}

/-- Outgoing phase-space boundary $\gamma_+ = \{(x, v) : x_3 = 0 \land v_3 < 0\}$ (where
$\langle v, n\rangle > 0$). -/
def outgoingPhaseBoundary3 : Set (Ed3 × Ed3) := {z | z.1 2 = 0 ∧ z.2 2 < 0}

/-- Grazing phase-space boundary $\gamma_0 = \{(x, v) : x_3 = 0 \land v_3 = 0\}$ (where
$\langle v, n\rangle = 0$). -/
def grazingPhaseBoundary3 : Set (Ed3 × Ed3) := {z | z.1 2 = 0 ∧ z.2 2 = 0}

@[simp, grind =]
lemma mem_phaseBoundary3_iff {z : Ed3 × Ed3} : z ∈ phaseBoundary3 ↔ z.1 2 = 0 := Iff.rfl

@[simp, grind =]
lemma mem_incomingPhaseBoundary3_iff {z : Ed3 × Ed3} :
    z ∈ incomingPhaseBoundary3 ↔ z.1 2 = 0 ∧ 0 < z.2 2 := Iff.rfl

@[simp, grind =]
lemma mem_outgoingPhaseBoundary3_iff {z : Ed3 × Ed3} :
    z ∈ outgoingPhaseBoundary3 ↔ z.1 2 = 0 ∧ z.2 2 < 0 := Iff.rfl

@[simp, grind =]
lemma mem_grazingPhaseBoundary3_iff {z : Ed3 × Ed3} :
    z ∈ grazingPhaseBoundary3 ↔ z.1 2 = 0 ∧ z.2 2 = 0 := Iff.rfl

/-- Characterization of `incomingPhaseBoundary3` via strict inward normal velocity
$\langle v, n\rangle < 0$. -/
theorem mem_incomingPhaseBoundary3_iff_inner {z : Ed3 × Ed3} :
    z ∈ incomingPhaseBoundary3 ↔
      z.1 ∈ boundaryPlane3 ∧ inner ℝ z.2 outwardNormalHalfSpace3 < 0 := by
  simp

/-- Disjointness of incoming and outgoing phase-space boundaries $\gamma_- \cap \gamma_+ =
\emptyset$. -/
theorem disjoint_incoming_outgoing_phaseBoundary3 :
    Disjoint incomingPhaseBoundary3 outgoingPhaseBoundary3 :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- Partition $\gamma = \gamma_- \cup \gamma_+ \cup \gamma_0$ of the phase-space boundary. -/
theorem phaseBoundary3_eq_union :
    phaseBoundary3 =
      incomingPhaseBoundary3 ∪ outgoingPhaseBoundary3 ∪ grazingPhaseBoundary3 := by
  ext ⟨x, v⟩
  simp only [mem_phaseBoundary3_iff, mem_union, mem_incomingPhaseBoundary3_iff,
    mem_outgoingPhaseBoundary3_iff, mem_grazingPhaseBoundary3_iff]
  constructor
  · intro hx
    rcases lt_trichotomy 0 (v 2) with hpos | hzero | hneg
    · exact Or.inl (Or.inl ⟨hx, hpos⟩)
    · exact Or.inr ⟨hx, hzero.symm⟩
    · exact Or.inl (Or.inr ⟨hx, hneg⟩)
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- Admissible forward-interior residence durations
$\{s \ge 0 : \forall \tau \in (0, s),\, X_3(t + \tau) > 0\}$. -/
def forwardExitTimeSet (X : ℝ → Ed3) (t : ℝ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Ioo 0 s, 0 < X (t + τ) 2}

/-- Admissible backward-interior residence durations
$\{s \ge 0 : \forall \tau \in (0, s),\, X_3(t - \tau) > 0\}$. -/
def backwardExitTimeSet (X : ℝ → Ed3) (t : ℝ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Ioo 0 s, 0 < X (t - τ) 2}

/-- Forward boundary exit time $t_{\mathbf{f}}(t) = \sup\,\mathrm{forwardExitTimeSet}(X, t)$. -/
def forwardExitTime (X : ℝ → Ed3) (t : ℝ) : ℝ := sSup (forwardExitTimeSet X t)

/-- Backward boundary exit time $t_{\mathbf{b}}(t) = \sup\,\mathrm{backwardExitTimeSet}(X, t)$. -/
def backwardExitTime (X : ℝ → Ed3) (t : ℝ) : ℝ := sSup (backwardExitTimeSet X t)

/-- Definitional unfolding of `forwardExitTime`. -/
lemma forwardExitTime_def (X : ℝ → Ed3) (t : ℝ) :
    forwardExitTime X t = sSup (forwardExitTimeSet X t) := rfl

/-- Definitional unfolding of `backwardExitTime`. -/
lemma backwardExitTime_def (X : ℝ → Ed3) (t : ℝ) :
    backwardExitTime X t = sSup (backwardExitTimeSet X t) := rfl

/-- Zero belongs to `forwardExitTimeSet X t`. -/
theorem zero_mem_forwardExitTimeSet (X : ℝ → Ed3) (t : ℝ) : 0 ∈ forwardExitTimeSet X t :=
  ⟨le_rfl, fun _ hτ ↦ False.elim (lt_irrefl 0 (hτ.1.trans hτ.2))⟩

/-- Zero belongs to `backwardExitTimeSet X t`. -/
theorem zero_mem_backwardExitTimeSet (X : ℝ → Ed3) (t : ℝ) : 0 ∈ backwardExitTimeSet X t :=
  ⟨le_rfl, fun _ hτ ↦ False.elim (lt_irrefl 0 (hτ.1.trans hτ.2))⟩

/-- Nonnegativity $0 \le t_{\mathbf{f}}(t)$. -/
theorem forwardExitTime_nonneg (X : ℝ → Ed3) (t : ℝ) : 0 ≤ forwardExitTime X t := by
  by_cases hbdd : BddAbove (forwardExitTimeSet X t)
  · exact le_csSup hbdd (zero_mem_forwardExitTimeSet X t)
  · simp [forwardExitTime_def, Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity $0 \le t_{\mathbf{b}}(t)$. -/
theorem backwardExitTime_nonneg (X : ℝ → Ed3) (t : ℝ) : 0 ≤ backwardExitTime X t := by
  by_cases hbdd : BddAbove (backwardExitTimeSet X t)
  · exact le_csSup hbdd (zero_mem_backwardExitTimeSet X t)
  · simp [backwardExitTime_def, Real.sSup_of_not_bddAbove hbdd]

/-- Every $\tau \in (0, t_{\mathbf{b}}(t))$ stays strictly inside `upperHalfSpace3` when
`backwardExitTimeSet X t` is bounded above. -/
theorem pos_of_lt_backwardExitTime {X : ℝ → Ed3} {t τ : ℝ}
    (hbdd : BddAbove (backwardExitTimeSet X t)) (hτ0 : 0 < τ) (hτ : τ < backwardExitTime X t) :
    0 < X (t - τ) 2 := by
  rw [backwardExitTime_def,
    lt_csSup_iff hbdd ⟨0, zero_mem_backwardExitTimeSet X t⟩] at hτ
  obtain ⟨s, hs, hτs⟩ := hτ
  exact hs.2 τ ⟨hτ0, hτs⟩

/-- Every $\tau \in (0, t_{\mathbf{f}}(t))$ stays strictly inside `upperHalfSpace3` when
`forwardExitTimeSet X t` is bounded above. -/
theorem pos_of_lt_forwardExitTime {X : ℝ → Ed3} {t τ : ℝ}
    (hbdd : BddAbove (forwardExitTimeSet X t)) (hτ0 : 0 < τ) (hτ : τ < forwardExitTime X t) :
    0 < X (t + τ) 2 := by
  rw [forwardExitTime_def,
    lt_csSup_iff hbdd ⟨0, zero_mem_forwardExitTimeSet X t⟩] at hτ
  obtain ⟨s, hs, hτs⟩ := hτ
  exact hs.2 τ ⟨hτ0, hτs⟩

/-- Strict positivity $0 < t_{\mathbf{b}}(t)$ at any interior point $X(t) \in \mathbb{R}^3_+$ for
a continuous trajectory with bounded-above `backwardExitTimeSet`. -/
theorem backwardExitTime_pos_of_mem_upperHalfSpace3 {X : ℝ → Ed3} {t : ℝ}
    (hcont : ContinuousAt (fun s ↦ X s 2) t) (hx : X t ∈ upperHalfSpace3)
    (hbdd : BddAbove (backwardExitTimeSet X t)) :
    0 < backwardExitTime X t := by
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (X t 2) hx
  have hmem : δ / 2 ∈ backwardExitTimeSet X t := by
    refine ⟨by positivity, fun τ hτ ↦ ?_⟩
    have hdist : dist (t - τ) t < δ := by
      rw [Real.dist_eq, show (t - τ) - t = -τ by ring, abs_neg, abs_of_pos hτ.1]
      linarith [hτ.2]
    have hlt := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1]
  exact (half_pos hδ).trans_le (le_csSup hbdd hmem)

/-- **Exact boundary hitting at the backward exit time**: if $s \mapsto X_3(s)$ is continuous,
$X(t) \in \mathbb{R}^3_+$, and `backwardExitTimeSet X t` is bounded above, then
$X(t - t_{\mathbf{b}}(t)) \in \partial\mathbb{R}^3_+$ ($X_3(t - t_{\mathbf{b}}(t)) = 0$). -/
theorem backwardExit_mem_boundaryPlane3 {X : ℝ → Ed3} {t : ℝ}
    (hcont : Continuous fun s ↦ X s 2) (hx : X t ∈ upperHalfSpace3)
    (hbdd : BddAbove (backwardExitTimeSet X t)) :
    X (t - backwardExitTime X t) ∈ boundaryPlane3 := by
  set sb := backwardExitTime X t
  have hsb_pos : 0 < sb :=
    backwardExitTime_pos_of_mem_upperHalfSpace3 hcont.continuousAt hx hbdd
  have hge : 0 ≤ X (t - sb) 2 := by
    have hlim : Tendsto (fun τ ↦ X (t - τ) 2) (𝓝[<] sb) (𝓝 (X (t - sb) 2)) :=
      ((hcont.comp (continuous_const.sub continuous_id)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hsb_pos] with τ hτ
    exact (pos_of_lt_backwardExitTime hbdd hτ.1 hτ.2).le
  rw [mem_boundaryPlane3_iff]
  by_contra hne
  have hgt : 0 < X (t - sb) 2 := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := t - sb)) (X (t - sb) 2) hgt
  have hmem : sb + δ / 2 ∈ backwardExitTimeSet X t := by
    refine ⟨by linarith, fun τ hτ ↦ ?_⟩
    by_cases hlt_sb : τ < sb
    · exact pos_of_lt_backwardExitTime hbdd hτ.1 hlt_sb
    · push Not at hlt_sb
      have hdist : dist (t - τ) (t - sb) < δ := by
        rw [Real.dist_eq, show (t - τ) - (t - sb) = -(τ - sb) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hlt_sb)]
        linarith [hτ.2]
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.1]
  have hle : sb + δ / 2 ≤ sb := le_csSup hbdd hmem
  linarith

/-- **Incoming/grazing velocity characterization at the backward exit point**: under the hypotheses
of `backwardExit_mem_boundaryPlane3`, if $\dot{X}_3(t - t_{\mathbf{b}}) =
(\hat{v}_m(V(t - t_{\mathbf{b}})))_3$ with $m \ne 0$, then
$(X(t - t_{\mathbf{b}}), V(t - t_{\mathbf{b}})) \in \gamma_- \cup \gamma_0$. -/
theorem backwardExit_mem_incoming_or_grazing {m : ℝ} (hm : m ≠ 0) {X V : ℝ → Ed3} {t : ℝ}
    (hcont : Continuous fun s ↦ X s 2) (hx : X t ∈ upperHalfSpace3)
    (hbdd : BddAbove (backwardExitTimeSet X t))
    (hdX : HasDerivAt (fun s ↦ X s 2)
      (massiveVelocity m (V (t - backwardExitTime X t)) 2) (t - backwardExitTime X t)) :
    (X (t - backwardExitTime X t), V (t - backwardExitTime X t)) ∈
      incomingPhaseBoundary3 ∪ grazingPhaseBoundary3 := by
  set sb := backwardExitTime X t
  have hbdry : X (t - sb) 2 = 0 := backwardExit_mem_boundaryPlane3 hcont hx hbdd
  have hsb_pos : 0 < sb :=
    backwardExitTime_pos_of_mem_upperHalfSpace3 hcont.continuousAt hx hbdd
  have hvel_nonneg : 0 ≤ massiveVelocity m (V (t - sb)) 2 := by
    have hslope := hdX.tendsto_slope_zero_right
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hsb_pos] with r hr
    have hpos : 0 < X (t - sb + r) 2 := by
      have harg : t - sb + r = t - (sb - r) := by ring
      rw [harg]
      exact pos_of_lt_backwardExitTime hbdd (sub_pos.mpr hr.2) (sub_lt_self sb hr.1)
    simp only [smul_eq_mul, hbdry, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hr.1.le) hpos.le
  have hEpos : 0 < massiveEnergy m (V (t - sb)) := massiveEnergy_pos hm _
  have hv3_nonneg : 0 ≤ V (t - sb) 2 := by
    simp only [massiveVelocity_def, PiLp.smul_apply, smul_eq_mul] at hvel_nonneg
    exact nonneg_of_mul_nonneg_right hvel_nonneg (inv_pos.mpr hEpos)
  rcases eq_or_lt_of_le hv3_nonneg with hv0 | hvpos
  · exact Or.inr ⟨hbdry, hv0.symm⟩
  · exact Or.inl ⟨hbdry, hvpos⟩

/-- **Unconditional `BddAbove` and joint $t_{\mathbf{b}} + t_{\mathbf{f}}$ bound under
gravitational confinement**: if $(X, V)$ experiences downward vertical deceleration
$\dot{V}_3 \le -\kappa m g$ and mechanical energy drift $|\dot{H}_{m, g}| \le \eta m g$
($0 \le \eta < \kappa$, $m, g > 0$) whenever in the upper half-space, then at any $t$ with
$X_3(t) \ge 0$, both `backwardExitTimeSet X t` and `forwardExitTimeSet X t` are bounded above and
$t_{\mathbf{b}}(t) + t_{\mathbf{f}}(t) \le \frac{2}{(\kappa - \eta) m g} H_{m, g}(X(t), V(t))$. -/
theorem bddAbove_exitTimeSets_and_sum_le {m g κ η t : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hη : 0 ≤ η) (hκ : η < κ) {X V : ℝ → Ed3} (hXt : 0 ≤ X t 2)
    (hX_cont : Continuous fun s ↦ X s 2) (hV3_cont : Continuous fun s ↦ V s 2)
    (hH_cont : Continuous fun s ↦ mechanicalEnergy m g (X s) (V s))
    (hV3_dec : ∀ s, 0 < X s 2 → ∃ dV3,
      HasDerivAt (fun r ↦ V r 2) dV3 s ∧ dV3 ≤ -κ * m * g)
    (hH_lip : ∀ s, 0 < X s 2 → ∃ dH,
      HasDerivAt (fun r ↦ mechanicalEnergy m g (X r) (V r)) dH s ∧
        |dH| ≤ η * m * g) :
    let B : ℝ := 2 / ((κ - η) * m * g) * mechanicalEnergy m g (X t) (V t)
    BddAbove (backwardExitTimeSet X t) ∧ BddAbove (forwardExitTimeSet X t) ∧
      backwardExitTime X t + forwardExitTime X t ≤ B := by
  intro B
  have hpair : ∀ sb ∈ backwardExitTimeSet X t, ∀ sf ∈ forwardExitTimeSet X t, sb + sf ≤ B := by
    intro sb hsb sf hsf
    by_cases hsb0 : sb = 0
    · by_cases hsf0 : sf = 0
      · subst hsb0 hsf0
        simp only [add_zero]
        have hpos : 0 < (κ - η) * m * g := mul_pos (mul_pos (sub_pos.mpr hκ) hm) hg
        exact mul_nonneg (div_nonneg zero_le_two hpos.le)
          (mechanicalEnergy_nonneg hm.le hg.le hXt (V t))
      · have hsf_pos : 0 < sf := lt_of_le_of_ne hsf.1 (Ne.symm hsf0)
        have hX_end : 0 ≤ X (t + sf) 2 := by
          have hlim : Tendsto (fun τ ↦ X (t + τ) 2) (𝓝[<] sf) (𝓝 (X (t + sf) 2)) :=
            ((hX_cont.comp (continuous_const.add continuous_id)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hsf_pos] with τ hτ
          exact (hsf.2 τ hτ).le
        have htr := (travel_time_le_of_vertical_deceleration hm hg hη hκ le_rfl
          (by linarith : t ≤ t + sf) hXt hX_end hV3_cont.continuousOn hH_cont.continuousOn
          (fun s hs ↦ hV3_dec s (by
            have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            simpa [add_sub_cancel] using hsf.2 (s - t) hmem))
          (fun s hs ↦ hH_lip s (by
            have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            simpa [add_sub_cancel] using hsf.2 (s - t) hmem))).2
        subst hsb0
        linarith
    · have hsb_pos : 0 < sb := lt_of_le_of_ne hsb.1 (Ne.symm hsb0)
      have hX_start : 0 ≤ X (t - sb) 2 := by
        have hlim : Tendsto (fun τ ↦ X (t - τ) 2) (𝓝[<] sb) (𝓝 (X (t - sb) 2)) :=
          ((hX_cont.comp (continuous_const.sub continuous_id)).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hsb_pos] with τ hτ
        exact (hsb.2 τ hτ).le
      by_cases hsf0 : sf = 0
      · have htr := (travel_time_le_of_vertical_deceleration hm hg hη hκ
          (by linarith : t - sb ≤ t) le_rfl hX_start hXt hV3_cont.continuousOn
          hH_cont.continuousOn
          (fun s hs ↦ hV3_dec s (by
            have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
            simpa [sub_sub_cancel] using hsb.2 (t - s) hmem))
          (fun s hs ↦ hH_lip s (by
            have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
            simpa [sub_sub_cancel] using hsb.2 (t - s) hmem))).2
        subst hsf0
        linarith
      · have hsf_pos : 0 < sf := lt_of_le_of_ne hsf.1 (Ne.symm hsf0)
        have hX_end : 0 ≤ X (t + sf) 2 := by
          have hlim : Tendsto (fun τ ↦ X (t + τ) 2) (𝓝[<] sf) (𝓝 (X (t + sf) 2)) :=
            ((hX_cont.comp (continuous_const.add continuous_id)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hsf_pos] with τ hτ
          exact (hsf.2 τ hτ).le
        by_cases hXt0 : X t 2 = 0
        · have htr_b := (travel_time_le_of_vertical_deceleration hm hg hη hκ
            (by linarith : t - sb ≤ t) le_rfl hX_start hXt hV3_cont.continuousOn
            hH_cont.continuousOn
            (fun s hs ↦ hV3_dec s (by
              have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
              simpa [sub_sub_cancel] using hsb.2 (t - s) hmem))
            (fun s hs ↦ hH_lip s (by
              have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
              simpa [sub_sub_cancel] using hsb.2 (t - s) hmem))).1
          have htr_f := (travel_time_le_of_vertical_deceleration hm hg hη hκ le_rfl
            (by linarith : t ≤ t + sf) hXt hX_end hV3_cont.continuousOn hH_cont.continuousOn
            (fun s hs ↦ hV3_dec s (by
              have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
              simpa [add_sub_cancel] using hsf.2 (s - t) hmem))
            (fun s hs ↦ hH_lip s (by
              have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
              simpa [add_sub_cancel] using hsf.2 (s - t) hmem))).1
          -- Combine the two intervals across t by adding V_3 differences!
          have hκpos : 0 < κ := lt_of_le_of_lt hη hκ
          have hκmg : 0 < κ * m * g := mul_pos (mul_pos hκpos hm) hg
          have h1 : sb * (κ * m * g) ≤ V (t - sb) 2 - V t 2 := by
            have := (le_div_iff₀ hκmg).mp (by simpa using htr_b); linarith
          have h2 : sf * (κ * m * g) ≤ V t 2 - V (t + sf) 2 := by
            have := (le_div_iff₀ hκmg).mp (by simpa using htr_f); linarith
          -- Energy drift on [t - sb, t] and [t, t + sf]
          let H : ℝ → ℝ := fun s ↦ mechanicalEnergy m g (X s) (V s)
          have hHa : H (t - sb) ≤ H t + η * m * g * sb := by
            have hlow : MonotoneOn (fun s ↦ H s + η * m * g * s) (Icc (t - sb) t) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
                (hH_cont.continuousOn.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
              · intro s hs; rw [interior_Icc] at hs
                have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                have hpos : 0 < X s 2 := by simpa [sub_sub_cancel] using hsb.2 (t - s) hmem
                obtain ⟨dH, hd, _⟩ := hH_lip s hpos
                exact (hd.add ((hasDerivAt_id s).const_mul
                  (η * m * g))).differentiableAt.differentiableWithinAt
              · intro s hs; rw [interior_Icc] at hs
                have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                have hpos : 0 < X s 2 := by simpa [sub_sub_cancel] using hsb.2 (t - s) hmem
                obtain ⟨dH, hd, hle⟩ := hH_lip s hpos
                have htot := hd.add ((hasDerivAt_id s).const_mul (η * m * g))
                change HasDerivAt (fun r ↦ H r + η * m * g * r) (dH + η * m * g * 1) s at htot
                rw [htot.deriv]
                linarith [(abs_le.mp hle).1]
            have := hlow (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
              (by linarith)
            linarith
          have hHb : H (t + sf) ≤ H t + η * m * g * sf := by
            have hup : AntitoneOn (fun s ↦ H s - η * m * g * s) (Icc t (t + sf)) := by
              refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                (hH_cont.continuousOn.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
              · intro s hs; rw [interior_Icc] at hs
                have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
                have hpos : 0 < X s 2 := by simpa [add_sub_cancel] using hsf.2 (s - t) hmem
                obtain ⟨dH, hd, _⟩ := hH_lip s hpos
                exact (hd.sub ((hasDerivAt_id s).const_mul
                  (η * m * g))).differentiableAt.differentiableWithinAt
              · intro s hs; rw [interior_Icc] at hs
                have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
                have hpos : 0 < X s 2 := by simpa [add_sub_cancel] using hsf.2 (s - t) hmem
                obtain ⟨dH, hd, hle⟩ := hH_lip s hpos
                have htot := hd.sub ((hasDerivAt_id s).const_mul (η * m * g))
                change HasDerivAt (fun r ↦ H r - η * m * g * r) (dH - η * m * g * 1) s at htot
                rw [htot.deriv]
                linarith [(abs_le.mp hle).2]
            have := hup (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
              (by linarith)
            linarith
          have hVa : V (t - sb) 2 ≤ H (t - sb) := by
            have h0 : V (t - sb) 2 ≤ ‖V (t - sb)‖ := by
              have hsq : |V (t - sb) 2| ^ 2 ≤ ‖V (t - sb)‖ ^ 2 := by
                rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs, sq_abs]
                nlinarith [sq_nonneg ((V (t - sb)).ofLp 0), sq_nonneg ((V (t - sb)).ofLp 1)]
              nlinarith [le_abs_self (V (t - sb) 2), abs_nonneg (V (t - sb) 2),
                norm_nonneg (V (t - sb))]
            exact h0.trans ((norm_le_massiveEnergy m _).trans
              (massiveEnergy_le_mechanicalEnergy hm.le hg.le hX_start _))
          have hVb : -V (t + sf) 2 ≤ H (t + sf) := by
            have h0 : -V (t + sf) 2 ≤ ‖V (t + sf)‖ := by
              have hsq : |V (t + sf) 2| ^ 2 ≤ ‖V (t + sf)‖ ^ 2 := by
                rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs, sq_abs]
                nlinarith [sq_nonneg ((V (t + sf)).ofLp 0), sq_nonneg ((V (t + sf)).ofLp 1)]
              nlinarith [neg_le_abs (V (t + sf) 2), abs_nonneg (V (t + sf) 2),
                norm_nonneg (V (t + sf))]
            exact h0.trans ((norm_le_massiveEnergy m _).trans
              (massiveEnergy_le_mechanicalEnergy hm.le hg.le hX_end _))
          have hdiff_pos : 0 < (κ - η) * m * g := mul_pos (mul_pos (sub_pos.mpr hκ) hm) hg
          dsimp only [B]
          rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]
          dsimp only [H] at hHa hHb hVa hVb
          nlinarith
        · have hXt_pos : 0 < X t 2 := lt_of_le_of_ne hXt (Ne.symm hXt0)
          have hpos_int : ∀ s ∈ Ioo (t - sb) (t + sf), 0 < X s 2 := fun s hs ↦ by
            rcases lt_trichotomy s t with hlt | rfl | hgt
            · have hmem : t - s ∈ Ioo 0 sb := ⟨by linarith, by linarith [hs.1]⟩
              simpa [sub_sub_cancel] using hsb.2 (t - s) hmem
            · exact hXt_pos
            · have hmem : s - t ∈ Ioo 0 sf := ⟨by linarith, by linarith [hs.2]⟩
              simpa [add_sub_cancel] using hsf.2 (s - t) hmem
          have htr := (travel_time_le_of_vertical_deceleration hm hg hη hκ
            (by linarith : t - sb ≤ t) (by linarith : t ≤ t + sf) hX_start hX_end
            hV3_cont.continuousOn hH_cont.continuousOn
            (fun s hs ↦ hV3_dec s (hpos_int s hs))
            (fun s hs ↦ hH_lip s (hpos_int s hs))).2
          dsimp only [B]
          linarith
  have hbdd_b : BddAbove (backwardExitTimeSet X t) :=
    ⟨B, fun sb hsb ↦ by simpa using hpair sb hsb 0 (zero_mem_forwardExitTimeSet X t)⟩
  have hbdd_f : BddAbove (forwardExitTimeSet X t) :=
    ⟨B, fun sf hsf ↦ by simpa using hpair 0 (zero_mem_backwardExitTimeSet X t) sf hsf⟩
  refine ⟨hbdd_b, hbdd_f, ?_⟩
  rw [backwardExitTime_def, forwardExitTime_def]
  have h1 : sSup (backwardExitTimeSet X t) ≤ B - sSup (forwardExitTimeSet X t) := by
    refine csSup_le ⟨0, zero_mem_backwardExitTimeSet X t⟩ fun sb hsb ↦ ?_
    rw [le_sub_iff_add_le']
    have h2 : sSup (forwardExitTimeSet X t) ≤ B - sb := by
      refine csSup_le ⟨0, zero_mem_forwardExitTimeSet X t⟩ fun sf hsf ↦ ?_
      linarith [hpair sb hsb sf hsf]
    linarith
  linarith

end PhaseBoundaryAndExitTimes

/-! ### 4. Grazing Kinetic Weights and Velocity-Lemma Quotient Differentiation -/

section GrazingWeights

/-- Squared kinetic grazing weight $\alpha^2 = x_3^2 + ((\hat{v}_m(v))_3)^2 -
2 F_{3, \mathrm{bdry}} \frac{x_3}{v^0_m(v)}$. -/
def kineticGrazingWeightSq (m f₃_bdry x₃ : ℝ) (v : Ed3) : ℝ :=
  x₃ ^ 2 + (massiveVelocity m v 2) ^ 2 - 2 * f₃_bdry * x₃ / massiveEnergy m v

/-- Kinetic grazing weight $\alpha = \sqrt{\alpha^2}$. -/
def kineticGrazingWeight (m f₃_bdry x₃ : ℝ) (v : Ed3) : ℝ :=
  Real.sqrt (kineticGrazingWeightSq m f₃_bdry x₃ v)

/-- Normalized bounded grazing weight $\tilde{\alpha}(\alpha) = \sqrt{\frac{\alpha^2}{1 +
\alpha^2}}$. -/
def normalizedGrazingWeight (α : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 / (1 + α ^ 2))

/-- Definitional unfolding of `kineticGrazingWeightSq`. -/
lemma kineticGrazingWeightSq_def (m f₃_bdry x₃ : ℝ) (v : Ed3) :
    kineticGrazingWeightSq m f₃_bdry x₃ v =
      x₃ ^ 2 + (massiveVelocity m v 2) ^ 2 - 2 * f₃_bdry * x₃ / massiveEnergy m v := rfl

/-- Definitional unfolding of `kineticGrazingWeight`. -/
lemma kineticGrazingWeight_def (m f₃_bdry x₃ : ℝ) (v : Ed3) :
    kineticGrazingWeight m f₃_bdry x₃ v =
      Real.sqrt (kineticGrazingWeightSq m f₃_bdry x₃ v) := rfl

/-- Definitional unfolding of `normalizedGrazingWeight`. -/
lemma normalizedGrazingWeight_def (α : ℝ) :
    normalizedGrazingWeight α = Real.sqrt (α ^ 2 / (1 + α ^ 2)) := rfl

/-- Nonnegativity of `kineticGrazingWeightSq` on $x_3 \ge 0$ under inward vertical boundary force
$f_{3, \mathrm{bdry}} \le 0$. -/
theorem kineticGrazingWeightSq_nonneg (m : ℝ) {f₃_bdry x₃ : ℝ} (hf : f₃_bdry ≤ 0) (hx : 0 ≤ x₃)
    (v : Ed3) :
    0 ≤ kineticGrazingWeightSq m f₃_bdry x₃ v := by
  rw [kineticGrazingWeightSq_def]
  have hterm : 0 ≤ -(2 * f₃_bdry * x₃) / massiveEnergy m v :=
    div_nonneg (by nlinarith) (massiveEnergy_nonneg m v)
  have heq : x₃ ^ 2 + (massiveVelocity m v 2) ^ 2 - 2 * f₃_bdry * x₃ / massiveEnergy m v =
      x₃ ^ 2 + (massiveVelocity m v 2) ^ 2 + -(2 * f₃_bdry * x₃) / massiveEnergy m v := by ring
  rw [heq]
  positivity

/-- Boundary evaluation $\alpha(0, v) = |(\hat{v}_m(v))_3|$ at $x_3 = 0$. -/
@[simp, grind =]
theorem kineticGrazingWeight_zero_height (m f₃_bdry : ℝ) (v : Ed3) :
    kineticGrazingWeight m f₃_bdry 0 v = |massiveVelocity m v 2| := by
  simp [kineticGrazingWeight_def, kineticGrazingWeightSq_def, Real.sqrt_sq_eq_abs]

/-- Vanishing of `normalizedGrazingWeight` at $\alpha = 0$. -/
@[simp, grind =]
theorem normalizedGrazingWeight_zero : normalizedGrazingWeight 0 = 0 := by
  simp [normalizedGrazingWeight_def]

/-- Nonnegativity and strict unit upper bound $0 \le \tilde{\alpha}(\alpha) < 1$. -/
theorem normalizedGrazingWeight_nonneg_and_lt_one (α : ℝ) :
    0 ≤ normalizedGrazingWeight α ∧ normalizedGrazingWeight α < 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hden : 0 < 1 + α ^ 2 := by positivity
  have hlt : α ^ 2 / (1 + α ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  calc normalizedGrazingWeight α = Real.sqrt (α ^ 2 / (1 + α ^ 2)) := rfl
    _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = 1 := Real.sqrt_one

/-- **Velocity-Lemma quotient derivative identity**: for any nonnegative function $u(s) \ge 0$
differentiable within $I$ at $s$ with derivative $u'$, the normalized weight square
$u(s) / (1 + u(s))$ has derivative $u' / (1 + u(s))^2$. -/
theorem hasDerivWithinAt_normalizedSq_of_hasDerivWithinAt {u : ℝ → ℝ} {I : Set ℝ} {s u' : ℝ}
    (hu_nn : 0 ≤ u s) (hd : HasDerivWithinAt u u' I s) :
    HasDerivWithinAt (fun r ↦ u r / (1 + u r)) (u' / (1 + u s) ^ 2) I s := by
  have hden_pos : 0 < 1 + u s := by linarith
  have hden_d : HasDerivWithinAt (fun r ↦ 1 + u r) u' I s := by
    simpa using hd.const_add 1
  have hquot := hd.div hden_d hden_pos.ne'
  refine hquot.congr_deriv ?_
  field_simp [hden_pos.ne']
  ring

end GrazingWeights

end KineticTransport
