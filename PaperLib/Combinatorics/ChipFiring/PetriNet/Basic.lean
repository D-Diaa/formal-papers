module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted and Elementary Petri Nets

Core algebraic and structural theory of weighted and elementary Petri nets over a base scalar type
`R`, place index type `P`, and transition index type `T`:

1. **Petri nets and incidence matrices**: pre-incidence matrix `pre : Matrix P T R`,
   post-incidence matrix `post : Matrix P T R`, net incidence matrix `incidence = post - pre`,
   elementary `{0, 1}` nets (`IsElementary`), place-conservative nets (`IsPlaceConservative`),
   and unit-weight nets (`IsUnitWeight`).
2. **Discrete state transition operators**: place-marking transition operator
   `stepPlace N dt qB uNeg uPos = qB + dt • (N.post *ᵥ uPos) - dt • (N.pre *ᵥ uNeg)` and
   transition-marking update `stepTransition dt qE uNeg uPos = qE - dt • uPos + dt • uNeg`,
   together with zero-duration symmetric firing reductions (`stepPlace_same`,
   `stepTransition_same`).
3. **$P$-invariants, $T$-invariants, and token conservation laws**: left-nullspace place invariants
   (`IsPInvariant`), right-nullspace steady-state transition flows (`IsTInvariant`), invariance of
   weighted place markings under $P$-invariants (`dotProduct_stepPlace_eq_of_isPInvariant`),
   place-token conservation (`sum_stepPlace_eq_of_isPlaceConservative`), and combined
   place-plus-transition token conservation (`sum_stepPlace_add_sum_stepTransition`) for
   unit-weight nets even under asynchronous input and output firings.
4. **Duality and concrete `Fin 2` witnesses**: arc-reversal dual net (`dual`) and concrete
   conservative and non-conservative `Fin 2` Petri nets.

## Main definitions

- `PaperLib.PetriNet`: weighted Petri net with pre- and post-incidence matrices.
- `PaperLib.PetriNet.incidence`: net incidence matrix `post - pre`.
- `PaperLib.PetriNet.IsElementary`, `PaperLib.PetriNet.IsPlaceConservative`,
  `PaperLib.PetriNet.IsUnitWeight`: structural predicates on arc weights.
- `PaperLib.PetriNet.dual`: arc-reversed Petri net swapping `pre` and `post`.
- `PaperLib.PetriNet.stepPlace`, `PaperLib.PetriNet.stepTransition`: discrete place- and
  transition-marking update operators.
- `PaperLib.PetriNet.IsPInvariant`, `PaperLib.PetriNet.IsTInvariant`: left and right nullspace
  invariants of the incidence matrix.

## Main results

- `PaperLib.PetriNet.isPlaceConservative_iff_sum_incidence_eq_zero`,
  `PaperLib.PetriNet.IsUnitWeight.isPlaceConservative`.
- `PaperLib.PetriNet.stepPlace_same`, `PaperLib.PetriNet.stepTransition_same`.
- `PaperLib.PetriNet.dotProduct_stepPlace_eq_of_isPInvariant`,
  `PaperLib.PetriNet.sum_stepPlace_eq_of_isPlaceConservative`,
  `PaperLib.PetriNet.stepPlace_eq_self_of_isTInvariant`,
  `PaperLib.PetriNet.sum_stepPlace_add_sum_stepTransition`.
- `PaperLib.PetriNet.exists_conservative_cycle_petriNet_fin2`,
  `PaperLib.PetriNet.exists_nonconservative_petriNet_fin2`.

## References

- D. Angeli, P. De Leenheer, E. D. Sontag, *A Petri net approach to the study of persistence in
  chemical reaction networks*, Mathematical Biosciences **210** (2007), no. 2, 598–618,
  DOI: `10.1016/j.mbs.2007.07.003`.
- R. J. van Glabbeek, G. D. Plotkin, *Configuration structures, event structures and Petri nets*,
  Theoretical Computer Science **410** (2009), no. 41, 4111–4159,
  DOI: `10.1016/j.tcs.2009.06.014`.
- J. C. Baez, J. Master, *Open Petri nets*, Mathematical Structures in Computer Science **30**
  (2020), no. 3, 314–341, DOI: `10.1017/s0960129520000043`.
- R. B. Bapat, *Graphs and Matrices*, Springer, 2010, DOI: `10.1007/978-1-4471-6569-9`.
- A. Berman, R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics **9**, SIAM, 1994, DOI: `10.1137/1.9781611971262`.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib

/-- A weighted Petri net with place index type `P`, transition index type `T`, and arc weights in
`R`, specified by its pre-incidence (input) matrix `pre` and post-incidence (output) matrix
`post`. -/
@[ext]
structure PetriNet (P T R : Type*) where
  /-- Input arc weights from places to transitions (`M⁻`). -/
  pre : Matrix P T R
  /-- Output arc weights from transitions to places (`M⁺`). -/
  post : Matrix P T R

namespace PetriNet

section StructuralPredicates

variable {P T R : Type*}

/-- Net incidence matrix `M = post - pre` of a Petri net. -/
def incidence [Sub R] (N : PetriNet P T R) : Matrix P T R :=
  N.post - N.pre

lemma incidence_apply [Sub R] (N : PetriNet P T R) (p : P) (t : T) :
    N.incidence p t = N.post p t - N.pre p t := by rfl

/-- An elementary Petri net has all pre- and post-incidence entries in `{0, 1}`. -/
def IsElementary [Zero R] [One R] (N : PetriNet P T R) : Prop :=
  (∀ p t, N.pre p t = 0 ∨ N.pre p t = 1) ∧ (∀ p t, N.post p t = 0 ∨ N.post p t = 1)

lemma isElementary_iff [Zero R] [One R] (N : PetriNet P T R) :
    N.IsElementary ↔
      (∀ p t, N.pre p t = 0 ∨ N.pre p t = 1) ∧ (∀ p t, N.post p t = 0 ∨ N.post p t = 1) :=
  Iff.rfl

/-- A Petri net is place-conservative if every transition has equal total input and output arc
weights (`∑ p, post p t = ∑ p, pre p t`). -/
def IsPlaceConservative [AddCommMonoid R] [Fintype P] (N : PetriNet P T R) : Prop :=
  ∀ t : T, ∑ p : P, N.post p t = ∑ p : P, N.pre p t

lemma isPlaceConservative_iff [AddCommMonoid R] [Fintype P] (N : PetriNet P T R) :
    N.IsPlaceConservative ↔ ∀ t : T, ∑ p : P, N.post p t = ∑ p : P, N.pre p t := Iff.rfl

/-- Equivalent characterization of place conservation via vanishing column sums of `incidence`. -/
theorem isPlaceConservative_iff_sum_incidence_eq_zero [AddCommGroup R] [Fintype P]
    (N : PetriNet P T R) :
    N.IsPlaceConservative ↔ ∀ t : T, ∑ p : P, N.incidence p t = 0 := by
  rw [isPlaceConservative_iff]
  refine forall_congr' fun t ↦ ?_
  simp only [incidence_apply, Finset.sum_sub_distrib, sub_eq_zero]

/-- A Petri net has unit transition weights if every transition consumes total weight `1` and
produces total weight `1`. -/
def IsUnitWeight [AddCommMonoid R] [One R] [Fintype P] (N : PetriNet P T R) : Prop :=
  (∀ t : T, ∑ p : P, N.pre p t = 1) ∧ (∀ t : T, ∑ p : P, N.post p t = 1)

lemma isUnitWeight_iff [AddCommMonoid R] [One R] [Fintype P] (N : PetriNet P T R) :
    N.IsUnitWeight ↔ (∀ t : T, ∑ p : P, N.pre p t = 1) ∧ (∀ t : T, ∑ p : P, N.post p t = 1) :=
  Iff.rfl

/-- Every unit-weight Petri net is place-conservative. -/
theorem IsUnitWeight.isPlaceConservative [AddCommMonoid R] [One R] [Fintype P]
    {N : PetriNet P T R} (hN : N.IsUnitWeight) : N.IsPlaceConservative :=
  fun t ↦ (hN.2 t).trans (hN.1 t).symm

/-- Dual (arc-reversed) Petri net obtained by swapping `pre` and `post`. -/
def dual (N : PetriNet P T R) : PetriNet P T R :=
  ⟨N.post, N.pre⟩

@[simp, grind =]
lemma dual_pre (N : PetriNet P T R) : N.dual.pre = N.post := by rfl

@[simp, grind =]
lemma dual_post (N : PetriNet P T R) : N.dual.post = N.pre := by rfl

@[simp, grind =]
lemma dual_dual (N : PetriNet P T R) : N.dual.dual = N := by
  ext <;> rfl

@[simp, grind =]
lemma dual_incidence [AddCommGroup R] (N : PetriNet P T R) : N.dual.incidence = -N.incidence := by
  ext p t; simp [incidence_apply]

theorem isElementary_dual_iff [Zero R] [One R] (N : PetriNet P T R) :
    N.dual.IsElementary ↔ N.IsElementary := by
  simp only [isElementary_iff, dual_pre, dual_post, and_comm]

theorem isPlaceConservative_dual_iff [AddCommMonoid R] [Fintype P] (N : PetriNet P T R) :
    N.dual.IsPlaceConservative ↔ N.IsPlaceConservative := by
  simp only [isPlaceConservative_iff, dual_pre, dual_post, eq_comm]

theorem isUnitWeight_dual_iff [AddCommMonoid R] [One R] [Fintype P] (N : PetriNet P T R) :
    N.dual.IsUnitWeight ↔ N.IsUnitWeight := by
  simp only [isUnitWeight_iff, dual_pre, dual_post, and_comm]

end StructuralPredicates

section StepOperatorsAndInvariants

variable {P T R : Type*} [CommRing R]

/-- Place-marking state transition operator over step duration `dt` with input firing vector
`uNeg` and output firing vector `uPos`:
`qB + dt • (N.post *ᵥ uPos) - dt • (N.pre *ᵥ uNeg)`. -/
def stepPlace [Fintype T] (N : PetriNet P T R) (dt : R) (qB : P → R)
    (uNeg uPos : T → R) : P → R :=
  qB + dt • (N.post *ᵥ uPos) - dt • (N.pre *ᵥ uNeg)

lemma stepPlace_apply [Fintype T] (N : PetriNet P T R) (dt : R) (qB : P → R)
    (uNeg uPos : T → R) (p : P) :
    N.stepPlace dt qB uNeg uPos p =
      qB p + dt * (N.post *ᵥ uPos) p - dt * (N.pre *ᵥ uNeg) p := by rfl

@[simp, grind =]
lemma stepPlace_zero_dt [Fintype T] (N : PetriNet P T R) (qB : P → R) (uNeg uPos : T → R) :
    N.stepPlace 0 qB uNeg uPos = qB := by
  ext p; simp [stepPlace_apply]

theorem stepPlace_zero_firing [Fintype T] (N : PetriNet P T R) (dt : R) (qB : P → R) :
    N.stepPlace dt qB 0 0 = qB := by
  ext p; simp [stepPlace_apply]

/-- When input and output firing vectors coincide (`uPos = uNeg = u`), `stepPlace` reduces to
`qB + dt • (N.incidence *ᵥ u)`. -/
@[simp, grind =]
theorem stepPlace_same [Fintype T] (N : PetriNet P T R) (dt : R) (qB : P → R) (u : T → R) :
    N.stepPlace dt qB u u = qB + dt • (N.incidence *ᵥ u) := by
  ext p
  simp only [stepPlace_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, incidence, sub_mulVec,
    Pi.sub_apply]
  ring

/-- Transition-marking state update operator over step duration `dt` with input firing vector
`uNeg` and output firing vector `uPos`: `qE - dt • uPos + dt • uNeg`. -/
def stepTransition (dt : R) (qE uNeg uPos : T → R) : T → R :=
  qE - dt • uPos + dt • uNeg

lemma stepTransition_apply (dt : R) (qE uNeg uPos : T → R) (t : T) :
    stepTransition dt qE uNeg uPos t = qE t - dt * uPos t + dt * uNeg t := by rfl

@[simp, grind =]
lemma stepTransition_zero_dt (qE uNeg uPos : T → R) :
    stepTransition 0 qE uNeg uPos = qE := by
  ext t; simp [stepTransition_apply]

theorem stepTransition_zero_firing (dt : R) (qE : T → R) :
    stepTransition dt qE 0 0 = qE := by
  ext t; simp [stepTransition_apply]

/-- When input and output firing vectors coincide (`uPos = uNeg = u`), `stepTransition` leaves the
transition marking unchanged. -/
@[simp, grind =]
theorem stepTransition_same (dt : R) (qE u : T → R) :
    stepTransition dt qE u u = qE := by
  ext t; simp [stepTransition_apply]

/-- A weight vector `w : P → R` is a $P$-invariant (left nullvector of `incidence`) if
`w ᵥ* N.incidence = 0`. -/
def IsPInvariant [Fintype P] (N : PetriNet P T R) (w : P → R) : Prop :=
  w ᵥ* N.incidence = 0

lemma isPInvariant_iff [Fintype P] (N : PetriNet P T R) (w : P → R) :
    N.IsPInvariant w ↔ w ᵥ* N.incidence = 0 := Iff.rfl

/-- A firing vector `u : T → R` is a $T$-invariant (steady-state flow) if
`N.incidence *ᵥ u = 0`. -/
def IsTInvariant [Fintype T] (N : PetriNet P T R) (u : T → R) : Prop :=
  N.incidence *ᵥ u = 0

lemma isTInvariant_iff [Fintype T] (N : PetriNet P T R) (u : T → R) :
    N.IsTInvariant u ↔ N.incidence *ᵥ u = 0 := Iff.rfl

theorem isPInvariant_dual_iff [Fintype P] (N : PetriNet P T R) (w : P → R) :
    N.dual.IsPInvariant w ↔ N.IsPInvariant w := by
  simp [isPInvariant_iff, vecMul_neg]

theorem isTInvariant_dual_iff [Fintype T] (N : PetriNet P T R) (u : T → R) :
    N.dual.IsTInvariant u ↔ N.IsTInvariant u := by
  simp [isTInvariant_iff, neg_mulVec]

/-- Every $P$-invariant `w` preserves the weighted token sum `w ⬝ᵥ qB` under any symmetric firing
step `u`. -/
theorem dotProduct_stepPlace_eq_of_isPInvariant [Fintype P] [Fintype T]
    {N : PetriNet P T R} {w : P → R} (hw : N.IsPInvariant w) (dt : R) (qB : P → R)
    (u : T → R) :
    w ⬝ᵥ N.stepPlace dt qB u u = w ⬝ᵥ qB := by
  rw [isPInvariant_iff] at hw
  rw [stepPlace_same, dotProduct_add, dotProduct_smul, dotProduct_mulVec, hw, zero_dotProduct,
    smul_zero, add_zero]

/-- In a place-conservative Petri net, symmetric firing steps preserve the total token count
`∑ p, qB p`. -/
theorem sum_stepPlace_eq_of_isPlaceConservative [Fintype P] [Fintype T]
    {N : PetriNet P T R} (hN : N.IsPlaceConservative) (dt : R) (qB : P → R) (u : T → R) :
    ∑ p : P, N.stepPlace dt qB u u p = ∑ p : P, qB p := by
  have hw : N.IsPInvariant (fun _ ↦ (1 : R)) := by
    rw [isPInvariant_iff]
    ext t
    simp only [vecMul, dotProduct, one_mul, Pi.zero_apply]
    exact (isPlaceConservative_iff_sum_incidence_eq_zero N).mp hN t
  simpa only [dotProduct, one_mul] using dotProduct_stepPlace_eq_of_isPInvariant hw dt qB u

/-- For any $T$-invariant `u`, symmetric firing leaves every place marking invariant. -/
theorem stepPlace_eq_self_of_isTInvariant [Fintype T]
    {N : PetriNet P T R} {u : T → R} (hu : N.IsTInvariant u) (dt : R) (qB : P → R) :
    N.stepPlace dt qB u u = qB := by
  rw [isTInvariant_iff] at hu
  rw [stepPlace_same, hu, smul_zero, add_zero]

/-- Combined place-plus-transition token conservation in a single step: for any unit-weight Petri
net, the sum of all place tokens and all transition tokens is preserved even when `uNeg ≠ uPos`. -/
theorem sum_stepPlace_add_sum_stepTransition [Fintype P] [Fintype T]
    {N : PetriNet P T R} (hN : N.IsUnitWeight) (dt : R) (qB : P → R) (qE uNeg uPos : T → R) :
    (∑ p : P, N.stepPlace dt qB uNeg uPos p) + (∑ t : T, stepTransition dt qE uNeg uPos t) =
      (∑ p : P, qB p) + (∑ t : T, qE t) := by
  have hpost : ∑ p : P, (N.post *ᵥ uPos) p = ∑ t : T, uPos t := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_mul, hN.2 t, one_mul]
  have hpre : ∑ p : P, (N.pre *ᵥ uNeg) p = ∑ t : T, uNeg t := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_mul, hN.1 t, one_mul]
  simp only [stepPlace_apply, stepTransition_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hpost, hpre]
  ring

end StepOperatorsAndInvariants

section Witnesses

private def cyclePreFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

private def cyclePostFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def cyclePetriNetFin2 : PetriNet (Fin 2) (Fin 2) ℝ :=
  ⟨cyclePreFin2, cyclePostFin2⟩

/-- Concrete non-degenerate `Fin 2` witness: an elementary unit-weight two-place cycle Petri net
admitting both a positive $P$-invariant and a positive $T$-invariant, and preserving combined
place-plus-transition tokens under distinct input/output firing vectors. -/
theorem exists_conservative_cycle_petriNet_fin2 :
    ∃ N : PetriNet (Fin 2) (Fin 2) ℝ,
      N.IsElementary ∧
      N.IsUnitWeight ∧
      N.IsPlaceConservative ∧
      N.IsPInvariant (fun _ ↦ 1) ∧
      N.IsTInvariant (fun _ ↦ 1) ∧
      (∑ p, N.stepPlace 1 ![3, 2] ![1, 0] ![0, 1] p) +
        (∑ t, stepTransition 1 ![1, 1] ![1, 0] ![0, 1] t) = 7 := by
  refine ⟨cyclePetriNetFin2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isElementary_iff]
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2]
  · rw [isUnitWeight_iff]
    constructor <;> intro t <;> fin_cases t <;>
      simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2]
  · rw [isPlaceConservative_iff]
    intro t; fin_cases t <;> simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2]
  · rw [isPInvariant_iff]
    ext t; fin_cases t <;>
      simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2, incidence_apply, vecMul, dotProduct]
  · rw [isTInvariant_iff]
    ext p; fin_cases p <;>
      simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2, incidence_apply, mulVec, dotProduct]
  · simp [cyclePetriNetFin2, cyclePreFin2, cyclePostFin2, stepPlace_apply, stepTransition_apply,
      mulVec, dotProduct]
    norm_num

private def sourceSinkPreFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def sourceSinkPostFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Sharpness witness: an elementary Petri net with a boundary source transition that is not
place-conservative and strictly increases total place tokens on symmetric firing. -/
theorem exists_nonconservative_petriNet_fin2 :
    ∃ N : PetriNet (Fin 2) (Fin 2) ℝ,
      N.IsElementary ∧
      ¬ N.IsPlaceConservative ∧
      ∑ p, N.stepPlace 1 ![2, 1] ![1, 0] ![1, 0] p ≠ ∑ p : Fin 2, (![2, 1] : Fin 2 → ℝ) p := by
  refine ⟨⟨sourceSinkPreFin2, sourceSinkPostFin2⟩, ?_, ?_, ?_⟩
  · rw [isElementary_iff]
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [sourceSinkPreFin2, sourceSinkPostFin2]
  · intro hcons
    rw [isPlaceConservative_iff] at hcons
    have h0 := hcons 0
    simp [sourceSinkPreFin2, sourceSinkPostFin2] at h0
  · simp [sourceSinkPreFin2, sourceSinkPostFin2, stepPlace_apply, mulVec, dotProduct]

end Witnesses

end PetriNet

end PaperLib
