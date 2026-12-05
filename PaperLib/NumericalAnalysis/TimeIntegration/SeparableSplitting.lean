module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Separable Symplectic Splitting Integrators
Canonical phase-space splitting integrators on product spaces `P × Q`: nonlinear drift and kick
shears, multi-stage splitting schemes encoded via `List (R ⊕ R)`, substep concatenation, exact
time-reversibility of palindromic schemes, classical leapfrog and Laskar–Robutel $\mathcal{SABA}$ /
$\mathcal{SBAB}$ families (including $5$-point Gauss–Lobatto $\mathcal{SBAB}_4$), Fréchet
symplecticity on inner-product phase spaces `E × E`, stage evaluation cost accounting, and
non-vacuity separation witnesses.

## Main declarations
- `SeparableSplitting.driftStep`, `SeparableSplitting.kickStep`,
  `SeparableSplitting.driftStep_driftStep`, `SeparableSplitting.kickStep_kickStep`,
  `SeparableSplitting.driftStep_neg_comp_driftStep`,
  `SeparableSplitting.kickStep_neg_comp_kickStep`.
- `SeparableSplitting.elemStage`, `SeparableSplitting.splittingStep`,
  `SeparableSplitting.substepConcatStep`, `SeparableSplitting.IsConsistentWeights`,
  `SeparableSplitting.IsTimeSymmetricWeights`, `SeparableSplitting.splittingStep_reverse_neg`,
  `SeparableSplitting.IsTimeSymmetricWeights.splittingStep_neg_self`,
  `SeparableSplitting.IsTimeSymmetricWeights.substepConcatStep_neg_self`.
- `SeparableSplitting.leapfrogDKDWeights`, `SeparableSplitting.leapfrogKDKWeights`,
  `SeparableSplitting.splittingStep_leapfrogDKD`, `SeparableSplitting.splittingStep_leapfrogKDK`,
  `SeparableSplitting.sabaStages`, `SeparableSplitting.sbabStages`,
  `SeparableSplitting.sbab4DriftList`, `SeparableSplitting.sbab4KickList`,
  `SeparableSplitting.sbab4Weights`, `SeparableSplitting.sbab4Weights_pos`,
  `SeparableSplitting.isConsistentWeights_sbab4Weights`,
  `SeparableSplitting.isTimeSymmetricWeights_sbab4Weights`.
- `SeparableSplitting.pairingSymplecticForm`, `SeparableSplitting.IsSymplecticLinear`,
  `SeparableSplitting.IsSymplecticFDerivAt`, `SeparableSplitting.isSymplecticFDerivAt_driftStep`,
  `SeparableSplitting.isSymplecticFDerivAt_kickStep`,
  `SeparableSplitting.isSymplecticFDerivAt_splittingStep`,
  `SeparableSplitting.isSymplecticFDerivAt_substepConcatStep`.
- `SeparableSplitting.driftCount`, `SeparableSplitting.kickCount`,
  `SeparableSplitting.stageEvalCost`, `SeparableSplitting.parallelSubstepCost`,
  `SeparableSplitting.correctorSubstepCost`, `SeparableSplitting.stageEvalCost_sbab4Weights`,
  `SeparableSplitting.parallelSubstepCost_sbab4Weights`,
  `SeparableSplitting.correctorSubstepCost_sbab4Weights`,
  `SeparableSplitting.not_isConsistentWeights_nil`,
  `SeparableSplitting.not_isTimeSymmetricWeights_lieTrotter`,
  `SeparableSplitting.not_isSymplecticLinear_scaleLeft`,
  `SeparableSplitting.not_isSymplecticFDerivAt_scaleLeft`,
  `SeparableSplitting.exists_splittingStep_lieTrotter_not_reversible`.
-/

@[expose] public section

namespace SeparableSplitting

/-! ### 1. Nonlinear Drift and Kick Shear Maps -/

section DriftDefs
variable {R P Q : Type*} [Add Q] [SMul R Q] (drift : P → Q)
/-- Nonlinear drift shear map `(p, q) ↦ (p, q + h • drift p)` on `P × Q`. -/
def driftStep (h : R) (z : P × Q) : P × Q := (z.1, z.2 + h • drift z.1)

lemma driftStep_def (h : R) (z : P × Q) : driftStep drift h z = (z.1, z.2 + h • drift z.1) := rfl

@[simp, grind =] lemma driftStep_fst (h : R) (z : P × Q) : (driftStep drift h z).1 = z.1 := rfl

@[simp, grind =] lemma driftStep_snd (h : R) (z : P × Q) :
    (driftStep drift h z).2 = z.2 + h • drift z.1 := rfl
end DriftDefs

section KickDefs
variable {R P Q : Type*} [Add P] [SMul R P] (kick : Q → P)
/-- Nonlinear kick shear map `(p, q) ↦ (p + h • kick q, q)` on `P × Q`. -/
def kickStep (h : R) (z : P × Q) : P × Q := (z.1 + h • kick z.2, z.2)

lemma kickStep_def (h : R) (z : P × Q) : kickStep kick h z = (z.1 + h • kick z.2, z.2) := rfl

@[simp, grind =] lemma kickStep_fst (h : R) (z : P × Q) :
    (kickStep kick h z).1 = z.1 + h • kick z.2 := rfl

@[simp, grind =] lemma kickStep_snd (h : R) (z : P × Q) : (kickStep kick h z).2 = z.2 := rfl
end KickDefs

section DriftSemigroup
variable {R P Q : Type*} [Semiring R] [AddCommMonoid Q] [Module R Q] (drift : P → Q)
/-- A zero-step drift shear is the identity on every phase-space point. -/
@[simp, grind =] theorem driftStep_zero_apply (z : P × Q) :
    driftStep drift (0 : R) z = z := by ext <;> simp

/-- Function-level zero-step identity `driftStep drift 0 = id`. -/
theorem driftStep_zero : driftStep drift (0 : R) = id := funext (driftStep_zero_apply drift)

/-- Additive semigroup law for successive drift shears along the same vector field. -/
theorem driftStep_driftStep (h₁ h₂ : R) (z : P × Q) :
    driftStep drift h₁ (driftStep drift h₂ z) = driftStep drift (h₁ + h₂) z := by
  ext; · rfl
  · simp only [driftStep_snd, driftStep_fst, add_smul]; rw [add_assoc, add_comm (h₂ • drift z.1)]

/-- Composition form of the drift shear semigroup law. -/
theorem driftStep_comp_driftStep (h₁ h₂ : R) :
    driftStep drift h₁ ∘ driftStep drift h₂ = driftStep drift (h₁ + h₂) :=
  funext (driftStep_driftStep drift h₁ h₂)
end DriftSemigroup

section KickSemigroup
variable {R P Q : Type*} [Semiring R] [AddCommMonoid P] [Module R P] (kick : Q → P)
/-- A zero-step kick shear is the identity on every phase-space point. -/
@[simp, grind =] theorem kickStep_zero_apply (z : P × Q) :
    kickStep kick (0 : R) z = z := by ext <;> simp

/-- Function-level zero-step identity `kickStep kick 0 = id`. -/
theorem kickStep_zero : kickStep kick (0 : R) = id := funext (kickStep_zero_apply kick)

/-- Additive semigroup law for successive kick shears along the same vector field. -/
theorem kickStep_kickStep (h₁ h₂ : R) (z : P × Q) :
    kickStep kick h₁ (kickStep kick h₂ z) = kickStep kick (h₁ + h₂) z := by
  ext
  · simp only [kickStep_fst, kickStep_snd, add_smul]; rw [add_assoc, add_comm (h₂ • kick z.2)]
  · rfl

/-- Composition form of the kick shear semigroup law. -/
theorem kickStep_comp_kickStep (h₁ h₂ : R) :
    kickStep kick h₁ ∘ kickStep kick h₂ = kickStep kick (h₁ + h₂) :=
  funext (kickStep_kickStep kick h₁ h₂)
end KickSemigroup

section DriftGroup
variable {R P Q : Type*} [Ring R] [AddCommGroup Q] [Module R Q] (drift : P → Q)
/-- Left inverse cancellation for a drift shear with negated step size. -/
@[simp, grind =] theorem driftStep_neg_driftStep (h : R) (z : P × Q) :
    driftStep drift (-h) (driftStep drift h z) = z := by
  rw [driftStep_driftStep, neg_add_cancel, driftStep_zero_apply]

/-- Right inverse cancellation for a drift shear with negated step size. -/
@[simp, grind =] theorem driftStep_driftStep_neg (h : R) (z : P × Q) :
    driftStep drift h (driftStep drift (-h) z) = z := by
  rw [driftStep_driftStep, add_neg_cancel, driftStep_zero_apply]

/-- Exact left inverse of `driftStep drift h` in function composition form. -/
theorem driftStep_neg_comp_driftStep (h : R) :
    driftStep drift (-h) ∘ driftStep drift h = id := funext (driftStep_neg_driftStep drift h)

/-- Exact right inverse of `driftStep drift h` in function composition form. -/
theorem driftStep_comp_driftStep_neg (h : R) :
    driftStep drift h ∘ driftStep drift (-h) = id := funext (driftStep_driftStep_neg drift h)
end DriftGroup

section KickGroup
variable {R P Q : Type*} [Ring R] [AddCommGroup P] [Module R P] (kick : Q → P)
/-- Left inverse cancellation for a kick shear with negated step size. -/
@[simp, grind =] theorem kickStep_neg_kickStep (h : R) (z : P × Q) :
    kickStep kick (-h) (kickStep kick h z) = z := by
  rw [kickStep_kickStep, neg_add_cancel, kickStep_zero_apply]

/-- Right inverse cancellation for a kick shear with negated step size. -/
@[simp, grind =] theorem kickStep_kickStep_neg (h : R) (z : P × Q) :
    kickStep kick h (kickStep kick (-h) z) = z := by
  rw [kickStep_kickStep, add_neg_cancel, kickStep_zero_apply]

/-- Exact left inverse of `kickStep kick h` in function composition form. -/
theorem kickStep_neg_comp_kickStep (h : R) :
    kickStep kick (-h) ∘ kickStep kick h = id := funext (kickStep_neg_kickStep kick h)

/-- Exact right inverse of `kickStep kick h` in function composition form. -/
theorem kickStep_comp_kickStep_neg (h : R) :
    kickStep kick h ∘ kickStep kick (-h) = id := funext (kickStep_kickStep_neg kick h)
end KickGroup

/-! ### 2. Multi-Stage Splitting Schemes and Substep Concatenation -/

section MultiStageOps
variable {R P Q : Type*} [Mul R] [Add P] [Add Q] [SMul R P] [SMul R Q]
  (drift : P → Q) (kick : Q → P)
/-- Elementary splitting stage encoded by `R ⊕ R`: `Sum.inl c` applies a drift shear of weight `c`,
and `Sum.inr d` applies a kick shear of weight `d`. -/
def elemStage (h : R) : R ⊕ R → P × Q → P × Q
  | Sum.inl c => driftStep drift (c * h)
  | Sum.inr d => kickStep kick (d * h)

lemma elemStage_def (h : R) :
    elemStage drift kick h =
      Sum.elim (fun c ↦ driftStep drift (c * h)) (fun d ↦ kickStep kick (d * h)) := by
  funext st; cases st <;> rfl

@[simp, grind =] lemma elemStage_inl (h c : R) (z : P × Q) :
    elemStage drift kick h (Sum.inl c) z = driftStep drift (c * h) z := rfl

@[simp, grind =] lemma elemStage_inr (h d : R) (z : P × Q) :
    elemStage drift kick h (Sum.inr d) z = kickStep kick (d * h) z := rfl

/-- Multi-stage splitting step obtained by folding `stages : List (R ⊕ R)` left to right. -/
def splittingStep (stages : List (R ⊕ R)) (h : R) (z : P × Q) : P × Q :=
  stages.foldl (fun w st ↦ elemStage drift kick h st w) z

lemma splittingStep_def (stages : List (R ⊕ R)) (h : R) (z : P × Q) :
    splittingStep drift kick stages h z =
      stages.foldl (fun w st ↦ elemStage drift kick h st w) z := rfl

@[simp, grind =] lemma splittingStep_nil (h : R) (z : P × Q) :
    splittingStep drift kick [] h z = z := rfl

@[simp, grind =] lemma splittingStep_cons (st : R ⊕ R) (stages : List (R ⊕ R)) (h : R) (z : P × Q) :
    splittingStep drift kick (st :: stages) h z =
      splittingStep drift kick stages h (elemStage drift kick h st z) := rfl

/-- Appending two stage lists composes their splitting maps sequentially. -/
theorem splittingStep_append (s₁ s₂ : List (R ⊕ R)) (h : R) (z : P × Q) :
    splittingStep drift kick (s₁ ++ s₂) h z =
      splittingStep drift kick s₂ h (splittingStep drift kick s₁ h z) := by
  simp [splittingStep_def, List.foldl_append]

/-- Concatenation of `j` consecutive substeps of `splittingStep drift kick stages h`. -/
def substepConcatStep (stages : List (R ⊕ R)) (j : ℕ) (h : R) (z : P × Q) : P × Q :=
  (splittingStep drift kick stages h)^[j] z

lemma substepConcatStep_def (stages : List (R ⊕ R)) (j : ℕ) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages j h z = (splittingStep drift kick stages h)^[j] z := rfl

@[simp, grind =] lemma substepConcatStep_zero (stages : List (R ⊕ R)) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages 0 h z = z := rfl

@[simp, grind =] lemma substepConcatStep_one (stages : List (R ⊕ R)) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages 1 h z = splittingStep drift kick stages h z := rfl

/-- Successor recurrence for substep concatenation. -/
theorem substepConcatStep_succ (stages : List (R ⊕ R)) (j : ℕ) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages (j + 1) h z =
      splittingStep drift kick stages h (substepConcatStep drift kick stages j h z) :=
  Function.iterate_succ_apply' (splittingStep drift kick stages h) j z

/-- Additivity of substep concatenation counts. -/
theorem substepConcatStep_add (stages : List (R ⊕ R)) (j₁ j₂ : ℕ) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages (j₁ + j₂) h z =
      substepConcatStep drift kick stages j₁ h (substepConcatStep drift kick stages j₂ h z) :=
  Function.iterate_add_apply (splittingStep drift kick stages h) j₁ j₂ z
end MultiStageOps

section WeightPredicates
variable {R : Type*}
/-- First-order consistency of a splitting weight list: drift and kick weights each sum to `1`. -/
def IsConsistentWeights [AddMonoid R] [One R] (stages : List (R ⊕ R)) : Prop :=
  (stages.map (Sum.elim id (fun _ ↦ (0 : R)))).sum = 1 ∧
    (stages.map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = 1

lemma isConsistentWeights_def [AddMonoid R] [One R] (stages : List (R ⊕ R)) :
    IsConsistentWeights stages =
      ((stages.map (Sum.elim id (fun _ ↦ (0 : R)))).sum = 1 ∧
        (stages.map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = 1) := rfl

@[simp, grind =] lemma isConsistentWeights_iff [AddMonoid R] [One R] {stages : List (R ⊕ R)} :
    IsConsistentWeights stages ↔
      (stages.map (Sum.elim id (fun _ ↦ (0 : R)))).sum = 1 ∧
        (stages.map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = 1 := Iff.rfl

/-- Palindromic time-symmetry of a splitting weight list: `stages.reverse = stages`. -/
def IsTimeSymmetricWeights (stages : List (R ⊕ R)) : Prop := stages.reverse = stages

lemma isTimeSymmetricWeights_def (stages : List (R ⊕ R)) :
    IsTimeSymmetricWeights stages = (stages.reverse = stages) := rfl

@[simp, grind =] lemma isTimeSymmetricWeights_iff {stages : List (R ⊕ R)} :
    IsTimeSymmetricWeights stages ↔ stages.reverse = stages := Iff.rfl
end WeightPredicates

section MultiStageAlgebra
variable {R P Q : Type*} [Semiring R] [AddCommMonoid P] [AddCommMonoid Q]
  [Module R P] [Module R Q] (drift : P → Q) (kick : Q → P)
/-- At step size `0`, every elementary stage reduces to the identity. -/
@[simp, grind =] theorem elemStage_zero (st : R ⊕ R) (z : P × Q) :
    elemStage drift kick (0 : R) st z = z := by cases st <;> simp

/-- At step size `0`, every multi-stage splitting map reduces to the identity. -/
@[simp, grind =] theorem splittingStep_zero (stages : List (R ⊕ R)) (z : P × Q) :
    splittingStep drift kick stages (0 : R) z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]

/-- At step size `0`, substep concatenation of any length reduces to the identity. -/
@[simp, grind =] theorem substepConcatStep_step_zero (stages : List (R ⊕ R)) (j : ℕ) (z : P × Q) :
    substepConcatStep drift kick stages j (0 : R) z = z := by
  induction j with | zero => rfl | succ _ ih => rw [substepConcatStep_succ, ih, splittingStep_zero]
end MultiStageAlgebra

section TimeReversibility
variable {R P Q : Type*} [Ring R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
/-- Left inverse cancellation of an elementary stage at negated step size. -/
@[simp, grind =] theorem elemStage_neg_elemStage (drift : P → Q) (kick : Q → P) (h : R)
    (st : R ⊕ R) (z : P × Q) : elemStage drift kick (-h) st (elemStage drift kick h st z) = z := by
  cases st with
  | inl c => simp only [elemStage_inl, mul_neg]; exact driftStep_neg_driftStep drift (c * h) z
  | inr d => simp only [elemStage_inr, mul_neg]; exact kickStep_neg_kickStep kick (d * h) z

/-- Right inverse cancellation of an elementary stage at negated step size. -/
@[simp, grind =] theorem elemStage_elemStage_neg (drift : P → Q) (kick : Q → P) (h : R)
    (st : R ⊕ R) (z : P × Q) : elemStage drift kick h st (elemStage drift kick (-h) st z) = z := by
  simpa using elemStage_neg_elemStage drift kick (-h) st z

/-- Exact adjoint inversion: the reversed stage list at `-h` inverts the forward step at `h`. -/
theorem splittingStep_reverse_neg (drift : P → Q) (kick : Q → P) (stages : List (R ⊕ R))
    (h : R) (z : P × Q) :
    splittingStep drift kick stages.reverse (-h) (splittingStep drift kick stages h z) = z := by
  induction stages generalizing z with
  | nil => rfl
  | cons st _ ih =>
    simp only [List.reverse_cons, splittingStep_cons, splittingStep_append, splittingStep_nil]
    rw [ih (elemStage drift kick h st z), elemStage_neg_elemStage]

/-- Exact time-reversibility of a palindromic splitting scheme. -/
theorem IsTimeSymmetricWeights.splittingStep_neg_self {stages : List (R ⊕ R)}
    (hsym : IsTimeSymmetricWeights stages) (drift : P → Q) (kick : Q → P) (h : R) (z : P × Q) :
    splittingStep drift kick stages (-h) (splittingStep drift kick stages h z) = z := by
  rw [isTimeSymmetricWeights_iff] at hsym
  have hrev := splittingStep_reverse_neg drift kick stages h z
  rwa [hsym] at hrev

/-- Exact backward-then-forward cancellation for a palindromic splitting scheme. -/
theorem IsTimeSymmetricWeights.splittingStep_self_neg {stages : List (R ⊕ R)}
    (hsym : IsTimeSymmetricWeights stages) (drift : P → Q) (kick : Q → P) (h : R) (z : P × Q) :
    splittingStep drift kick stages h (splittingStep drift kick stages (-h) z) = z := by
  simpa using hsym.splittingStep_neg_self drift kick (-h) z

/-- Function-composition time-reversibility of a palindromic splitting scheme. -/
theorem IsTimeSymmetricWeights.splittingStep_neg_comp_self {stages : List (R ⊕ R)}
    (hsym : IsTimeSymmetricWeights stages) (drift : P → Q) (kick : Q → P) (h : R) :
    splittingStep drift kick stages (-h) ∘ splittingStep drift kick stages h = id :=
  funext (hsym.splittingStep_neg_self drift kick h)

/-- Exact time-reversibility of `j`-substep concatenation for any palindromic splitting scheme. -/
theorem IsTimeSymmetricWeights.substepConcatStep_neg_self {stages : List (R ⊕ R)}
    (hsym : IsTimeSymmetricWeights stages) (drift : P → Q) (kick : Q → P)
    (j : ℕ) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages j (-h) (substepConcatStep drift kick stages j h z) = z := by
  induction j generalizing z with
  | zero => rfl
  | succ _ ih =>
    rw [substepConcatStep_def, Function.iterate_succ_apply, ← substepConcatStep_def,
      substepConcatStep_succ, hsym.splittingStep_neg_self, ih]

/-- Backward-then-forward cancellation for `j`-substep concatenation of a palindromic scheme. -/
theorem IsTimeSymmetricWeights.substepConcatStep_self_neg {stages : List (R ⊕ R)}
    (hsym : IsTimeSymmetricWeights stages) (drift : P → Q) (kick : Q → P)
    (j : ℕ) (h : R) (z : P × Q) :
    substepConcatStep drift kick stages j h (substepConcatStep drift kick stages j (-h) z) = z := by
  simpa using hsym.substepConcatStep_neg_self drift kick j (-h) z
end TimeReversibility

/-! ### 3. Leapfrog, $\mathcal{SABA}$/$\mathcal{SBAB}$ Interleavings, and $\mathcal{SBAB}_4$ -/

section CanonicalSchemes
/-- Classical second-order Störmer–Verlet / leapfrog drift–kick–drift (DKD) weights. -/
noncomputable def leapfrogDKDWeights : List (ℝ ⊕ ℝ) := [Sum.inl (1 / 2), Sum.inr 1, Sum.inl (1 / 2)]

lemma leapfrogDKDWeights_def :
    leapfrogDKDWeights = [Sum.inl (1 / 2), Sum.inr 1, Sum.inl (1 / 2)] := rfl

/-- Classical second-order Störmer–Verlet / leapfrog kick–drift–kick (KDK) weights. -/
noncomputable def leapfrogKDKWeights : List (ℝ ⊕ ℝ) := [Sum.inr (1 / 2), Sum.inl 1, Sum.inr (1 / 2)]

lemma leapfrogKDKWeights_def :
    leapfrogKDKWeights = [Sum.inr (1 / 2), Sum.inl 1, Sum.inr (1 / 2)] := rfl

/-- The leapfrog DKD scheme is first-order consistent. -/
theorem isConsistentWeights_leapfrogDKDWeights : IsConsistentWeights leapfrogDKDWeights := by
  rw [isConsistentWeights_iff, leapfrogDKDWeights_def]; constructor <;> norm_num

/-- The leapfrog DKD scheme is palindromic (time-symmetric). -/
theorem isTimeSymmetricWeights_leapfrogDKDWeights : IsTimeSymmetricWeights leapfrogDKDWeights := rfl

/-- The leapfrog KDK scheme is first-order consistent. -/
theorem isConsistentWeights_leapfrogKDKWeights : IsConsistentWeights leapfrogKDKWeights := by
  rw [isConsistentWeights_iff, leapfrogKDKWeights_def]; constructor <;> norm_num

/-- The leapfrog KDK scheme is palindromic (time-symmetric). -/
theorem isTimeSymmetricWeights_leapfrogKDKWeights : IsTimeSymmetricWeights leapfrogKDKWeights := rfl

/-- Closed-form coordinate update of the drift–kick–drift (DKD) leapfrog integrator. -/
theorem splittingStep_leapfrogDKD {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    splittingStep drift kick leapfrogDKDWeights h z =
      let qMid := z.2 + ((1 / 2 : ℝ) * h) • drift z.1
      let pNext := z.1 + h • kick qMid
      (pNext, qMid + ((1 / 2 : ℝ) * h) • drift pNext) := by
  simp [leapfrogDKDWeights_def, driftStep_def, kickStep_def]

/-- Closed-form coordinate update of the kick–drift–kick (KDK) leapfrog integrator. -/
theorem splittingStep_leapfrogKDK {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    splittingStep drift kick leapfrogKDKWeights h z =
      let pMid := z.1 + ((1 / 2 : ℝ) * h) • kick z.2
      let qNext := z.2 + h • drift pMid
      (pMid + ((1 / 2 : ℝ) * h) • kick qNext, qNext) := by
  simp [leapfrogKDKWeights_def, driftStep_def, kickStep_def]

section Interleaving
variable {R : Type*}
/-- Interleaved $\mathcal{SABA}$-type stage sequence starting with drift weights `c` and
alternating with kick weights `d`. -/
def sabaStages : List R → List R → List (R ⊕ R)
  | [], ds => ds.map Sum.inr
  | c :: cs, [] => (c :: cs).map Sum.inl
  | c :: cs, d :: ds => Sum.inl c :: Sum.inr d :: sabaStages cs ds

/-- Interleaved $\mathcal{SBAB}$-type stage sequence starting with kick weights `d` and
alternating with drift weights `c`, defined as `(sabaStages d c).map Sum.swap`. -/
def sbabStages (d c : List R) : List (R ⊕ R) := (sabaStages d c).map Sum.swap

lemma sbabStages_def (d c : List R) : sbabStages d c = (sabaStages d c).map Sum.swap := rfl

@[simp, grind =] lemma sabaStages_nil_left (ds : List R) :
    sabaStages [] ds = ds.map Sum.inr := rfl

@[simp, grind =] lemma sabaStages_cons_nil (c : R) (cs : List R) :
    sabaStages (c :: cs) [] = (c :: cs).map Sum.inl := rfl

@[simp, grind =] lemma sabaStages_cons_cons (c : R) (cs : List R) (d : R) (ds : List R) :
    sabaStages (c :: cs) (d :: ds) = Sum.inl c :: Sum.inr d :: sabaStages cs ds := rfl

@[simp, grind =] lemma sbabStages_nil_left (cs : List R) :
    sbabStages [] cs = cs.map Sum.inl := by simp [sbabStages_def, List.map_map, Function.comp_def]

@[simp, grind =] lemma sbabStages_cons_nil (d : R) (ds : List R) :
    sbabStages (d :: ds) [] = (d :: ds).map Sum.inr := by
  simp [sbabStages_def, List.map_map, Function.comp_def]

@[simp, grind =] lemma sbabStages_cons_cons (d : R) (ds : List R) (c : R) (cs : List R) :
    sbabStages (d :: ds) (c :: cs) = Sum.inr d :: Sum.inl c :: sbabStages ds cs := rfl

private lemma map_sum_elim_left_zero [AddMonoid R] (xs : List R) :
    ((xs.map Sum.inr).map (Sum.elim id (fun _ ↦ (0 : R)))).sum = 0 := by induction xs <;> simp

private lemma map_sum_elim_right_zero [AddMonoid R] (xs : List R) :
    ((xs.map Sum.inl).map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = 0 := by induction xs <;> simp

/-- Drift weight sum of `sabaStages c d` equals `c.sum`. -/
theorem sum_drift_sabaStages [AddMonoid R] (c d : List R) :
    ((sabaStages c d).map (Sum.elim id (fun _ ↦ (0 : R)))).sum = c.sum := by
  induction c generalizing d with
  | nil => exact map_sum_elim_left_zero d
  | cons _ _ ih => cases d with
    | nil => simp [List.map_map, Function.comp_def] | cons _ ys => simp [ih ys]

/-- Kick weight sum of `sabaStages c d` equals `d.sum`. -/
theorem sum_kick_sabaStages [AddMonoid R] (c d : List R) :
    ((sabaStages c d).map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = d.sum := by
  induction c generalizing d with
  | nil => simp [List.map_map, Function.comp_def]
  | cons x xs ih => cases d with
    | nil => exact map_sum_elim_right_zero (x :: xs) | cons _ ys => simp [ih ys]

/-- Drift weight sum of `sbabStages d c` equals `c.sum`. -/
theorem sum_drift_sbabStages [AddMonoid R] (d c : List R) :
    ((sbabStages d c).map (Sum.elim id (fun _ ↦ (0 : R)))).sum = c.sum := by
  rw [sbabStages_def, List.map_map]
  have h : ((Sum.elim id (fun _ : R ↦ (0 : R))) ∘ Sum.swap : R ⊕ R → R) =
      Sum.elim (fun _ : R ↦ (0 : R)) id := by funext st; cases st <;> rfl
  rw [h, sum_kick_sabaStages]

/-- Kick weight sum of `sbabStages d c` equals `d.sum`. -/
theorem sum_kick_sbabStages [AddMonoid R] (d c : List R) :
    ((sbabStages d c).map (Sum.elim (fun _ ↦ (0 : R)) id)).sum = d.sum := by
  rw [sbabStages_def, List.map_map]
  have h : ((Sum.elim (fun _ : R ↦ (0 : R)) id) ∘ Sum.swap : R ⊕ R → R) =
      Sum.elim id (fun _ : R ↦ (0 : R)) := by funext st; cases st <;> rfl
  rw [h, sum_drift_sabaStages]

/-- Consistency characterization for `sabaStages c d`. -/
theorem isConsistentWeights_sabaStages_iff [AddMonoid R] [One R] (c d : List R) :
    IsConsistentWeights (sabaStages c d) ↔ c.sum = 1 ∧ d.sum = 1 := by
  simp [IsConsistentWeights, sum_drift_sabaStages, sum_kick_sabaStages]

/-- Consistency characterization for `sbabStages d c`. -/
theorem isConsistentWeights_sbabStages_iff [AddMonoid R] [One R] (d c : List R) :
    IsConsistentWeights (sbabStages d c) ↔ c.sum = 1 ∧ d.sum = 1 := by
  simp [IsConsistentWeights, sum_drift_sbabStages, sum_kick_sbabStages]

private lemma sabaStages_append_singleton (a b : List R) (x y : R)
    (hlen : a.length = b.length + 1) :
    sabaStages (a ++ [x]) (b ++ [y]) = sabaStages a b ++ [Sum.inr y, Sum.inl x] := by
  induction b generalizing a with
  | nil => cases a with | nil => simp at hlen | cons _ as => cases as with
    | nil => rfl | cons _ _ => simp at hlen
  | cons _ bs ih => cases a with
    | nil => simp at hlen | cons _ as => simp [ih as (by simpa using hlen)]

/-- Reversal of `sabaStages c d` when `c.length = d.length + 1`. -/
theorem reverse_sabaStages (c d : List R) (hlen : c.length = d.length + 1) :
    (sabaStages c d).reverse = sabaStages c.reverse d.reverse := by
  induction d generalizing c with
  | nil => cases c with | nil => simp at hlen | cons _ cs => cases cs with
    | nil => rfl | cons _ _ => simp at hlen
  | cons d₀ ds ih => cases c with
    | nil => simp at hlen
    | cons c₀ cs =>
      have hsub : cs.length = ds.length + 1 := by simpa using hlen
      have hrev : cs.reverse.length = ds.reverse.length + 1 := by simpa using hsub
      simp [ih cs hsub, sabaStages_append_singleton cs.reverse ds.reverse c₀ d₀ hrev]

/-- Reversal of `sbabStages d c` when `d.length = c.length + 1`. -/
theorem reverse_sbabStages (d c : List R) (hlen : d.length = c.length + 1) :
    (sbabStages d c).reverse = sbabStages d.reverse c.reverse := by
  rw [sbabStages_def, ← List.map_reverse, reverse_sabaStages d c hlen, sbabStages_def]

/-- A balanced `sabaStages c d` scheme (`c.length = d.length + 1`) with palindromic weight lists
`c` and `d` is time-symmetric. -/
theorem isTimeSymmetricWeights_sabaStages {c d : List R}
    (hlen : c.length = d.length + 1) (hc : c.reverse = c) (hd : d.reverse = d) :
    IsTimeSymmetricWeights (sabaStages c d) := by
  rw [isTimeSymmetricWeights_iff, reverse_sabaStages c d hlen, hc, hd]

/-- A balanced `sbabStages d c` scheme (`d.length = c.length + 1`) with palindromic weight lists
`d` and `c` is time-symmetric. -/
theorem isTimeSymmetricWeights_sbabStages {d c : List R}
    (hlen : d.length = c.length + 1) (hd : d.reverse = d) (hc : c.reverse = c) :
    IsTimeSymmetricWeights (sbabStages d c) := by
  rw [isTimeSymmetricWeights_iff, reverse_sbabStages d c hlen, hd, hc]
end Interleaving

/-- Laskar–Robutel $5$-point Gauss–Lobatto $\mathcal{SBAB}_4$ drift weights. -/
noncomputable def sbab4DriftList : List ℝ :=
  [1 / 2 - Real.sqrt 21 / 14, Real.sqrt 21 / 14, Real.sqrt 21 / 14, 1 / 2 - Real.sqrt 21 / 14]

lemma sbab4DriftList_def :
    sbab4DriftList = [1 / 2 - Real.sqrt 21 / 14, Real.sqrt 21 / 14,
      Real.sqrt 21 / 14, 1 / 2 - Real.sqrt 21 / 14] := rfl

/-- Laskar–Robutel $5$-point Gauss–Lobatto $\mathcal{SBAB}_4$ kick weights. -/
noncomputable def sbab4KickList : List ℝ := [1 / 20, 49 / 180, 16 / 45, 49 / 180, 1 / 20]

lemma sbab4KickList_def : sbab4KickList = [1 / 20, 49 / 180, 16 / 45, 49 / 180, 1 / 20] := rfl

/-- Complete $9$-stage Laskar–Robutel $\mathcal{SBAB}_4$ splitting weights. -/
noncomputable def sbab4Weights : List (ℝ ⊕ ℝ) := sbabStages sbab4KickList sbab4DriftList

lemma sbab4Weights_def : sbab4Weights = sbabStages sbab4KickList sbab4DriftList := rfl

/-- Explicit $9$-element stage expansion of `sbab4Weights`. -/
theorem sbab4Weights_eq :
    sbab4Weights = [Sum.inr (1 / 20), Sum.inl (1 / 2 - Real.sqrt 21 / 14), Sum.inr (49 / 180),
      Sum.inl (Real.sqrt 21 / 14), Sum.inr (16 / 45), Sum.inl (Real.sqrt 21 / 14),
      Sum.inr (49 / 180), Sum.inl (1 / 2 - Real.sqrt 21 / 14), Sum.inr (1 / 20)] := rfl

/-- Equivalence between the $\sqrt{21}/14$ and $\sqrt{3/7}/2$ representations of the interior
$\mathcal{SBAB}_4$ drift weight. -/
theorem sqrt_21_div_14_eq_sqrt_three_sevenths_div_two :
    Real.sqrt 21 / 14 = Real.sqrt (3 / 7 : ℝ) / 2 := by
  have hsq : Real.sqrt (3 / 7 : ℝ) = Real.sqrt 21 / 7 := by
    rw [show (3 / 7 : ℝ) = 21 / 49 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 21),
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; ring

/-- Every weight in the $9$-stage Laskar–Robutel $\mathcal{SBAB}_4$ scheme is strictly positive. -/
theorem sbab4Weights_pos : ∀ st ∈ sbab4Weights, 0 < Sum.elim id id st := by
  have hsqrt_pos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 21 < 7 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (21 : ℝ) < 7 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  intro st hst; rw [sbab4Weights_eq] at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq] <;> linarith

/-- The Laskar–Robutel $\mathcal{SBAB}_4$ weights are first-order consistent. -/
theorem isConsistentWeights_sbab4Weights : IsConsistentWeights sbab4Weights := by
  rw [sbab4Weights_def, isConsistentWeights_sbabStages_iff, sbab4DriftList_def, sbab4KickList_def]
  exact ⟨by simp only [List.sum_cons, List.sum_nil, add_zero]; ring, by norm_num⟩

/-- The Laskar–Robutel $\mathcal{SBAB}_4$ weights are palindromic (time-symmetric). -/
theorem isTimeSymmetricWeights_sbab4Weights : IsTimeSymmetricWeights sbab4Weights := by
  rw [sbab4Weights_def]; exact isTimeSymmetricWeights_sbabStages (by rfl) (by rfl) (by rfl)
end CanonicalSchemes

/-! ### 4. Fréchet Symplecticity of Drift, Kick, and Multi-Stage Splitting Maps -/

section Symplecticity
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Canonical pairing symplectic $2$-form $\omega(u, v) = \langle u_1, v_2 \rangle -
\langle v_1, u_2 \rangle$ on `E × E`. -/
def pairingSymplecticForm (u v : E × E) : ℝ := ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ

lemma pairingSymplecticForm_def (u v : E × E) :
    pairingSymplecticForm u v = ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ := rfl

@[simp, grind =] lemma pairingSymplecticForm_apply (u v : E × E) :
    pairingSymplecticForm u v = ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ := rfl

/-- Skew-symmetry $\omega(u, v) = -\omega(v, u)$ of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_antisymm (u v : E × E) :
    pairingSymplecticForm u v = -pairingSymplecticForm v u := by
  simp only [pairingSymplecticForm_apply]; ring

/-- Alternating property $\omega(u, u) = 0$ of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_self (u : E × E) : pairingSymplecticForm u u = 0 := by simp

/-- Left additivity of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_add_left (u₁ u₂ v : E × E) :
    pairingSymplecticForm (u₁ + u₂) v =
      pairingSymplecticForm u₁ v + pairingSymplecticForm u₂ v := by
  simp only [pairingSymplecticForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left,
    inner_add_right]; ring

/-- Right additivity of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_add_right (u v₁ v₂ : E × E) :
    pairingSymplecticForm u (v₁ + v₂) =
      pairingSymplecticForm u v₁ + pairingSymplecticForm u v₂ := by
  simp only [pairingSymplecticForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left,
    inner_add_right]; ring

/-- Left scalar homogeneity of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_smul_left (a : ℝ) (u v : E × E) :
    pairingSymplecticForm (a • u) v = a * pairingSymplecticForm u v := by
  simp only [pairingSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Right scalar homogeneity of `pairingSymplecticForm`. -/
theorem pairingSymplecticForm_smul_right (a : ℝ) (u v : E × E) :
    pairingSymplecticForm u (a • v) = a * pairingSymplecticForm u v := by
  simp only [pairingSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Vanishing of `pairingSymplecticForm` at left zero. -/
theorem pairingSymplecticForm_zero_left (v : E × E) : pairingSymplecticForm 0 v = 0 := by simp

/-- Vanishing of `pairingSymplecticForm` at right zero. -/
theorem pairingSymplecticForm_zero_right (u : E × E) : pairingSymplecticForm u 0 = 0 := by simp

/-- Left nondegeneracy of `pairingSymplecticForm` on `E × E`. -/
theorem pairingSymplecticForm_nondegenerate_left {u : E × E}
    (hu : ∀ v : E × E, pairingSymplecticForm u v = 0) : u = 0 := by
  have h1 : ⟪u.1, u.1⟫_ℝ = 0 := by simpa using hu (0, u.1)
  have h2 : ⟪u.2, u.2⟫_ℝ = 0 := by simpa using hu (u.2, 0)
  ext; · exact inner_self_eq_zero.mp h1
  · exact inner_self_eq_zero.mp h2

/-- Right nondegeneracy of `pairingSymplecticForm` on `E × E`. -/
theorem pairingSymplecticForm_nondegenerate_right {v : E × E}
    (hv : ∀ u : E × E, pairingSymplecticForm u v = 0) : v = 0 :=
  pairingSymplecticForm_nondegenerate_left fun u ↦ by
    rw [pairingSymplecticForm_antisymm, hv u, neg_zero]

/-- A continuous linear map `L : (E × E) →L[ℝ] (E × E)` is symplectic if it preserves
`pairingSymplecticForm`. -/
def IsSymplecticLinear (L : (E × E) →L[ℝ] (E × E)) : Prop :=
  ∀ u v : E × E, pairingSymplecticForm (L u) (L v) = pairingSymplecticForm u v

lemma isSymplecticLinear_def (L : (E × E) →L[ℝ] (E × E)) :
    IsSymplecticLinear L =
      (∀ u v : E × E, pairingSymplecticForm (L u) (L v) = pairingSymplecticForm u v) := rfl

@[simp, grind =] lemma isSymplecticLinear_iff {L : (E × E) →L[ℝ] (E × E)} :
    IsSymplecticLinear L ↔
      ∀ u v : E × E, pairingSymplecticForm (L u) (L v) = pairingSymplecticForm u v := Iff.rfl

/-- The identity continuous linear map on `E × E` is symplectic. -/
theorem isSymplecticLinear_id : IsSymplecticLinear (ContinuousLinearMap.id ℝ (E × E)) :=
  fun _ _ ↦ rfl

/-- Composition of symplectic continuous linear maps is symplectic. -/
theorem IsSymplecticLinear.comp {L₁ L₂ : (E × E) →L[ℝ] (E × E)}
    (h₁ : IsSymplecticLinear L₁) (h₂ : IsSymplecticLinear L₂) :
    IsSymplecticLinear (L₁.comp L₂) := fun u v ↦ (h₁ (L₂ u) (L₂ v)).trans (h₂ u v)

/-- Every symplectic continuous linear map on `E × E` is injective. -/
theorem IsSymplecticLinear.injective {L : (E × E) →L[ℝ] (E × E)} (hL : IsSymplecticLinear L) :
    Function.Injective L := by
  intro u v huv
  have hsub : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp <| pairingSymplecticForm_nondegenerate_left fun w ↦ by
    rw [← hL (u - v) w, hsub, pairingSymplecticForm_zero_left]

/-- A map `Φ : E × E → E × E` is Fréchet symplectic at `z` if it admits a symplectic Fréchet
derivative `L` at `z`. -/
def IsSymplecticFDerivAt (Φ : E × E → E × E) (z : E × E) : Prop :=
  ∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z ∧ IsSymplecticLinear L

lemma isSymplecticFDerivAt_def (Φ : E × E → E × E) (z : E × E) :
    IsSymplecticFDerivAt Φ z =
      (∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z ∧ IsSymplecticLinear L) := rfl

@[simp, grind =] lemma isSymplecticFDerivAt_iff {Φ : E × E → E × E} {z : E × E} :
    IsSymplecticFDerivAt Φ z ↔
      ∃ L : (E × E) →L[ℝ] (E × E), HasFDerivAt Φ L z ∧ IsSymplecticLinear L := Iff.rfl

/-- The identity map on `E × E` is Fréchet symplectic at every point. -/
theorem isSymplecticFDerivAt_id (z : E × E) : IsSymplecticFDerivAt (id : E × E → E × E) z :=
  ⟨ContinuousLinearMap.id ℝ (E × E), hasFDerivAt_id z, isSymplecticLinear_id⟩

/-- Chain rule for Fréchet symplecticity: composition of symplectic maps is symplectic. -/
theorem IsSymplecticFDerivAt.comp {Φ Ψ : E × E → E × E} {z : E × E}
    (hΨ : IsSymplecticFDerivAt Ψ (Φ z)) (hΦ : IsSymplecticFDerivAt Φ z) :
    IsSymplecticFDerivAt (Ψ ∘ Φ) z := by
  rcases hΨ with ⟨LΨ, hLΨ, hsymΨ⟩; rcases hΦ with ⟨LΦ, hLΦ, hsymΦ⟩
  exact ⟨LΨ.comp LΦ, hLΨ.comp z hLΦ, hsymΨ.comp hsymΦ⟩

/-- Iterates of an everywhere Fréchet symplectic map are Fréchet symplectic at every point. -/
theorem IsSymplecticFDerivAt.iterate {Φ : E × E → E × E}
    (hΦ : ∀ w : E × E, IsSymplecticFDerivAt Φ w) (n : ℕ) (z : E × E) :
    IsSymplecticFDerivAt (Φ^[n]) z := by
  induction n generalizing z with
  | zero => exact isSymplecticFDerivAt_id z
  | succ k ih =>
    have hcomp : Φ^[k + 1] = Φ ∘ Φ^[k] := funext (Function.iterate_succ_apply' Φ k)
    rw [hcomp]; exact (hΦ (Φ^[k] z)).comp (ih z)

/-- Explicit Fréchet derivative of a drift shear `driftStep drift h` at `z`. -/
theorem hasFDerivAt_driftStep {drift : E → E} {L_d : E →L[ℝ] E} {z : E × E}
    (hL : HasFDerivAt drift L_d z.1) (h : ℝ) :
    HasFDerivAt (driftStep drift h)
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E + h • L_d.comp (ContinuousLinearMap.fst ℝ E E))) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add ((hL.comp z hasFDerivAt_fst).const_smul h))

/-- Explicit Fréchet derivative of a kick shear `kickStep kick h` at `z`. -/
theorem hasFDerivAt_kickStep {kick : E → E} {L_k : E →L[ℝ] E} {z : E × E}
    (hL : HasFDerivAt kick L_k z.2) (h : ℝ) :
    HasFDerivAt (kickStep kick h)
      ((ContinuousLinearMap.fst ℝ E E + h • L_k.comp (ContinuousLinearMap.snd ℝ E E)).prod
        (ContinuousLinearMap.snd ℝ E E)) z :=
  (hasFDerivAt_fst.add ((hL.comp z hasFDerivAt_snd).const_smul h)).prodMk hasFDerivAt_snd

/-- A drift shear `driftStep drift h` is Fréchet symplectic at `z` whenever `drift` has a
symmetric Fréchet derivative at `z.1`. -/
theorem isSymplecticFDerivAt_driftStep {drift : E → E} {L_d : E →L[ℝ] E} {z : E × E}
    (hL : HasFDerivAt drift L_d z.1)
    (hsym : ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ) (h : ℝ) :
    IsSymplecticFDerivAt (driftStep drift h) z := by
  refine ⟨_, hasFDerivAt_driftStep hL h, fun u v ↦ ?_⟩
  simp only [pairingSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, inner_add_right, real_inner_smul_right]
  have hcomm : ⟪u.1, L_d v.1⟫_ℝ = ⟪v.1, L_d u.1⟫_ℝ := by rw [← hsym u.1 v.1, real_inner_comm]
  rw [hcomm]; ring

/-- A kick shear `kickStep kick h` is Fréchet symplectic at `z` whenever `kick` has a symmetric
Fréchet derivative at `z.2`. -/
theorem isSymplecticFDerivAt_kickStep {kick : E → E} {L_k : E →L[ℝ] E} {z : E × E}
    (hL : HasFDerivAt kick L_k z.2)
    (hsym : ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ) (h : ℝ) :
    IsSymplecticFDerivAt (kickStep kick h) z := by
  refine ⟨_, hasFDerivAt_kickStep hL h, fun u v ↦ ?_⟩
  simp only [pairingSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  have hcomm : ⟪L_k u.2, v.2⟫_ℝ = ⟪L_k v.2, u.2⟫_ℝ := by rw [hsym u.2 v.2, real_inner_comm]
  rw [hcomm]; ring

/-- Every elementary stage `elemStage drift kick h st` is Fréchet symplectic at `z` whenever
`drift` and `kick` have symmetric Fréchet derivatives at `z.1` and `z.2`. -/
theorem isSymplecticFDerivAt_elemStage {drift kick : E → E} {L_d L_k : E →L[ℝ] E} {z : E × E}
    (hLd : HasFDerivAt drift L_d z.1) (hsym_d : ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ)
    (hLk : HasFDerivAt kick L_k z.2) (hsym_k : ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ)
    (h : ℝ) (st : ℝ ⊕ ℝ) : IsSymplecticFDerivAt (elemStage drift kick h st) z := by
  cases st with
  | inl c => exact isSymplecticFDerivAt_driftStep hLd hsym_d (c * h)
  | inr d => exact isSymplecticFDerivAt_kickStep hLk hsym_k (d * h)

/-- Every multi-stage splitting map `splittingStep drift kick stages h` is Fréchet symplectic
everywhere whenever `drift` and `kick` have everywhere symmetric Fréchet derivatives. -/
theorem isSymplecticFDerivAt_splittingStep {drift kick : E → E}
    (hdrift : ∀ p : E, ∃ L_d : E →L[ℝ] E, HasFDerivAt drift L_d p ∧
      ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ)
    (hkick : ∀ q : E, ∃ L_k : E →L[ℝ] E, HasFDerivAt kick L_k q ∧
      ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ)
    (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (z : E × E) :
    IsSymplecticFDerivAt (splittingStep drift kick stages h) z := by
  induction stages generalizing z with
  | nil => exact isSymplecticFDerivAt_id z
  | cons st rest ih =>
    have hcomp : splittingStep drift kick (st :: rest) h =
        splittingStep drift kick rest h ∘ elemStage drift kick h st := rfl
    rw [hcomp]
    obtain ⟨L_d, hLd, hsym_d⟩ := hdrift z.1
    obtain ⟨L_k, hLk, hsym_k⟩ := hkick z.2
    exact (ih (elemStage drift kick h st z)).comp
      (isSymplecticFDerivAt_elemStage hLd hsym_d hLk hsym_k h st)

/-- Every `j`-substep concatenation `substepConcatStep drift kick stages j h` is Fréchet
symplectic everywhere whenever `drift` and `kick` have everywhere symmetric Fréchet derivatives. -/
theorem isSymplecticFDerivAt_substepConcatStep {drift kick : E → E}
    (hdrift : ∀ p : E, ∃ L_d : E →L[ℝ] E, HasFDerivAt drift L_d p ∧
      ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ)
    (hkick : ∀ q : E, ∃ L_k : E →L[ℝ] E, HasFDerivAt kick L_k q ∧
      ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ)
    (stages : List (ℝ ⊕ ℝ)) (j : ℕ) (h : ℝ) (z : E × E) :
    IsSymplecticFDerivAt (substepConcatStep drift kick stages j h) z :=
  IsSymplecticFDerivAt.iterate
    (fun w ↦ isSymplecticFDerivAt_splittingStep hdrift hkick stages h w) j z
end Symplecticity

/-! ### 5. Stage Evaluation Cost Accounting -/

section StageCost
section StageCount
variable {R : Type*}
/-- Number of drift (`Sum.inl`) stages in a splitting scheme `stages`. -/
def driftCount : List (R ⊕ R) → ℕ
  | [] => 0
  | Sum.inl _ :: rest => driftCount rest + 1
  | Sum.inr _ :: rest => driftCount rest

/-- Number of kick (`Sum.inr`) stages in a splitting scheme `stages`. -/
def kickCount (stages : List (R ⊕ R)) : ℕ := driftCount (stages.map Sum.swap)

lemma kickCount_def (stages : List (R ⊕ R)) :
    kickCount stages = driftCount (stages.map Sum.swap) := rfl

@[simp, grind =] lemma driftCount_nil : driftCount ([] : List (R ⊕ R)) = 0 := rfl

@[simp, grind =] lemma driftCount_cons_inl (c : R) (rest : List (R ⊕ R)) :
    driftCount (Sum.inl c :: rest) = driftCount rest + 1 := rfl

@[simp, grind =] lemma driftCount_cons_inr (d : R) (rest : List (R ⊕ R)) :
    driftCount (Sum.inr d :: rest) = driftCount rest := rfl

@[simp, grind =] lemma kickCount_nil : kickCount ([] : List (R ⊕ R)) = 0 := rfl

@[simp, grind =] lemma kickCount_cons_inl (c : R) (rest : List (R ⊕ R)) :
    kickCount (Sum.inl c :: rest) = kickCount rest := rfl

@[simp, grind =] lemma kickCount_cons_inr (d : R) (rest : List (R ⊕ R)) :
    kickCount (Sum.inr d :: rest) = kickCount rest + 1 := rfl

/-- Additivity of `driftCount` under list concatenation. -/
@[simp, grind =] theorem driftCount_append (s₁ s₂ : List (R ⊕ R)) :
    driftCount (s₁ ++ s₂) = driftCount s₁ + driftCount s₂ := by
  induction s₁ with
  | nil => simp
  | cons st _ ih => cases st with | inl _ => simp [ih]; omega | inr _ => simp [ih]

/-- Additivity of `kickCount` under list concatenation. -/
@[simp, grind =] theorem kickCount_append (s₁ s₂ : List (R ⊕ R)) :
    kickCount (s₁ ++ s₂) = kickCount s₁ + kickCount s₂ := by
  simp [kickCount_def, List.map_append]

/-- Partition identity: drift and kick counts sum to the total number of stages. -/
theorem driftCount_add_kickCount (stages : List (R ⊕ R)) :
    driftCount stages + kickCount stages = stages.length := by
  induction stages with | nil => rfl | cons st _ ih => cases st <;> simp <;> omega

/-- Reversing a stage list preserves `driftCount`. -/
@[simp, grind =] theorem driftCount_reverse (stages : List (R ⊕ R)) :
    driftCount stages.reverse = driftCount stages := by
  induction stages with | nil => rfl | cons st _ ih => cases st <;> simp [ih]

/-- Reversing a stage list preserves `kickCount`. -/
@[simp, grind =] theorem kickCount_reverse (stages : List (R ⊕ R)) :
    kickCount stages.reverse = kickCount stages := by
  simp [kickCount_def, List.map_reverse]

private lemma driftCount_map_inl (xs : List R) : driftCount (xs.map Sum.inl) = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

private lemma driftCount_map_inr (xs : List R) : driftCount (xs.map Sum.inr) = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Drift count of `sabaStages c d` equals `c.length`. -/
@[simp, grind =] theorem driftCount_sabaStages (c d : List R) :
    driftCount (sabaStages c d) = c.length := by
  induction c generalizing d with
  | nil => exact driftCount_map_inr d
  | cons x xs ih => cases d with
    | nil => exact driftCount_map_inl (x :: xs) | cons _ ys => simp [ih ys]

/-- Kick count of `sabaStages c d` equals `d.length`. -/
@[simp, grind =] theorem kickCount_sabaStages (c d : List R) :
    kickCount (sabaStages c d) = d.length := by
  induction c generalizing d with
  | nil => simpa [kickCount_def, List.map_map, Function.comp_def] using driftCount_map_inl d
  | cons x xs ih => cases d with
    | nil =>
      simpa [kickCount_def, List.map_map, Function.comp_def] using driftCount_map_inr (x :: xs)
    | cons _ ys => simp [ih ys]

/-- Drift count of `sbabStages d c` equals `c.length`. -/
@[simp, grind =] theorem driftCount_sbabStages (d c : List R) :
    driftCount (sbabStages d c) = c.length := kickCount_sabaStages d c

/-- Kick count of `sbabStages d c` equals `d.length`. -/
@[simp, grind =] theorem kickCount_sbabStages (d c : List R) :
    kickCount (sbabStages d c) = d.length := by
  rw [kickCount_def, sbabStages_def, List.map_map]; simp [Function.comp_def]

/-- Single-substep stage evaluation cost `(driftCount stages) * T_A + (kickCount stages) * T_B`. -/
def stageEvalCost (stages : List (R ⊕ R)) (T_A T_B : ℝ) : ℝ :=
  (driftCount stages : ℝ) * T_A + (kickCount stages : ℝ) * T_B

lemma stageEvalCost_def (stages : List (R ⊕ R)) (T_A T_B : ℝ) :
    stageEvalCost stages T_A T_B =
      (driftCount stages : ℝ) * T_A + (kickCount stages : ℝ) * T_B := rfl

/-- Total predictor evaluation cost `j * stageEvalCost stages T_A T_B` across `j` substeps. -/
def parallelSubstepCost (stages : List (R ⊕ R)) (j : ℕ) (T_A T_B : ℝ) : ℝ :=
  (j : ℝ) * stageEvalCost stages T_A T_B

lemma parallelSubstepCost_def (stages : List (R ⊕ R)) (j : ℕ) (T_A T_B : ℝ) :
    parallelSubstepCost stages j T_A T_B = (j : ℝ) * stageEvalCost stages T_A T_B := rfl

/-- Corrector evaluation cost `j * (driftCount stages) * T_A + T_B` across `j` substeps. -/
def correctorSubstepCost (stages : List (R ⊕ R)) (j : ℕ) (T_A T_B : ℝ) : ℝ :=
  (j : ℝ) * (driftCount stages : ℝ) * T_A + T_B

lemma correctorSubstepCost_def (stages : List (R ⊕ R)) (j : ℕ) (T_A T_B : ℝ) :
    correctorSubstepCost stages j T_A T_B =
      (j : ℝ) * (driftCount stages : ℝ) * T_A + T_B := rfl

/-- Nonnegativity of `stageEvalCost` for nonnegative stage costs `T_A, T_B`. -/
theorem stageEvalCost_nonneg (stages : List (R ⊕ R)) {T_A T_B : ℝ}
    (hA : 0 ≤ T_A) (hB : 0 ≤ T_B) : 0 ≤ stageEvalCost stages T_A T_B := by
  rw [stageEvalCost_def]; positivity

/-- Nonnegativity of `parallelSubstepCost` for nonnegative stage costs `T_A, T_B`. -/
theorem parallelSubstepCost_nonneg (stages : List (R ⊕ R)) (j : ℕ) {T_A T_B : ℝ}
    (hA : 0 ≤ T_A) (hB : 0 ≤ T_B) : 0 ≤ parallelSubstepCost stages j T_A T_B := by
  rw [parallelSubstepCost_def]
  exact mul_nonneg (Nat.cast_nonneg j) (stageEvalCost_nonneg stages hA hB)

/-- Nonnegativity of `correctorSubstepCost` for nonnegative stage costs `T_A, T_B`. -/
theorem correctorSubstepCost_nonneg (stages : List (R ⊕ R)) (j : ℕ) {T_A T_B : ℝ}
    (hA : 0 ≤ T_A) (hB : 0 ≤ T_B) : 0 ≤ correctorSubstepCost stages j T_A T_B := by
  rw [correctorSubstepCost_def]; positivity
end StageCount

/-- The $\mathcal{SBAB}_4$ scheme performs exactly $4$ drift evaluations per substep. -/
theorem driftCount_sbab4Weights : driftCount sbab4Weights = 4 := by
  rw [sbab4Weights_def, driftCount_sbabStages, sbab4DriftList_def]; rfl

/-- The $\mathcal{SBAB}_4$ scheme performs exactly $5$ kick evaluations per substep. -/
theorem kickCount_sbab4Weights : kickCount sbab4Weights = 5 := by
  rw [sbab4Weights_def, kickCount_sbabStages, sbab4KickList_def]; rfl

/-- Single-substep evaluation cost of $\mathcal{SBAB}_4$: `4 * T_A + 5 * T_B`. -/
theorem stageEvalCost_sbab4Weights (T_A T_B : ℝ) :
    stageEvalCost sbab4Weights T_A T_B = 4 * T_A + 5 * T_B := by
  rw [stageEvalCost_def, driftCount_sbab4Weights, kickCount_sbab4Weights]; norm_num

/-- Predictor evaluation cost of `j`-substep $\mathcal{SBAB}_4$: `j * (4 * T_A + 5 * T_B)`. -/
theorem parallelSubstepCost_sbab4Weights (j : ℕ) (T_A T_B : ℝ) :
    parallelSubstepCost sbab4Weights j T_A T_B = (j : ℝ) * (4 * T_A + 5 * T_B) := by
  rw [parallelSubstepCost_def, stageEvalCost_sbab4Weights]

/-- Corrector evaluation cost of `j`-substep $\mathcal{SBAB}_4$: `4 * j * T_A + T_B`. -/
theorem correctorSubstepCost_sbab4Weights (j : ℕ) (T_A T_B : ℝ) :
    correctorSubstepCost sbab4Weights j T_A T_B = 4 * (j : ℝ) * T_A + T_B := by
  rw [correctorSubstepCost_def, driftCount_sbab4Weights]; push_cast; ring
end StageCost

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section SeparationWitnesses
open scoped InnerProductSpace
/-- Positive consistency witness: `[drift 1, kick 1]` is consistent over `[AddMonoid R] [One R]`. -/
theorem isConsistentWeights_lieTrotter {R : Type*} [AddMonoid R] [One R] :
    IsConsistentWeights [Sum.inl (1 : R), Sum.inr (1 : R)] := by simp [IsConsistentWeights]

/-- Negative consistency witness: on any nontrivial semiring `R`, `[]` is not consistent. -/
theorem not_isConsistentWeights_nil {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsConsistentWeights ([] : List (R ⊕ R)) := by
  rw [isConsistentWeights_iff]; rintro ⟨h, _⟩; simp at h

/-- Negative consistency witness: on any nontrivial semiring `R`, `[Sum.inl 1]` is inconsistent. -/
theorem not_isConsistentWeights_driftOnly {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsConsistentWeights [Sum.inl (1 : R)] := by
  rw [isConsistentWeights_iff]; rintro ⟨_, h⟩; simp at h

/-- Negative time-symmetry witness: `[Sum.inl c, Sum.inr d]` is never palindromic. -/
theorem not_isTimeSymmetricWeights_lieTrotter {R : Type*} (c d : R) :
    ¬ IsTimeSymmetricWeights [Sum.inl c, Sum.inr d] := by
  rw [isTimeSymmetricWeights_iff]; simp

/-- Negative linear symplecticity witness on nontrivial `E`: `(p, q) ↦ (2 • p, q)` is not
symplectic. -/
theorem not_isSymplecticLinear_scaleLeft {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsSymplecticLinear
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E)) := by
  intro hsym; obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hpos : 0 < ⟪e, e⟫_ℝ := real_inner_self_pos.mpr he
  have heq := hsym (e, 0) (0, e)
  simp only [pairingSymplecticForm_apply, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inner_zero_right, sub_zero,
    real_inner_smul_left] at heq
  linarith

/-- Negative Fréchet symplecticity witness on nontrivial `E`: `w ↦ (2 • w.1, w.2)` is not Fréchet
symplectic at any `z`. -/
theorem not_isSymplecticFDerivAt_scaleLeft {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (z : E × E) :
    ¬ IsSymplecticFDerivAt (fun w : E × E ↦ ((2 : ℝ) • w.1, w.2)) z := by
  rintro ⟨L, hL, hsym⟩
  have hscale : HasFDerivAt (fun w : E × E ↦ ((2 : ℝ) • w.1, w.2))
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E)) z :=
    (hasFDerivAt_fst.const_smul (2 : ℝ)).prodMk hasFDerivAt_snd
  exact not_isSymplecticLinear_scaleLeft (hL.unique hscale ▸ hsym)

/-- Non-reversibility separation witness: on any nontrivial `R`-module `E`, the non-symmetric
Lie–Trotter scheme `[Sum.inl 1, Sum.inr 1]` fails time-reversibility at step `1` for `id, id`. -/
theorem exists_splittingStep_lieTrotter_not_reversible {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [Nontrivial E] :
    ∃ z : E × E,
      splittingStep (id : E → E) (id : E → E) [Sum.inl (1 : R), Sum.inr (1 : R)] (-1)
        (splittingStep (id : E → E) (id : E → E) [Sum.inl (1 : R), Sum.inr (1 : R)] 1 z) ≠ z := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine ⟨(e, 0), fun hEq ↦ ?_⟩
  have hsnd := congr_arg Prod.snd hEq
  simp only [splittingStep_cons, splittingStep_nil, elemStage_inl, elemStage_inr,
    driftStep_def, kickStep_def, id_eq, one_mul, one_smul, neg_smul, zero_add] at hsnd
  have hcalc : e + -(e + e) = -e := by abel
  rw [hcalc] at hsnd
  exact he (neg_eq_zero.mp hsnd)
end SeparationWitnesses

end SeparableSplitting
