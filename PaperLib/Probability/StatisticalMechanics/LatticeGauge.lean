/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryIrrepSkeleton
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
public import PaperLib.RepresentationTheory.Compact.CharacterExpansion
public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Data.List.Rotate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Lattice Gauge Theory on Oriented 2-Complexes and State-Sum Character Expansions

Finite lattice gauge theory on oriented 2-complexes with compact Hausdorff structure groups:
oriented walks and loops, finite cubic sublattices of $\mathbb{Z}^d$, parallel-transport holonomy,
gauge transformations and Haar-measure invariance, Wilson loop expectations, spectral and
topological state-sum coefficients, and unconditional state-sum expansions for the $U(N)$ Wilson
action.

Every result in this module is proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Walks, complexes, and cubic sublattices**: `LatticeGauge.stepSrc`, `LatticeGauge.stepDst`,
  `LatticeGauge.IsWalk`, `LatticeGauge.IsClosedWalk`, `LatticeGauge.OrientedComplex`,
  `LatticeGauge.IsLoop`, `LatticeGauge.reverseWord`, `LatticeGauge.rotateWord`,
  `LatticeGauge.edgeOccurs`, `LatticeGauge.defectSupport`, `LatticeGauge.CubicVertex`,
  `LatticeGauge.cubicVertexEmbed`, `LatticeGauge.cubicStep`, `LatticeGauge.CubicEdge`,
  `LatticeGauge.CubicPlaquette`, `LatticeGauge.cubicPlaquetteBoundary`, `LatticeGauge.cubicBox`.
* **Holonomy and gauge symmetry**: `LatticeGauge.holonomy`, `LatticeGauge.continuous_holonomy`,
  `LatticeGauge.exists_conj_holonomy_rotateWord`, `LatticeGauge.gaugeTransform`,
  `LatticeGauge.holonomy_gaugeTransform_of_isWalk`, `LatticeGauge.haarConfigMeasure`,
  `LatticeGauge.measurePreserving_gaugeTransform`.
* **Wilson loops, state-sum coefficients, and Wilson action**: `LatticeGauge.plaquetteWeight`,
  `LatticeGauge.partitionFunction`, `LatticeGauge.wilsonLoopRep`,
  `LatticeGauge.wilsonLoopUnitary`, `LatticeGauge.wilsonExpectationRep`,
  `LatticeGauge.wilsonExpectationUnitary`, `LatticeGauge.spectralCoeff`,
  `LatticeGauge.topologicalCoeffRep`, `LatticeGauge.topologicalCoeffUnitary`,
  `LatticeGauge.spectralPartitionFunction`, `LatticeGauge.spectralWeight`,
  `LatticeGauge.spectralExpectation`,
  `LatticeGauge.partitionFunction_eq_tsum_spectralCoeff_mul_topologicalCoeffRep`,
  `LatticeGauge.wilsonExpectationRep_eq_tsum_spectralCoeff_mul_topologicalCoeff`,
  `LatticeGauge.wilsonExpectationUnitary_eq_tsum_spectralCoeff_mul_topologicalCoeff`,
  `LatticeGauge.wilsonExpectationRep_eq_div_spectralExpectation`,
  `LatticeGauge.wilsonExpectationUnitary_eq_div_spectralExpectation`,
  `LatticeGauge.hasAbsSummableCharacterExpansion_wilsonAction`,
  `LatticeGauge.partitionFunction_wilsonAction_re_pos`,
  `LatticeGauge.spectralPartitionFunction_wilsonAction_ne_zero`,
  `LatticeGauge.wilsonExpectationUnitary_wilsonAction_eq_tsum`,
  `LatticeGauge.wilsonExpectationUnitary_wilsonAction_eq_div_spectralExpectation`,
  `LatticeGauge.cubicBox_two_one_wilsonAction_witness`.
-/

public section

open scoped BigOperators
open MeasureTheory

namespace LatticeGauge

private theorem continuous_finset_prod_aux {X κ M : Type*} [TopologicalSpace X]
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (s : Finset κ) {f : κ → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (1 : M))
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_aux {X κ M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset κ) {f : κ → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : M))
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem inv_mul_eq_div_of_mul_eq {Z Zhat A num den : ℂ}
    (hZ : Z ≠ 0) (hZhat : Zhat ≠ 0) (hnum : num = Zhat⁻¹ * A) (hden : den = Zhat⁻¹ * Z) :
    Z⁻¹ * A = num / den := by
  have hden_ne : den ≠ 0 := by rw [hden]; exact mul_ne_zero (inv_ne_zero hZhat) hZ
  rw [eq_div_iff hden_ne, hnum, hden]
  calc
    Z⁻¹ * A * (Zhat⁻¹ * Z) = Zhat⁻¹ * (Z⁻¹ * Z) * A := by ring
    _ = Zhat⁻¹ * A := by rw [inv_mul_cancel₀ hZ, mul_one]

/-! ### Section 1: Oriented 2-Complexes, Walks, Loops, and Cubic Sublattices -/

section Walks

variable {V E : Type*}

/-- Source vertex of a signed edge step `(e, b)` (`true` = forward, `false` = reversed). -/
def stepSrc (src dst : E → V) (s : E × Bool) : V := if s.2 then src s.1 else dst s.1

/-- Unfolding identity for `stepSrc`. -/
theorem stepSrc_def (src dst : E → V) (s : E × Bool) :
    stepSrc src dst s = if s.2 then src s.1 else dst s.1 := by rfl

/-- The source of a forward step `(e, true)` is `src e`. -/
@[simp] theorem stepSrc_true (src dst : E → V) (e : E) : stepSrc src dst (e, true) = src e := by
  rfl

/-- The source of a reversed step `(e, false)` is `dst e`. -/
@[simp] theorem stepSrc_false (src dst : E → V) (e : E) : stepSrc src dst (e, false) = dst e := by
  rfl

/-- Target vertex of a signed edge step `(e, b)` (`true` = forward, `false` = reversed). -/
def stepDst (src dst : E → V) (s : E × Bool) : V := if s.2 then dst s.1 else src s.1

/-- Unfolding identity for `stepDst`. -/
theorem stepDst_def (src dst : E → V) (s : E × Bool) :
    stepDst src dst s = if s.2 then dst s.1 else src s.1 := by rfl

/-- The target of a forward step `(e, true)` is `dst e`. -/
@[simp] theorem stepDst_true (src dst : E → V) (e : E) : stepDst src dst (e, true) = dst e := by
  rfl

/-- The target of a reversed step `(e, false)` is `src e`. -/
@[simp] theorem stepDst_false (src dst : E → V) (e : E) : stepDst src dst (e, false) = src e := by
  rfl

/-- Flipping a step's orientation exchanges source and target. -/
@[simp] theorem stepSrc_flip (src dst : E → V) (s : E × Bool) :
    stepSrc src dst (s.1, !s.2) = stepDst src dst s := by
  cases s with | mk e b => cases b <;> rfl

/-- Flipping a step's orientation exchanges target and source. -/
@[simp] theorem stepDst_flip (src dst : E → V) (s : E × Bool) :
    stepDst src dst (s.1, !s.2) = stepSrc src dst s := by
  cases s with | mk e b => cases b <;> rfl

/-- Predicate expressing that a signed edge word `w` is an oriented walk from `u` to `v`. -/
def IsWalk (src dst : E → V) : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: w => stepSrc src dst s = u ∧ IsWalk src dst (stepDst src dst s) v w

/-- Empty-word characterization of `IsWalk`. -/
@[simp] theorem isWalk_nil (src dst : E → V) (u v : V) : IsWalk src dst u v [] ↔ u = v := by rfl

/-- Cons characterization of `IsWalk`. -/
@[simp] theorem isWalk_cons (src dst : E → V) (u v : V) (s : E × Bool) (w : List (E × Bool)) :
    IsWalk src dst u v (s :: w) ↔
      stepSrc src dst s = u ∧ IsWalk src dst (stepDst src dst s) v w := by rfl

/-- Concatenation of composable oriented walks is an oriented walk. -/
theorem IsWalk.append {src dst : E → V} {u v t : V} {w₁ w₂ : List (E × Bool)}
    (h₁ : IsWalk src dst u v w₁) (h₂ : IsWalk src dst v t w₂) :
    IsWalk src dst u t (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil => rw [isWalk_nil] at h₁; simpa [h₁] using h₂
  | cons s w₁ ih => rw [isWalk_cons] at h₁; exact ⟨h₁.1, ih h₁.2⟩

private theorem isWalk_append_iff {src dst : E → V} {u t : V} {w₁ w₂ : List (E × Bool)} :
    IsWalk src dst u t (w₁ ++ w₂) ↔ ∃ v, IsWalk src dst u v w₁ ∧ IsWalk src dst v t w₂ := by
  induction w₁ generalizing u with
  | nil => simp
  | cons s w₁ ih =>
    constructor
    · rintro ⟨hs, hw⟩; rcases ih.mp hw with ⟨v, h₁, h₂⟩; exact ⟨v, ⟨hs, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨hs, h₁⟩, h₂⟩; exact ⟨hs, ih.mpr ⟨v, h₁, h₂⟩⟩

/-- Predicate expressing that a signed edge word `w` is a closed oriented walk. -/
def IsClosedWalk (src dst : E → V) : List (E × Bool) → Prop
  | [] => True
  | s :: w => IsWalk src dst (stepSrc src dst s) (stepSrc src dst s) (s :: w)

/-- The empty word is a closed walk. -/
@[simp] theorem isClosedWalk_nil (src dst : E → V) : IsClosedWalk src dst [] := by trivial

/-- Cons characterization of `IsClosedWalk`. -/
@[simp] theorem isClosedWalk_cons (src dst : E → V) (s : E × Bool) (w : List (E × Bool)) :
    IsClosedWalk src dst (s :: w) ↔
      IsWalk src dst (stepSrc src dst s) (stepSrc src dst s) (s :: w) := by rfl

/-- Any walk starting and ending at the same vertex is a closed walk. -/
theorem isClosedWalk_of_isWalk {src dst : E → V} {u : V} {w : List (E × Bool)}
    (hw : IsWalk src dst u u w) : IsClosedWalk src dst w := by
  cases w with
  | nil => trivial
  | cons s w => rw [isWalk_cons] at hw; rw [isClosedWalk_cons, hw.1]; exact hw

end Walks

/-- An oriented 2-complex with vertices `V`, oriented edges `E`, and oriented plaquettes `P`
whose boundaries are closed walks. -/
structure OrientedComplex.{u} where
  /-- Vertex set. -/
  V : Type u
  /-- Oriented edge set. -/
  E : Type u
  /-- Oriented plaquette set. -/
  P : Type u
  /-- Source vertex of an oriented edge. -/
  src : E → V
  /-- Target vertex of an oriented edge. -/
  dst : E → V
  /-- Boundary walk of an oriented plaquette. -/
  plaquetteBoundary : P → List (E × Bool)
  /-- Every plaquette boundary is a closed oriented walk. -/
  plaquetteBoundary_isClosed : ∀ p, IsClosedWalk src dst (plaquetteBoundary p)

/-- A closed loop on an oriented 2-complex `Λ`. -/
def IsLoop (Λ : OrientedComplex) (w : List (Λ.E × Bool)) : Prop := IsClosedWalk Λ.src Λ.dst w

/-- Unfolding identity for `IsLoop`. -/
theorem isLoop_def (Λ : OrientedComplex) (w : List (Λ.E × Bool)) :
    IsLoop Λ w = IsClosedWalk Λ.src Λ.dst w := by rfl

/-- Characterization of `IsLoop`. -/
@[simp] theorem isLoop_iff (Λ : OrientedComplex) (w : List (Λ.E × Bool)) :
    IsLoop Λ w ↔ IsClosedWalk Λ.src Λ.dst w := by rfl

/-- Every plaquette boundary of `Λ` is a loop. -/
theorem isLoop_plaquetteBoundary (Λ : OrientedComplex) (p : Λ.P) :
    IsLoop Λ (Λ.plaquetteBoundary p) := Λ.plaquetteBoundary_isClosed p

section Words

variable {V E : Type*}

/-- Reversal of a signed edge word, reversing step order and flipping every orientation bit. -/
def reverseWord (w : List (E × Bool)) : List (E × Bool) := (w.map fun s ↦ (s.1, !s.2)).reverse

/-- Unfolding identity for `reverseWord`. -/
theorem reverseWord_def (w : List (E × Bool)) :
    reverseWord w = (w.map fun s ↦ (s.1, !s.2)).reverse := by rfl

/-- Reversal of the empty word is the empty word. -/
@[simp] theorem reverseWord_nil : reverseWord ([] : List (E × Bool)) = [] := by rfl

/-- Cons identity for `reverseWord`. -/
@[simp] theorem reverseWord_cons (s : E × Bool) (w : List (E × Bool)) :
    reverseWord (s :: w) = reverseWord w ++ [(s.1, !s.2)] := by simp [reverseWord]

/-- Append identity for `reverseWord`. -/
@[simp] theorem reverseWord_append (w₁ w₂ : List (E × Bool)) :
    reverseWord (w₁ ++ w₂) = reverseWord w₂ ++ reverseWord w₁ := by simp [reverseWord]

/-- Word reversal is an involution. -/
@[simp] theorem reverseWord_reverseWord (w : List (E × Bool)) :
    reverseWord (reverseWord w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s with | mk e b => simp [ih]

/-- Reversing an oriented walk from `u` to `v` yields an oriented walk from `v` to `u`. -/
theorem isWalk_reverseWord {src dst : E → V} {u v : V} {w : List (E × Bool)}
    (hw : IsWalk src dst u v w) : IsWalk src dst v u (reverseWord w) := by
  induction w generalizing u with
  | nil => rw [isWalk_nil] at hw; simp [hw]
  | cons s w ih =>
    rw [isWalk_cons] at hw
    rw [reverseWord_cons]
    refine (ih hw.2).append ?_
    simp [hw.1]

/-- Reversing a closed walk yields a closed walk. -/
theorem isClosedWalk_reverseWord {src dst : E → V} {w : List (E × Bool)}
    (hw : IsClosedWalk src dst w) : IsClosedWalk src dst (reverseWord w) := by
  cases w with
  | nil => simp
  | cons s w => rw [isClosedWalk_cons] at hw; exact isClosedWalk_of_isWalk (isWalk_reverseWord hw)

/-- Cyclic rotation of a signed edge word by `k` steps. -/
def rotateWord (k : ℕ) (w : List (E × Bool)) : List (E × Bool) := w.rotate k

/-- Unfolding identity for `rotateWord`. -/
theorem rotateWord_def (k : ℕ) (w : List (E × Bool)) : rotateWord k w = w.rotate k := by rfl

/-- Cyclic rotation preserves closed walks. -/
theorem isClosedWalk_rotateWord {src dst : E → V} (k : ℕ) {w : List (E × Bool)}
    (hw : IsClosedWalk src dst w) : IsClosedWalk src dst (rotateWord k w) := by
  cases w with
  | nil => simp [rotateWord]
  | cons s w =>
    rw [isClosedWalk_cons] at hw
    let l : List (E × Bool) := s :: w
    let m : ℕ := k % l.length
    have hsplit : l.take m ++ l.drop m = l := List.take_append_drop m l
    have hrot : rotateWord k l = l.drop m ++ l.take m := by
      rw [rotateWord_def]; exact List.rotate_eq_drop_append_take_mod
    have hw' : IsWalk src dst (stepSrc src dst s) (stepSrc src dst s) (l.take m ++ l.drop m) := by
      rwa [hsplit]
    rcases isWalk_append_iff.mp hw' with ⟨v, h₁, h₂⟩
    rw [show rotateWord k (s :: w) = l.drop m ++ l.take m from hrot]
    exact isClosedWalk_of_isWalk (h₂.append h₁)

/-- Predicate expressing that an edge `e` appears with either orientation in `w`. -/
def edgeOccurs (e : E) (w : List (E × Bool)) : Prop := ∃ b : Bool, (e, b) ∈ w

/-- Unfolding identity for `edgeOccurs`. -/
theorem edgeOccurs_def (e : E) (w : List (E × Bool)) :
    edgeOccurs e w = ∃ b : Bool, (e, b) ∈ w := by rfl

/-- Characterization of `edgeOccurs`. -/
@[simp] theorem edgeOccurs_iff (e : E) (w : List (E × Bool)) :
    edgeOccurs e w ↔ ∃ b : Bool, (e, b) ∈ w := by rfl

end Words

/-- Set of edges outside `T` that occur in at least one loop in `L`. -/
def defectSupport {Λ : OrientedComplex} (T : Set Λ.E)
    (L : List (List (Λ.E × Bool))) : Set Λ.E :=
  {e | e ∉ T ∧ ∃ w ∈ L, edgeOccurs e w}

/-- Unfolding identity for `defectSupport`. -/
theorem defectSupport_def {Λ : OrientedComplex} (T : Set Λ.E)
    (L : List (List (Λ.E × Bool))) :
    defectSupport T L = {e | e ∉ T ∧ ∃ w ∈ L, edgeOccurs e w} := by rfl

/-- Membership characterization for `defectSupport`. -/
@[simp] theorem mem_defectSupport_iff {Λ : OrientedComplex} (T : Set Λ.E)
    (L : List (List (Λ.E × Bool))) (e : Λ.E) :
    e ∈ defectSupport T L ↔ e ∉ T ∧ ∃ w ∈ L, edgeOccurs e w := by rfl

/-! #### Finite Cubic Sublattices of $\mathbb{Z}^d$ -/

/-- Vertices of the finite `d`-dimensional cubic box $\prod_{i=0}^{d-1} \{0, \dots, L_i\}$. -/
abbrev CubicVertex (d : ℕ) (L : Fin d → ℕ) : Type := ∀ i : Fin d, Fin (L i + 1)

/-- Canonical embedding of a finite cubic box vertex into $\mathbb{Z}^d$. -/
def cubicVertexEmbed {d : ℕ} {L : Fin d → ℕ} : CubicVertex d L ↪ (Fin d → ℤ) where
  toFun x i := (x i : ℤ)
  inj' x y h := by funext i; exact Fin.ext (Int.ofNat.inj (congr_fun h i))

/-- Unfolding identity for `cubicVertexEmbed`. -/
theorem cubicVertexEmbed_def {d : ℕ} {L : Fin d → ℕ} :
    (cubicVertexEmbed (d := d) (L := L) : CubicVertex d L → Fin d → ℤ) =
      fun x i ↦ (x i : ℤ) := by rfl

/-- Coordinate evaluation of `cubicVertexEmbed`. -/
@[simp] theorem cubicVertexEmbed_apply {d : ℕ} {L : Fin d → ℕ}
    (x : CubicVertex d L) (i : Fin d) : cubicVertexEmbed x i = (x i : ℤ) := by rfl

/-- Advance a cubic box vertex `x` by `+1` in coordinate `dir` when `x dir < L dir`. -/
def cubicStep {d : ℕ} {L : Fin d → ℕ} (x : CubicVertex d L) (dir : Fin d)
    (h : (x dir : ℕ) < L dir) : CubicVertex d L :=
  Function.update x dir ⟨(x dir : ℕ) + 1, Nat.succ_lt_succ h⟩

/-- Unfolding identity for `cubicStep`. -/
theorem cubicStep_def {d : ℕ} {L : Fin d → ℕ} (x : CubicVertex d L) (dir : Fin d)
    (h : (x dir : ℕ) < L dir) :
    cubicStep x dir h = Function.update x dir ⟨(x dir : ℕ) + 1, Nat.succ_lt_succ h⟩ := by rfl

/-- Coordinate evaluation of `cubicStep`. -/
@[simp] theorem cubicStep_apply {d : ℕ} {L : Fin d → ℕ} (x : CubicVertex d L) (dir : Fin d)
    (h : (x dir : ℕ) < L dir) (k : Fin d) :
    cubicStep x dir h k =
      if hk : k = dir then hk ▸ ⟨(x dir : ℕ) + 1, Nat.succ_lt_succ h⟩ else x k := by
  by_cases hk : k = dir
  · subst hk; simp [cubicStep]
  · simp [cubicStep, hk]

private theorem cubicStep_comm {d : ℕ} {L : Fin d → ℕ} (x : CubicVertex d L)
    {i j : Fin d} (hij : i ≠ j) (hi : (x i : ℕ) < L i) (hj : (x j : ℕ) < L j) :
    cubicStep (cubicStep x i hi) j (by simpa [hij.symm] using hj) =
      cubicStep (cubicStep x j hj) i (by simpa [hij] using hi) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [cubicStep, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [cubicStep, hij.symm]
    · simp [cubicStep, hki, hkj]

/-- Oriented unit edges of the finite cubic box $\prod_{i=0}^{d-1} \{0, \dots, L_i\}$. -/
@[ext] structure CubicEdge (d : ℕ) (L : Fin d → ℕ) : Type where
  /-- Base vertex of the edge. -/
  x : CubicVertex d L
  /-- Positive coordinate direction of the edge. -/
  dir : Fin d
  /-- Upper-boundary admissibility `x dir < L dir`. -/
  h : (x dir : ℕ) < L dir

instance instDecidableEqCubicEdge (d : ℕ) (L : Fin d → ℕ) : DecidableEq (CubicEdge d L) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.x = e₂.x ∧ e₁.dir = e₂.dir)
    ⟨fun ⟨hx, hd⟩ ↦ CubicEdge.ext hx hd, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

instance instFintypeCubicEdge (d : ℕ) (L : Fin d → ℕ) : Fintype (CubicEdge d L) :=
  Fintype.ofEquiv (Σ x : CubicVertex d L, { dir : Fin d // (x dir : ℕ) < L dir })
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun e ↦ ⟨e.x, ⟨e.dir, e.h⟩⟩
      left_inv := fun p ↦ by cases p with | mk x d => cases d; rfl
      right_inv := fun e ↦ by cases e; rfl }

/-- Oriented unit plaquettes (2-cells) of the finite cubic box. -/
@[ext] structure CubicPlaquette (d : ℕ) (L : Fin d → ℕ) : Type where
  /-- Base vertex of the plaquette. -/
  x : CubicVertex d L
  /-- First coordinate direction. -/
  i : Fin d
  /-- Second coordinate direction. -/
  j : Fin d
  /-- Strict ordering `i < j`. -/
  hij : i < j
  /-- Upper-boundary admissibility in direction `i`. -/
  hi : (x i : ℕ) < L i
  /-- Upper-boundary admissibility in direction `j`. -/
  hj : (x j : ℕ) < L j

instance instDecidableEqCubicPlaquette (d : ℕ) (L : Fin d → ℕ) :
    DecidableEq (CubicPlaquette d L) := fun p₁ p₂ ↦
  decidable_of_iff (p₁.x = p₂.x ∧ p₁.i = p₂.i ∧ p₁.j = p₂.j)
    ⟨fun ⟨hx, hi, hj⟩ ↦ CubicPlaquette.ext hx hi hj, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

instance instFintypeCubicPlaquette (d : ℕ) (L : Fin d → ℕ) : Fintype (CubicPlaquette d L) :=
  Fintype.ofEquiv
    (Σ x : CubicVertex d L,
      { p : Fin d × Fin d // p.1 < p.2 ∧ (x p.1 : ℕ) < L p.1 ∧ (x p.2 : ℕ) < L p.2 })
    { toFun := fun q ↦ ⟨q.1, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
      invFun := fun p ↦ ⟨p.x, ⟨(p.i, p.j), ⟨p.hij, p.hi, p.hj⟩⟩⟩
      left_inv := fun q ↦ by rcases q with ⟨x, ⟨⟨i, j⟩, ⟨hij, hi, hj⟩⟩⟩; rfl
      right_inv := fun p ↦ by cases p; rfl }

/-- Oriented 4-step boundary walk of a unit plaquette `p` in the cubic box. -/
def cubicPlaquetteBoundary {d : ℕ} {L : Fin d → ℕ} (p : CubicPlaquette d L) :
    List (CubicEdge d L × Bool) :=
  [ (⟨p.x, p.i, p.hi⟩, true),
    (⟨cubicStep p.x p.i p.hi, p.j, by simpa [ne_of_gt p.hij] using p.hj⟩, true),
    (⟨cubicStep p.x p.j p.hj, p.i, by simpa [ne_of_lt p.hij] using p.hi⟩, false),
    (⟨p.x, p.j, p.hj⟩, false) ]

/-- Unfolding identity for `cubicPlaquetteBoundary`. -/
theorem cubicPlaquetteBoundary_def {d : ℕ} {L : Fin d → ℕ} (p : CubicPlaquette d L) :
    cubicPlaquetteBoundary p =
      [ (⟨p.x, p.i, p.hi⟩, true),
        (⟨cubicStep p.x p.i p.hi, p.j, by simpa [ne_of_gt p.hij] using p.hj⟩, true),
        (⟨cubicStep p.x p.j p.hj, p.i, by simpa [ne_of_lt p.hij] using p.hi⟩, false),
        (⟨p.x, p.j, p.hj⟩, false) ] := by rfl

/-- Every cubic plaquette boundary walk is closed. -/
theorem cubicPlaquetteBoundary_isClosed {d : ℕ} {L : Fin d → ℕ} (p : CubicPlaquette d L) :
    IsClosedWalk (fun e : CubicEdge d L ↦ e.x)
      (fun e : CubicEdge d L ↦ cubicStep e.x e.dir e.h)
      (cubicPlaquetteBoundary p) := by
  simp only [cubicPlaquetteBoundary, isClosedWalk_cons, isWalk_cons, isWalk_nil,
    stepSrc_true, stepDst_true, stepSrc_false, stepDst_false, true_and, and_true]
  exact (cubicStep_comm p.x (ne_of_lt p.hij) p.hi p.hj).symm

/-- Finite `d`-dimensional cubic sublattice of $\mathbb{Z}^d$ of side lengths `L`. -/
@[expose] def cubicBox (d : ℕ) (L : Fin d → ℕ) : OrientedComplex.{0} where
  V := CubicVertex d L
  E := CubicEdge d L
  P := CubicPlaquette d L
  src := fun e ↦ e.x
  dst := fun e ↦ cubicStep e.x e.dir e.h
  plaquetteBoundary := cubicPlaquetteBoundary
  plaquetteBoundary_isClosed := cubicPlaquetteBoundary_isClosed

/-- Unfolding identity for `cubicBox`. -/
theorem cubicBox_def (d : ℕ) (L : Fin d → ℕ) :
    cubicBox d L =
      { V := CubicVertex d L, E := CubicEdge d L, P := CubicPlaquette d L
        src := fun e ↦ e.x, dst := fun e ↦ cubicStep e.x e.dir e.h
        plaquetteBoundary := cubicPlaquetteBoundary
        plaquetteBoundary_isClosed := cubicPlaquetteBoundary_isClosed } := by rfl

instance instDecidableEqCubicBoxV (d : ℕ) (L : Fin d → ℕ) : DecidableEq (cubicBox d L).V :=
  inferInstanceAs (DecidableEq (CubicVertex d L))

instance instDecidableEqCubicBoxE (d : ℕ) (L : Fin d → ℕ) : DecidableEq (cubicBox d L).E :=
  inferInstanceAs (DecidableEq (CubicEdge d L))

instance instDecidableEqCubicBoxP (d : ℕ) (L : Fin d → ℕ) : DecidableEq (cubicBox d L).P :=
  inferInstanceAs (DecidableEq (CubicPlaquette d L))

instance instFintypeCubicBoxV (d : ℕ) (L : Fin d → ℕ) : Fintype (cubicBox d L).V :=
  inferInstanceAs (Fintype (CubicVertex d L))

instance instFintypeCubicBoxE (d : ℕ) (L : Fin d → ℕ) : Fintype (cubicBox d L).E :=
  inferInstanceAs (Fintype (CubicEdge d L))

instance instFintypeCubicBoxP (d : ℕ) (L : Fin d → ℕ) : Fintype (cubicBox d L).P :=
  inferInstanceAs (Fintype (CubicPlaquette d L))

/-! ### Section 2: Holonomy, Gauge Transformations, and Haar Configuration Measure -/

section Holonomy

variable {E G : Type*} [Group G]

/-- Parallel-transport holonomy of `U : E → G` along a signed edge word `w`. -/
def holonomy (U : E → G) (w : List (E × Bool)) : G :=
  (w.map fun s ↦ if s.2 then U s.1 else (U s.1)⁻¹).prod

/-- Unfolding identity for `holonomy`. -/
theorem holonomy_def (U : E → G) (w : List (E × Bool)) :
    holonomy U w = (w.map fun s ↦ if s.2 then U s.1 else (U s.1)⁻¹).prod := by rfl

/-- Holonomy of the empty word is the group identity. -/
@[simp] theorem holonomy_nil (U : E → G) : holonomy U [] = 1 := by rfl

/-- Cons factorization for `holonomy`. -/
@[simp] theorem holonomy_cons (U : E → G) (s : E × Bool) (w : List (E × Bool)) :
    holonomy U (s :: w) = (if s.2 then U s.1 else (U s.1)⁻¹) * holonomy U w := by
  simp [holonomy]

/-- Holonomy is multiplicative under word concatenation. -/
@[simp] theorem holonomy_append (U : E → G) (w₁ w₂ : List (E × Bool)) :
    holonomy U (w₁ ++ w₂) = holonomy U w₁ * holonomy U w₂ := by simp [holonomy]

/-- Holonomy along the reversed word equals the inverse holonomy. -/
@[simp] theorem holonomy_reverseWord (U : E → G) (w : List (E × Bool)) :
    holonomy U (reverseWord w) = (holonomy U w)⁻¹ := by
  induction w with
  | nil => simp
  | cons s w ih => cases s with | mk e b => cases b <;> simp [ih]

/-- Cyclic rotation of a word conjugates its holonomy. -/
theorem exists_conj_holonomy_rotateWord (U : E → G) (k : ℕ) (w : List (E × Bool)) :
    ∃ c : G, holonomy U (rotateWord k w) = c * holonomy U w * c⁻¹ := by
  let m : ℕ := k % w.length
  let a : G := holonomy U (w.take m)
  let b : G := holonomy U (w.drop m)
  have hsplit : holonomy U w = a * b := by
    rw [← List.take_append_drop m w, holonomy_append]
  have hrot : holonomy U (rotateWord k w) = b * a := by
    rw [rotateWord_def, List.rotate_eq_drop_append_take_mod, holonomy_append]
  refine ⟨a⁻¹, ?_⟩
  rw [hrot, hsplit]; group

/-- Any class function evaluated on a holonomy is invariant under cyclic rotation. -/
theorem isClassFunction_holonomy_rotateWord {F : Type*} {f : G → F}
    (hf : TauCeti.IsClassFunction f) (U : E → G) (k : ℕ) (w : List (E × Bool)) :
    f (holonomy U (rotateWord k w)) = f (holonomy U w) := by
  rcases exists_conj_holonomy_rotateWord U k w with ⟨c, hc⟩
  rw [hc]; exact TauCeti.isClassFunction_iff.mp hf (holonomy U w) c

/-- For any fixed word `w`, the holonomy map `U ↦ holonomy U w` is continuous on `E → G`. -/
theorem continuous_holonomy [TopologicalSpace G] [IsTopologicalGroup G] (w : List (E × Bool)) :
    Continuous fun U : E → G ↦ holonomy U w := by
  induction w with
  | nil => simpa using (continuous_const : Continuous fun _ : E → G ↦ (1 : G))
  | cons s w ih =>
    cases s with
    | mk e b =>
      cases b
      · have hfun : (fun U : E → G ↦ holonomy U ((e, false) :: w)) =
            fun U : E → G ↦ (U e)⁻¹ * holonomy U w := by funext U; simp [holonomy_cons]
        rw [hfun]; exact (continuous_apply e : Continuous fun U : E → G ↦ U e).inv.mul ih
      · have hfun : (fun U : E → G ↦ holonomy U ((e, true) :: w)) =
            fun U : E → G ↦ U e * holonomy U w := by funext U; simp [holonomy_cons]
        rw [hfun]; exact (continuous_apply e : Continuous fun U : E → G ↦ U e).mul ih

/-- Gauge transformation of an edge configuration `U : Λ.E → G` by `g : Λ.V → G`. -/
def gaugeTransform (Λ : OrientedComplex) (g : Λ.V → G) (U : Λ.E → G) : Λ.E → G :=
  fun e ↦ g (Λ.src e) * U e * (g (Λ.dst e))⁻¹

/-- Unfolding identity for `gaugeTransform`. -/
theorem gaugeTransform_def (Λ : OrientedComplex) (g : Λ.V → G) (U : Λ.E → G) :
    gaugeTransform Λ g U = fun e ↦ g (Λ.src e) * U e * (g (Λ.dst e))⁻¹ := by rfl

/-- Evaluation of `gaugeTransform` at an oriented edge `e`. -/
@[simp] theorem gaugeTransform_apply (Λ : OrientedComplex) (g : Λ.V → G) (U : Λ.E → G)
    (e : Λ.E) : gaugeTransform Λ g U e = g (Λ.src e) * U e * (g (Λ.dst e))⁻¹ := by rfl

/-- The identity gauge transformation acts trivially. -/
@[simp] theorem gaugeTransform_one (Λ : OrientedComplex) (U : Λ.E → G) :
    gaugeTransform Λ (1 : Λ.V → G) U = U := by funext e; simp

/-- Gauge transformations compose as a left action of `Λ.V → G`. -/
@[simp] theorem gaugeTransform_mul (Λ : OrientedComplex) (g₁ g₂ : Λ.V → G) (U : Λ.E → G) :
    gaugeTransform Λ (g₁ * g₂) U = gaugeTransform Λ g₁ (gaugeTransform Λ g₂ U) := by
  funext e; simp [mul_assoc]

/-- Under a gauge transformation `g`, the holonomy along a walk from `u` to `v` transforms by
`g u * holonomy U w * (g v)⁻¹`. -/
theorem holonomy_gaugeTransform_of_isWalk (Λ : OrientedComplex) (g : Λ.V → G) (U : Λ.E → G)
    {u v : Λ.V} {w : List (Λ.E × Bool)} (hw : IsWalk Λ.src Λ.dst u v w) :
    holonomy (gaugeTransform Λ g U) w = g u * holonomy U w * (g v)⁻¹ := by
  induction w generalizing u with
  | nil => rw [isWalk_nil] at hw; simp [hw]
  | cons s w ih =>
    rw [isWalk_cons] at hw; rcases hw with ⟨hs, hw'⟩
    rw [holonomy_cons, holonomy_cons, ih hw']
    cases s with
    | mk e b =>
      cases b
      · simp only [stepSrc_false, stepDst_false] at hs ⊢; subst hs; simp [mul_assoc]
      · simp only [stepSrc_true, stepDst_true] at hs ⊢; subst hs; simp [mul_assoc]

/-- Any class function evaluated on the holonomy of a loop is gauge invariant. -/
theorem isClassFunction_holonomy_gaugeTransform {F : Type*} (Λ : OrientedComplex) {f : G → F}
    (hf : TauCeti.IsClassFunction f) (g : Λ.V → G) (U : Λ.E → G) {w : List (Λ.E × Bool)}
    (hw : IsLoop Λ w) :
    f (holonomy (gaugeTransform Λ g U) w) = f (holonomy U w) := by
  cases w with
  | nil => simp
  | cons s w =>
    rw [isLoop_iff, isClosedWalk_cons] at hw
    rw [holonomy_gaugeTransform_of_isWalk Λ g U hw]
    exact TauCeti.isClassFunction_iff.mp hf (holonomy U (s :: w)) (g (stepSrc Λ.src Λ.dst s))

end Holonomy

/-! ### Section 3: Haar Configuration Measure, Plaquette Weights, and Wilson Loops -/

/-- Product Haar probability measure on edge configurations `E → G`. -/
noncomputable def haarConfigMeasure (E G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype E] :
    Measure (E → G) :=
  Measure.pi fun _ : E ↦ TauCeti.haarProb G

/-- Unfolding identity for `haarConfigMeasure`. -/
theorem haarConfigMeasure_def (E G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype E] :
    haarConfigMeasure E G = Measure.pi fun _ : E ↦ TauCeti.haarProb G := by rfl

/-- Gauge transformations preserve the product Haar configuration measure. -/
theorem measurePreserving_gaugeTransform {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Λ : OrientedComplex) [Fintype Λ.E] (g : Λ.V → G) :
    MeasurePreserving (gaugeTransform Λ g)
      (haarConfigMeasure Λ.E G) (haarConfigMeasure Λ.E G) := by
  let φ : Λ.E → G → G := fun e x ↦ g (Λ.src e) * x * (g (Λ.dst e))⁻¹
  have hφ_mp : ∀ e : Λ.E, MeasurePreserving (φ e) (TauCeti.haarProb G) (TauCeti.haarProb G) :=
    fun e ↦ (measurePreserving_mul_right (TauCeti.haarProb G) (g (Λ.dst e))⁻¹).comp
      (measurePreserving_mul_left (TauCeti.haarProb G) (g (Λ.src e)))
  have hmeas : Measurable (gaugeTransform Λ g) :=
    Measurable.of_eval fun e ↦ (hφ_mp e).measurable.comp (measurable_pi_apply e)
  refine ⟨hmeas, ?_⟩
  rw [haarConfigMeasure_def]
  have hmap : Measure.map (fun U : Λ.E → G ↦ fun e ↦ φ e (U e))
      (Measure.pi fun _ : Λ.E ↦ TauCeti.haarProb G) =
      Measure.pi fun e : Λ.E ↦ Measure.map (φ e) (TauCeti.haarProb G) :=
    Measure.pi_map_pi fun e ↦ (hφ_mp e).measurable.aemeasurable
  have hfun : gaugeTransform Λ g = fun U : Λ.E → G ↦ fun e ↦ φ e (U e) := by funext U e; rfl
  rw [hfun, hmap]
  congr 1; funext e; exact (hφ_mp e).map_eq

/-- Plaquette Boltzmann weight $\prod_{p \in P} Q_p(U_{\partial p})$. -/
def plaquetteWeight {G : Type*} [Group G] (Λ : OrientedComplex) [Fintype Λ.P]
    (Q : Λ.P → G → ℂ) (U : Λ.E → G) : ℂ :=
  ∏ p : Λ.P, Q p (holonomy U (Λ.plaquetteBoundary p))

/-- Unfolding identity for `plaquetteWeight`. -/
theorem plaquetteWeight_def {G : Type*} [Group G] (Λ : OrientedComplex) [Fintype Λ.P]
    (Q : Λ.P → G → ℂ) (U : Λ.E → G) :
    plaquetteWeight Λ Q U = ∏ p : Λ.P, Q p (holonomy U (Λ.plaquetteBoundary p)) := by rfl

/-- The plaquette Boltzmann weight is continuous when every plaquette factor is continuous. -/
theorem continuous_plaquetteWeight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Λ : OrientedComplex) [Fintype Λ.P]
    {Q : Λ.P → G → ℂ} (hQ : ∀ p, Continuous (Q p)) :
    Continuous fun U : Λ.E → G ↦ plaquetteWeight Λ Q U :=
  continuous_finset_prod_aux Finset.univ fun p _ ↦
    (hQ p).comp (continuous_holonomy (Λ.plaquetteBoundary p))

/-- The plaquette Boltzmann weight is gauge invariant when every plaquette factor is central. -/
theorem plaquetteWeight_gaugeTransform {G : Type*} [Group G] (Λ : OrientedComplex)
    [Fintype Λ.P] {Q : Λ.P → G → ℂ} (hQ : ∀ p, TauCeti.IsClassFunction (Q p))
    (g : Λ.V → G) (U : Λ.E → G) :
    plaquetteWeight Λ Q (gaugeTransform Λ g U) = plaquetteWeight Λ Q U :=
  Finset.prod_congr rfl fun p _ ↦
    isClassFunction_holonomy_gaugeTransform Λ (hQ p) g U (isLoop_plaquetteBoundary Λ p)

/-- Lattice gauge partition function $Z_\Lambda(Q) = \int_{G^E} \prod_p Q_p(U_{\partial p})\,dU$. -/
noncomputable def partitionFunction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P] (Q : Λ.P → G → ℂ) : ℂ :=
  ∫ U : Λ.E → G, plaquetteWeight Λ Q U ∂(haarConfigMeasure Λ.E G)

/-- Unfolding identity for `partitionFunction`. -/
theorem partitionFunction_def {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P] (Q : Λ.P → G → ℂ) :
    partitionFunction Λ Q =
      ∫ U : Λ.E → G, plaquetteWeight Λ Q U ∂(haarConfigMeasure Λ.E G) := by rfl

section WilsonLoops

variable {G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Product of representation-character Wilson loops $\prod_{\ell \in L} \chi_\rho(U_\ell)$ for
a finite-dimensional continuous representation `ρ`. -/
noncomputable def wilsonLoopRep (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ) {E : Type*}
    (L : List (List (E × Bool))) (U : E → G) : ℂ :=
  (L.map fun ℓ ↦ ContRepresentation.character ρ hρ (holonomy U ℓ)).prod

/-- Unfolding identity for `wilsonLoopRep`. -/
theorem wilsonLoopRep_def (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ) {E : Type*}
    (L : List (List (E × Bool))) (U : E → G) :
    wilsonLoopRep ρ hρ L U =
      (L.map fun ℓ ↦ ContRepresentation.character ρ hρ (holonomy U ℓ)).prod := by rfl

/-- The empty Wilson loop list evaluates to `1`. -/
@[simp] theorem wilsonLoopRep_nil (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ)
    {E : Type*} (U : E → G) :
    wilsonLoopRep ρ hρ ([] : List (List (E × Bool))) U = 1 := by rfl

/-- Cons factorization for `wilsonLoopRep`. -/
@[simp] theorem wilsonLoopRep_cons (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ)
    {E : Type*} (ℓ : List (E × Bool)) (L : List (List (E × Bool))) (U : E → G) :
    wilsonLoopRep ρ hρ (ℓ :: L) U =
      ContRepresentation.character ρ hρ (holonomy U ℓ) * wilsonLoopRep ρ hρ L U := by
  simp [wilsonLoopRep]

/-- Any product of representation-character Wilson loops is continuous on `E → G`. -/
theorem continuous_wilsonLoopRep [IsTopologicalGroup G] (ρ : ContRepresentation ℂ G V)
    (hρ : Continuous ρ) {E : Type*} (L : List (List (E × Bool))) :
    Continuous fun U : E → G ↦ wilsonLoopRep ρ hρ L U := by
  induction L with
  | nil => simpa using (continuous_const : Continuous fun _ : E → G ↦ (1 : ℂ))
  | cons ℓ L ih =>
    have hfun : (fun U : E → G ↦ wilsonLoopRep ρ hρ (ℓ :: L) U) = fun U : E → G ↦
        ContRepresentation.character ρ hρ (holonomy U ℓ) * wilsonLoopRep ρ hρ L U := by
      funext U; exact wilsonLoopRep_cons ρ hρ ℓ L U
    rw [hfun]
    exact ((ContRepresentation.character ρ hρ).continuous.comp (continuous_holonomy ℓ)).mul ih

/-- A product of representation-character Wilson loops along closed loops is gauge invariant. -/
theorem wilsonLoopRep_gaugeTransform (Λ : OrientedComplex) (ρ : ContRepresentation ℂ G V)
    (hρ : Continuous ρ) {L : List (List (Λ.E × Bool))} (hL : ∀ ℓ ∈ L, IsLoop Λ ℓ)
    (g : Λ.V → G) (U : Λ.E → G) :
    wilsonLoopRep ρ hρ L (gaugeTransform Λ g U) = wilsonLoopRep ρ hρ L U := by
  induction L with
  | nil => rfl
  | cons ℓ L ih =>
    rw [wilsonLoopRep_cons, wilsonLoopRep_cons,
      isClassFunction_holonomy_gaugeTransform Λ
        (ContRepresentation.isClassFunction_character ρ hρ) g U
        (hL ℓ (by simp)),
      ih fun ℓ' hm ↦ hL ℓ' (by simp [hm])]

end WilsonLoops

/-- Product of fundamental-trace Wilson loops $\prod_{\ell \in L} \mathrm{tr}(U_\ell)$ for
$U(N)$. -/
def wilsonLoopUnitary (N : ℕ) {E : Type*} (L : List (List (E × Bool)))
    (U : E → Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
  (L.map fun ℓ ↦
    ((holonomy U ℓ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace).prod

/-- Unfolding identity for `wilsonLoopUnitary`. -/
theorem wilsonLoopUnitary_def (N : ℕ) {E : Type*} (L : List (List (E × Bool)))
    (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonLoopUnitary N L U =
      (L.map fun ℓ ↦
        ((holonomy U ℓ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ).trace).prod := by rfl

/-- The empty unitary Wilson loop list evaluates to `1`. -/
@[simp] theorem wilsonLoopUnitary_nil (N : ℕ) {E : Type*}
    (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonLoopUnitary N ([] : List (List (E × Bool))) U = 1 := by rfl

/-- Cons factorization for `wilsonLoopUnitary`. -/
@[simp] theorem wilsonLoopUnitary_cons (N : ℕ) {E : Type*} (ℓ : List (E × Bool))
    (L : List (List (E × Bool))) (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonLoopUnitary N (ℓ :: L) U =
      ((holonomy U ℓ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace *
        wilsonLoopUnitary N L U := by simp [wilsonLoopUnitary]

private theorem isClassFunction_unitaryTrace (N : ℕ) :
    TauCeti.IsClassFunction fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  rw [TauCeti.isClassFunction_iff]
  intro U V
  have hmul :
      ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
          ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hinv :
      ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
        (V : Matrix (Fin N) (Fin N) ℂ) = 1 := congr_arg Subtype.val (inv_mul_cancel V)
  rw [hmul, Matrix.trace_mul_cycle, hinv, Matrix.one_mul]

private theorem continuous_unitaryTrace (N : ℕ) :
    Continuous fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  unfold Matrix.trace
  exact continuous_finset_sum_aux Finset.univ fun i _ ↦
    (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

/-- Any product of $U(N)$ fundamental-trace Wilson loops is continuous on `E → U(N)`. -/
theorem continuous_wilsonLoopUnitary (N : ℕ) {E : Type*} (L : List (List (E × Bool))) :
    Continuous fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦ wilsonLoopUnitary N L U := by
  induction L with
  | nil =>
    simpa using (continuous_const :
      Continuous fun _ : E → Matrix.unitaryGroup (Fin N) ℂ ↦ (1 : ℂ))
  | cons ℓ L ih =>
    have hfun : (fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦ wilsonLoopUnitary N (ℓ :: L) U) =
        fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦
          ((holonomy U ℓ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace *
            wilsonLoopUnitary N L U := by funext U; exact wilsonLoopUnitary_cons N ℓ L U
    rw [hfun]; exact ((continuous_unitaryTrace N).comp (continuous_holonomy ℓ)).mul ih

/-- A product of $U(N)$ fundamental-trace Wilson loops along closed loops is gauge invariant. -/
theorem wilsonLoopUnitary_gaugeTransform (N : ℕ) (Λ : OrientedComplex)
    {L : List (List (Λ.E × Bool))} (hL : ∀ ℓ ∈ L, IsLoop Λ ℓ)
    (g : Λ.V → Matrix.unitaryGroup (Fin N) ℂ) (U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonLoopUnitary N L (gaugeTransform Λ g U) = wilsonLoopUnitary N L U := by
  induction L with
  | nil => rfl
  | cons ℓ L ih =>
    rw [wilsonLoopUnitary_cons, wilsonLoopUnitary_cons,
      isClassFunction_holonomy_gaugeTransform Λ (isClassFunction_unitaryTrace N) g U
        (hL ℓ (by simp)),
      ih fun ℓ' hm ↦ hL ℓ' (by simp [hm])]

/-- For `0 < N`, the fundamental-trace unitary Wilson loop equals the character Wilson loop in
the fundamental irreducible representation of $U(N)$. -/
theorem wilsonLoopUnitary_eq_wilsonLoopRep_fundamental (N : ℕ) (hN : 0 < N) {E : Type*}
    (L : List (List (E × Bool))) (U : E → Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonLoopUnitary N L U =
      wilsonLoopRep
        (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.fundamentalWeight N hN)).rep
        (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.fundamentalWeight N hN)).continuous_rep
        L U := by
  induction L with
  | nil => rfl
  | cons ℓ L ih =>
    rw [wilsonLoopUnitary_cons, wilsonLoopRep_cons, ih, UnitaryRep.character_unitaryWeylIrrepModel,
      UnitaryRep.unitaryWeylChar_fundamentalWeight N hN]

section ExpectationsAndCoefficients

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized expectation value of a representation-character Wilson loop product `L` for any
finite-dimensional continuous representation `ρ`. -/
noncomputable def wilsonExpectationRep (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    (Q : Λ.P → G → ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ)
    (L : List (List (Λ.E × Bool))) : ℂ :=
  (partitionFunction Λ Q)⁻¹ *
    ∫ U : Λ.E → G, wilsonLoopRep ρ hρ L U * plaquetteWeight Λ Q U ∂(haarConfigMeasure Λ.E G)

/-- Unfolding identity for `wilsonExpectationRep`. -/
theorem wilsonExpectationRep_def (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    (Q : Λ.P → G → ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ)
    (L : List (List (Λ.E × Bool))) :
    wilsonExpectationRep Λ Q ρ hρ L =
      (partitionFunction Λ Q)⁻¹ *
        ∫ U : Λ.E → G, wilsonLoopRep ρ hρ L U * plaquetteWeight Λ Q U
          ∂(haarConfigMeasure Λ.E G) := by rfl

/-- The expectation of the empty Wilson loop list equals `1` when `partitionFunction ≠ 0`. -/
theorem wilsonExpectationRep_nil (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {Q : Λ.P → G → ℂ} (hZ : partitionFunction Λ Q ≠ 0) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (ρ : ContRepresentation ℂ G V)
    (hρ : Continuous ρ) :
    wilsonExpectationRep Λ Q ρ hρ [] = 1 := by
  rw [wilsonExpectationRep_def]; simp only [wilsonLoopRep_nil, one_mul]; exact inv_mul_cancel₀ hZ

/-- Spectral (character-Fourier) state-sum coefficient $\prod_{p \in P} c_{\alpha(p)}(Q_p)$. -/
noncomputable def spectralCoeff (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (α : Λ.P → ι) : ℂ :=
  ∏ p : Λ.P, TauCeti.characterFourierCoeff (models (α p)) (Q p)

/-- Unfolding identity for `spectralCoeff`. -/
theorem spectralCoeff_def (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (α : Λ.P → ι) :
    spectralCoeff Λ models Q α =
      ∏ p : Λ.P, TauCeti.characterFourierCoeff (models (α p)) (Q p) := by rfl

/-- Topological (Haar-integrated character) state-sum coefficient for representation Wilson
loops in any finite-dimensional continuous representation `ρ`. -/
noncomputable def topologicalCoeffRep (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (ρ : ContRepresentation ℂ G V)
    (hρ : Continuous ρ) (L : List (List (Λ.E × Bool))) (α : Λ.P → ι) : ℂ :=
  ∫ U : Λ.E → G,
    wilsonLoopRep ρ hρ L U *
      (∏ p : Λ.P,
        ContRepresentation.character (models (α p)).rep (models (α p)).continuous_rep
          (holonomy U (Λ.plaquetteBoundary p)))
    ∂(haarConfigMeasure Λ.E G)

/-- Unfolding identity for `topologicalCoeffRep`. -/
theorem topologicalCoeffRep_def (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (ρ : ContRepresentation ℂ G V)
    (hρ : Continuous ρ) (L : List (List (Λ.E × Bool))) (α : Λ.P → ι) :
    topologicalCoeffRep Λ models ρ hρ L α =
      ∫ U : Λ.E → G,
        wilsonLoopRep ρ hρ L U *
          (∏ p : Λ.P,
            ContRepresentation.character (models (α p)).rep (models (α p)).continuous_rep
              (holonomy U (Λ.plaquetteBoundary p)))
        ∂(haarConfigMeasure Λ.E G) := by rfl

/-- Spectral partition function
$\widehat{Z}_\Lambda(Q) = \sum_\alpha \prod_p c_{\alpha(p)}(Q_p)$. -/
noncomputable def spectralPartitionFunction (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) : ℂ :=
  ∑' α : Λ.P → ι, spectralCoeff Λ models Q α

/-- Unfolding identity for `spectralPartitionFunction`. -/
theorem spectralPartitionFunction_def (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) :
    spectralPartitionFunction Λ models Q = ∑' α : Λ.P → ι, spectralCoeff Λ models Q α := by rfl

/-- Normalized spectral weight $\widehat{Z}_\Lambda(Q)^{-1} \prod_p c_{\alpha(p)}(Q_p)$. -/
noncomputable def spectralWeight (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (α : Λ.P → ι) : ℂ :=
  (spectralPartitionFunction Λ models Q)⁻¹ * spectralCoeff Λ models Q α

/-- Unfolding identity for `spectralWeight`. -/
theorem spectralWeight_def (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (α : Λ.P → ι) :
    spectralWeight Λ models Q α =
      (spectralPartitionFunction Λ models Q)⁻¹ * spectralCoeff Λ models Q α := by rfl

/-- Spectral expectation $\sum_\alpha w(\alpha)\,f(\alpha)$ on plaquette labelings. -/
noncomputable def spectralExpectation (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (f : (Λ.P → ι) → ℂ) : ℂ :=
  ∑' α : Λ.P → ι, spectralWeight Λ models Q α * f α

/-- Unfolding identity for `spectralExpectation`. -/
theorem spectralExpectation_def (Λ : OrientedComplex) [Fintype Λ.P]
    (models : ι → TauCeti.IrrepModel ℂ G) (Q : Λ.P → C(G, ℂ)) (f : (Λ.P → ι) → ℂ) :
    spectralExpectation Λ models Q f =
      ∑' α : Λ.P → ι, spectralWeight Λ models Q α * f α := by rfl

/-! ### Section 4: State-Sum Representation Theorems -/

/-- **Partition-function state-sum expansion** over an irreducible skeleton. -/
theorem partitionFunction_eq_tsum_spectralCoeff_mul_topologicalCoeffRep [T2Space G]
    (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {Q : Λ.P → C(G, ℂ)}
    (hQ : ∀ p, CompactGroupFourier.HasAbsSummableCharacterExpansion models (Q p))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ) :
    partitionFunction Λ (fun p ↦ Q p) =
      ∑' α : Λ.P → ι, spectralCoeff Λ models Q α * topologicalCoeffRep Λ models ρ hρ [] α := by
  have hex := CompactGroupFourier.integral_mul_prod_eq_tsum_characterFourierCoeff
    (E := Λ.E) (P := Λ.P) h hQ (W := fun _ : Λ.E → G ↦ (1 : ℂ)) continuous_const
    (fun p U ↦ holonomy U (Λ.plaquetteBoundary p))
    (fun p ↦ continuous_holonomy (Λ.plaquetteBoundary p))
  simpa [partitionFunction_def, plaquetteWeight_def, haarConfigMeasure_def,
    spectralCoeff_def, topologicalCoeffRep_def, wilsonLoopRep_nil] using hex

/-- **Representation Wilson loop state-sum expansion** over an irreducible skeleton for any
finite-dimensional continuous representation `ρ`. -/
theorem wilsonExpectationRep_eq_tsum_spectralCoeff_mul_topologicalCoeff [T2Space G]
    (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {Q : Λ.P → C(G, ℂ)}
    (hQ : ∀ p, CompactGroupFourier.HasAbsSummableCharacterExpansion models (Q p))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ) (L : List (List (Λ.E × Bool))) :
    wilsonExpectationRep Λ (fun p ↦ Q p) ρ hρ L =
      (partitionFunction Λ (fun p ↦ Q p))⁻¹ *
        ∑' α : Λ.P → ι, spectralCoeff Λ models Q α * topologicalCoeffRep Λ models ρ hρ L α := by
  rw [wilsonExpectationRep_def]; congr 1
  have hex := CompactGroupFourier.integral_mul_prod_eq_tsum_characterFourierCoeff
    (E := Λ.E) (P := Λ.P) h hQ (W := wilsonLoopRep ρ hρ L) (continuous_wilsonLoopRep ρ hρ L)
    (fun p U ↦ holonomy U (Λ.plaquetteBoundary p))
    (fun p ↦ continuous_holonomy (Λ.plaquetteBoundary p))
  simpa [plaquetteWeight_def, haarConfigMeasure_def,
    spectralCoeff_def, topologicalCoeffRep_def] using hex

/-- **Spectral-ratio state-sum formula for representation Wilson loops** in any
finite-dimensional continuous representation `ρ`. -/
theorem wilsonExpectationRep_eq_div_spectralExpectation [T2Space G]
    (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {Q : Λ.P → C(G, ℂ)}
    (hQ : ∀ p, CompactGroupFourier.HasAbsSummableCharacterExpansion models (Q p))
    (hZ : partitionFunction Λ (fun p ↦ Q p) ≠ 0)
    (hZhat : spectralPartitionFunction Λ models Q ≠ 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ContRepresentation ℂ G V) (hρ : Continuous ρ) (L : List (List (Λ.E × Bool))) :
    wilsonExpectationRep Λ (fun p ↦ Q p) ρ hρ L =
      spectralExpectation Λ models Q (topologicalCoeffRep Λ models ρ hρ L) /
        spectralExpectation Λ models Q (topologicalCoeffRep Λ models ρ hρ []) := by
  rw [wilsonExpectationRep_eq_tsum_spectralCoeff_mul_topologicalCoeff Λ h hQ ρ hρ L]
  refine inv_mul_eq_div_of_mul_eq hZ hZhat ?_ ?_
  · simp only [spectralExpectation_def, spectralWeight_def, mul_assoc, tsum_mul_left]
  · simp only [spectralExpectation_def, spectralWeight_def, mul_assoc, tsum_mul_left]
    rw [← partitionFunction_eq_tsum_spectralCoeff_mul_topologicalCoeffRep Λ h hQ ρ hρ]

end ExpectationsAndCoefficients

/-- Normalized expectation value of a $U(N)$ fundamental-trace Wilson loop product `L`. -/
noncomputable def wilsonExpectationUnitary (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (Q : Λ.P → Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (L : List (List (Λ.E × Bool))) : ℂ :=
  (partitionFunction Λ Q)⁻¹ *
    ∫ U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ,
      wilsonLoopUnitary N L U * plaquetteWeight Λ Q U
      ∂(haarConfigMeasure Λ.E (Matrix.unitaryGroup (Fin N) ℂ))

/-- Unfolding identity for `wilsonExpectationUnitary`. -/
theorem wilsonExpectationUnitary_def (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (Q : Λ.P → Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (L : List (List (Λ.E × Bool))) :
    wilsonExpectationUnitary N Λ Q L =
      (partitionFunction Λ Q)⁻¹ *
        ∫ U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ,
          wilsonLoopUnitary N L U * plaquetteWeight Λ Q U
          ∂(haarConfigMeasure Λ.E (Matrix.unitaryGroup (Fin N) ℂ)) := by rfl

/-- The $U(N)$ Wilson expectation of the empty loop list equals `1` when `partitionFunction ≠ 0`. -/
theorem wilsonExpectationUnitary_nil (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] {Q : Λ.P → Matrix.unitaryGroup (Fin N) ℂ → ℂ}
    (hZ : partitionFunction Λ Q ≠ 0) :
    wilsonExpectationUnitary N Λ Q [] = 1 := by
  rw [wilsonExpectationUnitary_def]; simp only [wilsonLoopUnitary_nil, one_mul]
  exact inv_mul_cancel₀ hZ

/-- Topological (Haar-integrated Weyl character) state-sum coefficient for $U(N)$ fundamental
Wilson loops. -/
noncomputable def topologicalCoeffUnitary (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (L : List (List (Λ.E × Bool)))
    (α : Λ.P → TauCeti.DominantWeight N) : ℂ :=
  ∫ U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ,
    wilsonLoopUnitary N L U *
      (∏ p : Λ.P, TauCeti.unitaryWeylChar N (α p) (holonomy U (Λ.plaquetteBoundary p)))
    ∂(haarConfigMeasure Λ.E (Matrix.unitaryGroup (Fin N) ℂ))

/-- Unfolding identity for `topologicalCoeffUnitary`. -/
theorem topologicalCoeffUnitary_def (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (L : List (List (Λ.E × Bool)))
    (α : Λ.P → TauCeti.DominantWeight N) :
    topologicalCoeffUnitary N Λ L α =
      ∫ U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ,
        wilsonLoopUnitary N L U *
          (∏ p : Λ.P, TauCeti.unitaryWeylChar N (α p) (holonomy U (Λ.plaquetteBoundary p)))
        ∂(haarConfigMeasure Λ.E (Matrix.unitaryGroup (Fin N) ℂ)) := by rfl

/-- **$U(N)$ Wilson loop state-sum expansion** over dominant-weight plaquette labelings. -/
theorem wilsonExpectationUnitary_eq_tsum_spectralCoeff_mul_topologicalCoeff
    (N : ℕ) (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {Q : Λ.P → C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)}
    (hQ : ∀ p, CompactGroupFourier.HasAbsSummableCharacterExpansion
      (UnitaryRep.unitaryWeylIrrepModel N) (Q p))
    (L : List (List (Λ.E × Bool))) :
    wilsonExpectationUnitary N Λ (fun p ↦ Q p) L =
      (partitionFunction Λ (fun p ↦ Q p))⁻¹ *
        ∑' α : Λ.P → TauCeti.DominantWeight N,
          spectralCoeff Λ (UnitaryRep.unitaryWeylIrrepModel N) Q α *
            topologicalCoeffUnitary N Λ L α := by
  rw [wilsonExpectationUnitary_def]; congr 1
  have hex := CompactGroupFourier.integral_mul_prod_eq_tsum_characterFourierCoeff
    (E := Λ.E) (P := Λ.P) (UnitaryRep.isIrrepSkeleton_unitaryWeylIrrepModel N) hQ
    (W := wilsonLoopUnitary N L) (continuous_wilsonLoopUnitary N L)
    (fun p U ↦ holonomy U (Λ.plaquetteBoundary p))
    (fun p ↦ continuous_holonomy (Λ.plaquetteBoundary p))
  have hchar : ∀ (α : Λ.P → TauCeti.DominantWeight N)
      (U : Λ.E → Matrix.unitaryGroup (Fin N) ℂ),
      (∏ p : Λ.P, ContRepresentation.character
        (UnitaryRep.unitaryWeylIrrepModel N (α p)).rep
        (UnitaryRep.unitaryWeylIrrepModel N (α p)).continuous_rep
        (holonomy U (Λ.plaquetteBoundary p))) =
      ∏ p : Λ.P, TauCeti.unitaryWeylChar N (α p) (holonomy U (Λ.plaquetteBoundary p)) := by
    intro α U; exact Finset.prod_congr rfl fun p _ ↦ by
      rw [UnitaryRep.character_unitaryWeylIrrepModel]
  simpa [plaquetteWeight_def, haarConfigMeasure_def, spectralCoeff_def,
    topologicalCoeffUnitary_def, hchar] using hex

/-- **Spectral-ratio state-sum formula for $U(N)$ Wilson loops.** -/
theorem wilsonExpectationUnitary_eq_div_spectralExpectation
    (N : ℕ) (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {Q : Λ.P → C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)}
    (hQ : ∀ p, CompactGroupFourier.HasAbsSummableCharacterExpansion
      (UnitaryRep.unitaryWeylIrrepModel N) (Q p))
    (hZ : partitionFunction Λ (fun p ↦ Q p) ≠ 0)
    (hZhat : spectralPartitionFunction Λ (UnitaryRep.unitaryWeylIrrepModel N) Q ≠ 0)
    (L : List (List (Λ.E × Bool))) :
    wilsonExpectationUnitary N Λ (fun p ↦ Q p) L =
      spectralExpectation Λ (UnitaryRep.unitaryWeylIrrepModel N) Q
          (topologicalCoeffUnitary N Λ L) /
        spectralExpectation Λ (UnitaryRep.unitaryWeylIrrepModel N) Q
          (topologicalCoeffUnitary N Λ []) := by
  have hZeq : partitionFunction Λ (fun p ↦ Q p) =
      ∑' α : Λ.P → TauCeti.DominantWeight N,
        spectralCoeff Λ (UnitaryRep.unitaryWeylIrrepModel N) Q α *
          topologicalCoeffUnitary N Λ [] α := by
    have h1 := wilsonExpectationUnitary_eq_tsum_spectralCoeff_mul_topologicalCoeff N Λ hQ []
    rw [wilsonExpectationUnitary_nil N Λ hZ] at h1
    simpa [mul_assoc, mul_inv_cancel_left₀ hZ] using
      congr_arg (fun z ↦ partitionFunction Λ (fun p ↦ Q p) * z) h1
  rw [wilsonExpectationUnitary_eq_tsum_spectralCoeff_mul_topologicalCoeff N Λ hQ L]
  refine inv_mul_eq_div_of_mul_eq hZ hZhat ?_ ?_
  · simp only [spectralExpectation_def, spectralWeight_def, mul_assoc, tsum_mul_left]
  · simp only [spectralExpectation_def, spectralWeight_def, mul_assoc, tsum_mul_left]
    rw [← hZeq]

/-! ### Section 5: Unconditional Specialization to the $U(N)$ Wilson Action -/

/-- The $U(N)$ Wilson action $\exp(t\,\mathrm{Re}\,\mathrm{tr}\,U)$ unconditionally has an
absolutely summable character expansion for every $N \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasAbsSummableCharacterExpansion_wilsonAction (N : ℕ) (t : ℝ) :
    CompactGroupFourier.HasAbsSummableCharacterExpansion
      (UnitaryRep.unitaryWeylIrrepModel N) (UnitaryRep.wilsonAction N t) :=
  (CompactGroupFourier.hasAbsSummableCharacterExpansion_iff _ _).mpr
    ⟨UnitaryRep.isClassFunction_wilsonAction N t,
      UnitaryRep.summable_dim_mul_norm_characterFourierCoeff_wilsonAction N t⟩

private theorem abs_mul_trace_re_le (N : ℕ) (t : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    |t * (U : Matrix (Fin N) (Fin N) ℂ).trace.re| ≤ |t| * (N : ℝ) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (UnitaryRep.norm_trace_unitary_le N U)) (abs_nonneg t)

private theorem measurable_matrix_mul {X : Type*} [MeasurableSpace X] {N : ℕ}
    {f g : X → Matrix (Fin N) (Fin N) ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable fun x ↦ ∑ k : Fin N, f x i k * g x k j
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private theorem measurable_holonomy_unitary_val (N : ℕ) {E : Type*} (w : List (E × Bool)) :
    Measurable fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦
      ((holonomy U w : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    cases s with
    | mk e b =>
      cases b
      · have hstep : Measurable fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦
            (((U e)⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
          (continuous_subtype_val.comp continuous_inv).measurable.comp (measurable_pi_apply e)
        simpa [holonomy_cons] using measurable_matrix_mul hstep ih
      · have hstep : Measurable fun U : E → Matrix.unitaryGroup (Fin N) ℂ ↦
            ((U e : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
          continuous_subtype_val.measurable.comp (measurable_pi_apply e)
        simpa [holonomy_cons] using measurable_matrix_mul hstep ih

/-- For every finite oriented 2-complex `Λ`, rank `N`, and real plaquette couplings `β`, the real
part of the $U(N)$ Wilson-action partition function is strictly positive. -/
theorem partitionFunction_wilsonAction_re_pos (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (β : Λ.P → ℝ) :
    0 < (partitionFunction Λ (fun p ↦ UnitaryRep.wilsonAction N (β p))).re := by
  let μ : Measure (Λ.E → Matrix.unitaryGroup (Fin N) ℂ) :=
    haarConfigMeasure Λ.E (Matrix.unitaryGroup (Fin N) ℂ)
  let f : (Λ.E → Matrix.unitaryGroup (Fin N) ℂ) → ℝ := fun U ↦
    ∏ p : Λ.P, Real.exp
      (β p * ((holonomy U (Λ.plaquetteBoundary p) : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ).trace.re)
  let c : ℝ := ∏ p : Λ.P, Real.exp (-(|β p| * (N : ℝ)))
  let M : ℝ := ∏ p : Λ.P, Real.exp (|β p| * (N : ℝ))
  have hc_pos : 0 < c := Finset.prod_pos fun p _ ↦ Real.exp_pos _
  have hf_meas : Measurable f := by
    refine Finset.measurable_prod Finset.univ fun p _ ↦ Real.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_re.measurable.comp ?_))
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp
        ((measurable_pi_apply i).comp (measurable_holonomy_unitary_val N (Λ.plaquetteBoundary p)))
  have : IsProbabilityMeasure μ := by
    rw [show μ = Measure.pi fun _ : Λ.E ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) from
      rfl]
    infer_instance
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ ↦ (Real.exp_pos _).le)]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p _ ↦
      Real.exp_le_exp.mpr (abs_le.mp (abs_mul_trace_re_le N (β p) _)).2
  have hZ_eq : partitionFunction Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)) =
      ((∫ U, f U ∂μ : ℝ) : ℂ) := by
    rw [partitionFunction_def]
    have hpw : ∀ U, plaquetteWeight Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)) U = (f U : ℂ) := by
      intro U; rw [plaquetteWeight_def]; simp only [UnitaryRep.wilsonAction_eq_ofReal_exp, f,
        Complex.ofReal_prod]
    simp_rw [hpw]; exact integral_ofReal
  have hint_ge : c ≤ ∫ U, f U ∂μ := by
    have hconst : ∫ _ : Λ.E → Matrix.unitaryGroup (Fin N) ℂ, c ∂μ = c := by simp
    rw [← hconst]
    exact integral_mono (integrable_const c) hf_int fun U ↦
      Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p _ ↦
        Real.exp_le_exp.mpr (abs_le.mp (abs_mul_trace_re_le N (β p) _)).1
  rw [hZ_eq, Complex.ofReal_re]
  exact lt_of_lt_of_le hc_pos hint_ge

/-- The $U(N)$ Wilson-action partition function is nonzero for every finite oriented 2-complex
and every real plaquette coupling function `β`. -/
theorem partitionFunction_wilsonAction_ne_zero (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (β : Λ.P → ℝ) :
    partitionFunction Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)) ≠ 0 := by
  intro h0
  have hpos := partitionFunction_wilsonAction_re_pos N Λ β
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem characterFourierCoeff_wilsonAction_trivial_re_pos (N : ℕ) (t : ℝ) :
    0 < (TauCeti.characterFourierCoeff
      (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.trivialWeight N))
      (UnitaryRep.wilsonAction N t)).re := by
  let μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)
  let f : Matrix.unitaryGroup (Fin N) ℂ → ℝ :=
    fun U ↦ Real.exp (t * (U : Matrix (Fin N) (Fin N) ℂ).trace.re)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp (continuous_unitaryTrace N)))
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hval : TauCeti.characterFourierCoeff
      (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.trivialWeight N))
      (UnitaryRep.wilsonAction N t) = ((∫ U, f U ∂μ : ℝ) : ℂ) := by
    rw [TauCeti.characterFourierCoeff_def]
    have hfun : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        UnitaryRep.wilsonAction N t U * (starRingEnd ℂ) (ContRepresentation.character
          (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.trivialWeight N)).rep
          (UnitaryRep.unitaryWeylIrrepModel N (UnitaryRep.trivialWeight N)).continuous_rep U) =
        (f U : ℂ) := fun U ↦ by
      rw [UnitaryRep.character_unitaryWeylIrrepModel, UnitaryRep.unitaryWeylChar_trivialWeight,
        map_one, mul_one, UnitaryRep.wilsonAction_eq_ofReal_exp]
    simp_rw [hfun]; exact integral_ofReal
  have hint_ge : Real.exp (-(|t| * (N : ℝ))) ≤ ∫ U, f U ∂μ := by
    have hconst : ∫ _ : Matrix.unitaryGroup (Fin N) ℂ, Real.exp (-(|t| * (N : ℝ))) ∂μ =
        Real.exp (-(|t| * (N : ℝ))) := by simp [μ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hf_int fun U ↦
      Real.exp_le_exp.mpr (abs_le.mp (abs_mul_trace_re_le N t U)).1
  rw [hval, Complex.ofReal_re]
  exact lt_of_lt_of_le (Real.exp_pos _) hint_ge

private theorem tsum_characterFourierCoeff_wilsonAction_ne_zero (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' l : TauCeti.DominantWeight N,
      TauCeti.characterFourierCoeff
        (UnitaryRep.unitaryWeylIrrepModel N l) (UnitaryRep.wilsonAction N t)) ≠ 0 := by
  have hsum := (hasAbsSummableCharacterExpansion_wilsonAction N t).summable_coeff
  have hsum_re := Complex.reCLM.summable hsum
  have hre_eq : (∑' l : TauCeti.DominantWeight N,
      TauCeti.characterFourierCoeff
        (UnitaryRep.unitaryWeylIrrepModel N l) (UnitaryRep.wilsonAction N t)).re =
      ∑' l : TauCeti.DominantWeight N,
        (TauCeti.characterFourierCoeff
          (UnitaryRep.unitaryWeylIrrepModel N l) (UnitaryRep.wilsonAction N t)).re :=
    Complex.reCLM.map_tsum hsum
  have hpos : 0 < (∑' l : TauCeti.DominantWeight N,
      TauCeti.characterFourierCoeff
        (UnitaryRep.unitaryWeylIrrepModel N l) (UnitaryRep.wilsonAction N t)).re := by
    rw [hre_eq]
    exact lt_of_lt_of_le (characterFourierCoeff_wilsonAction_trivial_re_pos N t)
      (hsum_re.le_tsum (UnitaryRep.trivialWeight N) fun l _ ↦
        (UnitaryRep.characterFourierCoeff_wilsonAction_re_nonneg N ht l).2)
  intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- For nonnegative plaquette couplings `0 ≤ β p`, the $U(N)$ Wilson-action spectral partition
function is nonzero. -/
theorem spectralPartitionFunction_wilsonAction_ne_zero (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.P] {β : Λ.P → ℝ} (hβ : ∀ p, 0 ≤ β p) :
    spectralPartitionFunction Λ (UnitaryRep.unitaryWeylIrrepModel N)
      (fun p ↦ UnitaryRep.wilsonAction N (β p)) ≠ 0 := by
  rw [spectralPartitionFunction_def]
  simp_rw [spectralCoeff_def]
  rw [CompactGroupFourier.tsum_prod_characterFourierCoeff
    (fun p ↦ hasAbsSummableCharacterExpansion_wilsonAction N (β p))]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
    tsum_characterFourierCoeff_wilsonAction_ne_zero N (hβ p)

/-- **Unconditional $U(N)$ Wilson-action state-sum expansion** for arbitrary real couplings `β`. -/
theorem wilsonExpectationUnitary_wilsonAction_eq_tsum (N : ℕ) (Λ : OrientedComplex)
    [Fintype Λ.E] [Fintype Λ.P] (β : Λ.P → ℝ) (L : List (List (Λ.E × Bool))) :
    wilsonExpectationUnitary N Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)) L =
      (partitionFunction Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)))⁻¹ *
        ∑' α : Λ.P → TauCeti.DominantWeight N,
          spectralCoeff Λ (UnitaryRep.unitaryWeylIrrepModel N)
            (fun p ↦ UnitaryRep.wilsonAction N (β p)) α *
            topologicalCoeffUnitary N Λ L α :=
  wilsonExpectationUnitary_eq_tsum_spectralCoeff_mul_topologicalCoeff N Λ
    (fun p ↦ hasAbsSummableCharacterExpansion_wilsonAction N (β p)) L

/-- **Unconditional $U(N)$ Wilson-action spectral-ratio formula** for nonnegative couplings `β`. -/
theorem wilsonExpectationUnitary_wilsonAction_eq_div_spectralExpectation
    (N : ℕ) (Λ : OrientedComplex) [Fintype Λ.E] [Fintype Λ.P]
    {β : Λ.P → ℝ} (hβ : ∀ p, 0 ≤ β p) (L : List (List (Λ.E × Bool))) :
    wilsonExpectationUnitary N Λ (fun p ↦ UnitaryRep.wilsonAction N (β p)) L =
      spectralExpectation Λ (UnitaryRep.unitaryWeylIrrepModel N)
          (fun p ↦ UnitaryRep.wilsonAction N (β p))
          (topologicalCoeffUnitary N Λ L) /
        spectralExpectation Λ (UnitaryRep.unitaryWeylIrrepModel N)
          (fun p ↦ UnitaryRep.wilsonAction N (β p))
          (topologicalCoeffUnitary N Λ []) :=
  wilsonExpectationUnitary_eq_div_spectralExpectation N Λ
    (fun p ↦ hasAbsSummableCharacterExpansion_wilsonAction N (β p))
    (partitionFunction_wilsonAction_ne_zero N Λ β)
    (spectralPartitionFunction_wilsonAction_ne_zero N Λ hβ) L

/-! ### Section 6: Concrete Non-Vacuity Witness on the Unit Square in $\mathbb{Z}^2$ -/

/-- Concrete non-vacuity witness on the $1 \times 1$ unit square in $\mathbb{Z}^2$ with gauge
group $U(2)$ and Wilson coupling $\beta = 1$: the complex has 4 vertices, 4 edges, and 1
plaquette, both partition functions are nonzero, and the spectral-ratio state-sum formula holds
for the plaquette boundary Wilson loop. -/
theorem cubicBox_two_one_wilsonAction_witness :
    let p₀ : (cubicBox 2 ![1, 1]).P :=
      ⟨fun _ ↦ 0, 0, 1, by decide, by decide, by decide⟩
    let Q : (cubicBox 2 ![1, 1]).P → C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) :=
      fun _ ↦ UnitaryRep.wilsonAction 2 1
    let L : List (List ((cubicBox 2 ![1, 1]).E × Bool)) :=
      [(cubicBox 2 ![1, 1]).plaquetteBoundary p₀]
    Fintype.card (cubicBox 2 ![1, 1]).V = 4 ∧
      Fintype.card (cubicBox 2 ![1, 1]).E = 4 ∧
      Fintype.card (cubicBox 2 ![1, 1]).P = 1 ∧
      partitionFunction (cubicBox 2 ![1, 1]) (fun p ↦ Q p) ≠ 0 ∧
      spectralPartitionFunction (cubicBox 2 ![1, 1])
        (UnitaryRep.unitaryWeylIrrepModel 2) Q ≠ 0 ∧
      wilsonExpectationUnitary 2 (cubicBox 2 ![1, 1]) (fun p ↦ Q p) L =
        spectralExpectation (cubicBox 2 ![1, 1]) (UnitaryRep.unitaryWeylIrrepModel 2) Q
            (topologicalCoeffUnitary 2 (cubicBox 2 ![1, 1]) L) /
          spectralExpectation (cubicBox 2 ![1, 1]) (UnitaryRep.unitaryWeylIrrepModel 2) Q
            (topologicalCoeffUnitary 2 (cubicBox 2 ![1, 1]) []) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact partitionFunction_wilsonAction_ne_zero 2 (cubicBox 2 ![1, 1]) (fun _ ↦ (1 : ℝ))
  · exact spectralPartitionFunction_wilsonAction_ne_zero 2 (cubicBox 2 ![1, 1])
      (β := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  · exact wilsonExpectationUnitary_wilsonAction_eq_div_spectralExpectation 2
      (cubicBox 2 ![1, 1]) (β := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) _

end LatticeGauge
