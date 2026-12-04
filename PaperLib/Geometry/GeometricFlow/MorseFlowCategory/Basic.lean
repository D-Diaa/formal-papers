/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import PaperLib.Topology.CategoryTheory.Basic
public import TauCeti.Geometry.Manifold.Morse.GradientFlow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient

import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
import TauCeti.Analysis.Calculus.Morse.OneDimensional
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.CategoryTheory.Nerve

/-!
# The Morse Flow Category and Classifying Space of a Riemannian Manifold

For a real-valued function `f : M → ℝ` on a boundaryless `C¹` manifold `M` modelled on a
finite-dimensional real normed space `E` whose tangent bundle carries a Riemannian metric, this
module constructs the height-reparametrized Morse flow category
`PaperLib.MorseTheory.MorseFlowCategory E f`, proves that it forms a topological category under
standard Lean axioms whenever `f` is continuous, defines its thin geometric realization
classifying space `PaperLib.MorseTheory.morseClassifyingSpace E f`, and proves base-case
homeomorphisms and non-compact sharpness counterexamples under standard Lean axioms.

## Mathematical design

Rather than quotienting parametrized trajectories by `ℝ`-translations and equipping moduli spaces of
broken trajectories with smooth manifold-with-corners charts in advance, each morphism `p ⟶ q` in
`PaperLib.MorseTheory.MorseFlowCategory E f` is represented directly by its continuous
height-reparametrized trace `γ : C(ℝ, M)` clamped to `q` on `(-∞, f q]` and to `p` on `[f p, +∞)`,
satisfying `f (γ s) = s` on `[f q, f p]` and pieced together from finitely many negative-gradient
integral curves `u_i : ℝ → M` of `-mgradient 𝓘(ℝ, E) f`. Keeping all broken-trajectory witness data
inside a `Prop` field ensures that `MorseFlowCategory E f` is a small category in `Type u`, that
morphism equality is pointwise equality of curves, and that categorical composition (piecewise
concatenation at the intermediate critical value `f q`) is strictly associative and continuous for
the compact-open topology on `C(ℝ, M)`.

## Main declarations

* `PaperLib.MorseTheory.MorseFlowCategory`, `PaperLib.MorseTheory.MorseFlowMorphism`,
  `PaperLib.MorseTheory.MorseFlowMorphism.ofSingleTrajectory`: object wrapper on critical points,
  height-reparametrized broken negative-gradient morphisms, category instance, and `1`-segment
  constructor.
* `PaperLib.MorseTheory.instTopologicalSpaceTotalMorseFlowCategory`,
  `PaperLib.MorseTheory.isTopologicalCategory_morseFlowCategory`: subspace total-arrow topology from
  `MorseFlowCategory E f × MorseFlowCategory E f × C(ℝ, M)` and continuity of source, target, unit,
  and composition when `f` is continuous.
* `PaperLib.MorseTheory.morseClassifyingSpace`: thin geometric realization
  `CategoryTheory.SimplicialObject.geometricRealization` applied to
  `TauCeti.topologicalNerve (MorseFlowCategory E f)`.
* `PaperLib.MorseTheory.isEmpty_morseClassifyingSpace_of_criticalPoints_eq_empty`,
  `PaperLib.MorseTheory.morseClassifyingSpace_homeomorph_of_unique_criticalPoint`,
  `PaperLib.MorseTheory.morseClassifyingSpace_homeomorph_of_finrank_eq_zero`: base cases proved
  unconditionally under standard Lean axioms, including all `0`-dimensional compact Hausdorff `C¹`
  manifolds.
* `PaperLib.MorseTheory.isMorse_id_real`,
  `PaperLib.MorseTheory.not_nonempty_homotopyEquiv_morseClassifyingSpace_id_real`,
  `PaperLib.MorseTheory.isMorse_neg_half_sq_real`,
  `PaperLib.MorseTheory.not_nonempty_homeomorph_morseClassifyingSpace_neg_half_sq_real`:
  compactness-sharpness counterexamples on `ℝ` proved under standard Lean axioms.

## References

* R. L. Cohen, J. D. S. Jones, and G. B. Segal, *Morse theory and classifying spaces*,
  Stanford/Warwick preprint, 1995.
* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. **2**(4) (2010), 469–526, DOI: 10.1142/S1793525310000409.
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Opposite Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

universe u

namespace PaperLib.MorseTheory

section ObjectCarrier

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- The object type of the **Morse flow category** of a real-valued function `f : M → ℝ` on a
manifold `M` modelled on `E`, wrapping `TauCeti.criticalPoints 𝓘(ℝ, E) f` in `Type u` with the
subspace topology inherited from `M`. -/
@[ext]
structure MorseFlowCategory (f : M → ℝ) : Type u where
  /-- The underlying critical point in `M`. -/
  point : M
  /-- Proof that `point` belongs to `TauCeti.criticalPoints 𝓘(ℝ, E) f`. -/
  mem_criticalPoints : point ∈ criticalPoints 𝓘(ℝ, E) f

namespace MorseFlowCategory

variable (f : M → ℝ)

/-- Equivalence between `MorseFlowCategory E f` and `↥(criticalPoints 𝓘(ℝ, E) f)`. -/
@[expose]
def equivSubtype : MorseFlowCategory E f ≃ ↥(criticalPoints 𝓘(ℝ, E) f) where
  toFun p := ⟨p.point, p.mem_criticalPoints⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

variable {E f}

@[simp, grind =]
theorem coe_equivSubtype_apply (p : MorseFlowCategory E f) :
    (equivSubtype E f p : M) = p.point := rfl

@[simp, grind =]
theorem equivSubtype_symm_point (p : ↥(criticalPoints 𝓘(ℝ, E) f)) :
    ((equivSubtype E f).symm p).point = (p : M) := rfl

variable (E f) in
/-- Objects of `MorseFlowCategory E f` carry the subspace topology induced from `M` by `point`. -/
instance instTopologicalSpace : TopologicalSpace (MorseFlowCategory E f) :=
  TopologicalSpace.induced MorseFlowCategory.point inferInstance

/-- The projection `MorseFlowCategory.point : MorseFlowCategory E f → M` is continuous. -/
@[fun_prop]
theorem continuous_point : Continuous (MorseFlowCategory.point : MorseFlowCategory E f → M) :=
  continuous_induced_dom

/-- The projection `MorseFlowCategory.point : MorseFlowCategory E f → M` is a topological
embedding. -/
theorem isEmbedding_point :
    Topology.IsEmbedding (MorseFlowCategory.point : MorseFlowCategory E f → M) where
  eq_induced := by rfl
  injective := by intro _ _ h; exact MorseFlowCategory.ext h

variable (E f) in
/-- Homeomorphism between `MorseFlowCategory E f` and `↥(criticalPoints 𝓘(ℝ, E) f)`. -/
def homeomorphSubtype : MorseFlowCategory E f ≃ₜ ↥(criticalPoints 𝓘(ℝ, E) f) where
  toEquiv := equivSubtype E f
  continuous_toFun := by exact continuous_point.subtype_mk _
  continuous_invFun := by exact isEmbedding_point.continuous_iff.mpr continuous_subtype_val

/-- At every object `p : MorseFlowCategory E f`, `mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f` vanishes. -/
theorem mfderiv_eq_zero (p : MorseFlowCategory E f) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p.point = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.mp p.mem_criticalPoints

instance instT2Space [T2Space M] : T2Space (MorseFlowCategory E f) :=
  isEmbedding_point.t2Space

instance instDiscreteTopology [DiscreteTopology M] :
    DiscreteTopology (MorseFlowCategory E f) :=
  isEmbedding_point.discreteTopology

end MorseFlowCategory

end ObjectCarrier

section MorphismsAndCategory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ}

/-- Predicate characterizing when a continuous curve `γ : C(ℝ, M)` is a height-reparametrized
broken negative-gradient trajectory of `f` from `p` to `q`. -/
@[expose]
def IsBrokenMorseFlowLine (p q : MorseFlowCategory E f) (γ : C(ℝ, M)) : Prop :=
  (p = q ∧ ∀ s : ℝ, γ s = p.point) ∨
    (p ≠ q ∧ f q.point < f p.point ∧
      (∀ s ≤ f q.point, γ s = q.point) ∧
      (∀ s ≥ f p.point, γ s = p.point) ∧
      (∀ s ∈ Set.Icc (f q.point) (f p.point), f (γ s) = s) ∧
      ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → MorseFlowCategory E f)
        (curves : Fin k → ℝ → M),
        pts 0 = p ∧ pts (Fin.last k) = q ∧
        (∀ i : Fin k, f (pts i.succ).point < f (pts i.castSucc).point) ∧
        (∀ i : Fin k,
          IsMIntegralCurve (curves i) (-mgradient 𝓘(ℝ, E) f) ∧
          Tendsto (curves i) atBot (𝓝 (pts i.castSucc).point) ∧
          Tendsto (curves i) atTop (𝓝 (pts i.succ).point) ∧
          ∀ s ∈ Set.Ioo (f (pts i.succ).point) (f (pts i.castSucc).point),
            γ s ∈ Set.range (curves i)))

/-- Explicit equivalence characterization of `PaperLib.MorseTheory.IsBrokenMorseFlowLine`. -/
theorem isBrokenMorseFlowLine_iff (p q : MorseFlowCategory E f) (γ : C(ℝ, M)) :
    IsBrokenMorseFlowLine p q γ ↔
      (p = q ∧ ∀ s : ℝ, γ s = p.point) ∨
        (p ≠ q ∧ f q.point < f p.point ∧
          (∀ s ≤ f q.point, γ s = q.point) ∧
          (∀ s ≥ f p.point, γ s = p.point) ∧
          (∀ s ∈ Set.Icc (f q.point) (f p.point), f (γ s) = s) ∧
          ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → MorseFlowCategory E f)
            (curves : Fin k → ℝ → M),
            pts 0 = p ∧ pts (Fin.last k) = q ∧
            (∀ i : Fin k, f (pts i.succ).point < f (pts i.castSucc).point) ∧
            (∀ i : Fin k,
              IsMIntegralCurve (curves i) (-mgradient 𝓘(ℝ, E) f) ∧
              Tendsto (curves i) atBot (𝓝 (pts i.castSucc).point) ∧
              Tendsto (curves i) atTop (𝓝 (pts i.succ).point) ∧
              ∀ s ∈ Set.Ioo (f (pts i.succ).point) (f (pts i.castSucc).point),
                γ s ∈ Set.range (curves i))) := Iff.rfl

/-- Morphisms `p ⟶ q` in `MorseFlowCategory E f`: continuous height-reparametrized broken
negative-gradient trajectories `γ : C(ℝ, M)` from `p` to `q`. Keeping all broken-trajectory
witnesses inside `Prop` ensures `MorseFlowMorphism p q : Type u`. -/
@[ext]
structure MorseFlowMorphism (p q : MorseFlowCategory E f) : Type u where
  /-- The underlying continuous height-reparametrized curve `ℝ → M`. -/
  toContinuousMap : C(ℝ, M)
  /-- Proof that `toContinuousMap` is either a constant curve at `p = q` or a height-reparametrized
  broken negative-gradient trajectory from `p` to `q`. -/
  isBrokenFlowLine : IsBrokenMorseFlowLine p q toContinuousMap

namespace MorseFlowMorphism

instance instFunLike (p q : MorseFlowCategory E f) :
    DFunLike (MorseFlowMorphism p q) ℝ (fun _ ↦ M) where
  coe α := α.toContinuousMap
  coe_injective := by intro _ _ h; exact MorseFlowMorphism.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem coe_toContinuousMap {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) (s : ℝ) :
    α.toContinuousMap s = α s := rfl

/-- Pointwise extensionality for `MorseFlowMorphism`. -/
theorem ext_apply {p q : MorseFlowCategory E f} {α β : MorseFlowMorphism p q}
    (h : ∀ s : ℝ, α s = β s) : α = β :=
  MorseFlowMorphism.ext (ContinuousMap.ext h)

/-- Every morphism `α : MorseFlowMorphism p q` satisfies `f q.point ≤ f p.point`. -/
theorem le_height {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) :
    f q.point ≤ f p.point := by
  rcases α.isBrokenFlowLine with ⟨rfl, -⟩ | ⟨-, hlt, -⟩
  · exact le_rfl
  · exact hlt.le

/-- If `p ≠ q`, every morphism `α : MorseFlowMorphism p q` satisfies `f q.point < f p.point`. -/
theorem lt_height_of_ne {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) (h : p ≠ q) :
    f q.point < f p.point := by
  rcases α.isBrokenFlowLine with ⟨heq, -⟩ | ⟨-, hlt, -⟩
  · exact (h heq).elim
  · exact hlt

/-- Every morphism `α : MorseFlowMorphism p q` is clamped to `q.point` on `(-∞, f q.point]`. -/
theorem apply_of_le {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) {s : ℝ}
    (hs : s ≤ f q.point) : α s = q.point := by
  rcases α.isBrokenFlowLine with ⟨rfl, hc⟩ | ⟨-, -, hle, -⟩
  · exact hc s
  · exact hle s hs

/-- Every morphism `α : MorseFlowMorphism p q` is clamped to `p.point` on `[f p.point, +∞)`. -/
theorem apply_of_ge {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) {s : ℝ}
    (hs : f p.point ≤ s) : α s = p.point := by
  rcases α.isBrokenFlowLine with ⟨rfl, hc⟩ | ⟨-, -, -, hge, -⟩
  · exact hc s
  · exact hge s hs

/-- Evaluation of `α : MorseFlowMorphism p q` at the target height `f q.point` gives `q.point`. -/
@[simp, grind =]
theorem apply_height_right {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) :
    α (f q.point) = q.point :=
  α.apply_of_le le_rfl

/-- Evaluation of `α : MorseFlowMorphism p q` at the source height `f p.point` gives `p.point`. -/
@[simp, grind =]
theorem apply_height_left {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) :
    α (f p.point) = p.point :=
  α.apply_of_ge le_rfl

/-- Every morphism `α : MorseFlowMorphism p q` calibrates height on `[f q.point, f p.point]`. -/
theorem map_height_of_mem_Icc {p q : MorseFlowCategory E f} (α : MorseFlowMorphism p q) {s : ℝ}
    (hs : s ∈ Set.Icc (f q.point) (f p.point)) : f (α s) = s := by
  rcases α.isBrokenFlowLine with ⟨rfl, hc⟩ | ⟨-, -, -, -, hcal, -⟩
  · have hs' : s = f p.point := le_antisymm hs.2 hs.1
    change f (α.toContinuousMap s) = s
    rw [hc s, hs']
  · exact hcal s hs

/-- The identity morphism at `p : MorseFlowCategory E f`, given by the constant curve at `p`. -/
@[expose]
def id (p : MorseFlowCategory E f) : MorseFlowMorphism p p where
  toContinuousMap := ContinuousMap.const ℝ p.point
  isBrokenFlowLine := by exact Or.inl ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem id_toContinuousMap (p : MorseFlowCategory E f) :
    (id p).toContinuousMap = ContinuousMap.const ℝ p.point := rfl

@[simp, grind =]
theorem id_apply (p : MorseFlowCategory E f) (s : ℝ) : id p s = p.point := rfl

/-- Every endomorphism `α : MorseFlowMorphism p p` equals `MorseFlowMorphism.id p`. -/
theorem eq_id {p : MorseFlowCategory E f} (α : MorseFlowMorphism p p) : α = id p := by
  rcases α.isBrokenFlowLine with ⟨_, hc⟩ | ⟨hne, -⟩
  · exact ext_apply hc
  · exact (hne rfl).elim

/-- Constructor building a `1`-segment morphism `p ⟶ q` (`k = 1`) from a single integral curve
`u : ℝ → M` of `-mgradient 𝓘(ℝ, E) f` running from `p` at `-∞` to `q` at `+∞` together with its
continuous height-reparametrization `γ : C(ℝ, M)`. -/
@[expose]
def ofSingleTrajectory {p q : MorseFlowCategory E f} (hpq : p ≠ q) (hlt : f q.point < f p.point)
    (u : ℝ → M) (hu : IsMIntegralCurve u (-mgradient 𝓘(ℝ, E) f))
    (hbot : Tendsto u atBot (𝓝 p.point)) (htop : Tendsto u atTop (𝓝 q.point))
    (γ : C(ℝ, M)) (hle : ∀ s ≤ f q.point, γ s = q.point)
    (hge : ∀ s ≥ f p.point, γ s = p.point)
    (hcal : ∀ s ∈ Set.Icc (f q.point) (f p.point), f (γ s) = s)
    (hrange : ∀ s ∈ Set.Ioo (f q.point) (f p.point), γ s ∈ Set.range u) :
    MorseFlowMorphism p q where
  toContinuousMap := γ
  isBrokenFlowLine := by
    refine Or.inr ⟨hpq, hlt, hle, hge, hcal, 1, Nat.one_pos,
      ![p, q], fun _ ↦ u, rfl, rfl, ?_, ?_⟩
    · intro i
      rw [Fin.eq_zero i]
      exact hlt
    · intro i
      rw [Fin.eq_zero i]
      exact ⟨hu, hbot, htop, hrange⟩

@[simp, grind =]
theorem ofSingleTrajectory_toContinuousMap {p q : MorseFlowCategory E f} (hpq : p ≠ q)
    (hlt : f q.point < f p.point) (u : ℝ → M) (hu : IsMIntegralCurve u (-mgradient 𝓘(ℝ, E) f))
    (hbot : Tendsto u atBot (𝓝 p.point)) (htop : Tendsto u atTop (𝓝 q.point))
    (γ : C(ℝ, M)) (hle : ∀ s ≤ f q.point, γ s = q.point)
    (hge : ∀ s ≥ f p.point, γ s = p.point)
    (hcal : ∀ s ∈ Set.Icc (f q.point) (f p.point), f (γ s) = s)
    (hrange : ∀ s ∈ Set.Ioo (f q.point) (f p.point), γ s ∈ Set.range u) :
    (ofSingleTrajectory hpq hlt u hu hbot htop γ hle hge hcal hrange).toContinuousMap = γ := rfl

@[simp, grind =]
theorem ofSingleTrajectory_apply {p q : MorseFlowCategory E f} (hpq : p ≠ q)
    (hlt : f q.point < f p.point) (u : ℝ → M) (hu : IsMIntegralCurve u (-mgradient 𝓘(ℝ, E) f))
    (hbot : Tendsto u atBot (𝓝 p.point)) (htop : Tendsto u atTop (𝓝 q.point))
    (γ : C(ℝ, M)) (hle : ∀ s ≤ f q.point, γ s = q.point)
    (hge : ∀ s ≥ f p.point, γ s = p.point)
    (hcal : ∀ s ∈ Set.Icc (f q.point) (f p.point), f (γ s) = s)
    (hrange : ∀ s ∈ Set.Ioo (f q.point) (f p.point), γ s ∈ Set.range u) (s : ℝ) :
    ofSingleTrajectory hpq hlt u hu hbot htop γ hle hge hcal hrange s = γ s := rfl

/-- Underlying continuous curve of the composite of `α : MorseFlowMorphism p q` and
`β : MorseFlowMorphism q r`, glued at the intermediate critical value `f q.point`. -/
@[expose]
def compContinuousMap {p q r : MorseFlowCategory E f} (α : MorseFlowMorphism p q)
    (β : MorseFlowMorphism q r) : C(ℝ, M) where
  toFun s := if s ≤ f q.point then β s else α s
  continuous_toFun := by
    refine Continuous.if_le β.toContinuousMap.continuous α.toContinuousMap.continuous
      continuous_id continuous_const fun s hs ↦ ?_
    rw [hs, β.apply_height_left, α.apply_height_right]

@[simp, grind =]
theorem compContinuousMap_apply {p q r : MorseFlowCategory E f} (α : MorseFlowMorphism p q)
    (β : MorseFlowMorphism q r) (s : ℝ) :
    compContinuousMap α β s = if s ≤ f q.point then β s else α s := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private def appendPts {k₁ k₂ : ℕ} (pts₁ : Fin (k₁ + 1) → MorseFlowCategory E f)
    (pts₂ : Fin (k₂ + 1) → MorseFlowCategory E f) (m : Fin (k₁ + k₂ + 1)) :
    MorseFlowCategory E f :=
  if hm : m.1 ≤ k₁ then pts₁ ⟨m.1, Nat.lt_succ_of_le hm⟩
  else pts₂ ⟨m.1 - k₁, by omega⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem appendPts_of_le {k₁ k₂ : ℕ} (pts₁ : Fin (k₁ + 1) → MorseFlowCategory E f)
    (pts₂ : Fin (k₂ + 1) → MorseFlowCategory E f) {m : Fin (k₁ + k₂ + 1)} (hm : m.1 ≤ k₁) :
    appendPts pts₁ pts₂ m = pts₁ ⟨m.1, Nat.lt_succ_of_le hm⟩ := by
  unfold appendPts
  split_ifs
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem appendPts_of_not_le {k₁ k₂ : ℕ} (pts₁ : Fin (k₁ + 1) → MorseFlowCategory E f)
    (pts₂ : Fin (k₂ + 1) → MorseFlowCategory E f) {m : Fin (k₁ + k₂ + 1)} (hm : ¬ m.1 ≤ k₁) :
    appendPts pts₁ pts₂ m = pts₂ ⟨m.1 - k₁, by omega⟩ := by
  unfold appendPts
  split_ifs
  rfl

omit [TopologicalSpace M] in
private def appendCurves {k₁ k₂ : ℕ} (curves₁ : Fin k₁ → ℝ → M) (curves₂ : Fin k₂ → ℝ → M)
    (i : Fin (k₁ + k₂)) : ℝ → M :=
  if hi : i.1 < k₁ then curves₁ ⟨i.1, hi⟩
  else curves₂ ⟨i.1 - k₁, by omega⟩

omit [TopologicalSpace M] in
private theorem appendCurves_of_lt {k₁ k₂ : ℕ} (curves₁ : Fin k₁ → ℝ → M)
    (curves₂ : Fin k₂ → ℝ → M) {i : Fin (k₁ + k₂)} (hi : i.1 < k₁) :
    appendCurves curves₁ curves₂ i = curves₁ ⟨i.1, hi⟩ := by
  unfold appendCurves
  split_ifs
  rfl

omit [TopologicalSpace M] in
private theorem appendCurves_of_not_lt {k₁ k₂ : ℕ} (curves₁ : Fin k₁ → ℝ → M)
    (curves₂ : Fin k₂ → ℝ → M) {i : Fin (k₁ + k₂)} (hi : ¬ i.1 < k₁) :
    appendCurves curves₁ curves₂ i = curves₂ ⟨i.1 - k₁, by omega⟩ := by
  unfold appendCurves
  split_ifs
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem appendPts_strictAnti {k₁ k₂ : ℕ}
    {pts₁ : Fin (k₁ + 1) → MorseFlowCategory E f}
    {pts₂ : Fin (k₂ + 1) → MorseFlowCategory E f}
    (hmatch : pts₁ (Fin.last k₁) = pts₂ 0)
    (hdec₁ : ∀ i : Fin k₁, f (pts₁ i.succ).point < f (pts₁ i.castSucc).point)
    (hdec₂ : ∀ j : Fin k₂, f (pts₂ j.succ).point < f (pts₂ j.castSucc).point) :
    ∀ i : Fin (k₁ + k₂),
      f (appendPts pts₁ pts₂ i.succ).point < f (appendPts pts₁ pts₂ i.castSucc).point := by
  rintro ⟨i, hi⟩
  by_cases hik : i < k₁
  · have hcs : (⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc.1 ≤ k₁ := by
      simp only [Fin.val_castSucc]; omega
    have hsc : (⟨i, hi⟩ : Fin (k₁ + k₂)).succ.1 ≤ k₁ := by
      simp only [Fin.val_succ]; omega
    rw [appendPts_of_le pts₁ pts₂ hsc, appendPts_of_le pts₁ pts₂ hcs]
    exact hdec₁ ⟨i, hik⟩
  · by_cases heq : i = k₁
    · subst heq
      have hcs : (⟨i, hi⟩ : Fin (i + k₂)).castSucc.1 ≤ i := by simp
      have hsc : ¬ (⟨i, hi⟩ : Fin (i + k₂)).succ.1 ≤ i := by
        simp only [Fin.val_succ]; omega
      rw [appendPts_of_le pts₁ pts₂ hcs, appendPts_of_not_le pts₁ pts₂ hsc]
      have hcs_eq : pts₁ ⟨(⟨i, hi⟩ : Fin (i + k₂)).castSucc.1, Nat.lt_succ_of_le hcs⟩ =
          pts₂ 0 := by
        rw [← hmatch]
        exact congrArg pts₁ (Fin.ext (by simp))
      have hsc_eq : pts₂ ⟨(⟨i, hi⟩ : Fin (i + k₂)).succ.1 - i, by omega⟩ =
          pts₂ (⟨0, by omega⟩ : Fin k₂).succ :=
        congrArg pts₂ (Fin.ext (by simp))
      rw [hcs_eq, hsc_eq]
      exact hdec₂ ⟨0, by omega⟩
    · have hcs : ¬ (⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc.1 ≤ k₁ := by
        simp only [Fin.val_castSucc]; omega
      have hsc : ¬ (⟨i, hi⟩ : Fin (k₁ + k₂)).succ.1 ≤ k₁ := by
        simp only [Fin.val_succ]; omega
      rw [appendPts_of_not_le pts₁ pts₂ hsc, appendPts_of_not_le pts₁ pts₂ hcs]
      have hcs_eq : pts₂ ⟨(⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc.1 - k₁, by omega⟩ =
          pts₂ (⟨i - k₁, by omega⟩ : Fin k₂).castSucc :=
        congrArg pts₂ (Fin.ext (by simp))
      have hsc_eq : pts₂ ⟨(⟨i, hi⟩ : Fin (k₁ + k₂)).succ.1 - k₁, by omega⟩ =
          pts₂ (⟨i - k₁, by omega⟩ : Fin k₂).succ :=
        congrArg pts₂ (Fin.ext (by simp; omega))
      rw [hcs_eq, hsc_eq]
      exact hdec₂ ⟨i - k₁, by omega⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem height_antitone_nat {k : ℕ} {pts : Fin (k + 1) → MorseFlowCategory E f}
    (hdec : ∀ i : Fin k, f (pts i.succ).point < f (pts i.castSucc).point) :
    ∀ {a b : ℕ} (ha : a < k + 1) (hb : b < k + 1), a ≤ b →
      f (pts ⟨b, hb⟩).point ≤ f (pts ⟨a, ha⟩).point := by
  intro a b ha hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < k := by omega
    have step : f (pts ⟨a + d + 1, hb⟩).point < f (pts ⟨a + d, by omega⟩).point :=
      hdec ⟨a + d, had⟩
    exact step.le.trans (ih (by omega) (Nat.le_add_right a d))

/-- Diagrammatic composition of `α : MorseFlowMorphism p q` and `β : MorseFlowMorphism q r`. -/
@[expose]
def comp {p q r : MorseFlowCategory E f} (α : MorseFlowMorphism p q)
    (β : MorseFlowMorphism q r) : MorseFlowMorphism p r where
  toContinuousMap := compContinuousMap α β
  isBrokenFlowLine := by
    rcases α.isBrokenFlowLine with ⟨rfl, hα⟩ |
      ⟨hpq, hlt₁, hle₁, hge₁, hcal₁, k₁, hk₁, pts₁, curves₁, hp₁, hq₁, hdec₁, hseg₁⟩
    · have heq : compContinuousMap α β = β.toContinuousMap := by
        ext s
        simp only [compContinuousMap_apply, coe_toContinuousMap]
        split_ifs with hs
        · rfl
        · push Not at hs
          change α.toContinuousMap s = β s
          rw [hα s, β.apply_of_ge hs.le]
      rw [heq]
      exact β.isBrokenFlowLine
    · rcases β.isBrokenFlowLine with ⟨rfl, hβ⟩ |
        ⟨hqr, hlt₂, hle₂, hge₂, hcal₂, k₂, hk₂, pts₂, curves₂, hq₂, hr₂, hdec₂, hseg₂⟩
      · have heq : compContinuousMap α β = α.toContinuousMap := by
          ext s
          simp only [compContinuousMap_apply, coe_toContinuousMap]
          split_ifs with hs
          · change β.toContinuousMap s = α.toContinuousMap s
            rw [hβ s, hle₁ s hs]
          · rfl
        rw [heq]
        exact Or.inr ⟨hpq, hlt₁, hle₁, hge₁, hcal₁, k₁, hk₁, pts₁, curves₁, hp₁, hq₁, hdec₁, hseg₁⟩
      · have hlt : f r.point < f p.point := hlt₂.trans hlt₁
        have hpr : p ≠ r := fun h ↦ hlt.ne (congrArg (fun x ↦ f x.point) h.symm)
        refine Or.inr ⟨hpr, hlt, ?_, ?_, ?_, k₁ + k₂, by omega, ?_⟩
        · intro s hs
          simp only [compContinuousMap_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ (h (hs.trans hlt₂.le)).elim]
          exact hle₂ s hs
        · intro s hs
          simp only [compContinuousMap_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (hlt₁.trans_le hs) h).elim]
          exact hge₁ s hs
        · rintro s ⟨hsr, hsp⟩
          simp only [compContinuousMap_apply]
          split_ifs with hsq
          · exact hcal₂ s ⟨hsr, hsq⟩
          · push Not at hsq
            exact hcal₁ s ⟨hsq.le, hsp⟩
        · have hmatch : pts₁ (Fin.last k₁) = pts₂ 0 := hq₁.trans hq₂.symm
          refine ⟨appendPts pts₁ pts₂, appendCurves curves₁ curves₂, ?_, ?_,
            appendPts_strictAnti hmatch hdec₁ hdec₂, ?_⟩
          · rw [appendPts_of_le pts₁ pts₂ (by simp)]
            exact hp₁
          · have hlast : ¬ (Fin.last (k₁ + k₂)).1 ≤ k₁ := by simp; omega
            rw [appendPts_of_not_le pts₁ pts₂ hlast]
            exact (congrArg pts₂ (Fin.ext (by simp))).trans hr₂
          · rintro ⟨i, hi⟩
            by_cases hik : i < k₁
            · have hcs : (⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc.1 ≤ k₁ := by
                simp only [Fin.val_castSucc]; omega
              have hsc : (⟨i, hi⟩ : Fin (k₁ + k₂)).succ.1 ≤ k₁ := by
                simp only [Fin.val_succ]; omega
              rw [appendCurves_of_lt curves₁ curves₂ hik,
                appendPts_of_le pts₁ pts₂ hcs, appendPts_of_le pts₁ pts₂ hsc]
              obtain ⟨hint, hbot, htop, hrg⟩ := hseg₁ ⟨i, hik⟩
              refine ⟨hint, hbot, htop, fun s hs ↦ ?_⟩
              have hfq : f q.point ≤ f (pts₁ ⟨i + 1, Nat.succ_lt_succ hik⟩).point := by
                rw [← hq₁]
                exact height_antitone_nat hdec₁ (Nat.succ_lt_succ hik) (Nat.lt_succ_self k₁) hik
              have hgt : f q.point < s := hfq.trans_lt hs.1
              simp only [compContinuousMap_apply]
              rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
              exact hrg s hs
            · have hnotlt : ¬ (⟨i, hi⟩ : Fin (k₁ + k₂)).1 < k₁ := hik
              rw [appendCurves_of_not_lt curves₁ curves₂ hnotlt]
              obtain ⟨hint, hbot, htop, hrg⟩ := hseg₂ ⟨i - k₁, by omega⟩
              have hpts_cs : appendPts pts₁ pts₂ (⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc =
                  pts₂ ⟨i - k₁, by omega⟩ := by
                by_cases heq : i = k₁
                · subst heq
                  have hcs : (⟨i, hi⟩ : Fin (i + k₂)).castSucc.1 ≤ i := by simp
                  rw [appendPts_of_le pts₁ pts₂ hcs]
                  have h1 : pts₁ ⟨(⟨i, hi⟩ : Fin (i + k₂)).castSucc.1, Nat.lt_succ_of_le hcs⟩ =
                      pts₁ (Fin.last i) := congrArg pts₁ (Fin.ext (by simp))
                  have h2 : pts₂ 0 = pts₂ ⟨i - i, by omega⟩ :=
                    congrArg pts₂ (Fin.ext (by simp))
                  exact h1.trans (hmatch.trans h2)
                · have hcs : ¬ (⟨i, hi⟩ : Fin (k₁ + k₂)).castSucc.1 ≤ k₁ := by
                    simp only [Fin.val_castSucc]; omega
                  rw [appendPts_of_not_le pts₁ pts₂ hcs]
                  exact congrArg pts₂ (Fin.ext (by simp))
              have hpts_sc : appendPts pts₁ pts₂ (⟨i, hi⟩ : Fin (k₁ + k₂)).succ =
                  pts₂ ⟨i - k₁ + 1, by omega⟩ := by
                have hsc : ¬ (⟨i, hi⟩ : Fin (k₁ + k₂)).succ.1 ≤ k₁ := by
                  simp only [Fin.val_succ]; omega
                rw [appendPts_of_not_le pts₁ pts₂ hsc]
                exact congrArg pts₂ (Fin.ext (by simp; omega))
              rw [hpts_cs, hpts_sc]
              refine ⟨hint, hbot, htop, fun s hs ↦ ?_⟩
              have hfq : f (pts₂ ⟨i - k₁, by omega⟩).point ≤ f q.point := by
                rw [← hq₂]
                exact height_antitone_nat hdec₂ (Nat.zero_lt_succ k₂) (by omega) (Nat.zero_le _)
              have hlt_q : s < f q.point := hs.2.trans_le hfq
              simp only [compContinuousMap_apply]
              rw [ite_eq_left_iff.mpr fun h ↦ (h hlt_q.le).elim]
              exact hrg s hs

@[simp, grind =]
theorem comp_apply {p q r : MorseFlowCategory E f} (α : MorseFlowMorphism p q)
    (β : MorseFlowMorphism q r) (s : ℝ) :
    comp α β s = if s ≤ f q.point then β s else α s := rfl

end MorseFlowMorphism

/-- Small category instance on `MorseFlowCategory E f` in universe `u`, with identity morphisms
given by constant curves and composition given by height-clamped concatenation. -/
instance instCategoryMorseFlowCategory : Category.{u} (MorseFlowCategory E f) where
  Hom := MorseFlowMorphism
  id := MorseFlowMorphism.id
  comp := MorseFlowMorphism.comp
  id_comp := by
    intro p q α
    exact MorseFlowMorphism.ext_apply fun s ↦ by
      change (if s ≤ f p.point then α s else p.point) = α s
      split_ifs with hs
      · rfl
      · push Not at hs
        exact (α.apply_of_ge hs.le).symm
  comp_id := by
    intro p q α
    exact MorseFlowMorphism.ext_apply fun s ↦ by
      change (if s ≤ f q.point then q.point else α s) = α s
      split_ifs with hs
      · exact (α.apply_of_le hs).symm
      · rfl
  assoc := by
    intro p q r w α β γ
    exact MorseFlowMorphism.ext_apply fun s ↦ by
      have hrq : f r.point ≤ f q.point := β.le_height
      change (if s ≤ f r.point then γ s else if s ≤ f q.point then β s else α s) =
        (if s ≤ f q.point then (if s ≤ f r.point then γ s else β s) else α s)
      by_cases hsr : s ≤ f r.point
      · have hsq : s ≤ f q.point := hsr.trans hrq
        simp [hsr, hsq]
      · simp [hsr]

@[simp, grind =]
theorem morseFlowCategory_id_toContinuousMap (p : MorseFlowCategory E f) :
    MorseFlowMorphism.toContinuousMap (𝟙 p) = ContinuousMap.const ℝ p.point := rfl

@[simp, grind =]
theorem morseFlowCategory_comp_toContinuousMap {p q r : MorseFlowCategory E f}
    (α : p ⟶ q) (β : q ⟶ r) :
    MorseFlowMorphism.toContinuousMap (α ≫ β) = MorseFlowMorphism.compContinuousMap α β := rfl

theorem morseFlowCategory_comp_apply {p q r : MorseFlowCategory E f} (α : p ⟶ q) (β : q ⟶ r)
    (s : ℝ) :
    (MorseFlowMorphism.toContinuousMap (α ≫ β)) s =
      if s ≤ f q.point then β.toContinuousMap s else α.toContinuousMap s := rfl

end MorphismsAndCategory

section TopologicalCategoryAndClassifyingSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ}

/-- Embedding coordinate map sending a total arrow `a : Quiver.Total (MorseFlowCategory E f)` to
`(a.left, a.right, a.hom.toContinuousMap)`. -/
@[expose]
def morseFlowTotalCoord (a : Quiver.Total (MorseFlowCategory E f)) :
    MorseFlowCategory E f × MorseFlowCategory E f × C(ℝ, M) :=
  (a.left, a.right, MorseFlowMorphism.toContinuousMap a.hom)

@[simp, grind =]
theorem morseFlowTotalCoord_apply (a : Quiver.Total (MorseFlowCategory E f)) :
    morseFlowTotalCoord a = (a.left, a.right, MorseFlowMorphism.toContinuousMap a.hom) := rfl

/-- Total arrows `Quiver.Total (MorseFlowCategory E f)` carry the subspace topology induced from
`MorseFlowCategory E f × MorseFlowCategory E f × C(ℝ, M)` (with the compact-open topology on
`C(ℝ, M)`). -/
instance instTopologicalSpaceTotalMorseFlowCategory :
    TopologicalSpace (Quiver.Total (MorseFlowCategory E f)) :=
  TopologicalSpace.induced morseFlowTotalCoord inferInstance

/-- The coordinate map `morseFlowTotalCoord` is a topological embedding. -/
theorem isEmbedding_morseFlowTotalCoord :
    Topology.IsEmbedding
      (morseFlowTotalCoord : Quiver.Total (MorseFlowCategory E f) →
        MorseFlowCategory E f × MorseFlowCategory E f × C(ℝ, M)) where
  eq_induced := by rfl
  injective := by
    rintro ⟨p₁, q₁, α₁⟩ ⟨p₂, q₂, α₂⟩ h
    simp only [morseFlowTotalCoord_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hγ⟩ := h
    exact congrArg (Quiver.Total.mk p₁ q₁) (MorseFlowMorphism.ext hγ)

@[fun_prop]
theorem continuous_morseFlowTotalCoord :
    Continuous (morseFlowTotalCoord : Quiver.Total (MorseFlowCategory E f) → _) :=
  continuous_induced_dom

@[fun_prop]
theorem continuous_toContinuousMap_total :
    Continuous
      (fun a : Quiver.Total (MorseFlowCategory E f) ↦ MorseFlowMorphism.toContinuousMap a.hom) :=
  continuous_snd.comp (continuous_snd.comp continuous_morseFlowTotalCoord)

instance instT2SpaceTotalMorseFlowCategory [T2Space M] :
    T2Space (Quiver.Total (MorseFlowCategory E f)) :=
  isEmbedding_morseFlowTotalCoord.t2Space

private theorem total_comp_toContinuousMap_apply (a b : Quiver.Total (MorseFlowCategory E f))
    (hab : a.right = b.left) (s : ℝ) :
    MorseFlowMorphism.toContinuousMap (a.comp b hab).hom s =
      if s ≤ f a.right.point then MorseFlowMorphism.toContinuousMap b.hom s
      else MorseFlowMorphism.toContinuousMap a.hom s := by
  rcases a with ⟨p, q, α⟩
  rcases b with ⟨q', r, β⟩
  dsimp only at hab
  subst hab
  rw [Quiver.Total.mk_comp_mk]
  rfl

/-- When `f : M → ℝ` is continuous, `MorseFlowCategory E f` is a topological category in Lean with
standard axioms: source, target, unit section, and composable-pair composition are continuous. -/
theorem isTopologicalCategory_morseFlowCategory (hf : Continuous f) :
    CategoryTheory.IsTopologicalCategory (MorseFlowCategory E f) where
  continuous_source := continuous_fst.comp continuous_morseFlowTotalCoord
  continuous_target := continuous_fst.comp (continuous_snd.comp continuous_morseFlowTotalCoord)
  continuous_unit := by
    rw [isEmbedding_morseFlowTotalCoord.isInducing.continuous_iff]
    refine continuous_id.prodMk (continuous_id.prodMk ?_)
    refine ContinuousMap.continuous_of_continuous_uncurry
      (fun p : MorseFlowCategory E f ↦ ContinuousMap.const ℝ p.point) ?_
    exact MorseFlowCategory.continuous_point.comp continuous_fst
  continuous_comp := by
    rw [isEmbedding_morseFlowTotalCoord.isInducing.continuous_iff]
    let P := {p : Quiver.Total (MorseFlowCategory E f) × Quiver.Total (MorseFlowCategory E f) //
      p.1.right = p.2.left}
    have hfst_left : Continuous fun p : P ↦ p.1.1.left :=
      (continuous_fst.comp continuous_morseFlowTotalCoord).comp
        (continuous_fst.comp continuous_subtype_val)
    have hsnd_right : Continuous fun p : P ↦ p.1.2.right :=
      (continuous_fst.comp (continuous_snd.comp continuous_morseFlowTotalCoord)).comp
        (continuous_snd.comp continuous_subtype_val)
    have hcurve : Continuous fun p : P ↦
        MorseFlowMorphism.toContinuousMap (p.1.1.comp p.1.2 p.2).hom := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hmid : Continuous fun q : P × ℝ ↦ f q.1.1.1.right.point :=
        hf.comp (MorseFlowCategory.continuous_point.comp
          ((continuous_fst.comp (continuous_snd.comp continuous_morseFlowTotalCoord)).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))
      have hev₁ : Continuous fun q : P × ℝ ↦
          MorseFlowMorphism.toContinuousMap q.1.1.1.hom q.2 :=
        continuous_eval.comp
          ((continuous_toContinuousMap_total.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
            continuous_snd)
      have hev₂ : Continuous fun q : P × ℝ ↦
          MorseFlowMorphism.toContinuousMap q.1.1.2.hom q.2 :=
        continuous_eval.comp
          ((continuous_toContinuousMap_total.comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
            continuous_snd)
      have hpasted : Continuous fun q : P × ℝ ↦
          if q.2 ≤ f q.1.1.1.right.point then MorseFlowMorphism.toContinuousMap q.1.1.2.hom q.2
          else MorseFlowMorphism.toContinuousMap q.1.1.1.hom q.2 := by
        refine Continuous.if_le hev₂ hev₁ continuous_snd hmid ?_
        rintro ⟨⟨⟨a, b⟩, hab⟩, s⟩ hs
        dsimp only at hab hs ⊢
        have hb : MorseFlowMorphism.toContinuousMap b.hom s = b.left.point := by
          rw [hs, hab]
          exact MorseFlowMorphism.apply_height_left b.hom
        have ha : MorseFlowMorphism.toContinuousMap a.hom s = a.right.point := by
          rw [hs]
          exact MorseFlowMorphism.apply_height_right a.hom
        rw [hb, ha, hab]
      exact hpasted.congr fun q ↦
        (total_comp_toContinuousMap_apply q.1.1.1 q.1.1.2 q.1.2 q.2).symm
    refine (hfst_left.prodMk (hsnd_right.prodMk hcurve)).congr fun p ↦ ?_
    simp only [Function.comp_apply, morseFlowTotalCoord_apply, Quiver.Total.comp_left,
      Quiver.Total.comp_right]

variable (E) in
/-- The **Morse classifying space** `𝓑𝓒_f` of `(M, g, f)`, defined as the thin geometric
realization of the topological nerve of `MorseFlowCategory E f`. -/
def morseClassifyingSpace (f : M → ℝ) : TopCat.{u} :=
  CategoryTheory.SimplicialObject.geometricRealization
    (TauCeti.topologicalNerve (MorseFlowCategory E f))

end TopologicalCategoryAndClassifyingSpace

section BaseCases

/-- On any manifold modelled on a zero-dimensional real vector space (`Subsingleton E`), the
topology of `M` is discrete because every chart maps an open neighborhood homeomorphically onto an
open subset of a subsingleton space. -/
private theorem discreteTopology_of_subsingleton_model {E : Type*} [TopologicalSpace E]
    [Subsingleton E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M] :
    DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hsub : ({x} : Set M) = (chartAt E x).source := by
    ext y
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ hy ▸ mem_chart_source E x, fun hy ↦ ?_⟩
    exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
  rw [hsub]
  exact (chartAt E x).open_source

/-- If `criticalPoints 𝓘(ℝ, E) f = ∅`, then `MorseFlowCategory E f` is empty. -/
theorem isEmpty_morseFlowCategory_of_criticalPoints_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
    (h : criticalPoints 𝓘(ℝ, E) f = ∅) : IsEmpty (MorseFlowCategory E f) :=
  ⟨fun p ↦ by
    have hm := p.mem_criticalPoints
    rw [h] at hm
    exact hm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ}

/-- **Empty critical locus base case**: if `criticalPoints 𝓘(ℝ, E) f = ∅`, then
`morseClassifyingSpace E f` is empty. Proved under standard Lean axioms. -/
theorem isEmpty_morseClassifyingSpace_of_criticalPoints_eq_empty
    (h : criticalPoints 𝓘(ℝ, E) f = ∅) : IsEmpty (morseClassifyingSpace E f) := by
  have hempty : IsEmpty (MorseFlowCategory E f) :=
    isEmpty_morseFlowCategory_of_criticalPoints_eq_empty h
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨k, x, -, -⟩ :=
    SimplicialObject.geometricRealization.ι_jointly_surjective
      (topologicalNerve (MorseFlowCategory E f)) z
  exact hempty.false (x.obj 0)

/-- When `MorseFlowCategory E f` has a unique object, every simplex space `ComposableArrows _ n`
has a unique element (since the unique endomorphism is the identity). -/
@[instance_reducible]
private def uniqueComposableArrowsOfUnique [Unique (MorseFlowCategory E f)] (n : ℕ) :
    Unique (ComposableArrows (MorseFlowCategory E f) n) where
  default := (Functor.const (Fin (n + 1))).obj default
  uniq F := by
    let G : ComposableArrows (MorseFlowCategory E f) n :=
      (Functor.const (Fin (n + 1))).obj default
    exact ComposableArrows.ext_of_totalArrow (F := F) (G := G) fun i j hij ↦ by
      rcases F.totalArrow i j hij with ⟨p₁, q₁, α₁⟩
      rcases G.totalArrow i j hij with ⟨p₂, q₂, α₂⟩
      obtain rfl : p₁ = default := Unique.eq_default p₁
      obtain rfl : q₁ = default := Unique.eq_default q₁
      obtain rfl : p₂ = default := Unique.eq_default p₂
      obtain rfl : q₂ = default := Unique.eq_default q₂
      rw [MorseFlowMorphism.eq_id α₁, MorseFlowMorphism.eq_id α₂]

/-- **Single-object base case**: if `MorseFlowCategory E f` has a unique object, then
`morseClassifyingSpace E f` is homeomorphic to `PUnit.{u + 1}`. Proved in Lean with standard
axioms. -/
theorem morseClassifyingSpace_homeomorph_of_unique [Unique (MorseFlowCategory E f)] :
    Nonempty (morseClassifyingSpace E f ≃ₜ PUnit.{u + 1}) := by
  let eIso : topologicalNerve (MorseFlowCategory E f) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{u + 1}) :=
    NatIso.ofComponents
      (fun Δ ↦
        let _ : Unique (ComposableArrows (MorseFlowCategory E f) Δ.unop.len) :=
          uniqueComposableArrowsOfUnique Δ.unop.len
        TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique
          (ComposableArrows (MorseFlowCategory E f) Δ.unop.len) PUnit.{u + 1}))
      (fun _ ↦ TopCat.ext fun _ ↦ PUnit.ext _ _)
  let rIso : morseClassifyingSpace E f ≅ TopCat.of PUnit.{u + 1} :=
    SimplicialObject.geometricRealizationFunctor.mapIso eIso ≪≫
      SimplicialObject.geometricRealization.constIso (TopCat.of PUnit.{u + 1})
  exact ⟨TopCat.homeoOfIso rIso⟩

/-- **Unique critical point base case**: if `criticalPoints 𝓘(ℝ, E) f = {p₀}`, then
`morseClassifyingSpace E f` is homeomorphic to `PUnit.{u + 1}`. Proved in Lean with standard
axioms. -/
theorem morseClassifyingSpace_homeomorph_of_unique_criticalPoint {p₀ : M}
    (h : criticalPoints 𝓘(ℝ, E) f = {p₀}) :
    Nonempty (morseClassifyingSpace E f ≃ₜ PUnit.{u + 1}) := by
  let uInst : Unique (MorseFlowCategory E f) :=
    { default := ⟨p₀, by rw [h]; exact Set.mem_singleton p₀⟩
      uniq := fun q ↦ MorseFlowCategory.ext <| by
        have hq := q.mem_criticalPoints
        rw [h, Set.mem_singleton_iff] at hq
        exact hq }
  exact @morseClassifyingSpace_homeomorph_of_unique E _ _ _ M _ _ _ _ f uInst

/-- On a discrete manifold `M`, every morphism `α : p ⟶ q` in `MorseFlowCategory E f` has `p = q`
and `α = 𝟙 p`, because `ℝ` is connected so every continuous curve `ℝ → M` is constant. -/
private theorem morseFlowMorphism_eq_of_discreteTopology [DiscreteTopology M]
    {p q : MorseFlowCategory E f} (α : p ⟶ q) :
    ∃ h : p = q, α = eqToHom h := by
  have hconst : ∀ s t : ℝ, MorseFlowMorphism.toContinuousMap α s =
      MorseFlowMorphism.toContinuousMap α t :=
    fun _ _ ↦ isPreconnected_univ.constant
      (MorseFlowMorphism.toContinuousMap α).continuous.continuousOn trivial trivial
  have hpq_pt : p.point = q.point := by
    have h1 : MorseFlowMorphism.toContinuousMap α (min (f p.point) (f q.point)) = q.point :=
      MorseFlowMorphism.apply_of_le α (min_le_right _ _)
    have h2 : MorseFlowMorphism.toContinuousMap α (max (f p.point) (f q.point)) = p.point :=
      MorseFlowMorphism.apply_of_ge α (le_max_left _ _)
    exact h2.symm.trans ((hconst _ _).trans h1)
  have hpq : p = q := MorseFlowCategory.ext hpq_pt
  subst hpq
  exact ⟨rfl, MorseFlowMorphism.eq_id α⟩

/-- **Zero-dimensional manifold base case**: for any `0`-dimensional `C¹` Riemannian manifold `M`
(`Module.finrank ℝ E = 0`) and any function `f : M → ℝ`, the Morse classifying space
`morseClassifyingSpace E f` is unconditionally homeomorphic to `M`. Proved in Lean with standard
axioms. -/
theorem morseClassifyingSpace_homeomorph_of_finrank_eq_zero
    (hdim : Module.finrank ℝ E = 0) :
    Nonempty (morseClassifyingSpace E f ≃ₜ M) := by
  have hsubE : Subsingleton E :=
    (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  have hdiscM : DiscreteTopology M := discreteTopology_of_subsingleton_model (E := E)
  have hcrit : ∀ x : M, x ∈ criticalPoints 𝓘(ℝ, E) f := fun x ↦ by
    rw [criticalPoints_eq_univ_of_subsingleton]
    trivial
  have hdiscTotal : DiscreteTopology (Quiver.Total (MorseFlowCategory E f)) := by
    have : DiscreteTopology C(ℝ, M) := by
      let e : C(ℝ, M) ≃ₜ M :=
        { toFun := fun γ ↦ γ 0
          invFun := fun x ↦ ContinuousMap.const ℝ x
          left_inv := fun γ ↦ ContinuousMap.ext fun s ↦
            isPreconnected_univ.constant γ.continuous.continuousOn trivial trivial
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_eval_const 0
          continuous_invFun := continuous_of_discreteTopology }
      exact e.isEmbedding.discreteTopology
    exact isEmbedding_morseFlowTotalCoord.discreteTopology
  have hdiscArrows : ∀ n : ℕ, DiscreteTopology (ComposableArrows (MorseFlowCategory E f) n) := by
    intro n
    rw [discreteTopology_iff_isOpen_singleton]
    intro F
    have hsing : ({F} : Set (ComposableArrows (MorseFlowCategory E f) n)) =
        ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (hij : i ≤ j),
          (fun G : ComposableArrows (MorseFlowCategory E f) n ↦ G.totalArrow i j hij) ⁻¹'
            {F.totalArrow i j hij} := by
      ext G
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ ComposableArrows.ext_of_totalArrow h⟩
    rw [hsing]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun hij ↦
        (isOpen_discrete _).preimage (ComposableArrows.continuous_totalArrow i j hij)
  let levelHomeo (n : ℕ) : ComposableArrows (MorseFlowCategory E f) n ≃ₜ M :=
    { toFun := fun F ↦ (F.obj 0).point
      invFun := fun x ↦ (Functor.const (Fin (n + 1))).obj ⟨x, hcrit x⟩
      left_inv := fun F ↦ by
        let p₀ : MorseFlowCategory E f := ⟨(F.obj 0).point, hcrit (F.obj 0).point⟩
        let G : ComposableArrows (MorseFlowCategory E f) n :=
          (Functor.const (Fin (n + 1))).obj p₀
        refine ComposableArrows.ext_of_totalArrow (F := G) (G := F) fun i j hij ↦ ?_
        obtain ⟨h0i, _⟩ :=
          morseFlowMorphism_eq_of_discreteTopology (F.map (homOfLE (Fin.zero_le i)))
        obtain ⟨hij_eq, hmap⟩ := morseFlowMorphism_eq_of_discreteTopology (F.map (homOfLE hij))
        rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def]
        dsimp only [G, Functor.const_obj_obj, Functor.const_obj_map]
        rw [hmap]
        have hi : F.obj i = p₀ := h0i.symm.trans (MorseFlowCategory.ext rfl)
        have hj : F.obj j = p₀ := hij_eq.symm.trans hi
        have eq_mk : ∀ (a b : MorseFlowCategory E f) (hab : a = b) (ha : a = p₀) (hb : b = p₀),
            (⟨p₀, p₀, 𝟙 p₀⟩ : Quiver.Total (MorseFlowCategory E f)) = ⟨a, b, eqToHom hab⟩ := by
          rintro a b _ rfl rfl
          simp
        exact eq_mk (F.obj i) (F.obj j) hij_eq hi hj
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        let _ := hdiscArrows n
        exact continuous_of_discreteTopology
      continuous_invFun := by
        let _ := hdiscArrows n
        exact continuous_of_discreteTopology }
  let nerveIso : topologicalNerve (MorseFlowCategory E f) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of M) :=
    NatIso.ofComponents
      (fun Δ ↦ TopCat.isoOfHomeo (levelHomeo Δ.unop.len))
      (fun {Δ Δ'} θ ↦ by
        ext F
        let Φ : Fin (Δ'.unop.len + 1) ⥤ Fin (Δ.unop.len + 1) :=
          (SimplexCategory.toCat.map θ.unop).toFunctor
        change ((F.whiskerLeft Φ).obj 0).point = (F.obj 0).point
        have hobj : (F.whiskerLeft Φ).obj 0 = F.obj (Φ.obj 0) := rfl
        rw [hobj]
        obtain ⟨h0, _⟩ := morseFlowMorphism_eq_of_discreteTopology
          (F.map (homOfLE (Fin.zero_le (Φ.obj 0))))
        exact congrArg MorseFlowCategory.point h0.symm)
  let rIso : morseClassifyingSpace E f ≅ TopCat.of M :=
    SimplicialObject.geometricRealizationFunctor.mapIso nerveIso ≪≫
      SimplicialObject.geometricRealization.constIso (TopCat.of M)
  exact ⟨TopCat.homeoOfIso rIso⟩

end BaseCases

section RealCounterexamples

/-! ### Non-compact sharpness counterexamples on `ℝ`

We verify under standard Lean axioms on `(M, E) = (ℝ, ℝ)` (with its standard Euclidean
`RiemannianBundle`) that compactness of `M` is indispensable for both the homotopy-equivalence and
homeomorphism statements, even when `f` is smooth and Morse, admits globally Euclidean Morse charts
at every critical point, and has Morse–Smale negative gradient flow. -/

/-- The real line `ℝ` is not compact, since the bounded-by-norm sets do not equal `univ`. -/
private theorem not_compactSpace_real : ¬ CompactSpace ℝ := by
  intro h
  obtain ⟨C, hC⟩ := (isCompact_univ (X := ℝ)).isBounded.subset_closedBall (0 : ℝ)
  have hmem : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C := hC trivial
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hmem
  linarith [le_abs_self C]

/-- The identity function `id : ℝ → ℝ` is a smooth Morse function on `ℝ`. -/
theorem isMorse_id_real : IsMorse 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  rw [isMorse_modelSpace_iff]
  refine ⟨contDiff_id, ?_⟩
  rw [hasNondegenerateCriticalPointsOn_iff]
  intro x _ hx
  have hx' : fderiv ℝ (fun y : ℝ ↦ y) x = 0 := hx
  rw [fderiv_fun_id] at hx'
  have h10 : (1 : ℝ) = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hx' 1
  exact absurd h10 one_ne_zero

/-- The identity function `id : ℝ → ℝ` has no critical points. -/
@[simp]
theorem criticalPoints_id_real : criticalPoints 𝓘(ℝ, ℝ) (id : ℝ → ℝ) = ∅ := by
  ext x
  rw [mem_criticalPoints_iff_fderiv_eq_zero, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : fderiv ℝ (fun y : ℝ ↦ y) x = 0 := hx
  rw [fderiv_fun_id] at hx'
  have h10 : (1 : ℝ) = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hx' 1
  exact one_ne_zero h10

/-- Every critical point of `id : ℝ → ℝ` vacuously admits a Euclidean Morse chart. -/
theorem exists_isEuclidean_morseChart_id_real :
    ∀ x : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (id : ℝ → ℝ) x = 0 →
      ∃ φ : MorseChart ℝ (id : ℝ → ℝ) x, φ.IsEuclidean := by
  intro x hx
  have hmem : x ∈ criticalPoints 𝓘(ℝ, ℝ) (id : ℝ → ℝ) :=
    mem_criticalPoints_iff_mfderiv_eq_zero.mpr hx
  rw [criticalPoints_id_real] at hmem
  exact hmem.elim

/-- The Morse classifying space `morseClassifyingSpace ℝ (id : ℝ → ℝ)` is empty. -/
theorem isEmpty_morseClassifyingSpace_id_real :
    IsEmpty (morseClassifyingSpace ℝ (id : ℝ → ℝ)) :=
  isEmpty_morseClassifyingSpace_of_criticalPoints_eq_empty criticalPoints_id_real

/-- **Sharpness counterexample 1 (homotopy equivalence fails without compactness)**: for the Morse
function `id : ℝ → ℝ` on non-compact `ℝ`, `morseClassifyingSpace ℝ (id : ℝ → ℝ)` is not homotopy
equivalent to `ℝ`. Proved under standard Lean axioms. -/
theorem not_nonempty_homotopyEquiv_morseClassifyingSpace_id_real :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (morseClassifyingSpace ℝ (id : ℝ → ℝ)) ℝ) := by
  rintro ⟨e⟩
  exact isEmpty_morseClassifyingSpace_id_real.false (e.invFun (0 : ℝ))

/-- For `id : ℝ → ℝ` on non-compact `ℝ`, `morseClassifyingSpace ℝ (id : ℝ → ℝ)` is not
homeomorphic to `ℝ`. Proved under standard Lean axioms. -/
theorem not_nonempty_homeomorph_morseClassifyingSpace_id_real :
    ¬ Nonempty (morseClassifyingSpace ℝ (id : ℝ → ℝ) ≃ₜ ℝ) :=
  fun ⟨e⟩ ↦ not_nonempty_homotopyEquiv_morseClassifyingSpace_id_real ⟨e.toHomotopyEquiv⟩

/-- Derivative formula for the inverted quadratic `x ↦ -(x ^ 2 / 2)` on `ℝ`. -/
private theorem hasDerivAt_neg_half_sq_real (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
  convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).neg using 1
  ring

/-- `deriv` formula for `x ↦ -(x ^ 2 / 2)` on `ℝ`. -/
private theorem deriv_neg_half_sq_real (x : ℝ) :
    deriv (fun y : ℝ ↦ -(y ^ 2 / 2)) x = -x :=
  (hasDerivAt_neg_half_sq_real x).deriv

/-- Second derivative of `x ↦ -(x ^ 2 / 2)` on `ℝ` equals `-1`. -/
private theorem iteratedDeriv_two_neg_half_sq_real (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ -(y ^ 2 / 2)) x = -1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_neg_half_sq_real]
  simp

/-- The critical set of `x ↦ -(x ^ 2 / 2)` on `ℝ` is `{0}`. -/
@[simp]
theorem criticalPoints_neg_half_sq_real :
    criticalPoints 𝓘(ℝ, ℝ) (fun x : ℝ ↦ -(x ^ 2 / 2)) = {0} := by
  ext x
  rw [mem_criticalPoints_iff_fderiv_eq_zero,
    (hasDerivAt_neg_half_sq_real x).hasFDerivAt.fderiv, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hx0 : -x = 0 := by simpa using ContinuousLinearMap.ext_iff.mp h 1
  linarith

/-- The inverted quadratic `x ↦ -(x ^ 2 / 2)` is a smooth Morse function on `ℝ` with a genuine
nondegenerate critical point at `0`. -/
theorem isMorse_neg_half_sq_real : IsMorse 𝓘(ℝ, ℝ) (fun x : ℝ ↦ -(x ^ 2 / 2)) := by
  rw [isMorse_modelSpace_iff]
  have hsmooth : ContDiff ℝ ∞ (fun y : ℝ ↦ -(y ^ 2 / 2)) := by fun_prop
  refine ⟨hsmooth, ?_⟩
  rw [hasNondegenerateCriticalPointsOn_iff]
  intro x _ hx
  have hx0 : x = 0 := by
    have hm : x ∈ criticalPoints 𝓘(ℝ, ℝ) (fun y : ℝ ↦ -(y ^ 2 / 2)) :=
      mem_criticalPoints_iff_fderiv_eq_zero.mpr hx
    rwa [criticalPoints_neg_half_sq_real, Set.mem_singleton_iff] at hm
  subst hx0
  rw [isNondegenerateCriticalPoint_real_iff ((hsmooth.of_le (by norm_num)).contDiffAt)]
  rw [deriv_neg_half_sq_real, iteratedDeriv_two_neg_half_sq_real]
  norm_num

/-- Every critical point of `x ↦ -(x ^ 2 / 2)` on `ℝ` admits a globally Euclidean Morse chart:
at `x = 0`, the identity chart on `ℝ` with weight `-1` puts `-(y ^ 2 / 2)` into exact quadratic
normal form with the standard Euclidean inner product. -/
theorem exists_isEuclidean_morseChart_neg_half_sq_real :
    ∀ x : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun y : ℝ ↦ -(y ^ 2 / 2)) x = 0 →
      ∃ φ : MorseChart ℝ (fun y : ℝ ↦ -(y ^ 2 / 2)) x, φ.IsEuclidean := by
  intro x hx
  have hx0 : x = 0 := by
    have hm : x ∈ criticalPoints 𝓘(ℝ, ℝ) (fun y : ℝ ↦ -(y ^ 2 / 2)) :=
      mem_criticalPoints_iff_mfderiv_eq_zero.mpr hx
    rwa [criticalPoints_neg_half_sq_real, Set.mem_singleton_iff] at hm
  subst hx0
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let uFin : Unique (Fin (Module.finrank ℝ ℝ)) :=
    { default := ⟨0, by omega⟩
      uniq := fun i ↦ Fin.ext (by omega) }
  let coordEquiv : ℝ ≃ₗ[ℝ] (Fin (Module.finrank ℝ ℝ) → ℝ) :=
    { toFun := fun v _ ↦ v
      invFun := fun g ↦ g uFin.default
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ funext fun i ↦ congrArg g (uFin.uniq i).symm }
  let φ : MorseChart ℝ (fun y : ℝ ↦ -(y ^ 2 / 2)) 0 :=
    { toChart := OpenPartialHomeomorph.refl ℝ
      mem_maximalAtlas := IsManifold.chart_mem_maximalAtlas 0
      mem_source := trivial
      apply_self := rfl
      coord := coordEquiv
      weight := fun _ ↦ -1
      weight_eq_neg_one_or_eq_one := fun _ ↦ Or.inl rfl
      ncard_weight_neg := by
        have hind : manifoldMorseIndex 𝓘(ℝ, ℝ) (fun y : ℝ ↦ -(y ^ 2 / 2)) 0 = 1 := by
          rw [manifoldMorseIndex_modelSpace]
          refine morseIndex_real_of_neg ?_
          rw [iteratedDeriv_two_neg_half_sq_real]
          norm_num
        have huniv : {i : Fin (Module.finrank ℝ ℝ) | (-1 : ℝ) < 0} = Set.univ := by
          ext i; simp
        rw [huniv, Set.ncard_univ, Nat.card_fin, hfin, hind]
      eq_quadratic := fun y _ ↦ by
        rw [Fintype.sum_unique]
        change -(y ^ 2 / 2) = -(0 ^ 2 / 2) + 2⁻¹ * (-1 * y ^ 2)
        ring }
  refine ⟨φ, φ.isEuclidean_iff.mpr fun y _ v w ↦ ?_⟩
  let vR : ℝ := v
  let wR : ℝ := w
  have hid : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ.toChart y = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  rw [hid]
  change wR * vR = ∑ i : Fin (Module.finrank ℝ ℝ), vR * wR
  rw [Fintype.sum_unique]
  ring

/-- For the Morse function `x ↦ -(x ^ 2 / 2)` on `ℝ`, `morseClassifyingSpace ℝ` is homeomorphic to
`PUnit.{1}`. Proved under standard Lean axioms. -/
theorem morseClassifyingSpace_neg_half_sq_real_homeomorph_punit :
    Nonempty (morseClassifyingSpace ℝ (fun x : ℝ ↦ -(x ^ 2 / 2)) ≃ₜ PUnit.{1}) :=
  morseClassifyingSpace_homeomorph_of_unique_criticalPoint criticalPoints_neg_half_sq_real

/-- **Sharpness counterexample 2 (homeomorphism fails without compactness even with a genuine
nondegenerate critical point and Euclidean Morse chart)**: for the Morse function
`x ↦ -(x ^ 2 / 2)` on non-compact `ℝ`, `morseClassifyingSpace ℝ (fun x : ℝ ↦ -(x ^ 2 / 2))` is
compact (`≃ₜ PUnit`) and hence not homeomorphic to `ℝ`. Proved under standard Lean axioms. -/
theorem not_nonempty_homeomorph_morseClassifyingSpace_neg_half_sq_real :
    ¬ Nonempty (morseClassifyingSpace ℝ (fun x : ℝ ↦ -(x ^ 2 / 2)) ≃ₜ ℝ) := by
  rintro ⟨eR⟩
  obtain ⟨eP⟩ := morseClassifyingSpace_neg_half_sq_real_homeomorph_punit
  have hcomp : CompactSpace ℝ := (eP.symm.trans eR).compactSpace
  exact not_compactSpace_real hcomp

end RealCounterexamples

end PaperLib.MorseTheory
