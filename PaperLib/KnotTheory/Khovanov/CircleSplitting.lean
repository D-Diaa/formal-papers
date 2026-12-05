module

public import TauCeti.KnotTheory.Khovanov.Resolution.Edge
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Mark

import PaperLib.KnotTheory.Khovanov.OrientationTransport
import TauCeti.KnotTheory.Khovanov.DisjointUnion

/-!
# Isolated-Circle Tensor Splitting and Saddle Commutation

This module formalizes the resolved-circle bijection, combinatorial marks, `R`-linear
isolated-circle label inclusions (`1` of quantum degree `+1`, `X` of quantum degree `-1`) and dual
coordinate projections, Frobenius pairing adjunctions, kink merge/split identities, quantum
homogeneity, and saddle edge commutation under adjoining a disjoint crossing-free circle.

## Main declarations

* `TauCeti.PDCode.adjoinCircleLastIndex`, `TauCeti.PDCode.adjoinCircleCastIndex`,
  `TauCeti.PDCode.adjoinCircleResolvedCircleEquiv`, `TauCeti.PDCode.adjoinCircleMark`,
  `TauCeti.OrientedPDCode.adjoinCircleMark`: resolved-circle bijection and combinatorial mark on
  the newly adjoined crossing-free circle.
* `TauCeti.Khovanov.sumUnitInlOne`, `TauCeti.Khovanov.sumUnitInrX`,
  `TauCeti.Khovanov.sumUnitFstOne`, `TauCeti.Khovanov.sumUnitSndX`,
  `TauCeti.Khovanov.sumUnitTensorEquivProd`: `R`-linear isolated-circle label inclusions, dual
  coordinate projections, and direct-sum splitting along an equivalence `τ ≃ σ ⊕ Unit`.
* `TauCeti.PDCode.adjoinCircleInlOne`, `TauCeti.PDCode.adjoinCircleInrX`,
  `TauCeti.PDCode.adjoinCircleFstOne`, `TauCeti.PDCode.adjoinCircleSndX`,
  `TauCeti.PDCode.adjoinCircleTensorEquivProd`: specializations to `adjoinCircle.ResolvedCircle`,
  together with kink merge/split identities (`TauCeti.PDCode.fiberwiseMul_adjoinCircleInlOne`,
  `TauCeti.PDCode.fiberwiseMul_adjoinCircleInrX`, `TauCeti.PDCode.adjoinCircleSndX_fiberwiseSplit`,
  `TauCeti.PDCode.adjoinCircleFstOne_fiberwiseSplit`), quantum homogeneity, and commutation with
  `resolutionMergeMap`, `resolutionSplitMap`, and `resolutionEdgeMap`.
* `TauCeti.Khovanov.instNontrivialCircleTensor`,
  `TauCeti.PDCode.exists_adjoinCircle_isPlanar_and_not_isPlanar`: `[Nontrivial]` carrier instance
  and planar/nonplanar diagram witnesses.
-/

public section
noncomputable section

open Finset PiTensorProduct DualNumber
open scoped TensorProduct

namespace TauCeti

/-! ### Section 1: Planarity, Crossing Counts, and Resolved Circles of `adjoinCircle` -/

namespace PDCode

variable {n : ℕ} (D : PDCode n)

private def adjoinCircleCrossingCircleEquiv (s : Fin n → Bool) :
    D.adjoinCircle.CrossingCircle s ≃ D.CrossingCircle s :=
  Quotient.congr (Equiv.refl _) fun x y ↦ by
    change Relation.EqvGen (D.adjoinCircle.CircleStep s) x y ↔ Relation.EqvGen (D.CircleStep s) x y
    rw [eqvGen_circleStep_iff, eqvGen_circleStep_iff, statePerm_adjoinCircle, adjoinCircle_edgePair]

/-- Adjoining a crossing-free circle does not change the number of resolved circles at any
crossing `c` in any smoothing state `s`. -/
@[simp] theorem card_circlesAt_adjoinCircle (s : Fin n → Bool) (c : Fin n) :
    #(D.adjoinCircle.circlesAt s c) = #(D.circlesAt s c) := by
  rw [← card_map (D.adjoinCircleCrossingCircleEquiv s).toEmbedding]; congr 1
  ext C; obtain ⟨x, rfl⟩ := Quotient.exists_rep C; rw [Finset.mem_map_equiv]
  have hsymm : (D.adjoinCircleCrossingCircleEquiv s).symm ⟦x⟧ = ⟦x⟧ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [hsymm, mem_circlesAt]; exact exists_congr fun k ↦ by
    rw [← (D.adjoinCircleCrossingCircleEquiv s).apply_eq_iff_eq]
    simp only [crossing_apply, adjoinCircle_halfEdge]; rfl

/-- Newly adjoined crossing-free circle index corresponding to `Fin.last _`. -/
def adjoinCircleLastIndex : Fin D.adjoinCircle.crossinglessComponentCount :=
  finCongr D.adjoinCircle_crossinglessComponentCount.symm (Fin.last D.crossinglessComponentCount)

/-- Cast an old crossing-free circle index of `D` into `D.adjoinCircle`. -/
def adjoinCircleCastIndex (i : Fin D.crossinglessComponentCount) :
    Fin D.adjoinCircle.crossinglessComponentCount :=
  finCongr D.adjoinCircle_crossinglessComponentCount.symm i.castSucc

/-- Defining formula for `adjoinCircleLastIndex`. -/
theorem adjoinCircleLastIndex_def : D.adjoinCircleLastIndex =
    finCongr D.adjoinCircle_crossinglessComponentCount.symm
      (Fin.last D.crossinglessComponentCount) := (rfl)

/-- Defining formula for `adjoinCircleCastIndex`. -/
theorem adjoinCircleCastIndex_def (i : Fin D.crossinglessComponentCount) :
    D.adjoinCircleCastIndex i =
      finCongr D.adjoinCircle_crossinglessComponentCount.symm i.castSucc := (rfl)

/-- Underlying natural number value of `adjoinCircleLastIndex`. -/
@[simp] theorem val_adjoinCircleLastIndex :
    (D.adjoinCircleLastIndex : ℕ) = D.crossinglessComponentCount := by simp [adjoinCircleLastIndex]

/-- Underlying natural number value of `adjoinCircleCastIndex i`. -/
@[simp] theorem val_adjoinCircleCastIndex (i : Fin D.crossinglessComponentCount) :
    (D.adjoinCircleCastIndex i : ℕ) = i := by simp [adjoinCircleCastIndex]

/-- Bijection `D.adjoinCircle.ResolvedCircle s ≃ D.ResolvedCircle s ⊕ Unit`. -/
def adjoinCircleResolvedCircleEquiv (s : Fin n → Bool) :
    D.adjoinCircle.ResolvedCircle s ≃ D.ResolvedCircle s ⊕ Unit :=
  ((D.adjoinCircleCrossingCircleEquiv s).sumCongr
    ((finCongr D.adjoinCircle_crossinglessComponentCount).trans
      (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)))).trans (Equiv.sumAssoc _ _ _).symm

/-- Action of `adjoinCircleResolvedCircleEquiv` on a crossing circle `⟦x⟧`. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_inl_mk (s : Fin n → Bool) (x : Fin (4 * n)) :
    D.adjoinCircleResolvedCircleEquiv s (.inl ⟦x⟧) = .inl (.inl ⟦x⟧) := (rfl)

/-- Action of `adjoinCircleResolvedCircleEquiv` on a cast crossing-free circle index. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_inr_castIndex (s : Fin n → Bool)
    (i : Fin D.crossinglessComponentCount) :
    D.adjoinCircleResolvedCircleEquiv s (.inr (D.adjoinCircleCastIndex i)) = .inl (.inr i) := by
  simp [adjoinCircleResolvedCircleEquiv, adjoinCircleCastIndex]

/-- Action of `adjoinCircleResolvedCircleEquiv` on the newly adjoined circle index. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_inr_lastIndex (s : Fin n → Bool) :
    D.adjoinCircleResolvedCircleEquiv s (.inr D.adjoinCircleLastIndex) = .inr () := by
  simp [adjoinCircleResolvedCircleEquiv, adjoinCircleLastIndex]

/-- Inverse action of `adjoinCircleResolvedCircleEquiv` on a crossing circle `⟦x⟧`. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk (s : Fin n → Bool)
    (x : Fin (4 * n)) : (D.adjoinCircleResolvedCircleEquiv s).symm (.inl (.inl ⟦x⟧)) = .inl ⟦x⟧ :=
  (D.adjoinCircleResolvedCircleEquiv s).symm_apply_eq.mpr rfl

/-- Inverse action of `adjoinCircleResolvedCircleEquiv` on an old crossing-free circle index. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_symm_inl_inr (s : Fin n → Bool)
    (i : Fin D.crossinglessComponentCount) :
    (D.adjoinCircleResolvedCircleEquiv s).symm (.inl (.inr i)) = .inr (D.adjoinCircleCastIndex i) :=
  (D.adjoinCircleResolvedCircleEquiv s).symm_apply_eq.mpr (by simp)

/-- Inverse action of `adjoinCircleResolvedCircleEquiv` on the newly adjoined circle `Unit`. -/
@[simp] theorem adjoinCircleResolvedCircleEquiv_symm_inr (s : Fin n → Bool) (u : Unit) :
    (D.adjoinCircleResolvedCircleEquiv s).symm (.inr u) = .inr D.adjoinCircleLastIndex :=
  (D.adjoinCircleResolvedCircleEquiv s).symm_apply_eq.mpr (by simp)

/-- `adjoinCircleResolvedCircleEquiv` intertwines `saddleResolvedCircleMap` with `id` on `Unit`. -/
theorem adjoinCircleResolvedCircleEquiv_saddleResolvedCircleMap {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    (ht' : #(D.adjoinCircle.circlesAt t c) = 1) (x : D.adjoinCircle.ResolvedCircle s) :
    D.adjoinCircleResolvedCircleEquiv t (D.adjoinCircle.saddleResolvedCircleMap hst ht' x) =
      Sum.map (D.saddleResolvedCircleMap hst ht) id (D.adjoinCircleResolvedCircleEquiv s x) := by
  rcases x with cx | i
  · obtain ⟨y, rfl⟩ := Quotient.exists_rep cx; simp
  · obtain ⟨j, rfl⟩ := (finCongr D.adjoinCircle_crossinglessComponentCount.symm).surjective i
    induction j using Fin.lastCases <;> rw [saddleResolvedCircleMap_inr]
    · exact (adjoinCircleResolvedCircleEquiv_inr_lastIndex D t).trans
        (congrArg (Sum.map _ id) (adjoinCircleResolvedCircleEquiv_inr_lastIndex D s).symm)
    · rename_i j
      change D.adjoinCircleResolvedCircleEquiv t (.inr (D.adjoinCircleCastIndex j)) =
        Sum.map _ id (D.adjoinCircleResolvedCircleEquiv s (.inr (D.adjoinCircleCastIndex j))); simp

/-- Combinatorial mark on the newly adjoined crossing-free circle of `D.adjoinCircle`. -/
def adjoinCircleMark : D.adjoinCircle.Mark := Mark.onCircle D.adjoinCircle D.adjoinCircleLastIndex

/-- Defining formula for `PDCode.adjoinCircleMark`. -/
theorem adjoinCircleMark_def :
    D.adjoinCircleMark = Mark.onCircle D.adjoinCircle D.adjoinCircleLastIndex := (rfl)

/-- In every smoothing state `s`, `D.adjoinCircleMark` selects the newly adjoined circle. -/
@[simp] theorem resolvedCircle_adjoinCircleMark (s : Fin n → Bool) :
    D.adjoinCircleMark.resolvedCircle s = .inr D.adjoinCircleLastIndex := by simp [adjoinCircleMark]

end PDCode

namespace OrientedPDCode

variable {n m : ℕ}

/-- Adjoining an oriented crossing-free circle preserves `stateCochainDegree`. -/
@[simp] theorem stateCochainDegree_adjoinCircle (D : OrientedPDCode n) (o : Bool)
    (s : Fin n → Bool) : (D.adjoinCircle o).stateCochainDegree s = D.stateCochainDegree s := by
  simp [stateCochainDegree_def, PaperLib.KnotTheory.Khovanov.negativeCrossingCount_adjoinCircle]

/-- Adjoining an oriented crossing-free circle preserves `stateQuantumShift`. -/
@[simp] theorem stateQuantumShift_adjoinCircle (D : OrientedPDCode n) (o : Bool)
    (s : Fin n → Bool) : (D.adjoinCircle o).stateQuantumShift s = D.stateQuantumShift s := by
  simp [stateQuantumShift_def, PaperLib.KnotTheory.Khovanov.positiveCrossingCount_adjoinCircle,
    PaperLib.KnotTheory.Khovanov.negativeCrossingCount_adjoinCircle]

/-- Positive crossing count is additive under `OrientedPDCode.disjointUnion`. -/
@[simp] theorem positiveCrossingCount_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).positiveCrossingCount =
      D.positiveCrossingCount + E.positiveCrossingCount := by
  simp only [positiveCrossingCount_def, Finset.card_filter, Fin.sum_univ_add,
    crossingSign_disjointUnion_castAdd, crossingSign_disjointUnion_natAdd]

/-- Negative crossing count is additive under `OrientedPDCode.disjointUnion`. -/
@[simp] theorem negativeCrossingCount_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).negativeCrossingCount =
      D.negativeCrossingCount + E.negativeCrossingCount := by
  have hD := D.positiveCrossingCount_add_negativeCrossingCount
  have hE := E.positiveCrossingCount_add_negativeCrossingCount
  have hDE := (D.disjointUnion E).positiveCrossingCount_add_negativeCrossingCount
  rw [positiveCrossingCount_disjointUnion] at hDE; omega

/-- Combinatorial mark on the newly adjoined crossing-free circle of `D.adjoinCircle o`. -/
def adjoinCircleMark (D : OrientedPDCode n) (o : Bool) : (D.adjoinCircle o).toPDCode.Mark :=
  cast (congrArg PDCode.Mark (D.toPDCode_adjoinCircle o).symm) D.toPDCode.adjoinCircleMark

/-- Defining formula for `OrientedPDCode.adjoinCircleMark`. -/
theorem adjoinCircleMark_def (D : OrientedPDCode n) (o : Bool) :
    D.adjoinCircleMark o =
      cast (congrArg PDCode.Mark (D.toPDCode_adjoinCircle o).symm) D.toPDCode.adjoinCircleMark :=
  (rfl)

private theorem resolvedCircle_cast_mark {P Q : PDCode n} (h : P = Q) (p : P.Mark)
    (s : Fin n → Bool) :
    (cast (congrArg PDCode.Mark h) p).resolvedCircle s =
      Sum.map (cast (congrArg (fun X : PDCode n ↦ X.CrossingCircle s) h))
        (finCongr (congrArg PDCode.crossinglessComponentCount h)) (p.resolvedCircle s) := by
  subst h; simp only [cast_eq, finCongr_refl]; cases p.resolvedCircle s <;> rfl

/-- In every smoothing state `s`, `D.adjoinCircleMark o` selects the newly adjoined circle. -/
@[simp] theorem resolvedCircle_adjoinCircleMark (D : OrientedPDCode n) (o : Bool)
    (s : Fin n → Bool) :
    (D.adjoinCircleMark o).resolvedCircle s =
      .inr (finCongr (by simp) (Fin.last D.crossinglessComponentCount)) := by
  rw [adjoinCircleMark_def, resolvedCircle_cast_mark (D.toPDCode_adjoinCircle o).symm,
    PDCode.resolvedCircle_adjoinCircleMark]
  simp [PDCode.adjoinCircleLastIndex]

end OrientedPDCode

/-! ### Section 2: Circle-Tensor Splitting Along `τ ≃ σ ⊕ Unit` and `D.adjoinCircle` -/

namespace Khovanov

/-- Non-vacuity witness: `CircleTensor R σ` is `[Nontrivial]` over any nontrivial commutative
semiring `R` and finite circle set `σ`. -/
instance instNontrivialCircleTensor (R : Type*) [CommSemiring R] [Nontrivial R] {σ : Type*}
    [Finite σ] : Nontrivial (CircleTensor R σ) := by
  classical
  have := Fintype.ofFinite σ
  exact ⟨⟨circleBasis R σ (fun _ ↦ false), 0, (circleBasis R σ).ne_zero _⟩⟩

section SumUnitSplitting

variable (R : Type*) [CommSemiring R] {σ τ : Type*} [Fintype σ] [Fintype τ] (e : τ ≃ σ ⊕ Unit)

/-- `R`-linear inclusion `ι₁` extending labellings on `σ` by `1` (degree `+1`). -/
def sumUnitInlOne : CircleTensor R σ →ₗ[R] CircleTensor R τ :=
  (circleBasis R σ).constr R fun l ↦ circleBasis R τ (Sum.elim l (fun _ ↦ false) ∘ e)

/-- `R`-linear inclusion `ι_X` extending labellings on `σ` by `X` (degree `-1`). -/
def sumUnitInrX : CircleTensor R σ →ₗ[R] CircleTensor R τ :=
  (circleBasis R σ).constr R fun l ↦ circleBasis R τ (Sum.elim l (fun _ ↦ true) ∘ e)

/-- `R`-linear coordinate projection `π₁` reading the `1`-labelled slice at `e.symm (.inr ())`. -/
def sumUnitFstOne : CircleTensor R τ →ₗ[R] CircleTensor R σ :=
  (circleBasis R τ).constr R fun l ↦
    if l (e.symm (.inr ())) then 0 else circleBasis R σ (fun c ↦ l (e.symm (.inl c)))

/-- `R`-linear coordinate projection `π_X` reading the `X`-labelled slice at `e.symm (.inr ())`. -/
def sumUnitSndX : CircleTensor R τ →ₗ[R] CircleTensor R σ :=
  (circleBasis R τ).constr R fun l ↦
    if l (e.symm (.inr ())) then circleBasis R σ (fun c ↦ l (e.symm (.inl c))) else 0

variable {R}

/-- Defining formula for `sumUnitInlOne`. -/
theorem sumUnitInlOne_def : sumUnitInlOne R e =
    (circleBasis R σ).constr R fun l ↦ circleBasis R τ (Sum.elim l (fun _ ↦ false) ∘ e) := (rfl)

/-- Defining formula for `sumUnitInrX`. -/
theorem sumUnitInrX_def : sumUnitInrX R e =
    (circleBasis R σ).constr R fun l ↦ circleBasis R τ (Sum.elim l (fun _ ↦ true) ∘ e) := (rfl)

/-- Defining formula for `sumUnitFstOne`. -/
theorem sumUnitFstOne_def : sumUnitFstOne R e = (circleBasis R τ).constr R fun l ↦
    if l (e.symm (.inr ())) then 0 else circleBasis R σ (fun c ↦ l (e.symm (.inl c))) := (rfl)

/-- Defining formula for `sumUnitSndX`. -/
theorem sumUnitSndX_def : sumUnitSndX R e = (circleBasis R τ).constr R fun l ↦
    if l (e.symm (.inr ())) then circleBasis R σ (fun c ↦ l (e.symm (.inl c))) else 0 := (rfl)

/-- Action of `sumUnitInlOne` on a circle basis vector `circleBasis R σ l`. -/
@[simp↓] theorem sumUnitInlOne_circleBasis (l : σ → Bool) :
    sumUnitInlOne R e (circleBasis R σ l) = circleBasis R τ (Sum.elim l (fun _ ↦ false) ∘ e) :=
  (circleBasis R σ).constr_basis R _ l

/-- Action of `sumUnitInrX` on a circle basis vector `circleBasis R σ l`. -/
@[simp↓] theorem sumUnitInrX_circleBasis (l : σ → Bool) :
    sumUnitInrX R e (circleBasis R σ l) = circleBasis R τ (Sum.elim l (fun _ ↦ true) ∘ e) :=
  (circleBasis R σ).constr_basis R _ l

/-- Action of `sumUnitFstOne` on a circle basis vector `circleBasis R τ l`. -/
@[simp↓] theorem sumUnitFstOne_circleBasis (l : τ → Bool) :
    sumUnitFstOne R e (circleBasis R τ l) =
      if l (e.symm (.inr ())) then 0 else circleBasis R σ (fun c ↦ l (e.symm (.inl c))) :=
  (circleBasis R τ).constr_basis R _ l

/-- Action of `sumUnitSndX` on a circle basis vector `circleBasis R τ l`. -/
@[simp↓] theorem sumUnitSndX_circleBasis (l : τ → Bool) :
    sumUnitSndX R e (circleBasis R τ l) =
      if l (e.symm (.inr ())) then circleBasis R σ (fun c ↦ l (e.symm (.inl c))) else 0 :=
  (circleBasis R τ).constr_basis R _ l

/-- Section-retraction identity `π₁ ∘ ι₁ = id` as linear maps. -/
@[simp] theorem sumUnitFstOne_comp_sumUnitInlOne :
    (sumUnitFstOne R e).comp (sumUnitInlOne R e) = LinearMap.id :=
  (circleBasis R σ).ext fun l ↦ by simp [-circleBasis_apply]

/-- Section-retraction identity `π_X ∘ ι_X = id` as linear maps. -/
@[simp] theorem sumUnitSndX_comp_sumUnitInrX :
    (sumUnitSndX R e).comp (sumUnitInrX R e) = LinearMap.id :=
  (circleBasis R σ).ext fun l ↦ by simp [-circleBasis_apply]

/-- Orthogonality identity `π₁ ∘ ι_X = 0` as linear maps. -/
@[simp] theorem sumUnitFstOne_comp_sumUnitInrX :
    (sumUnitFstOne R e).comp (sumUnitInrX R e) = 0 :=
  (circleBasis R σ).ext fun l ↦ by simp [-circleBasis_apply]

/-- Orthogonality identity `π_X ∘ ι₁ = 0` as linear maps. -/
@[simp] theorem sumUnitSndX_comp_sumUnitInlOne :
    (sumUnitSndX R e).comp (sumUnitInlOne R e) = 0 :=
  (circleBasis R σ).ext fun l ↦ by simp [-circleBasis_apply]

/-- Completeness identity `ι₁ ∘ π₁ + ι_X ∘ π_X = id` as linear maps. -/
@[simp] theorem sumUnitInlOne_comp_sumUnitFstOne_add_sumUnitInrX_comp_sumUnitSndX :
    (sumUnitInlOne R e).comp (sumUnitFstOne R e) +
      (sumUnitInrX R e).comp (sumUnitSndX R e) = LinearMap.id := by
  refine (circleBasis R τ).ext fun l ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    sumUnitFstOne_circleBasis, sumUnitSndX_circleBasis]
  cases hl : l (e.symm (.inr ())) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, add_zero, zero_add,
      sumUnitInlOne_circleBasis, sumUnitInrX_circleBasis] <;>
    (congr 1; funext i; obtain ⟨c | ⟨⟩, rfl⟩ := e.symm.surjective i <;> simp [hl])

/-- Elementwise section-retraction identity `π₁ (ι₁ z) = z`. -/
@[simp] theorem sumUnitFstOne_sumUnitInlOne (z : CircleTensor R σ) :
    sumUnitFstOne R e (sumUnitInlOne R e z) = z :=
  DFunLike.congr_fun (sumUnitFstOne_comp_sumUnitInlOne e) z

/-- Elementwise section-retraction identity `π_X (ι_X z) = z`. -/
@[simp] theorem sumUnitSndX_sumUnitInrX (z : CircleTensor R σ) :
    sumUnitSndX R e (sumUnitInrX R e z) = z :=
  DFunLike.congr_fun (sumUnitSndX_comp_sumUnitInrX e) z

/-- Elementwise orthogonality identity `π₁ (ι_X z) = 0`. -/
@[simp] theorem sumUnitFstOne_sumUnitInrX (z : CircleTensor R σ) :
    sumUnitFstOne R e (sumUnitInrX R e z) = 0 :=
  DFunLike.congr_fun (sumUnitFstOne_comp_sumUnitInrX e) z

/-- Elementwise orthogonality identity `π_X (ι₁ z) = 0`. -/
@[simp] theorem sumUnitSndX_sumUnitInlOne (z : CircleTensor R σ) :
    sumUnitSndX R e (sumUnitInlOne R e z) = 0 :=
  DFunLike.congr_fun (sumUnitSndX_comp_sumUnitInlOne e) z

/-- Elementwise completeness identity `ι₁ (π₁ w) + ι_X (π_X w) = w`. -/
@[simp] theorem sumUnitInlOne_sumUnitFstOne_add_sumUnitInrX_sumUnitSndX (w : CircleTensor R τ) :
    sumUnitInlOne R e (sumUnitFstOne R e w) + sumUnitInrX R e (sumUnitSndX R e w) = w :=
  DFunLike.congr_fun (sumUnitInlOne_comp_sumUnitFstOne_add_sumUnitInrX_comp_sumUnitSndX e) w

variable (R) in
/-- Bundled `R`-linear equivalence `CircleTensor R τ ≃ₗ[R] CircleTensor R σ × CircleTensor R σ`. -/
def sumUnitTensorEquivProd : CircleTensor R τ ≃ₗ[R] CircleTensor R σ × CircleTensor R σ :=
  LinearEquiv.ofLinearMap ((sumUnitFstOne R e).prod (sumUnitSndX R e))
    ((sumUnitInlOne R e).coprod (sumUnitInrX R e)) (LinearMap.ext fun ⟨x, y⟩ ↦ by simp)
    (sumUnitInlOne_comp_sumUnitFstOne_add_sumUnitInrX_comp_sumUnitSndX e)

/-- Forward evaluation of `sumUnitTensorEquivProd`. -/
@[simp] theorem sumUnitTensorEquivProd_apply (w : CircleTensor R τ) :
    sumUnitTensorEquivProd R e w = (sumUnitFstOne R e w, sumUnitSndX R e w) := (rfl)

/-- Inverse evaluation of `sumUnitTensorEquivProd`. -/
@[simp] theorem sumUnitTensorEquivProd_symm_apply (p : CircleTensor R σ × CircleTensor R σ) :
    (sumUnitTensorEquivProd R e).symm p = sumUnitInlOne R e p.1 + sumUnitInrX R e p.2 := (rfl)

private theorem circleDuality_sumUnit_aux (b : Bool)
    (P : CircleTensor R τ →ₗ[R] CircleTensor R σ) (I : CircleTensor R σ →ₗ[R] CircleTensor R τ)
    (hP : ∀ l, P (circleBasis R τ l) =
      if l (e.symm (.inr ())) = b then circleBasis R σ (fun c ↦ l (e.symm (.inl c))) else 0)
    (hI : ∀ k, I (circleBasis R σ k) = circleBasis R τ (Sum.elim k (fun _ ↦ !b) ∘ e)) (x y) :
    circleDuality R σ (P x) y = circleDuality R τ x (I y) := by
  refine DFunLike.congr_fun (DFunLike.congr_fun (f := (circleDuality R σ).toLinearMap.comp P)
    (g := ((circleDuality R τ).toLinearMap.flip.comp I).flip)
    (LinearMap.ext_basis (circleBasis R τ) (circleBasis R σ) fun l k ↦ ?_) x) y
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, hP, hI]
  split_ifs with hl
  · simp only [circleDuality_apply_circleBasis, Module.Basis.repr_self, Finsupp.single_apply,
      Function.comp_apply]; congr 1; apply propext
    refine ⟨fun hk ↦ funext fun i ↦ ?_, fun hk ↦ funext fun c ↦ by
      simpa using congrFun hk (e.symm (.inl c))⟩
    obtain ⟨c | ⟨⟩, rfl⟩ := e.symm.surjective i <;> [simpa using congrFun hk _; simp [hl]]
  · simp only [map_zero, LinearMap.zero_apply, circleDuality_apply_circleBasis,
      Module.Basis.repr_self, Finsupp.single_apply, Function.comp_apply]
    symm; rw [ite_eq_right_iff]; intro hk
    have hlast := congrFun hk (e.symm (.inr ())); cases b <;> simp_all

/-- Frobenius pairing adjunction between `sumUnitSndX` and `sumUnitInlOne`. -/
@[simp] theorem circleDuality_sumUnitSndX (x : CircleTensor R τ) (y : CircleTensor R σ) :
    circleDuality R σ (sumUnitSndX R e x) y = circleDuality R τ x (sumUnitInlOne R e y) :=
  circleDuality_sumUnit_aux e true _ _ (by simp [-circleBasis_apply])
    (sumUnitInlOne_circleBasis e) x y

/-- Frobenius pairing adjunction between `sumUnitFstOne` and `sumUnitInrX`. -/
@[simp] theorem circleDuality_sumUnitFstOne (x : CircleTensor R τ) (y : CircleTensor R σ) :
    circleDuality R σ (sumUnitFstOne R e x) y = circleDuality R τ x (sumUnitInrX R e y) :=
  circleDuality_sumUnit_aux e false _ _ (fun l ↦ by
    rw [sumUnitFstOne_circleBasis]; cases l (e.symm (.inr ())) <;> rfl)
    (sumUnitInrX_circleBasis e) x y

/-- Multiplying by `X` on the isolated circle sends `sumUnitInlOne` to `sumUnitInrX`. -/
@[simp] theorem circleX_inr_sumUnitInlOne [DecidableEq τ] (z : CircleTensor R σ) :
    circleX R (e.symm (.inr ())) (sumUnitInlOne R e z) = sumUnitInrX R e z := by
  refine DFunLike.congr_fun (f := (circleX R (e.symm (.inr ()))).comp (sumUnitInlOne R e))
    ((circleBasis R σ).ext fun l ↦ ?_) z
  simp only [LinearMap.comp_apply, sumUnitInlOne_circleBasis, sumUnitInrX_circleBasis,
    circleX_circleBasis, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr,
    Bool.false_eq_true, ↓reduceIte]; congr 1; funext i
  by_cases hi : i = e.symm (.inr ())
  · subst hi; simp
  · rw [Function.update_of_ne hi]; obtain ⟨c | ⟨⟩, rfl⟩ := e.symm.surjective i <;>
      [simp; exact False.elim (hi rfl)]

/-- Multiplying by `X` on the isolated circle annihilates `sumUnitInrX`. -/
@[simp] theorem circleX_inr_sumUnitInrX [DecidableEq τ] (z : CircleTensor R σ) :
    circleX R (e.symm (.inr ())) (sumUnitInrX R e z) = 0 := by
  rw [← circleX_inr_sumUnitInlOne, circleX_circleX]

/-- Projecting onto the `1`-labelled slice annihilates the image of `circleX` on the isolated
circle. -/
@[simp] theorem sumUnitFstOne_circleX_inr [DecidableEq τ] (w : CircleTensor R τ) :
    sumUnitFstOne R e (circleX R (e.symm (.inr ())) w) = 0 := by
  conv_lhs => rw [← sumUnitInlOne_sumUnitFstOne_add_sumUnitInrX_sumUnitSndX e w]
  rw [map_add, circleX_inr_sumUnitInlOne, circleX_inr_sumUnitInrX, add_zero,
    sumUnitFstOne_sumUnitInrX]

/-- Projecting onto the `X`-labelled slice after `circleX` on the isolated circle recovers
`sumUnitFstOne`. -/
@[simp] theorem sumUnitSndX_circleX_inr [DecidableEq τ] (w : CircleTensor R τ) :
    sumUnitSndX R e (circleX R (e.symm (.inr ())) w) = sumUnitFstOne R e w := by
  conv_lhs => rw [← sumUnitInlOne_sumUnitFstOne_add_sumUnitInrX_sumUnitSndX e w]
  rw [map_add, circleX_inr_sumUnitInlOne, circleX_inr_sumUnitInrX, add_zero,
    sumUnitSndX_sumUnitInrX]

private theorem sumUnitInlOne_eq_reindex_tmulEquiv (z : CircleTensor R σ) :
    sumUnitInlOne R e z = reindex R (fun _ ↦ R[ε]) e.symm
      (tmulEquiv R R[ε] (z ⊗ₜ circleBasis R Unit (fun _ ↦ false))) := by
  refine DFunLike.congr_fun (g := (reindex R (fun _ ↦ R[ε]) e.symm).toLinearMap.comp
    ((tmulEquiv R R[ε]).toLinearMap.comp
      (TensorProduct.mk R _ _ |>.flip (circleBasis R Unit (fun _ ↦ false)))))
    ((circleBasis R σ).ext fun l ↦ ?_) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
    TensorProduct.mk_apply, sumUnitInlOne_circleBasis, tmulEquiv_circleBasis,
    reindex_circleBasis, Equiv.symm_symm]

end SumUnitSplitting

section SumUnitGrading

variable (R : Type*) [CommRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] (e : τ ≃ σ ⊕ Unit)

private theorem labelingQuantumDegree_sumUnit (b : Bool) (l : σ → Bool) :
    labelingQuantumDegree τ (Sum.elim l (fun _ ↦ b) ∘ e) =
      labelingQuantumDegree σ l + (bif b then -1 else 1) := by
  rw [labelingQuantumDegree_def, labelingQuantumDegree_def, ← e.symm.sum_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_unique]

private theorem isHomogeneous_sumUnitInl_aux (b : Bool)
    (M : CircleTensor R σ →ₗ[R] CircleTensor R τ)
    (hM : ∀ l, M (circleBasis R σ l) = circleBasis R τ (Sum.elim l (fun _ ↦ b) ∘ e)) :
    TauCeti.LinearMap.IsHomogeneous M (circleQuantumGrading R σ).piece
      (circleQuantumGrading R τ).piece (bif b then -1 else 1) := by
  classical
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
  rw [mem_circleQuantumGrading_piece_iff] at hx
  rw [← (circleBasis R σ).sum_repr x, map_sum]; refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [map_smul, hM]; by_cases hl : (circleBasis R σ).repr x l = 0
  · simp [hl]
  · refine Submodule.smul_mem _ _ ?_; rw [← hx l hl, ← labelingQuantumDegree_sumUnit e b l]
    exact circleBasis_mem_circleQuantumGrading_piece _

private theorem isHomogeneous_sumUnitProj_aux (b : Bool)
    (P : CircleTensor R τ →ₗ[R] CircleTensor R σ)
    (hP : ∀ l, P (circleBasis R τ l) =
      if l (e.symm (.inr ())) = b then circleBasis R σ (fun c ↦ l (e.symm (.inl c))) else 0) :
    TauCeti.LinearMap.IsHomogeneous P (circleQuantumGrading R τ).piece
      (circleQuantumGrading R σ).piece (bif b then 1 else -1) := by
  classical
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
  rw [mem_circleQuantumGrading_piece_iff] at hx
  rw [← (circleBasis R τ).sum_repr x, map_sum]; refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [map_smul, hP]; by_cases hl : (circleBasis R τ).repr x l = 0
  · simp [hl]
  · split_ifs with hlast
    · refine Submodule.smul_mem _ _ ?_
      have hdeg := hx l hl
      rw [show l = Sum.elim (fun c ↦ l (e.symm (.inl c))) (fun _ ↦ b) ∘ e by
        funext i; obtain ⟨c | ⟨⟩, rfl⟩ := e.symm.surjective i <;> simp [hlast],
        labelingQuantumDegree_sumUnit] at hdeg
      rw [show p + (bif b then 1 else -1) = labelingQuantumDegree σ (fun c ↦ l (e.symm (.inl c))) by
        cases b <;> (simp at hdeg ⊢; omega)]
      exact circleBasis_mem_circleQuantumGrading_piece _
    · simp

end SumUnitGrading

end Khovanov

namespace PDCode

universe u

variable {n : ℕ} (D : PDCode n)

section AdjoinCircleSplitting

variable (s : Fin n → Bool) (R : Type u) [CommSemiring R]

/-- `R`-linear inclusion `ι₁` extending labellings of `D.ResolvedCircle s` by `1` (degree `+1`). -/
def adjoinCircleInlOne : Khovanov.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
    Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) :=
  Khovanov.sumUnitInlOne R (D.adjoinCircleResolvedCircleEquiv s)

/-- `R`-linear inclusion `ι_X` extending labellings of `D.ResolvedCircle s` by `X` (degree `-1`). -/
def adjoinCircleInrX : Khovanov.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
    Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) :=
  Khovanov.sumUnitInrX R (D.adjoinCircleResolvedCircleEquiv s)

/-- `R`-linear coordinate projection `π₁` reading the `1`-labelled slice at the adjoined circle. -/
def adjoinCircleFstOne : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) →ₗ[R]
    Khovanov.CircleTensor R (D.ResolvedCircle s) :=
  Khovanov.sumUnitFstOne R (D.adjoinCircleResolvedCircleEquiv s)

/-- `R`-linear coordinate projection `π_X` reading the `X`-labelled slice at the adjoined circle. -/
def adjoinCircleSndX : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) →ₗ[R]
    Khovanov.CircleTensor R (D.ResolvedCircle s) :=
  Khovanov.sumUnitSndX R (D.adjoinCircleResolvedCircleEquiv s)

/-- Bundled `R`-linear equivalence splitting `CircleTensor R (D.adjoinCircle.ResolvedCircle s)`. -/
def adjoinCircleTensorEquivProd : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) ≃ₗ[R]
    Khovanov.CircleTensor R (D.ResolvedCircle s) × Khovanov.CircleTensor R (D.ResolvedCircle s) :=
  Khovanov.sumUnitTensorEquivProd R (D.adjoinCircleResolvedCircleEquiv s)

/-- Defining formula for `adjoinCircleInlOne`. -/
theorem adjoinCircleInlOne_def :
    D.adjoinCircleInlOne s R = Khovanov.sumUnitInlOne R (D.adjoinCircleResolvedCircleEquiv s) :=
  (rfl)

/-- Defining formula for `adjoinCircleInrX`. -/
theorem adjoinCircleInrX_def :
    D.adjoinCircleInrX s R = Khovanov.sumUnitInrX R (D.adjoinCircleResolvedCircleEquiv s) := (rfl)

/-- Defining formula for `adjoinCircleFstOne`. -/
theorem adjoinCircleFstOne_def :
    D.adjoinCircleFstOne s R = Khovanov.sumUnitFstOne R (D.adjoinCircleResolvedCircleEquiv s) :=
  (rfl)

/-- Defining formula for `adjoinCircleSndX`. -/
theorem adjoinCircleSndX_def :
    D.adjoinCircleSndX s R = Khovanov.sumUnitSndX R (D.adjoinCircleResolvedCircleEquiv s) := (rfl)

/-- Defining formula for `adjoinCircleTensorEquivProd`. -/
theorem adjoinCircleTensorEquivProd_def : D.adjoinCircleTensorEquivProd s R =
    Khovanov.sumUnitTensorEquivProd R (D.adjoinCircleResolvedCircleEquiv s) := (rfl)

/-- Forward evaluation of `adjoinCircleTensorEquivProd`. -/
@[simp] theorem adjoinCircleTensorEquivProd_apply (w) :
    D.adjoinCircleTensorEquivProd s R w =
      (D.adjoinCircleFstOne s R w, D.adjoinCircleSndX s R w) := (rfl)

/-- Inverse evaluation of `adjoinCircleTensorEquivProd`. -/
@[simp] theorem adjoinCircleTensorEquivProd_symm_apply (p) :
    (D.adjoinCircleTensorEquivProd s R).symm p =
      D.adjoinCircleInlOne s R p.1 + D.adjoinCircleInrX s R p.2 := (rfl)

/-- Action of `adjoinCircleInlOne` on a circle basis vector `circleBasis R _ l`. -/
@[simp↓] theorem adjoinCircleInlOne_circleBasis (l : D.ResolvedCircle s → Bool) :
    D.adjoinCircleInlOne s R (Khovanov.circleBasis R _ l) =
      Khovanov.circleBasis R _ (Sum.elim l (fun _ ↦ false) ∘ D.adjoinCircleResolvedCircleEquiv s) :=
  Khovanov.sumUnitInlOne_circleBasis _ l

/-- Action of `adjoinCircleInrX` on a circle basis vector `circleBasis R _ l`. -/
@[simp↓] theorem adjoinCircleInrX_circleBasis (l : D.ResolvedCircle s → Bool) :
    D.adjoinCircleInrX s R (Khovanov.circleBasis R _ l) =
      Khovanov.circleBasis R _ (Sum.elim l (fun _ ↦ true) ∘ D.adjoinCircleResolvedCircleEquiv s) :=
  Khovanov.sumUnitInrX_circleBasis _ l

/-- Action of `adjoinCircleFstOne` on a circle basis vector `circleBasis R _ l`. -/
@[simp↓] theorem adjoinCircleFstOne_circleBasis (l : D.adjoinCircle.ResolvedCircle s → Bool) :
    D.adjoinCircleFstOne s R (Khovanov.circleBasis R _ l) =
      if l (.inr D.adjoinCircleLastIndex) then 0 else Khovanov.circleBasis R _
        (fun c ↦ l ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c))) := by
  rw [adjoinCircleFstOne_def, Khovanov.sumUnitFstOne_circleBasis,
    adjoinCircleResolvedCircleEquiv_symm_inr]

/-- Action of `adjoinCircleSndX` on a circle basis vector `circleBasis R _ l`. -/
@[simp↓] theorem adjoinCircleSndX_circleBasis (l : D.adjoinCircle.ResolvedCircle s → Bool) :
    D.adjoinCircleSndX s R (Khovanov.circleBasis R _ l) =
      if l (.inr D.adjoinCircleLastIndex) then Khovanov.circleBasis R _
        (fun c ↦ l ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c))) else 0 := by
  rw [adjoinCircleSndX_def, Khovanov.sumUnitSndX_circleBasis,
    adjoinCircleResolvedCircleEquiv_symm_inr]

/-- Section-retraction identity `π₁ ∘ ι₁ = id` for `D.adjoinCircle` as linear maps. -/
@[simp] theorem adjoinCircleFstOne_comp_adjoinCircleInlOne :
    (D.adjoinCircleFstOne s R).comp (D.adjoinCircleInlOne s R) = LinearMap.id :=
  Khovanov.sumUnitFstOne_comp_sumUnitInlOne _

/-- Section-retraction identity `π_X ∘ ι_X = id` for `D.adjoinCircle` as linear maps. -/
@[simp] theorem adjoinCircleSndX_comp_adjoinCircleInrX :
    (D.adjoinCircleSndX s R).comp (D.adjoinCircleInrX s R) = LinearMap.id :=
  Khovanov.sumUnitSndX_comp_sumUnitInrX _

/-- Orthogonality identity `π₁ ∘ ι_X = 0` for `D.adjoinCircle` as linear maps. -/
@[simp] theorem adjoinCircleFstOne_comp_adjoinCircleInrX :
    (D.adjoinCircleFstOne s R).comp (D.adjoinCircleInrX s R) = 0 :=
  Khovanov.sumUnitFstOne_comp_sumUnitInrX _

/-- Orthogonality identity `π_X ∘ ι₁ = 0` for `D.adjoinCircle` as linear maps. -/
@[simp] theorem adjoinCircleSndX_comp_adjoinCircleInlOne :
    (D.adjoinCircleSndX s R).comp (D.adjoinCircleInlOne s R) = 0 :=
  Khovanov.sumUnitSndX_comp_sumUnitInlOne _

/-- Completeness identity `ι₁ ∘ π₁ + ι_X ∘ π_X = id` for `D.adjoinCircle` as linear maps. -/
@[simp] theorem adjoinCircleInlOne_comp_fstOne_add_inrX_comp_sndX :
    (D.adjoinCircleInlOne s R).comp (D.adjoinCircleFstOne s R) +
      (D.adjoinCircleInrX s R).comp (D.adjoinCircleSndX s R) = LinearMap.id :=
  Khovanov.sumUnitInlOne_comp_sumUnitFstOne_add_sumUnitInrX_comp_sumUnitSndX _

/-- Elementwise section-retraction identity `π₁ (ι₁ z) = z` for `D.adjoinCircle`. -/
@[simp] theorem adjoinCircleFstOne_adjoinCircleInlOne (z) :
    D.adjoinCircleFstOne s R (D.adjoinCircleInlOne s R z) = z :=
  Khovanov.sumUnitFstOne_sumUnitInlOne _ z

/-- Elementwise section-retraction identity `π_X (ι_X z) = z` for `D.adjoinCircle`. -/
@[simp] theorem adjoinCircleSndX_adjoinCircleInrX (z) :
    D.adjoinCircleSndX s R (D.adjoinCircleInrX s R z) = z :=
  Khovanov.sumUnitSndX_sumUnitInrX _ z

/-- Elementwise orthogonality identity `π₁ (ι_X z) = 0` for `D.adjoinCircle`. -/
@[simp] theorem adjoinCircleFstOne_adjoinCircleInrX (z) :
    D.adjoinCircleFstOne s R (D.adjoinCircleInrX s R z) = 0 :=
  Khovanov.sumUnitFstOne_sumUnitInrX _ z

/-- Elementwise orthogonality identity `π_X (ι₁ z) = 0` for `D.adjoinCircle`. -/
@[simp] theorem adjoinCircleSndX_adjoinCircleInlOne (z) :
    D.adjoinCircleSndX s R (D.adjoinCircleInlOne s R z) = 0 :=
  Khovanov.sumUnitSndX_sumUnitInlOne _ z

/-- Elementwise completeness identity `ι₁ (π₁ w) + ι_X (π_X w) = w` for `D.adjoinCircle`. -/
@[simp] theorem adjoinCircleInlOne_fstOne_add_inrX_sndX (w) :
    D.adjoinCircleInlOne s R (D.adjoinCircleFstOne s R w) +
      D.adjoinCircleInrX s R (D.adjoinCircleSndX s R w) = w :=
  Khovanov.sumUnitInlOne_sumUnitFstOne_add_sumUnitInrX_sumUnitSndX _ w

/-- Multiplying by `X` on the adjoined circle sends `adjoinCircleInlOne` to `adjoinCircleInrX`. -/
@[simp] theorem circleX_lastIndex_adjoinCircleInlOne (z) :
    Khovanov.circleX R (.inr D.adjoinCircleLastIndex) (D.adjoinCircleInlOne s R z) =
      D.adjoinCircleInrX s R z := by
  simpa [adjoinCircleInlOne_def, adjoinCircleInrX_def] using
    Khovanov.circleX_inr_sumUnitInlOne (R := R) (D.adjoinCircleResolvedCircleEquiv s) z

/-- Multiplying by `X` on the adjoined circle annihilates `adjoinCircleInrX`. -/
@[simp] theorem circleX_lastIndex_adjoinCircleInrX (z) :
    Khovanov.circleX R (.inr D.adjoinCircleLastIndex) (D.adjoinCircleInrX s R z) = 0 := by
  simpa [adjoinCircleInrX_def] using
    Khovanov.circleX_inr_sumUnitInrX (R := R) (D.adjoinCircleResolvedCircleEquiv s) z

/-- `circleX` on an old resolved circle `c₀` commutes with `adjoinCircleInlOne`. -/
theorem circleX_inl_adjoinCircleInlOne (c₀ : D.ResolvedCircle s) (z) :
    Khovanov.circleX R ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c₀))
      (D.adjoinCircleInlOne s R z) = D.adjoinCircleInlOne s R (Khovanov.circleX R c₀ z) := by
  classical
  refine DFunLike.congr_fun (f := (Khovanov.circleX R
    ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c₀))).comp (D.adjoinCircleInlOne s R))
    (g := (D.adjoinCircleInlOne s R).comp (Khovanov.circleX R c₀))
    ((Khovanov.circleBasis R _).ext fun l ↦ ?_) z
  simp only [LinearMap.comp_apply, adjoinCircleInlOne_circleBasis, Khovanov.circleX_circleBasis,
    Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl]
  split_ifs with hl
  · simp
  · rw [adjoinCircleInlOne_circleBasis]; congr 1; funext i
    obtain ⟨c | ⟨⟩, rfl⟩ := (D.adjoinCircleResolvedCircleEquiv s).symm.surjective i
    · by_cases hc : c = c₀
      · subst hc
        simp only [Function.update_self, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl]
      · have hne : (D.adjoinCircleResolvedCircleEquiv s).symm (.inl c) ≠
            (D.adjoinCircleResolvedCircleEquiv s).symm (.inl c₀) :=
          fun h' ↦ hc (Sum.inl.inj ((D.adjoinCircleResolvedCircleEquiv s).symm.injective h'))
        simp only [Function.update_of_ne hne, Function.comp_apply, Equiv.apply_symm_apply,
          Sum.elim_inl, Function.update_of_ne hc]
    · have hne : (D.adjoinCircleResolvedCircleEquiv s).symm (.inr ()) ≠
          (D.adjoinCircleResolvedCircleEquiv s).symm (.inl c₀) :=
        fun h' ↦ Sum.inr_ne_inl ((D.adjoinCircleResolvedCircleEquiv s).symm.injective h')
      simp only [Function.update_of_ne hne, Function.comp_apply, Equiv.apply_symm_apply,
        Sum.elim_inr]

/-- `circleX` on an old resolved circle `c₀` commutes with `adjoinCircleInrX`. -/
theorem circleX_inl_adjoinCircleInrX (c₀ : D.ResolvedCircle s) (z) :
    Khovanov.circleX R ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c₀))
      (D.adjoinCircleInrX s R z) = D.adjoinCircleInrX s R (Khovanov.circleX R c₀ z) := by
  rw [← circleX_lastIndex_adjoinCircleInlOne, ← circleX_lastIndex_adjoinCircleInlOne,
    ← circleX_inl_adjoinCircleInlOne, Khovanov.circleX_apply, Khovanov.circleX_apply,
    Khovanov.circleX_apply, Khovanov.circleX_apply]; ring

/-- Merging the adjoined `1`-labelled circle into an existing circle `c₀` acts as the identity. -/
theorem fiberwiseMul_adjoinCircleInlOne {f : D.adjoinCircle.ResolvedCircle s → D.ResolvedCircle s}
    (hf_old : ∀ c, f ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c)) = c) (z) :
    fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f (D.adjoinCircleInlOne s R z) = z := by
  classical
  let e := D.adjoinCircleResolvedCircleEquiv s
  refine DFunLike.congr_fun
    (f := (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f).toLinearMap ∘ₗ D.adjoinCircleInlOne s R)
    (g := LinearMap.id) ((Khovanov.circleBasis R _).ext fun l ↦ ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
    adjoinCircleInlOne_circleBasis, Khovanov.fiberwiseMul_circleBasis]
  have hle : ∀ j, #{i | f i = j ∧ (Sum.elim l (fun _ ↦ false) ∘ e) i = true} ≤ 1 := fun j ↦
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha hb
      obtain ⟨ca | ⟨⟩, rfl⟩ := e.symm.surjective a <;>
        obtain ⟨cb | ⟨⟩, rfl⟩ := e.symm.surjective b
      · congr 2; exact (hf_old ca).symm.trans (ha.1.trans (hb.1.symm.trans (hf_old cb)))
      · exfalso; exact Bool.false_ne_true (by simpa [e] using hb.2)
      · exfalso; exact Bool.false_ne_true (by simpa [e] using ha.2)
      · rfl
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd hle h']; congr 1; funext c
  by_cases hc : l c = true
  · rw [hc, decide_eq_true_eq]; exact ⟨e.symm (.inl c), hf_old c, by simp [hc, e]⟩
  · simp only [Bool.not_eq_true] at hc; rw [hc, decide_eq_false_iff_not]
    rintro ⟨a, rfl, ha⟩; obtain ⟨ca | ⟨⟩, rfl⟩ := e.symm.surjective a
    · have hca : l ca = true := by simpa [e] using ha
      rw [hf_old ca] at hc; exact Bool.false_ne_true (hc.symm.trans hca)
    · simp [e] at ha

/-- Merging the adjoined `X`-labelled circle into `c₀` acts as `circleX R c₀`. -/
theorem fiberwiseMul_adjoinCircleInrX {f : D.adjoinCircle.ResolvedCircle s → D.ResolvedCircle s}
    {c₀ : D.ResolvedCircle s}
    (hf_old : ∀ c, f ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c)) = c)
    (hf_new : f (.inr D.adjoinCircleLastIndex) = c₀) (z) :
    fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) f (D.adjoinCircleInrX s R z) =
      Khovanov.circleX R c₀ z := by
  rw [← circleX_lastIndex_adjoinCircleInlOne, Khovanov.fiberwiseMul_circleX, hf_new,
    fiberwiseMul_adjoinCircleInlOne D s R hf_old]

/-- Splitting `c₀` into `(c₀, c_last)` along `f` and projecting onto `π_X` recovers `z`. -/
theorem adjoinCircleSndX_fiberwiseSplit {f : D.adjoinCircle.ResolvedCircle s → D.ResolvedCircle s}
    (hf_old : ∀ c, f ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c)) = c) (z) :
    D.adjoinCircleSndX s R (Khovanov.fiberwiseSplit f z) = z := by
  apply (Khovanov.circleDuality R _).injective; refine LinearMap.ext fun y ↦ ?_
  rw [adjoinCircleSndX_def, Khovanov.circleDuality_sumUnitSndX, ← adjoinCircleInlOne_def,
    Khovanov.circleDuality_fiberwiseSplit, fiberwiseMul_adjoinCircleInlOne D s R hf_old]

/-- Splitting `c₀` into `(c₀, c_last)` along `f` and projecting onto `π₁` gives `circleX R c₀ z`. -/
theorem adjoinCircleFstOne_fiberwiseSplit {f : D.adjoinCircle.ResolvedCircle s → D.ResolvedCircle s}
    {c₀ : D.ResolvedCircle s}
    (hf_old : ∀ c, f ((D.adjoinCircleResolvedCircleEquiv s).symm (.inl c)) = c)
    (hf_new : f (.inr D.adjoinCircleLastIndex) = c₀) (z) :
    D.adjoinCircleFstOne s R (Khovanov.fiberwiseSplit f z) = Khovanov.circleX R c₀ z := by
  apply (Khovanov.circleDuality R _).injective; refine LinearMap.ext fun y ↦ ?_
  rw [adjoinCircleFstOne_def, Khovanov.circleDuality_sumUnitFstOne, ← adjoinCircleInrX_def,
    Khovanov.circleDuality_fiberwiseSplit, fiberwiseMul_adjoinCircleInrX D s R hf_old hf_new,
    Khovanov.circleDuality_apply_eq_repr_mul, Khovanov.circleDuality_apply_eq_repr_mul,
    Khovanov.circleX_apply, Khovanov.circleX_apply]; congr 2; ring

end AdjoinCircleSplitting

section AdjoinCircleGrading

variable (s : Fin n → Bool) (R : Type u) [CommRing R]

/-- `adjoinCircleInlOne` has internal quantum degree `+1`. -/
theorem isHomogeneous_adjoinCircleInlOne :
    TauCeti.LinearMap.IsHomogeneous (D.adjoinCircleInlOne s R)
      (Khovanov.circleQuantumGrading R (D.ResolvedCircle s)).piece
      (Khovanov.circleQuantumGrading R (D.adjoinCircle.ResolvedCircle s)).piece 1 :=
  Khovanov.isHomogeneous_sumUnitInl_aux R (D.adjoinCircleResolvedCircleEquiv s) false _
    (Khovanov.sumUnitInlOne_circleBasis _)

/-- `adjoinCircleInrX` has internal quantum degree `-1`. -/
theorem isHomogeneous_adjoinCircleInrX :
    TauCeti.LinearMap.IsHomogeneous (D.adjoinCircleInrX s R)
      (Khovanov.circleQuantumGrading R (D.ResolvedCircle s)).piece
      (Khovanov.circleQuantumGrading R (D.adjoinCircle.ResolvedCircle s)).piece (-1) :=
  Khovanov.isHomogeneous_sumUnitInl_aux R (D.adjoinCircleResolvedCircleEquiv s) true _
    (Khovanov.sumUnitInrX_circleBasis _)

/-- `adjoinCircleFstOne` has internal quantum degree `-1`. -/
theorem isHomogeneous_adjoinCircleFstOne :
    TauCeti.LinearMap.IsHomogeneous (D.adjoinCircleFstOne s R)
      (Khovanov.circleQuantumGrading R (D.adjoinCircle.ResolvedCircle s)).piece
      (Khovanov.circleQuantumGrading R (D.ResolvedCircle s)).piece (-1) :=
  Khovanov.isHomogeneous_sumUnitProj_aux R (D.adjoinCircleResolvedCircleEquiv s) false _ fun l ↦ by
    rw [adjoinCircleFstOne_def, Khovanov.sumUnitFstOne_circleBasis]
    cases l ((D.adjoinCircleResolvedCircleEquiv s).symm (.inr ())) <;> rfl

/-- `adjoinCircleSndX` has internal quantum degree `+1`. -/
theorem isHomogeneous_adjoinCircleSndX :
    TauCeti.LinearMap.IsHomogeneous (D.adjoinCircleSndX s R)
      (Khovanov.circleQuantumGrading R (D.adjoinCircle.ResolvedCircle s)).piece
      (Khovanov.circleQuantumGrading R (D.ResolvedCircle s)).piece 1 :=
  Khovanov.isHomogeneous_sumUnitProj_aux R (D.adjoinCircleResolvedCircleEquiv s) true _ fun l ↦ by
    rw [adjoinCircleSndX_def, Khovanov.sumUnitSndX_circleBasis]

end AdjoinCircleGrading

section AdjoinCircleSaddles

variable {s t : Fin n → Bool} {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
  (R : Type u) [CommSemiring R]

private theorem proj_comm_of_inl_comm (f : Khovanov.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
    Khovanov.CircleTensor R (D.ResolvedCircle t))
    (F : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle t))
    (hi₁ : ∀ z, F (D.adjoinCircleInlOne s R z) = D.adjoinCircleInlOne t R (f z))
    (hi₂ : ∀ z, F (D.adjoinCircleInrX s R z) = D.adjoinCircleInrX t R (f z)) (w) :
    D.adjoinCircleFstOne t R (F w) = f (D.adjoinCircleFstOne s R w) ∧
      D.adjoinCircleSndX t R (F w) = f (D.adjoinCircleSndX s R w) := by
  constructor
  · conv_lhs => rw [← D.adjoinCircleInlOne_fstOne_add_inrX_sndX s R w]
    rw [map_add, hi₁, hi₂, map_add, adjoinCircleFstOne_adjoinCircleInlOne,
      adjoinCircleFstOne_adjoinCircleInrX, add_zero]
  · conv_lhs => rw [← D.adjoinCircleInlOne_fstOne_add_inrX_sndX s R w]
    rw [map_add, hi₁, hi₂, map_add, adjoinCircleSndX_adjoinCircleInlOne,
      adjoinCircleSndX_adjoinCircleInrX, zero_add]

private theorem split_comm_of_merge_proj
    {f : D.adjoinCircle.ResolvedCircle t → D.adjoinCircle.ResolvedCircle s}
    {g : D.ResolvedCircle t → D.ResolvedCircle s}
    (I_s : Khovanov.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s))
    (I_t : Khovanov.CircleTensor R (D.ResolvedCircle t) →ₗ[R]
      Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle t))
    (P_s : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (D.ResolvedCircle s))
    (P_t : Khovanov.CircleTensor R (D.adjoinCircle.ResolvedCircle t) →ₗ[R]
      Khovanov.CircleTensor R (D.ResolvedCircle t))
    (hdual_s : ∀ x y, Khovanov.circleDuality R _ (P_s x) y = Khovanov.circleDuality R _ x (I_s y))
    (hdual_t : ∀ x y, Khovanov.circleDuality R _ (P_t x) y = Khovanov.circleDuality R _ x (I_t y))
    (hm : ∀ w, P_s (fiberwiseMul f w) = fiberwiseMul g (P_t w)) (z) :
    Khovanov.fiberwiseSplit f (I_s z) = I_t (Khovanov.fiberwiseSplit g z) := by
  refine (Khovanov.circleDuality R _).injective (LinearMap.ext fun w ↦ ?_)
  rw [Khovanov.circleDuality_fiberwiseSplit, Khovanov.circleDuality_comm, ← hdual_s, hm w,
    Khovanov.circleDuality_comm, ← Khovanov.circleDuality_fiberwiseSplit,
    Khovanov.circleDuality_comm, hdual_t, Khovanov.circleDuality_comm]

/-- `resolutionMergeMap` commutes with `adjoinCircleInlOne`. -/
theorem resolutionMergeMap_adjoinCircleInlOne (hs : #(D.circlesAt s c) = 2)
    (hs' : #(D.adjoinCircle.circlesAt s c) = 2) (z) :
    D.adjoinCircle.resolutionMergeMap hst hc hs' R (D.adjoinCircleInlOne s R z) =
      D.adjoinCircleInlOne t R (D.resolutionMergeMap hst hc hs R z) := by
  have hsq : (D.adjoinCircleResolvedCircleEquiv t).symm ∘ Sum.map (D.saddleResolvedCircleMap hst
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) id =
      D.adjoinCircle.saddleResolvedCircleMap hst
        (D.adjoinCircle.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs') ∘
        (D.adjoinCircleResolvedCircleEquiv s).symm := by
    funext x; apply (D.adjoinCircleResolvedCircleEquiv t).injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    simpa using (D.adjoinCircleResolvedCircleEquiv_saddleResolvedCircleMap hst _ _
      ((D.adjoinCircleResolvedCircleEquiv s).symm x)).symm
  rw [resolutionMergeMap_def, resolutionMergeMap_def, adjoinCircleInlOne_def,
    adjoinCircleInlOne_def, Khovanov.sumUnitInlOne_eq_reindex_tmulEquiv,
    Khovanov.sumUnitInlOne_eq_reindex_tmulEquiv, ← reindex_fiberwiseMul _ _ hsq,
    fiberwiseMul_sum_map, fiberwiseMul_id, AlgHom.id_apply]

/-- `resolutionMergeMap` commutes with `adjoinCircleInrX`. -/
theorem resolutionMergeMap_adjoinCircleInrX (hs : #(D.circlesAt s c) = 2)
    (hs' : #(D.adjoinCircle.circlesAt s c) = 2) (z) :
    D.adjoinCircle.resolutionMergeMap hst hc hs' R (D.adjoinCircleInrX s R z) =
      D.adjoinCircleInrX t R (D.resolutionMergeMap hst hc hs R z) := by
  have hlast : D.adjoinCircle.saddleResolvedCircleMap hst
      (D.adjoinCircle.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs')
      (.inr D.adjoinCircleLastIndex) = .inr D.adjoinCircleLastIndex := by simp
  rw [← circleX_lastIndex_adjoinCircleInlOne, D.adjoinCircle.resolutionMergeMap_def hst hc hs' R,
    Khovanov.fiberwiseMul_circleX, hlast, ← D.adjoinCircle.resolutionMergeMap_def hst hc hs' R,
    D.resolutionMergeMap_adjoinCircleInlOne hst hc R hs hs', circleX_lastIndex_adjoinCircleInlOne]

/-- `adjoinCircleFstOne` commutes with `resolutionMergeMap`. -/
theorem adjoinCircleFstOne_resolutionMergeMap (hs : #(D.circlesAt s c) = 2)
    (hs' : #(D.adjoinCircle.circlesAt s c) = 2) (w) :
    D.adjoinCircleFstOne t R (D.adjoinCircle.resolutionMergeMap hst hc hs' R w) =
      D.resolutionMergeMap hst hc hs R (D.adjoinCircleFstOne s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionMergeMap hst hc hs R).toLinearMap
    (D.adjoinCircle.resolutionMergeMap hst hc hs' R).toLinearMap
    (D.resolutionMergeMap_adjoinCircleInlOne hst hc R hs hs')
    (D.resolutionMergeMap_adjoinCircleInrX hst hc R hs hs') w).1

/-- `adjoinCircleSndX` commutes with `resolutionMergeMap`. -/
theorem adjoinCircleSndX_resolutionMergeMap (hs : #(D.circlesAt s c) = 2)
    (hs' : #(D.adjoinCircle.circlesAt s c) = 2) (w) :
    D.adjoinCircleSndX t R (D.adjoinCircle.resolutionMergeMap hst hc hs' R w) =
      D.resolutionMergeMap hst hc hs R (D.adjoinCircleSndX s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionMergeMap hst hc hs R).toLinearMap
    (D.adjoinCircle.resolutionMergeMap hst hc hs' R).toLinearMap
    (D.resolutionMergeMap_adjoinCircleInlOne hst hc R hs hs')
    (D.resolutionMergeMap_adjoinCircleInrX hst hc R hs hs') w).2

/-- `resolutionSplitMap` commutes with `adjoinCircleInlOne`. -/
theorem resolutionSplitMap_adjoinCircleInlOne (ht : #(D.circlesAt t c) = 2)
    (ht' : #(D.adjoinCircle.circlesAt t c) = 2) (z) :
    D.adjoinCircle.resolutionSplitMap hst hc ht' R (D.adjoinCircleInlOne s R z) =
      D.adjoinCircleInlOne t R (D.resolutionSplitMap hst hc ht R z) := by
  simpa only [resolutionSplitMap_def] using D.split_comm_of_merge_proj R
    (D.adjoinCircleInlOne s R) (D.adjoinCircleInlOne t R)
    (D.adjoinCircleSndX s R) (D.adjoinCircleSndX t R)
    (Khovanov.circleDuality_sumUnitSndX _) (Khovanov.circleDuality_sumUnitSndX _)
    (fun w ↦ by simpa only [resolutionMergeMap_def] using
      D.adjoinCircleSndX_resolutionMergeMap (fun j hj ↦ (hst j hj).symm) hc.symm R ht ht' w) z

/-- `resolutionSplitMap` commutes with `adjoinCircleInrX`. -/
theorem resolutionSplitMap_adjoinCircleInrX (ht : #(D.circlesAt t c) = 2)
    (ht' : #(D.adjoinCircle.circlesAt t c) = 2) (z) :
    D.adjoinCircle.resolutionSplitMap hst hc ht' R (D.adjoinCircleInrX s R z) =
      D.adjoinCircleInrX t R (D.resolutionSplitMap hst hc ht R z) := by
  simpa only [resolutionSplitMap_def] using D.split_comm_of_merge_proj R
    (D.adjoinCircleInrX s R) (D.adjoinCircleInrX t R)
    (D.adjoinCircleFstOne s R) (D.adjoinCircleFstOne t R)
    (Khovanov.circleDuality_sumUnitFstOne _) (Khovanov.circleDuality_sumUnitFstOne _)
    (fun w ↦ by simpa only [resolutionMergeMap_def] using
      D.adjoinCircleFstOne_resolutionMergeMap (fun j hj ↦ (hst j hj).symm) hc.symm R ht ht' w) z

/-- `adjoinCircleFstOne` commutes with `resolutionSplitMap`. -/
theorem adjoinCircleFstOne_resolutionSplitMap (ht : #(D.circlesAt t c) = 2)
    (ht' : #(D.adjoinCircle.circlesAt t c) = 2) (w) :
    D.adjoinCircleFstOne t R (D.adjoinCircle.resolutionSplitMap hst hc ht' R w) =
      D.resolutionSplitMap hst hc ht R (D.adjoinCircleFstOne s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionSplitMap hst hc ht R)
    (D.adjoinCircle.resolutionSplitMap hst hc ht' R)
    (D.resolutionSplitMap_adjoinCircleInlOne hst hc R ht ht')
    (D.resolutionSplitMap_adjoinCircleInrX hst hc R ht ht') w).1

/-- `adjoinCircleSndX` commutes with `resolutionSplitMap`. -/
theorem adjoinCircleSndX_resolutionSplitMap (ht : #(D.circlesAt t c) = 2)
    (ht' : #(D.adjoinCircle.circlesAt t c) = 2) (w) :
    D.adjoinCircleSndX t R (D.adjoinCircle.resolutionSplitMap hst hc ht' R w) =
      D.resolutionSplitMap hst hc ht R (D.adjoinCircleSndX s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionSplitMap hst hc ht R)
    (D.adjoinCircle.resolutionSplitMap hst hc ht' R)
    (D.resolutionSplitMap_adjoinCircleInlOne hst hc R ht ht')
    (D.resolutionSplitMap_adjoinCircleInrX hst hc R ht ht') w).2

/-- `resolutionEdgeMap` commutes with `adjoinCircleInlOne`. -/
theorem resolutionEdgeMap_adjoinCircleInlOne
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (h' : #(D.adjoinCircle.circlesAt s c) = 2 ∨ #(D.adjoinCircle.circlesAt t c) = 2) (z) :
    D.adjoinCircle.resolutionEdgeMap hst hc h' R (D.adjoinCircleInlOne s R z) =
      D.adjoinCircleInlOne t R (D.resolutionEdgeMap hst hc h R z) := by
  by_cases hs : #(D.circlesAt s c) = 2
  · rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc h R hs,
      D.adjoinCircle.resolutionEdgeMap_eq_resolutionMergeMap hst hc h' R (by simpa using hs)]
    exact D.resolutionMergeMap_adjoinCircleInlOne hst hc R hs (by simpa using hs) z
  · have ht := h.resolve_left hs
    rw [D.resolutionEdgeMap_eq_resolutionSplitMap hst hc h R ht,
      D.adjoinCircle.resolutionEdgeMap_eq_resolutionSplitMap hst hc h' R (by simpa using ht)]
    exact D.resolutionSplitMap_adjoinCircleInlOne hst hc R ht (by simpa using ht) z

/-- `resolutionEdgeMap` commutes with `adjoinCircleInrX`. -/
theorem resolutionEdgeMap_adjoinCircleInrX
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (h' : #(D.adjoinCircle.circlesAt s c) = 2 ∨ #(D.adjoinCircle.circlesAt t c) = 2) (z) :
    D.adjoinCircle.resolutionEdgeMap hst hc h' R (D.adjoinCircleInrX s R z) =
      D.adjoinCircleInrX t R (D.resolutionEdgeMap hst hc h R z) := by
  by_cases hs : #(D.circlesAt s c) = 2
  · rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc h R hs,
      D.adjoinCircle.resolutionEdgeMap_eq_resolutionMergeMap hst hc h' R (by simpa using hs)]
    exact D.resolutionMergeMap_adjoinCircleInrX hst hc R hs (by simpa using hs) z
  · have ht := h.resolve_left hs
    rw [D.resolutionEdgeMap_eq_resolutionSplitMap hst hc h R ht,
      D.adjoinCircle.resolutionEdgeMap_eq_resolutionSplitMap hst hc h' R (by simpa using ht)]
    exact D.resolutionSplitMap_adjoinCircleInrX hst hc R ht (by simpa using ht) z

/-- `adjoinCircleFstOne` commutes with `resolutionEdgeMap`. -/
theorem adjoinCircleFstOne_resolutionEdgeMap
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (h' : #(D.adjoinCircle.circlesAt s c) = 2 ∨ #(D.adjoinCircle.circlesAt t c) = 2) (w) :
    D.adjoinCircleFstOne t R (D.adjoinCircle.resolutionEdgeMap hst hc h' R w) =
      D.resolutionEdgeMap hst hc h R (D.adjoinCircleFstOne s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionEdgeMap hst hc h R)
    (D.adjoinCircle.resolutionEdgeMap hst hc h' R)
    (D.resolutionEdgeMap_adjoinCircleInlOne hst hc R h h')
    (D.resolutionEdgeMap_adjoinCircleInrX hst hc R h h') w).1

/-- `adjoinCircleSndX` commutes with `resolutionEdgeMap`. -/
theorem adjoinCircleSndX_resolutionEdgeMap
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (h' : #(D.adjoinCircle.circlesAt s c) = 2 ∨ #(D.adjoinCircle.circlesAt t c) = 2) (w) :
    D.adjoinCircleSndX t R (D.adjoinCircle.resolutionEdgeMap hst hc h' R w) =
      D.resolutionEdgeMap hst hc h R (D.adjoinCircleSndX s R w) :=
  (D.proj_comm_of_inl_comm R (D.resolutionEdgeMap hst hc h R)
    (D.adjoinCircle.resolutionEdgeMap hst hc h' R)
    (D.resolutionEdgeMap_adjoinCircleInlOne hst hc R h h')
    (D.resolutionEdgeMap_adjoinCircleInrX hst hc R h h') w).2

end AdjoinCircleSaddles

/-- Non-vacuity and non-tautology witnesses on one-crossing diagrams: `kink.adjoinCircle` is planar,
while there exists `D : PDCode 1` such that `D.adjoinCircle` is not planar; moreover over `ℤ`,
`adjoinCircleTensorEquivProd` splits a nontrivial circle tensor into nontrivial factors. -/
theorem exists_adjoinCircle_isPlanar_and_not_isPlanar :
    Nontrivial (Khovanov.CircleTensor ℤ (kink.adjoinCircle.ResolvedCircle (fun _ ↦ false))) ∧
      (∃ D : PDCode 1, D.adjoinCircle.IsPlanar) ∧
      (∃ D : PDCode 1, ¬ D.adjoinCircle.IsPlanar) := by
  refine ⟨inferInstance, ⟨kink, (isPlanar_adjoinCircle kink).mpr isPlanar_kink⟩, ?_⟩
  obtain ⟨D, hD⟩ := exists_not_isPlanar
  exact ⟨D, mt (isPlanar_adjoinCircle D).mp hD⟩

end PDCode

end TauCeti
