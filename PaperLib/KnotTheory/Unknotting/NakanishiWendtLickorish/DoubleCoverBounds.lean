module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.KnotTheory.Markov.TristramLevine
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.BraidWord.Equivalence
import TauCeti.KnotTheory.BraidWord.FreeCancellation.SeifertMatrix
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.BraidRelation
import TauCeti.KnotTheory.Markov.Conway
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.SeifertMatrix.FittingIdeal
import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway
import TauCeti.RingTheory.FittingIdeal.Determinant
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Crossing-Change Unknotting Graph and Nakanishi Index

Algebraic foundations for unknotting-number bounds on closed braids (`BraidKnotQuotient`) under
standard Lean axioms: `crossingGraph`, `braidUnknottingNumber`, `braidUnknottingNumber_trefoil`,
`moduleMinGen`, `SeifertAlexanderModule`, `alexanderFittingIdeal`, `nakanishiIndex`,
`braidWord_seifertMatrix_flipSign`, `moduleMinGen_coker_le_add_one_of_sub_eq_smul_vecMulVec`, and
`IsCrossingMove.nakanishiIndex_le_add_one`.
-/

public section

open scoped Matrix Polynomial
open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory

namespace KnotTheory.Unknotting

/-! ### Section 1: Braid-Knot Quotient, Crossing Graph, and Unknotting Number -/

section CrossingUnknotting

open BraidGroup

/-- Setoid of Markov equivalence on `MarkovBraid`. -/
@[expose] def braidKnotSetoid : Setoid MarkovBraid := ⟨MarkovEquiv, MarkovEquiv.equivalence⟩

/-- Closed braids up to Markov equivalence (`MarkovBraid` modulo `TauCeti.MarkovEquiv`). -/
abbrev BraidKnotQuotient : Type := Quotient braidKnotSetoid

/-- Canonical projection from `MarkovBraid` to `BraidKnotQuotient`. -/
@[expose] def toBraidKnot (β : MarkovBraid) : BraidKnotQuotient := Quotient.mk braidKnotSetoid β

/-- Equality in `BraidKnotQuotient` iff Markov-equivalent. -/
@[simp] theorem toBraidKnot_eq_iff {β γ : MarkovBraid} :
    toBraidKnot β = toBraidKnot γ ↔ MarkovEquiv β γ := Quotient.eq'

/-- Surjectivity of `toBraidKnot`. -/
theorem toBraidKnot_surjective : Function.Surjective toBraidKnot := Quotient.mk_surjective

/-- The unknot class in `BraidKnotQuotient`. -/
def unknotBraid : BraidKnotQuotient := toBraidKnot ⟨0, 1⟩

/-- Defining equation for `unknotBraid`. -/
theorem unknotBraid_def : unknotBraid = toBraidKnot ⟨0, 1⟩ := by rw [unknotBraid]

/-- Number of closure components descended to `BraidKnotQuotient`. -/
noncomputable def braidComponentCount : BraidKnotQuotient → ℕ :=
  Quotient.lift MarkovBraid.componentCount fun _ _ h ↦ MarkovEquiv.componentCount_eq h

/-- Evaluating `braidComponentCount` on a Markov-braid representative. -/
@[simp, grind =] theorem braidComponentCount_toBraidKnot (β : MarkovBraid) :
    braidComponentCount (toBraidKnot β) = β.componentCount := by rw [braidComponentCount]; rfl

/-- The unknot has `1` component. -/
@[simp, grind =] theorem braidComponentCount_unknot : braidComponentCount unknotBraid = 1 := by
  simp [unknotBraid_def]

/-- A Markov class in `BraidKnotQuotient` presents a knot iff it has `1` component. -/
def IsBraidKnot (K : BraidKnotQuotient) : Prop := braidComponentCount K = 1

/-- Characterization of `IsBraidKnot`. -/
@[simp] theorem isBraidKnot_iff (K : BraidKnotQuotient) :
    IsBraidKnot K ↔ braidComponentCount K = 1 := by rw [IsBraidKnot]

/-- The unknot presents a knot. -/
theorem isBraidKnot_unknot : IsBraidKnot unknotBraid :=
  (isBraidKnot_iff _).mpr braidComponentCount_unknot

/-- Mirror involution on `BraidGroup n`, inverting every generator `σ_i ↦ σ_i⁻¹`. -/
def braidGroupMirror {n : ℕ} : BraidGroup n →* BraidGroup n :=
  BraidGroup.lift (fun i ↦ (sigma i)⁻¹)
    (fun h ↦ by
      simpa only [_root_.mul_inv_rev] using congrArg Inv.inv (sigma_mul_sigma_comm h.symm))
    (fun h ↦ by simpa only [_root_.mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_braid h))

/-- Mirror on `sigma i`. -/
@[simp] theorem braidGroupMirror_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidGroupMirror (sigma i) = (sigma i)⁻¹ := by rw [braidGroupMirror]; exact lift_sigma _ _ _ i

/-- `braidGroupMirror` is involutive. -/
@[simp] theorem braidGroupMirror_mirror {n : ℕ} (b : BraidGroup n) :
    braidGroupMirror (braidGroupMirror b) = b :=
  DFunLike.congr_fun (BraidGroup.hom_ext fun i ↦ by simp :
    braidGroupMirror.comp (braidGroupMirror (n := n)) = MonoidHom.id _) b

private theorem braidGroupMirror_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidGroupMirror (strandIncl b) = strandIncl (braidGroupMirror b) :=
  DFunLike.congr_fun (BraidGroup.hom_ext fun i ↦ by simp [strandIncl_sigma] :
    (braidGroupMirror (n := n + 2)).comp strandIncl =
      strandIncl.comp (braidGroupMirror (n := n + 1))) b

private theorem braidGroupMirror_sigma_zpow {n : ℕ} (j : Fin (n - 1)) (k : ℤ) :
    braidGroupMirror (sigma (n := n) j ^ k) = sigma j ^ (-k) := by
  rw [map_zpow, braidGroupMirror_sigma, _root_.inv_zpow', _root_.zpow_neg]

/-- Mirror reflection on `MarkovBraid`. -/
def markovBraidMirror (β : MarkovBraid) : MarkovBraid := ⟨β.predStrands, braidGroupMirror β.braid⟩

/-- Defining equation for `markovBraidMirror`. -/
theorem markovBraidMirror_def (β : MarkovBraid) :
    markovBraidMirror β = ⟨β.predStrands, braidGroupMirror β.braid⟩ := by rw [markovBraidMirror]

/-- `markovBraidMirror` is involutive. -/
@[simp] theorem markovBraidMirror_mirror (β : MarkovBraid) :
    markovBraidMirror (markovBraidMirror β) = β := by
      rcases β with ⟨n, b⟩; simp [markovBraidMirror_def]

private theorem markovEquiv_mirror {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovEquiv (markovBraidMirror β) (markovBraidMirror γ) := by
  refine MarkovEquiv.induction
    (motive := fun α δ ↦ MarkovEquiv (markovBraidMirror α) (markovBraidMirror δ))
    (fun hm ↦ ?_) (fun _ ↦ MarkovEquiv.refl _) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h
  cases hm with
  | conj b c => simpa [markovBraidMirror_def, map_mul, map_inv] using
      (IsMarkovMove.conj (braidGroupMirror b) (braidGroupMirror c)).markovEquiv
  | stabilize b => simpa [markovBraidMirror_def, map_mul, braidGroupMirror_strandIncl] using
      (IsMarkovMove.stabilizeInv (braidGroupMirror b)).markovEquiv
  | stabilizeInv b =>
    simpa [markovBraidMirror_def, map_mul, map_inv, braidGroupMirror_strandIncl] using
      (IsMarkovMove.stabilize (braidGroupMirror b)).markovEquiv

/-- Mirror reflection descended to `BraidKnotQuotient`. -/
def braidMirror : BraidKnotQuotient → BraidKnotQuotient :=
  Quotient.lift (fun β ↦ toBraidKnot (markovBraidMirror β)) fun _ _ h ↦
    toBraidKnot_eq_iff.mpr (markovEquiv_mirror h)

/-- Evaluating `braidMirror` on a representative braid. -/
@[simp, grind =] theorem braidMirror_toBraidKnot (β : MarkovBraid) :
    braidMirror (toBraidKnot β) = toBraidKnot (markovBraidMirror β) := by rw [braidMirror]; rfl

/-- `braidMirror` is involutive. -/
@[simp] theorem braidMirror_mirror (K : BraidKnotQuotient) : braidMirror (braidMirror K) = K :=
  Quotient.inductionOn K fun β ↦ by
    change braidMirror (braidMirror (toBraidKnot β)) = toBraidKnot β
    rw [braidMirror_toBraidKnot, braidMirror_toBraidKnot, markovBraidMirror_mirror]

/-- The unknot equals its own mirror. -/
@[simp] theorem braidMirror_unknot : braidMirror unknotBraid = unknotBraid := by
  simp [unknotBraid_def, markovBraidMirror_def]

/-- Two Markov braids differ by a single **crossing step** when they share the same strand count
and differ inside a braid product by inverting one Artin generator `σ_i^ε ↔ σ_i^{-ε}`. -/
def IsCrossingStep (β γ : MarkovBraid) : Prop :=
  ∃ (n : ℕ) (b c : BraidGroup (n + 1)) (i : Fin n) (ε : ℤˣ),
    β = ⟨n, b * sigma (n := n + 1) i ^ (ε : ℤ) * c⟩ ∧
      γ = ⟨n, b * sigma (n := n + 1) i ^ (-(ε : ℤ)) * c⟩

/-- Characterization of `IsCrossingStep`. -/
theorem isCrossingStep_iff {β γ : MarkovBraid} : IsCrossingStep β γ ↔
    ∃ (n : ℕ) (b c : BraidGroup (n + 1)) (i : Fin n) (ε : ℤˣ),
      β = ⟨n, b * sigma (n := n + 1) i ^ (ε : ℤ) * c⟩ ∧
        γ = ⟨n, b * sigma (n := n + 1) i ^ (-(ε : ℤ)) * c⟩ := by rw [IsCrossingStep]

/-- `IsCrossingStep` is symmetric. -/
theorem IsCrossingStep.symm {β γ : MarkovBraid} (h : IsCrossingStep β γ) : IsCrossingStep γ β :=
  let ⟨n, b, c, i, ε, hβ, hγ⟩ := h; ⟨n, b, c, i, -ε, by simpa using hγ, by simpa using hβ⟩

private theorem permHom_sigma_zpow_unit {n : ℕ} (j : Fin n) (ε : ℤˣ) :
    permHom (n + 1) (sigma (n := n + 1) j ^ (ε : ℤ)) = transposition (n := n + 1) j := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv, permHom_sigma,
      inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) j)]

/-- A crossing step preserves the number of closure components. -/
theorem IsCrossingStep.componentCount_eq {β γ : MarkovBraid} (h : IsCrossingStep β γ) :
    β.componentCount = γ.componentCount := by
  obtain ⟨n, b, c, i, ε, rfl, rfl⟩ := h
  simp only [MarkovBraid.componentCount, map_mul]
  have hneg : permHom (n + 1) (sigma (n := n + 1) i ^ (-(ε : ℤ))) =
      transposition (n := n + 1) i := by
    simpa only [Units.val_neg] using permHom_sigma_zpow_unit (n := n) i (-ε)
  rw [permHom_sigma_zpow_unit (n := n), hneg]

/-- Mirror reflection preserves `IsCrossingStep`. -/
theorem IsCrossingStep.mirror {β γ : MarkovBraid} (h : IsCrossingStep β γ) :
    IsCrossingStep (markovBraidMirror β) (markovBraidMirror γ) := by
  obtain ⟨n, b, c, i, ε, rfl, rfl⟩ := h
  exact ⟨n, braidGroupMirror b, braidGroupMirror c, i, -ε,
    by simp [markovBraidMirror_def, map_mul, braidGroupMirror_sigma_zpow],
    by simp [markovBraidMirror_def, map_mul, braidGroupMirror_sigma_zpow]⟩

/-- Positive witness for `IsCrossingStep`: changing `σ₀` to `σ₀⁻¹` on two strands. -/
theorem isCrossingStep_twoStrand_one_neg_one :
    IsCrossingStep ⟨1, sigma (n := 2) 0⟩ ⟨1, (sigma (n := 2) 0)⁻¹⟩ :=
      ⟨1, 1, 1, 0, 1, by simp, by simp⟩

/-- Negative witness for `IsCrossingStep`: unequal component counts preclude a step. -/
theorem not_isCrossingStep_of_componentCount_ne {β γ : MarkovBraid}
    (h : β.componentCount ≠ γ.componentCount) : ¬ IsCrossingStep β γ :=
  fun hs ↦ h hs.componentCount_eq

/-- Two Markov equivalence classes differ by a **crossing move** when they have Markov-braid
representatives related by a single `IsCrossingStep`. -/
def IsCrossingMove (K L : BraidKnotQuotient) : Prop :=
  ∃ β γ : MarkovBraid, IsCrossingStep β γ ∧ toBraidKnot β = K ∧ toBraidKnot γ = L

/-- Characterization of `IsCrossingMove`. -/
theorem isCrossingMove_iff {K L : BraidKnotQuotient} : IsCrossingMove K L ↔
    ∃ β γ : MarkovBraid, IsCrossingStep β γ ∧ toBraidKnot β = K ∧ toBraidKnot γ = L := by
  rw [IsCrossingMove]

/-- A crossing step between Markov braids induces a crossing move on `BraidKnotQuotient`. -/
theorem isCrossingMove_of_isCrossingStep {β γ : MarkovBraid} (h : IsCrossingStep β γ) :
    IsCrossingMove (toBraidKnot β) (toBraidKnot γ) := ⟨β, γ, h, rfl, rfl⟩

/-- `IsCrossingMove` is symmetric. -/
theorem IsCrossingMove.symm {K L : BraidKnotQuotient} (h : IsCrossingMove K L) :
    IsCrossingMove L K := let ⟨β, γ, hstep, hK, hL⟩ := h; ⟨γ, β, hstep.symm, hL, hK⟩

/-- A crossing move preserves the number of closure components. -/
theorem IsCrossingMove.componentCount_eq {K L : BraidKnotQuotient} (h : IsCrossingMove K L) :
    braidComponentCount K = braidComponentCount L :=
  let ⟨_, _, hstep, hK, hL⟩ := h; hK ▸ hL ▸ by simpa using hstep.componentCount_eq

/-- Mirror reflection preserves `IsCrossingMove`. -/
theorem IsCrossingMove.mirror {K L : BraidKnotQuotient} (h : IsCrossingMove K L) :
    IsCrossingMove (braidMirror K) (braidMirror L) :=
  let ⟨β, γ, hstep, hK, hL⟩ := h
  ⟨markovBraidMirror β, markovBraidMirror γ, hstep.mirror, hK ▸ rfl, hL ▸ rfl⟩

/-- Positive witness for `IsCrossingMove`: the right-handed trefoil unknots in one move. -/
theorem isCrossingMove_trefoil_unknot :
    IsCrossingMove (toBraidKnot ⟨1, sigma (n := 2) 0 ^ 3⟩) unknotBraid :=
  ⟨⟨1, sigma (n := 2) 0 ^ 3⟩, ⟨1, sigma (n := 2) 0⟩,
    ⟨1, sigma (n := 2) 0, sigma (n := 2) 0, 0, 1, by simp [pow_three, mul_assoc], by simp⟩,
    rfl, by rw [unknotBraid_def, toBraidKnot_eq_iff]; exact markovEquiv_sigma_last_one_one⟩

/-- Negative witness for `IsCrossingMove`: unequal component counts preclude a move. -/
theorem not_isCrossingMove_of_componentCount_ne {K L : BraidKnotQuotient}
    (h : braidComponentCount K ≠ braidComponentCount L) : ¬ IsCrossingMove K L :=
  fun hm ↦ h hm.componentCount_eq

/-- The unknot and the two-component unlink do not differ by a crossing move. -/
theorem not_isCrossingMove_unknot_two_unlink :
    ¬ IsCrossingMove unknotBraid (toBraidKnot ⟨1, 1⟩) :=
      not_isCrossingMove_of_componentCount_ne (by simp)

/-- The **crossing-change graph** on `BraidKnotQuotient`: distinct Markov classes joined by a
single crossing move. -/
def crossingGraph : SimpleGraph BraidKnotQuotient where
  Adj K L := K ≠ L ∧ IsCrossingMove K L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `crossingGraph` iff distinct and related by a crossing move. -/
@[simp] theorem crossingGraph_adj {K L : BraidKnotQuotient} :
    crossingGraph.Adj K L ↔ K ≠ L ∧ IsCrossingMove K L := Iff.rfl

/-- Mirror reflection is a graph automorphism of `crossingGraph`. -/
def crossingGraphMirrorIso : crossingGraph ≃g crossingGraph where
  toFun := braidMirror
  invFun := braidMirror
  left_inv := braidMirror_mirror
  right_inv := braidMirror_mirror
  map_rel_iff' {K L} :=
    ⟨fun h ↦ ⟨fun hKL ↦ h.1 (congrArg braidMirror hKL), by simpa using h.2.mirror⟩,
      fun h ↦ ⟨fun hKL ↦ h.1 (by simpa using congrArg braidMirror hKL), h.2.mirror⟩⟩

/-- Evaluating `crossingGraphMirrorIso` gives `braidMirror`. -/
@[simp, grind =] theorem crossingGraphMirrorIso_apply (K : BraidKnotQuotient) :
    crossingGraphMirrorIso K = braidMirror K := by rw [crossingGraphMirrorIso]; rfl

/-- Mirror reflection preserves extended distance in `crossingGraph`. -/
@[simp] theorem edist_crossingGraph_mirror (K L : BraidKnotQuotient) :
    crossingGraph.edist (braidMirror K) (braidMirror L) = crossingGraph.edist K L :=
  crossingGraphMirrorIso.edist_eq K L

/-- Classes related by a single crossing move are at distance at most `1` in `crossingGraph`. -/
theorem edist_crossingGraph_le_one_of_isCrossingMove {K L : BraidKnotQuotient}
    (h : IsCrossingMove K L) : crossingGraph.edist K L ≤ 1 :=
  SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
    ((Classical.em (K = L)).elim Or.inr fun hKL ↦ Or.inl ⟨hKL, h⟩)

/-- Classes related by a single crossing move are reachable in `crossingGraph`. -/
theorem reachable_crossingGraph_of_isCrossingMove {K L : BraidKnotQuotient}
    (h : IsCrossingMove K L) : crossingGraph.Reachable K L :=
  SimpleGraph.reachable_of_edist_ne_top
    ((edist_crossingGraph_le_one_of_isCrossingMove h).trans_lt (by decide)).ne

/-- The **braid unknotting number** $u(K) \in \mathbb{N}_\infty$: extended distance from `K`
to `unknotBraid` in `crossingGraph`. -/
noncomputable def braidUnknottingNumber (K : BraidKnotQuotient) : ℕ∞ :=
  crossingGraph.edist K unknotBraid

/-- Defining equation for `braidUnknottingNumber`. -/
theorem braidUnknottingNumber_def (K : BraidKnotQuotient) :
    braidUnknottingNumber K = crossingGraph.edist K unknotBraid := by rw [braidUnknottingNumber]

/-- A Markov class has braid unknotting number `0` iff it equals the unknot. -/
@[simp] theorem braidUnknottingNumber_eq_zero_iff {K : BraidKnotQuotient} :
    braidUnknottingNumber K = 0 ↔ K = unknotBraid :=
  braidUnknottingNumber_def K ▸ SimpleGraph.edist_eq_zero_iff

/-- The unknot has braid unknotting number `0`. -/
@[simp] theorem braidUnknottingNumber_unknot : braidUnknottingNumber unknotBraid = 0 :=
  braidUnknottingNumber_eq_zero_iff.mpr rfl

/-- Mirror reflection preserves the braid unknotting number. -/
@[simp] theorem braidUnknottingNumber_mirror (K : BraidKnotQuotient) :
    braidUnknottingNumber (braidMirror K) = braidUnknottingNumber K := by
  rw [braidUnknottingNumber_def, ← braidMirror_unknot, edist_crossingGraph_mirror,
    braidUnknottingNumber_def]

/-- A single crossing move changes `braidUnknottingNumber` by at most `1`. -/
theorem IsCrossingMove.braidUnknottingNumber_le {K L : BraidKnotQuotient}
    (h : IsCrossingMove K L) : braidUnknottingNumber K ≤ braidUnknottingNumber L + 1 :=
  SimpleGraph.edist_triangle.trans <|
    (add_le_add (edist_crossingGraph_le_one_of_isCrossingMove h) le_rfl).trans_eq (add_comm _ _)

private theorem componentCount_eq_of_crossingReachable {K L : BraidKnotQuotient}
    (h : crossingGraph.Reachable K L) : braidComponentCount K = braidComponentCount L := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with | refl => rfl | tail _ hadj ih => exact ih.trans hadj.2.componentCount_eq

/-- Any Markov class with finite braid unknotting number is a knot. -/
theorem isKnot_of_braidUnknottingNumber_ne_top {K : BraidKnotQuotient}
    (h : braidUnknottingNumber K ≠ ⊤) : IsBraidKnot K := by
  rw [isBraidKnot_iff,
    componentCount_eq_of_crossingReachable (SimpleGraph.reachable_of_edist_ne_top h),
    braidComponentCount_unknot]

/-- The right-handed trefoil has braid unknotting number `1`. -/
theorem braidUnknottingNumber_trefoil :
    braidUnknottingNumber (toBraidKnot ⟨1, sigma (n := 2) 0 ^ 3⟩) = 1 := by
  have hle : braidUnknottingNumber (toBraidKnot ⟨1, sigma (n := 2) 0 ^ 3⟩) ≤ 1 := by
    simpa only [braidUnknottingNumber_unknot, zero_add] using
      isCrossingMove_trefoil_unknot.braidUnknottingNumber_le
  have hne : toBraidKnot ⟨1, sigma (n := 2) 0 ^ 3⟩ ≠ unknotBraid := fun h ↦ by
    rw [unknotBraid_def, toBraidKnot_eq_iff] at h
    have hcon := MarkovEquiv.conwayPolynomial_eq h
    rw [MarkovBraid.conwayPolynomial_sigma_pow_three, MarkovBraid.conwayPolynomial_one] at hcon
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hcon
    norm_num at hc
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne))

end CrossingUnknotting

/-! ### Section 2: Nakanishi Index and the Alexander-Module Bound -/

section NakanishiIndex

/-- Minimum number of generators of an `R`-module `M` (meaningful for finitely generated `M`). -/
noncomputable def moduleMinGen (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : ℕ :=
  sInf {k : ℕ | ∃ s : Fin k → M, Submodule.span R (Set.range s) = ⊤}

/-- An explicit `k`-element spanning family bounds `moduleMinGen R M ≤ k`. -/
theorem moduleMinGen_le_of_span_eq_top {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {k : ℕ} (s : Fin k → M) (hs : Submodule.span R (Set.range s) = ⊤) :
    moduleMinGen R M ≤ k := by rw [moduleMinGen]; exact Nat.sInf_le ⟨s, hs⟩

/-- A finitely generated module admits a spanning family of cardinality `moduleMinGen R M`. -/
theorem exists_span_eq_top_of_moduleMinGen (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] :
    ∃ s : Fin (moduleMinGen R M) → M, Submodule.span R (Set.range s) = ⊤ :=
  let ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  Nat.sInf_mem (s := {k : ℕ | ∃ s : Fin k → M, Submodule.span R (Set.range s) = ⊤}) ⟨n, s, hs⟩

/-- A finitely generated module has `moduleMinGen R M = 0` iff it is a subsingleton. -/
@[simp] theorem moduleMinGen_eq_zero_iff (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] : moduleMinGen R M = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦
    Nat.eq_zero_of_le_zero (moduleMinGen_le_of_span_eq_top ![] (Subsingleton.elim _ _))⟩
  obtain ⟨s, hs⟩ := exists_span_eq_top_of_moduleMinGen R M
  have hs' : Submodule.span R (Set.range (s ∘ finCongr h.symm)) = ⊤ := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hs]
  exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top
    (by simpa only [Set.range_eq_empty, Submodule.span_empty] using hs'))

/-- `R`-linearly isomorphic modules have the same `moduleMinGen`. -/
theorem moduleMinGen_congr {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    moduleMinGen R M = moduleMinGen R N := by
  have hset : {k : ℕ | ∃ s : Fin k → M, Submodule.span R (Set.range s) = ⊤} =
      {k : ℕ | ∃ s : Fin k → N, Submodule.span R (Set.range s) = ⊤} := Set.ext fun k ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨e ∘ s, by
      rw [Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hs,
        Submodule.map_top, LinearEquiv.range]⟩,
    fun ⟨s, hs⟩ ↦ ⟨e.symm ∘ s, by
      rw [Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hs,
        Submodule.map_top, LinearEquiv.range]⟩⟩
  rw [moduleMinGen, moduleMinGen, hset]

/-- A surjective `R`-linear map cannot increase `moduleMinGen`. -/
theorem moduleMinGen_le_of_surjective {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Module.Finite R M]
    {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    moduleMinGen R N ≤ moduleMinGen R M := by
  obtain ⟨s, hs⟩ := exists_span_eq_top_of_moduleMinGen R M
  refine moduleMinGen_le_of_span_eq_top (f ∘ s) ?_
  rw [Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- Quotienting by a cyclic submodule decreases `moduleMinGen` by at most `1`. -/
theorem moduleMinGen_le_add_one_of_quotient_cyclic {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : M) :
    moduleMinGen R M ≤ moduleMinGen R (M ⧸ Submodule.span R {x}) + 1 := by
  let S : Submodule R M := Submodule.span R {x}
  let _ : Module.Finite R (M ⧸ S) := Module.Finite.quotient R S
  obtain ⟨t, ht⟩ := exists_span_eq_top_of_moduleMinGen R (M ⧸ S)
  let k := moduleMinGen R (M ⧸ S)
  choose s' hs' using fun i : Fin k ↦ Submodule.Quotient.mk_surjective S (t i)
  refine moduleMinGen_le_of_span_eq_top (Fin.snoc s' x) (eq_top_iff.mpr fun m _ ↦ ?_)
  obtain ⟨c, hc⟩ := (span_range_eq_top_iff_surjective_fintypeLinearCombination (R := R)
    (v := t)).mp ht (S.mkQ m)
  have hdiff : m - ∑ i : Fin k, c i • s' i ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change S.mkQ (m - ∑ i : Fin k, c i • s' i) = 0
    rw [map_sub, map_sum]; simp only [map_smul, Submodule.mkQ_apply, hs']
    change S.mkQ m - ∑ i : Fin k, c i • t i = 0
    rw [← Fintype.linearCombination_apply, hc, sub_self]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hdiff
  rw [show m = (∑ i : Fin k, c i • s' i) + r • x by rw [hr]; abel]
  exact add_mem (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, Fin.snoc_last _ _⟩))

private theorem fittingIdeal_eq_top_of_moduleMinGen_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] {k : ℕ} (hk : moduleMinGen R M ≤ k) :
    TauCeti.fittingIdeal R M k = ⊤ := by
  nontriviality R
  obtain ⟨s, hs⟩ := exists_span_eq_top_of_moduleMinGen R M
  refine TauCeti.fittingIdeal_eq_top_of_surjective
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination (R := R) (v := s)).mp hs) ?_
  simpa [Module.finrank_fintype_fun_eq_card] using hk

/-- The **Seifert Alexander module** of a square matrix `V` over `R`: the finitely presented
`R[T;T⁻¹]`-module `(ι → R[T;T⁻¹]) ⧸ range(T • V - Vᵀ)`. -/
abbrev SeifertAlexanderModule {R ι : Type*} [CommRing R] [Fintype ι] (V : Matrix ι ι R) :
    Type _ :=
  (ι → R[T;T⁻¹]) ⧸ LinearMap.range (alexanderMatrix V).mulVecLin

/-- The `k`-th **Alexander Fitting ideal** `E_k(V)` of a square matrix `V` over `R`. -/
noncomputable def alexanderFittingIdeal {R ι : Type*} [CommRing R] [Fintype ι]
    (V : Matrix ι ι R) (k : ℕ) : Ideal R[T;T⁻¹] :=
  TauCeti.fittingIdeal R[T;T⁻¹] (SeifertAlexanderModule V) k

private theorem minorsIdeal_range_mulVec_eq_span_det_submatrix {S ι : Type*} [CommRing S]
    [Fintype ι] (A : Matrix ι ι S) (p : ℕ) :
    (LinearMap.range A.mulVecLin).minorsIdeal p = Ideal.span
      (Set.range fun rc : (Fin p → ι) × (Fin p → ι) ↦ (A.submatrix rc.1 rc.2).det) := by
  classical
  apply le_antisymm
  · rw [Submodule.minorsIdeal_le_iff]
    intro f v hv
    have hrange : LinearMap.range A.mulVecLin =
        Submodule.span S (Set.range fun j : ι ↦ A *ᵥ Pi.single j 1) := by
      refine le_antisymm ?_
        (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, rfl⟩))
      rintro _ ⟨u, rfl⟩
      have hu : u = ∑ j : ι, u j • Pi.single j (1 : S) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [show A.mulVecLin u = ∑ j : ι, u j • (A *ᵥ Pi.single j 1) by
        conv_lhs => rw [hu, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine TauCeti.det_mem_of_mem_span f (fun i ↦ hrange ▸ hv i) fun w hw ↦ ?_
    choose c hc using hw
    rw [show (Matrix.of fun i j ↦ f j (w i)).det =
        (Matrix.of fun j i ↦ (Module.Dual.eval S (ι → S) (w i)) (f j)).det by
      rw [← Matrix.det_transpose]; rfl]
    have hspanDual : ∀ g : Module.Dual S (ι → S), g ∈ Submodule.span S
        (Set.range (fun r : ι ↦ LinearMap.proj r : ι → Module.Dual S (ι → S))) := fun g ↦ by
      have hg : g = ∑ r : ι, g (Pi.single r 1) • LinearMap.proj r := by
        refine LinearMap.ext fun w₀ ↦ ?_
        have hw₀ : w₀ = ∑ r : ι, w₀ r • Pi.single r (1 : S) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        calc g w₀ = g (∑ r : ι, w₀ r • Pi.single r 1) := congrArg g hw₀
          _ = ∑ r : ι, w₀ r * g (Pi.single r 1) := by simp [map_sum, map_smul, smul_eq_mul]
          _ = (∑ r : ι, g (Pi.single r 1) • LinearMap.proj r) w₀ := by
              simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rw [hg]; exact sum_mem fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    refine TauCeti.det_mem_of_mem_span (fun i ↦ Module.Dual.eval S (ι → S) (w i))
      (fun j ↦ hspanDual (f j)) fun g hg ↦ ?_
    choose r hr using hg
    have hmat : (Matrix.of fun j i ↦ (Module.Dual.eval S (ι → S) (w i)) (g j)) = A.submatrix r c :=
      Matrix.ext fun j i ↦ by
        rw [Matrix.of_apply, Module.Dual.eval_apply, ← hr j, ← hc i]; dsimp only
        rw [LinearMap.proj_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          Matrix.submatrix_apply]
    rw [hmat]; exact Ideal.subset_span ⟨(r, c), rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨⟨r, c⟩, rfl⟩
    have hmat : (A.submatrix r c).det = (Matrix.of fun i j ↦
        (LinearMap.proj (r j) : Module.Dual S (ι → S)) (A *ᵥ Pi.single (c i) 1)).det := by
      rw [← Matrix.det_transpose]; congr 1; ext i j; simp [Matrix.submatrix_apply]
    change (A.submatrix r c).det ∈ (LinearMap.range A.mulVecLin).minorsIdeal p
    rw [hmat]; exact Submodule.det_mem_minorsIdeal _ fun i ↦ ⟨Pi.single (c i) 1, rfl⟩

/-- Determinantal characterization of `alexanderFittingIdeal`. -/
theorem alexanderFittingIdeal_eq_span_det_submatrix {R ι : Type*} [CommRing R] [Fintype ι]
    (V : Matrix ι ι R) (k : ℕ) :
    alexanderFittingIdeal V k = Ideal.span
      (Set.range fun rc : (Fin (Fintype.card ι - k) → ι) × (Fin (Fintype.card ι - k) → ι) ↦
        ((alexanderMatrix V).submatrix rc.1 rc.2).det) := by
  classical
  nontriviality R[T;T⁻¹]
  rw [alexanderFittingIdeal, TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _),
    Submodule.ker_mkQ, Module.finrank_fintype_fun_eq_card,
    minorsIdeal_range_mulVec_eq_span_det_submatrix]

private noncomputable def cokerFromBlocksOneEquiv {S ι : Type*} [CommRing S] [Fintype ι]
    (A : Matrix ι ι S) : ((ι ⊕ Fin 2 → S) ⧸
      LinearMap.range (fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) S)).mulVecLin) ≃ₗ[S]
      ((ι → S) ⧸ LinearMap.range A.mulVecLin) := by
  let K := LinearMap.range (fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) S)).mulVecLin
  let L := LinearMap.range A.mulVecLin
  let fwd : (ι ⊕ Fin 2 → S) →ₗ[S] ((ι → S) ⧸ L) := L.mkQ.comp (LinearMap.funLeft S S Sum.inl)
  have hker : K ≤ LinearMap.ker fwd := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨u ∘ Sum.inl, funext fun i ↦ by simp [fromBlocks_mulVec]⟩
  let inj0 : (ι → S) →ₗ[S] (ι ⊕ Fin 2 → S) :=
    { toFun := fun v ↦ Sum.elim v 0
      map_add' := fun _ _ ↦ funext fun x ↦ by cases x <;> simp
      map_smul' := fun _ _ ↦ funext fun x ↦ by cases x <;> simp }
  have hker2 : L ≤ LinearMap.ker (K.mkQ.comp inj0) := by
    rintro _ ⟨u, hu⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Sum.elim u 0, funext fun x ↦ by cases x <;> simp [inj0, fromBlocks_mulVec, ← hu]⟩
  refine LinearEquiv.ofLinearMap (Submodule.liftQ K fwd hker) (Submodule.liftQ L (K.mkQ.comp inj0)
    hker2) (LinearMap.ext fun q ↦ by obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective L q; rfl)
    (LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K q
      rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact ⟨Sum.elim 0 (-(v ∘ Sum.inr)),
        funext fun x ↦ by cases x <;> simp [inj0, fromBlocks_mulVec]⟩)

private noncomputable def cokerMulEquiv {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    {A B L R' : Matrix ι ι S} (hL : IsUnit L.det) (hR : IsUnit R'.det) (hAB : L * A * R' = B) :
    ((ι → S) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[S] ((ι → S) ⧸ LinearMap.range B.mulVecLin) := by
  let eL : (ι → S) ≃ₗ[S] (ι → S) := LinearEquiv.ofLinearMap L.mulVecLin L⁻¹.mulVecLin
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL])
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL])
  refine Submodule.Quotient.equiv _ _ eL (SetLike.ext fun w ↦ ?_)
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨A *ᵥ (R' *ᵥ v), ⟨R' *ᵥ v, rfl⟩, by
    change L *ᵥ (A *ᵥ (R' *ᵥ v)) = w; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB, hv]⟩⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨R'⁻¹ *ᵥ u, by
    change B *ᵥ (R'⁻¹ *ᵥ u) = L *ᵥ (A *ᵥ u)
    rw [← hAB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R' hR, Matrix.mul_one]⟩

private noncomputable def cokerSubmatrixEquiv {S ι κ : Type*} [CommRing S] [Fintype ι] [Fintype κ]
    (A : Matrix ι ι S) (e : κ ≃ ι) :
    ((κ → S) ⧸ LinearMap.range (A.submatrix e e).mulVecLin) ≃ₗ[S]
      ((ι → S) ⧸ LinearMap.range A.mulVecLin) := by
  let φ : (κ → S) ≃ₗ[S] (ι → S) := LinearEquiv.funCongrLeft S S e.symm
  refine Submodule.Quotient.equiv _ _ φ (SetLike.ext fun w ↦ ?_)
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨A.submatrix e e *ᵥ (v ∘ e), ⟨v ∘ e, rfl⟩, funext fun i ↦ by
    change ∑ x : κ, A (e (e.symm i)) (e x) * v (e x) = w i
    rw [Equiv.apply_symm_apply, e.sum_comp (fun j ↦ A i j * v j)]; exact congrFun hv i⟩⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨φ u, funext fun i ↦ ?_⟩
  change ∑ j : ι, A i j * u (e.symm j) = ∑ x : κ, A (e (e.symm i)) (e x) * u x
  rw [Equiv.apply_symm_apply, ← e.sum_comp (fun j ↦ A i j * u (e.symm j))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Equiv.symm_apply_apply]

private noncomputable def enlargeShearL {R ι : Type*} [CommRing R] [DecidableEq ι] (ξ : ι → R) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹] :=
  fromBlocks 1 (Matrix.of fun i ↦ ![0, T 1 * C (ξ i)]) 0 (Matrix.of ![![0, -1], ![1, 0]])

private noncomputable def enlargeShearR {R ι : Type*} [CommRing R] [DecidableEq ι] (ξ : ι → R) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R[T;T⁻¹] :=
  fromBlocks 1 0 (Matrix.of ![fun _ ↦ 0, fun j ↦ T (-1) * C (ξ j)])
    (Matrix.of ![![1, 0], ![0, T (-1)]])

private lemma isUnit_det_enlargeShearL {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (ξ : ι → R) : IsUnit (enlargeShearL ξ).det := by
  rw [enlargeShearL, det_fromBlocks_zero₂₁, det_one, one_mul, det_fin_two_of]; simp

private lemma isUnit_det_enlargeShearR {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (ξ : ι → R) : IsUnit (enlargeShearR ξ).det := by
  have hswap : (enlargeShearR ξ)ᵀ = fromBlocks 1
      (Matrix.of ![fun _ ↦ 0, fun j ↦ T (-1) * C (ξ j)])ᵀ 0
      (Matrix.of ![![1, 0], ![0, T (-1)]])ᵀ := by
    rw [enlargeShearR, fromBlocks_transpose, transpose_one, transpose_zero]
  rw [← det_transpose, hswap, det_fromBlocks_zero₂₁, det_one, one_mul, det_transpose,
    det_fin_two_of]
  simpa using isUnit_T (R := R) (-1)

private lemma mul_alexanderMatrix_enlargeColumn_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι R) (ξ : ι → R) :
    enlargeShearL ξ * alexanderMatrix (enlargeColumn V ξ) * enlargeShearR ξ =
      fromBlocks (alexanderMatrix V) 0 0 1 := by
  have hT : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h1 : enlargeShearL ξ * alexanderMatrix (enlargeColumn V ξ) = fromBlocks (alexanderMatrix V) 0
      (Matrix.of ![fun _ ↦ 0, fun j ↦ -C (ξ j)]) (Matrix.of ![![1, 0], ![0, T 1]]) := by
    rw [enlargeShearL, alexanderMatrix_enlargeColumn, fromBlocks_multiply]; congr 1
    · exact Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact Matrix.ext fun i j ↦ by fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact Matrix.ext fun i j ↦ by
        rw [Matrix.zero_mul, zero_add]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  rw [h1, enlargeShearR, fromBlocks_multiply]; congr 1; · simp
  · simp
  · rw [Matrix.mul_one]; refine Matrix.ext fun i j ↦ ?_; fin_cases i; · simp
    · simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      rw [← mul_assoc, hT, one_mul, neg_add_cancel]
  · exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hT]

private lemma mul_alexanderMatrix_enlargeRow_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι R) (η : ι → R) :
    (enlargeShearR η)ᵀ * alexanderMatrix (enlargeRow V η) * (enlargeShearL η)ᵀ =
      fromBlocks (alexanderMatrix V) 0 0 1 := by
  have htr := congrArg Matrix.transpose (mul_alexanderMatrix_enlargeColumn_mul Vᵀ η)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, transpose_alexanderMatrix, ← enlargeRow_def,
    fromBlocks_transpose, transpose_alexanderMatrix, transpose_transpose, transpose_zero,
    transpose_zero, transpose_one, ← Matrix.mul_assoc] at htr

/-- Reindexing along `e : κ ≃ ι` induces an `R[T;T⁻¹]`-linear isomorphism on
`SeifertAlexanderModule`. -/
noncomputable def seifertAlexanderModuleSubmatrixEquiv {R ι κ : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] (V : Matrix ι ι R) (e : κ ≃ ι) :
    SeifertAlexanderModule (V.submatrix e e) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (Submodule.quotEquivOfEq _ _ (by rw [Matrix.alexanderMatrix_submatrix V e])).trans
    (cokerSubmatrixEquiv (alexanderMatrix V) e)

/-- Unimodular congruence `P * V * Pᵀ` induces an isomorphism on `SeifertAlexanderModule`. -/
noncomputable def seifertAlexanderModuleCongrEquiv {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) {P : Matrix ι ι R} (hP : IsUnit P.det) :
    SeifertAlexanderModule (P * V * Pᵀ) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP.map C)
    (by rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP.map C)
    (alexanderMatrix_congruence P V).symm).symm

/-- Elementary column enlargement induces an isomorphism on `SeifertAlexanderModule`. -/
noncomputable def seifertAlexanderModuleEnlargeColumnEquiv {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) (ξ : ι → R) :
    SeifertAlexanderModule (enlargeColumn V ξ) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv (isUnit_det_enlargeShearL ξ) (isUnit_det_enlargeShearR ξ)
    (mul_alexanderMatrix_enlargeColumn_mul V ξ)).trans (cokerFromBlocksOneEquiv (alexanderMatrix V))

/-- Elementary row enlargement induces an isomorphism on `SeifertAlexanderModule`. -/
noncomputable def seifertAlexanderModuleEnlargeRowEquiv {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) (η : ι → R) :
    SeifertAlexanderModule (enlargeRow V η) ≃ₗ[R[T;T⁻¹]] SeifertAlexanderModule V :=
  (cokerMulEquiv (L := (enlargeShearR η)ᵀ) (R' := (enlargeShearL η)ᵀ)
    (by simpa using isUnit_det_enlargeShearR η) (by simpa using isUnit_det_enlargeShearL η)
    (mul_alexanderMatrix_enlargeRow_mul V η)).trans (cokerFromBlocksOneEquiv (alexanderMatrix V))

/-- S-equivalence invariance of `SeifertAlexanderModule`. -/
theorem sEquivalent_nonempty_seifertAlexanderModule_linearEquiv {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) :
    Nonempty (SeifertAlexanderModule V.2 ≃ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule W.2) := by
  refine IntegralSquareMatrix.SEquivalent.induction
    (motive := fun A B ↦
      Nonempty (SeifertAlexanderModule A.2 ≃ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule B.2))
    (fun hmove ↦ ?_) (fun _ ↦ ⟨LinearEquiv.refl _ _⟩)
    (fun _ ⟨e⟩ ↦ ⟨e.symm⟩) (fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩) h
  cases hmove with
  | congr M P hP => exact ⟨(seifertAlexanderModuleCongrEquiv M hP).symm⟩
  | enlargeColumn M ξ =>
    rw [enlargeColumnFin_def]
    exact ⟨((seifertAlexanderModuleSubmatrixEquiv (enlargeColumn M ξ) finSumFinEquiv.symm).trans
      (seifertAlexanderModuleEnlargeColumnEquiv M ξ)).symm⟩
  | enlargeRow M η =>
    rw [enlargeRowFin_def]
    exact ⟨((seifertAlexanderModuleSubmatrixEquiv (enlargeRow M η) finSumFinEquiv.symm).trans
      (seifertAlexanderModuleEnlargeRowEquiv M η)).symm⟩

/-- A braid word uses all generator levels `Fin (n - 1)` when every level appears as some letter. -/
def BraidUsesAllLevels {n : ℕ} (w : BraidWord n) : Prop := ∀ i : Fin (n - 1), ∃ x ∈ w, x.1 = i

/-- Characterization of `BraidUsesAllLevels`. -/
@[simp] theorem braidUsesAllLevels_iff {n : ℕ} (w : BraidWord n) :
    BraidUsesAllLevels w ↔ ∀ i : Fin (n - 1), ∃ x ∈ w, x.1 = i := by rw [BraidUsesAllLevels]

/-- Canonical trivial-braid padding word using every generator level on `n` strands. -/
def braidLevelPad (n : ℕ) : BraidWord n :=
  (List.finRange (n - 1)).flatMap fun i ↦ [(i, 1), (i, -1)]

/-- The padding word `braidLevelPad n` represents `1 : BraidGroup n`. -/
@[simp] theorem toBraid_braidLevelPad (n : ℕ) : (braidLevelPad n).toBraid = 1 := by
  have haux : ∀ l : List (Fin (n - 1)),
      BraidWord.toBraid (l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)) = 1 := fun l ↦ by
    induction l with | nil => simp | cons i l ih =>
      rw [List.flatMap_cons, BraidWord.toBraid_append, ih, mul_one]; simp [BraidWord.toBraid_cons]
  exact haux (List.finRange (n - 1))

/-- Appending `braidLevelPad n` produces an all-level braid word. -/
theorem braidUsesAllLevels_append_pad {n : ℕ} (w : BraidWord n) :
    BraidUsesAllLevels (w ++ braidLevelPad n) := fun i ↦
  ⟨(i, 1), List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩), rfl⟩

/-- Every `b : BraidGroup n` is represented by an all-level braid word. -/
theorem exists_toBraid_eq_and_braidUsesAllLevels {n : ℕ} (b : BraidGroup n) :
    ∃ w : BraidWord n, w.toBraid = b ∧ BraidUsesAllLevels w := by
  obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective b
  exact ⟨u ++ braidLevelPad n, by rw [BraidWord.toBraid_append, toBraid_braidLevelPad, mul_one],
    braidUsesAllLevels_append_pad u⟩

/-- Canonical `IntegralSquareMatrix` of a `BraidWord n` obtained via `Fintype.equivFin`. -/
@[expose] noncomputable def braidIntegralSeifertMatrix {n : ℕ} (w : BraidWord n) :
    IntegralSquareMatrix :=
  ⟨Fintype.card w.seifertLoops,
    w.seifertMatrix.submatrix (Fintype.equivFin w.seifertLoops).symm
      (Fintype.equivFin w.seifertLoops).symm⟩

private theorem sEquivalent_of_equiv {m n : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin m) (Fin m) ℤ) :
    IntegralSquareMatrix.SEquivalent ⟨m, A⟩ ⟨n, A.submatrix e e⟩ := by
  have hmn : n = m := by simpa using Fintype.card_congr e
  subst hmn
  let P : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix e id
  have hP : IsUnit P.det := by
    have hp := Matrix.det_permute e (1 : Matrix (Fin n) (Fin n) ℤ)
    rw [Matrix.det_one, mul_one] at hp; exact hp ▸ Units.isUnit (Equiv.Perm.sign e)
  have hPA : P * A * Pᵀ = A.submatrix e e := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  exact hPA ▸ IntegralSquareMatrix.sEquivalent_congr A P hP

private theorem sEquivalent_submatrix_braidIntegralSeifertMatrix {n N : ℕ} (w : BraidWord n)
    (e : Fin N ≃ w.seifertLoops) :
    IntegralSquareMatrix.SEquivalent ⟨N, w.seifertMatrix.submatrix e e⟩
      (braidIntegralSeifertMatrix w) := by
  let f : Fin N ≃ Fin (Fintype.card w.seifertLoops) := e.trans (Fintype.equivFin w.seifertLoops)
  have hlen : N = Fintype.card w.seifertLoops := by simpa using Fintype.card_eq.mpr ⟨f⟩
  subst hlen
  have heq : (w.seifertMatrix.submatrix e e).submatrix f.symm f.symm =
      w.seifertMatrix.submatrix (Fintype.equivFin w.seifertLoops).symm
        (Fintype.equivFin w.seifertLoops).symm := by ext a b; simp [f]
  dsimp only [braidIntegralSeifertMatrix]
  exact heq ▸ sEquivalent_of_equiv f.symm _

private theorem sEquivalent_of_congr_seifert {n m : ℕ} {w : BraidWord n} {w' : BraidWord m}
    (ι : w'.seifertLoops ≃ w.seifertLoops) (P : Matrix w.seifertLoops w.seifertLoops ℤ)
    (hP : IsUnit P.det) (hW : w'.seifertMatrix = (P * w.seifertMatrix * Pᵀ).submatrix ι ι) :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w')
      (braidIntegralSeifertMatrix w) := by
  let e := (Fintype.equivFin w.seifertLoops).symm
  let e' := (Fintype.equivFin w'.seifertLoops).symm
  let Vw := w.seifertMatrix.submatrix e e
  let Vw' := w'.seifertMatrix.submatrix e' e'
  let ψ : Fin (Fintype.card w'.seifertLoops) ≃ Fin (Fintype.card w.seifertLoops) :=
    e'.trans (ι.trans e.symm)
  let P_fin := P.submatrix e e
  have hP_fin : IsUnit P_fin.det := by simpa [P_fin, Matrix.det_submatrix_equiv_self] using hP
  have hs1 := IntegralSquareMatrix.sEquivalent_congr Vw P_fin hP_fin
  have hs2 := sEquivalent_of_equiv ψ (P_fin * Vw * P_finᵀ)
  have heq : (P_fin * Vw * P_finᵀ).submatrix ψ ψ = Vw' := by
    have hmul : P_fin * Vw * P_finᵀ = (P * w.seifertMatrix * Pᵀ).submatrix e e := by
      dsimp only [P_fin, Vw]
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul (he₂ := e.bijective),
        ← Matrix.submatrix_mul (he₂ := e.bijective)]
    ext a b
    dsimp only [Vw']
    rw [Matrix.submatrix_apply, hmul, Matrix.submatrix_apply, hW, Matrix.submatrix_apply]
    simp [ψ, e, e']
  exact (heq ▸ hs2).symm.trans hs1.symm

private theorem sEquivalent_of_enlarge_seifert {n m : ℕ} {w : BraidWord n} {w' : BraidWord m}
    (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P T : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ)
    (Tfin : Matrix (Fin (Fintype.card w.seifertLoops + 2))
      (Fin (Fintype.card w.seifertLoops + 2)) ℤ) (hP : IsUnit P.det)
    (hPV : P * (w'.seifertMatrix.submatrix ι ι) * Pᵀ = T)
    (hTfin : T.submatrix (finSumFinEquiv.symm.trans
        ((Fintype.equivFin w.seifertLoops).symm.sumCongr (Equiv.refl (Fin 2))))
      (finSumFinEquiv.symm.trans
        ((Fintype.equivFin w.seifertLoops).symm.sumCongr (Equiv.refl (Fin 2)))) = Tfin)
    (hs3 : IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
      ⟨Fintype.card w.seifertLoops + 2, Tfin⟩) :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w')
      (braidIntegralSeifertMatrix w) := by
  let eSum : Fin (Fintype.card w.seifertLoops + 2) ≃ w.seifertLoops ⊕ Fin 2 :=
    finSumFinEquiv.symm.trans ((Fintype.equivFin w.seifertLoops).symm.sumCongr (Equiv.refl (Fin 2)))
  let P_fin := P.submatrix eSum eSum
  have hP_fin : IsUnit P_fin.det := by simpa [P_fin, Matrix.det_submatrix_equiv_self] using hP
  have hmul : P_fin * ((w'.seifertMatrix.submatrix ι ι).submatrix eSum eSum) * P_finᵀ = Tfin := by
    dsimp only [P_fin]
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul (he₂ := eSum.bijective),
      ← Matrix.submatrix_mul (he₂ := eSum.bijective), hPV]; exact hTfin
  have hs1 := sEquivalent_submatrix_braidIntegralSeifertMatrix w' (eSum.trans ι)
  have hs2 := IntegralSquareMatrix.sEquivalent_congr
    ((w'.seifertMatrix.submatrix ι ι).submatrix eSum eSum) P_fin hP_fin
  exact hs1.symm.trans ((rfl : w'.seifertMatrix.submatrix (eSum.trans ι) (eSum.trans ι) =
    (w'.seifertMatrix.submatrix ι ι).submatrix eSum eSum) ▸ (hs2.trans (hmul ▸ hs3.symm)))

private theorem sEquivalent_insert_seifert {n : ℕ} (u v : BraidWord n) {i : Fin (n - 1)}
    (ε : ℤˣ) (hi : ∃ x ∈ u ++ v, x.1 = i) :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (u ++ (i, ε) :: (i, -ε) :: v))
      (braidIntegralSeifertMatrix (u ++ v)) := by
  let e := (Fintype.equivFin (u ++ v).seifertLoops).symm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨ι, P, η, hP, hPV⟩ := BraidWord.exists_seifertMatrix_insert_congr_enlargeRow u v i hi
    refine sEquivalent_of_enlarge_seifert ι P _ _ hP hPV ?_
      (IntegralSquareMatrix.sEquivalent_enlargeRow (braidIntegralSeifertMatrix (u ++ v)).2 (η ∘ e))
    rw [enlargeRowFin_def]; ext a b
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
      braidIntegralSeifertMatrix]
    rcases finSumFinEquiv.symm a with i₀ | i₀ <;> rcases finSumFinEquiv.symm b with j₀ | j₀
    · simp [e]
    · simp
    · fin_cases i₀ <;> simp [e]
    · fin_cases i₀ <;> fin_cases j₀ <;> simp
  · obtain ⟨ι, P, ξ, hP, hPV⟩ :=
      BraidWord.exists_seifertMatrix_insert_congr_enlargeColumn u v i hi
    refine sEquivalent_of_enlarge_seifert ι P _ _ hP hPV ?_
      (IntegralSquareMatrix.sEquivalent_enlargeColumn (braidIntegralSeifertMatrix (u ++ v)).2
        (ξ ∘ e))
    rw [enlargeColumnFin_def]; ext a b
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
      braidIntegralSeifertMatrix]
    rcases finSumFinEquiv.symm a with i₀ | i₀ <;> rcases finSumFinEquiv.symm b with j₀ | j₀
    · simp [e]
    · fin_cases j₀ <;> simp [e]
    · simp
    · fin_cases i₀ <;> fin_cases j₀ <;> simp

private theorem sEquivalent_rotate_seifert {n : ℕ} (w : BraidWord n) (k : ℕ) :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (w.rotate k))
      (braidIntegralSeifertMatrix w) := by
  induction k generalizing w with
  | zero => simp [IntegralSquareMatrix.SEquivalent.refl]
  | succ k ih => cases w with
    | nil => simp [IntegralSquareMatrix.SEquivalent.refl]
    | cons x v =>
      rw [List.rotate_cons_succ]
      obtain ⟨ι, P, hP, hι⟩ := BraidWord.exists_seifertMatrix_append_singleton (x := x) (v := v)
      exact (ih (v ++ [x])).trans (sEquivalent_of_congr_seifert ι P hP hι)

private theorem sEquivalent_append_pad_seifert {n : ℕ} {z : BraidWord n}
    (hz : BraidUsesAllLevels z) :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (z ++ braidLevelPad n))
      (braidIntegralSeifertMatrix z) := by
  have haux : ∀ (l : List (Fin (n - 1))) (u : BraidWord n), BraidUsesAllLevels u →
      IntegralSquareMatrix.SEquivalent
        (braidIntegralSeifertMatrix (u ++ l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)))
        (braidIntegralSeifertMatrix u) := fun l ↦ by
    induction l with
    | nil => intro u _; simp [IntegralSquareMatrix.SEquivalent.refl]
    | cons i l ih =>
      intro u hu
      have hu' : BraidUsesAllLevels (u ++ [(i, 1), (i, -1)]) := fun j ↦
        let ⟨x, hx, hxj⟩ := hu j; ⟨x, List.mem_append_left _ hx, hxj⟩
      simpa only [List.flatMap_cons, List.append_assoc, List.append_nil] using
        (ih _ hu').trans (sEquivalent_insert_seifert u [] (1 : ℤˣ) (by simpa using hu i))
  exact haux (List.finRange (n - 1)) z hz

private theorem sEquivalent_wordEquiv_append_pad {n : ℕ} {w w' : BraidWord n}
    (h : BraidWord.WordEquiv w w') :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (w ++ braidLevelPad n))
      (braidIntegralSeifertMatrix (w' ++ braidLevelPad n)) := by
  have hartin {u v : BraidWord n} (hs : BraidWord.ArtinStep u v) :
      IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (u ++ braidLevelPad n))
        (braidIntegralSeifertMatrix (v ++ braidLevelPad n)) := by
    have hs' : BraidWord.ArtinStep (u ++ braidLevelPad n) (v ++ braidLevelPad n) := by
      cases hs with
      | commute u₀ v₀ h₀ =>
        simpa only [List.append_assoc, List.cons_append] using
          BraidWord.ArtinStep.commute u₀ (v₀ ++ braidLevelPad n) h₀
      | braid u₀ v₀ ε h₀ =>
        simpa only [List.append_assoc, List.cons_append] using
          BraidWord.ArtinStep.braid u₀ (v₀ ++ braidLevelPad n) ε h₀
    obtain ⟨ι, P, hP, hPV⟩ := BraidWord.exists_seifertMatrix_of_artinStep hs'
    exact (sEquivalent_of_congr_seifert ι P hP hPV).symm
  have hins (u₀ v₀ : BraidWord n) (i : Fin (n - 1)) (ε : ℤˣ) :
      IntegralSquareMatrix.SEquivalent
        (braidIntegralSeifertMatrix (u₀ ++ [(i, ε), (i, -ε)] ++ v₀ ++ braidLevelPad n))
        (braidIntegralSeifertMatrix (u₀ ++ v₀ ++ braidLevelPad n)) := by
    obtain ⟨x, hx, hxi⟩ := braidUsesAllLevels_append_pad (u₀ ++ v₀) i
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      sEquivalent_insert_seifert u₀ (v₀ ++ braidLevelPad n) ε
        ⟨x, by simpa [List.append_assoc] using hx, hxi⟩
  have hcancel {u v : BraidWord n} (hs : BraidWord.FreeCancelStep u v) :
      IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (u ++ braidLevelPad n))
        (braidIntegralSeifertMatrix (v ++ braidLevelPad n)) := by
    cases hs with
    | insert u₀ v₀ i ε => exact (hins u₀ v₀ i ε).symm
    | delete u₀ v₀ i ε => exact hins u₀ v₀ i ε
  exact h.induction hartin hcancel (fun _ ↦ IntegralSquareMatrix.SEquivalent.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- All-level braid words representing the same braid have S-equivalent Seifert matrices. -/
theorem sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq {n : ℕ} {w w' : BraidWord n}
    (hb : w.toBraid = w'.toBraid) (hw : BraidUsesAllLevels w) (hw' : BraidUsesAllLevels w') :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
      (braidIntegralSeifertMatrix w') :=
  (sEquivalent_append_pad_seifert hw).symm.trans
    ((sEquivalent_wordEquiv_append_pad (BraidWord.toBraid_eq_iff_wordEquiv.mp hb)).trans
      (sEquivalent_append_pad_seifert hw'))

private theorem braidUsesAllLevels_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    BraidUsesAllLevels (w.stabilize ε) ↔ BraidUsesAllLevels w := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ Fin.lastCases
    ⟨(Fin.last n, ε), by rw [BraidWord.stabilize_def]; simp, rfl⟩ (fun j ↦ ?_) i⟩
  · obtain ⟨x, hx, hxi⟩ := h i.castSucc
    rw [BraidWord.stabilize_def, List.mem_append, BraidWord.strandIncl_def, List.mem_map,
      List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · exact ⟨y, hy, Fin.castSucc_injective _ hxi⟩
    · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at hxi; omega
  · obtain ⟨y, hy, hyj⟩ := h j; rw [BraidWord.stabilize_def]
    exact ⟨(y.1.castSucc, y.2), List.mem_append_left _ (by
      rw [BraidWord.strandIncl_def]; exact List.mem_map.mpr ⟨y, hy, rfl⟩),
        congrArg Fin.castSucc hyj⟩

private theorem sEquivalent_of_isMarkovMove_seifert {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    ∀ (w : BraidWord (β.predStrands + 1)) (w' : BraidWord (γ.predStrands + 1)),
      w.toBraid = β.braid → w'.toBraid = γ.braid →
      BraidUsesAllLevels w → BraidUsesAllLevels w' →
      IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
        (braidIntegralSeifertMatrix w') := by
  cases h with
  | @conj k b c =>
    intro w w' hb hc hw hw'; dsimp only at hb hc
    obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective c
    let uInv : BraidWord (k + 1) := u.reverse.map fun x ↦ (x.1, -x.2)
    have huInv : uInv.toBraid = u.toBraid⁻¹ := BraidWord.toBraid_reverse_map_neg u
    have hall1 : BraidUsesAllLevels (u ++ (w' ++ uInv)) := fun i ↦
      let ⟨x, hx, hxi⟩ := hw' i; ⟨x, List.mem_append_right _ (List.mem_append_left _ hx), hxi⟩
    have hall2 : BraidUsesAllLevels (w' ++ uInv ++ u) := fun i ↦
      let ⟨x, hx, hxi⟩ := hw' i; ⟨x, List.mem_append_left _ (List.mem_append_left _ hx), hxi⟩
    have hrot : IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix (w' ++ uInv ++ u))
        (braidIntegralSeifertMatrix (u ++ (w' ++ uInv))) := by
      have hr := sEquivalent_rotate_seifert (u ++ (w' ++ uInv)) u.length
      rw [List.rotate_append_length_eq, ← List.append_assoc] at hr
      simpa only [List.append_assoc] using hr
    exact (sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq
        (by rw [hb, ← hc, BraidWord.toBraid_append, BraidWord.toBraid_append, huInv, mul_assoc])
        hw hall1).trans (hrot.symm.trans (sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq
        (by rw [BraidWord.toBraid_append, BraidWord.toBraid_append, huInv, mul_assoc,
          inv_mul_cancel, mul_one]) hall2 hw'))
  | @stabilize k b =>
    intro w w' hb hc hw hw'; dsimp only at hb hc
    obtain ⟨ι, hι⟩ := BraidWord.exists_seifertMatrix_stabilize (w := w') (ε := 1)
    exact (sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq
        (by rw [hb, ← hc, BraidWord.toBraid_stabilize, Units.val_one, zpow_one]) hw
        ((braidUsesAllLevels_stabilize w' 1).mpr hw')).trans
      (sEquivalent_of_congr_seifert ι 1 (by simp) (by simpa using hι))
  | @stabilizeInv k b =>
    intro w w' hb hc hw hw'; dsimp only at hb hc
    obtain ⟨ι, hι⟩ := BraidWord.exists_seifertMatrix_stabilize (w := w') (ε := -1)
    exact (sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq
        (by rw [hb, ← hc, BraidWord.toBraid_stabilize, Units.val_neg, Units.val_one,
          _root_.zpow_neg, zpow_one]) hw ((braidUsesAllLevels_stabilize w' (-1)).mpr hw')).trans
      (sEquivalent_of_congr_seifert ι 1 (by simp) (by simpa using hι))

/-- Markov-equivalent all-level braid words have S-equivalent Seifert matrices. -/
theorem markovEquiv_sEquivalent_braidIntegralSeifertMatrix {n m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (h : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩)
    (hw : BraidUsesAllLevels w) (hw' : BraidUsesAllLevels w') :
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
      (braidIntegralSeifertMatrix w') := by
  refine MarkovEquiv.induction (motive := fun α δ ↦
      ∀ (u : BraidWord (α.predStrands + 1)) (v : BraidWord (δ.predStrands + 1)),
        u.toBraid = α.braid → v.toBraid = δ.braid → BraidUsesAllLevels u → BraidUsesAllLevels v →
        IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix u)
          (braidIntegralSeifertMatrix v))
    sEquivalent_of_isMarkovMove_seifert
    (fun _ _ _ hu hv hallu hallv ↦
      sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq (hu.trans hv.symm) hallu hallv)
    (fun _ ih u v hu hv hallu hallv ↦ (ih v u hv hu hallv hallu).symm)
    (fun {α δ η} _ _ ih₁ ih₂ u v hu hv hallu hallv ↦ by
      obtain ⟨z, hz, hallz⟩ := exists_toBraid_eq_and_braidUsesAllLevels δ.braid
      exact (ih₁ u z hu hz hallu hallz).trans (ih₂ z v hz hv hallz hallv))
    h w w' rfl rfl hw hw'

/-- The **Nakanishi index** of a square integral matrix `V`: the minimum number of generators
of its Seifert Alexander module `SeifertAlexanderModule V` over `ℤ[T;T⁻¹]`. -/
noncomputable def seifertNakanishiIndex {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : ℕ :=
  moduleMinGen ℤ[T;T⁻¹] (SeifertAlexanderModule V)

/-- Defining equation for `seifertNakanishiIndex`. -/
theorem seifertNakanishiIndex_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertNakanishiIndex V = moduleMinGen ℤ[T;T⁻¹] (SeifertAlexanderModule V) := by
  rw [seifertNakanishiIndex]

/-- Bijective reindexing preserves `seifertNakanishiIndex`. -/
@[simp] theorem seifertNakanishiIndex_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℤ) (e : κ ≃ ι) :
    seifertNakanishiIndex (V.submatrix e e) = seifertNakanishiIndex V :=
  moduleMinGen_congr (seifertAlexanderModuleSubmatrixEquiv V e)

/-- S-equivalent integral square matrices have the same `seifertNakanishiIndex`. -/
theorem seifertNakanishiIndex_eq_of_sEquivalent {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) : seifertNakanishiIndex V.2 = seifertNakanishiIndex W.2 :=
  let ⟨e⟩ := sEquivalent_nonempty_seifertAlexanderModule_linearEquiv h; moduleMinGen_congr e

/-- If `alexanderFittingIdeal V k ≠ ⊤`, then `k < seifertNakanishiIndex V`. -/
theorem lt_seifertNakanishiIndex_of_alexanderFittingIdeal_ne_top {ι : Type*} [Fintype ι]
    {V : Matrix ι ι ℤ} {k : ℕ} (h : alexanderFittingIdeal V k ≠ ⊤) :
    k < seifertNakanishiIndex V :=
  lt_of_not_ge fun hle ↦ h (fittingIdeal_eq_top_of_moduleMinGen_le hle)

/-- The **Nakanishi index** of a `MarkovBraid`, computed from any all-level representing
braid word. -/
noncomputable def braidNakanishiIndex (β : MarkovBraid) : ℕ :=
  seifertNakanishiIndex
    (braidIntegralSeifertMatrix (exists_toBraid_eq_and_braidUsesAllLevels β.braid).choose).2

/-- Any all-level braid word representing `β` computes `braidNakanishiIndex β`. -/
theorem braidNakanishiIndex_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (hu : BraidUsesAllLevels w) :
    braidNakanishiIndex β = seifertNakanishiIndex w.seifertMatrix := by
  have hspec := (exists_toBraid_eq_and_braidUsesAllLevels β.braid).choose_spec
  have hs := sEquivalent_braidIntegralSeifertMatrix_of_toBraid_eq (hspec.1.trans hw.symm) hspec.2 hu
  rw [braidNakanishiIndex, seifertNakanishiIndex_eq_of_sEquivalent hs,
    braidIntegralSeifertMatrix, seifertNakanishiIndex_submatrix_equiv]

/-- Markov-equivalent braids have the same Nakanishi index. -/
theorem braidNakanishiIndex_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidNakanishiIndex β = braidNakanishiIndex γ := by
  rcases β with ⟨n, b⟩; rcases γ with ⟨m, c⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_braidUsesAllLevels b
  obtain ⟨w', rfl, hu'⟩ := exists_toBraid_eq_and_braidUsesAllLevels c
  rw [braidNakanishiIndex_eq_of_toBraid_eq rfl hu, braidNakanishiIndex_eq_of_toBraid_eq rfl hu']
  have hs : IntegralSquareMatrix.SEquivalent
      ⟨_, w.seifertMatrix.submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm⟩
      ⟨_, w'.seifertMatrix.submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm⟩ :=
    markovEquiv_sEquivalent_braidIntegralSeifertMatrix h hu hu'
  have heq := seifertNakanishiIndex_eq_of_sEquivalent hs
  dsimp only at heq
  rwa [seifertNakanishiIndex_submatrix_equiv, seifertNakanishiIndex_submatrix_equiv] at heq

/-- The **Nakanishi index** $m(K) \in \mathbb{N}$ of a Markov class `K : BraidKnotQuotient`. -/
noncomputable def nakanishiIndex : BraidKnotQuotient → ℕ :=
  Quotient.lift braidNakanishiIndex fun _ _ h ↦ braidNakanishiIndex_eq_of_markovEquiv h

/-- Evaluating `nakanishiIndex` on a representative Markov braid. -/
@[simp, grind =] theorem nakanishiIndex_toBraidKnot (β : MarkovBraid) :
    nakanishiIndex (toBraidKnot β) = braidNakanishiIndex β := by rw [nakanishiIndex]; rfl

/-- Evaluating `nakanishiIndex` from an all-level braid word representing `K`. -/
theorem nakanishiIndex_eq_of_toBraid_eq {n : ℕ} {w : BraidWord (n + 1)} {K : BraidKnotQuotient}
    (hK : toBraidKnot ⟨n, w.toBraid⟩ = K) (hu : BraidUsesAllLevels w) :
    nakanishiIndex K = seifertNakanishiIndex w.seifertMatrix :=
  hK ▸ nakanishiIndex_toBraidKnot ⟨n, w.toBraid⟩ ▸ braidNakanishiIndex_eq_of_toBraid_eq rfl hu

/-- The unknot has Nakanishi index `0`. -/
@[simp] theorem nakanishiIndex_unknot : nakanishiIndex unknotBraid = 0 := by
  rw [nakanishiIndex_eq_of_toBraid_eq (n := 0) (w := ([] : BraidWord 1))
    (by rw [unknotBraid_def]; exact congrArg (fun b ↦ toBraidKnot ⟨0, b⟩) BraidWord.toBraid_nil)
    (fun i ↦ Fin.elim0 i), seifertNakanishiIndex_def, moduleMinGen_eq_zero_iff]
  infer_instance

/-- If `alexanderFittingIdeal w.seifertMatrix k ≠ ⊤` for an all-level word representing `K`,
then `k < nakanishiIndex K`. -/
theorem lt_nakanishiIndex_of_alexanderFittingIdeal_ne_top {n : ℕ} {w : BraidWord (n + 1)}
    {K : BraidKnotQuotient} (hK : toBraidKnot ⟨n, w.toBraid⟩ = K) (hu : BraidUsesAllLevels w)
    {k : ℕ} (hfit : alexanderFittingIdeal w.seifertMatrix k ≠ ⊤) : k < nakanishiIndex K :=
  (nakanishiIndex_eq_of_toBraid_eq hK hu) ▸
    lt_seifertNakanishiIndex_of_alexanderFittingIdeal_ne_top hfit

/-- **Single-crossing-flip rank-1 Seifert formula**: if `w` and `w'` have the same length and
same `levelAt` everywhere, and differ in `signAt` at a single index `k < w.length`, then
`w'.seifertMatrix` differs from `w.seifertMatrix` by `(w.signAt k) • vecMulVec v v`. -/
theorem braidWord_seifertMatrix_flipSign {n : ℕ} {w w' : BraidWord n}
    (hlen : w'.length = w.length) (hlvl : ∀ j, w'.levelAt j = w.levelAt j)
    {k : ℕ} (hk : k < w.length) (hsk : w'.signAt k = -w.signAt k)
    (hs : ∀ j, j ≠ k → w'.signAt j = w.signAt j) :
    ∃ e : w.seifertLoops ≃ w'.seifertLoops,
      (∀ a : w.seifertLoops, (e a).1 = a.1) ∧
      w'.seifertMatrix.submatrix e e - w.seifertMatrix =
        (w.signAt k) • Matrix.vecMulVec
          (fun a : w.seifertLoops ↦ (if a.1.1 = k then (1 : ℤ) else 0) -
            (if a.1.2 = k then 1 else 0))
          (fun a : w.seifertLoops ↦ (if a.1.1 = k then (1 : ℤ) else 0) -
            (if a.1.2 = k then 1 else 0)) := by
  let e : w.seifertLoops ≃ w'.seifertLoops := Equiv.subtypeEquivRight fun p ↦ by
    simp only [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff, hlen, hlvl]
  have he : ∀ a : w.seifertLoops, (e a).1 = a.1 := fun _ ↦ rfl
  refine ⟨e, he, ?_⟩
  ext a b
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, BraidWord.seifertMatrix_apply, e.apply_eq_iff_eq, he, hlvl]
  have haL := (BraidWord.mem_seifertLoops _).mp a.2
  have hbL := (BraidWord.mem_seifertLoops _).mp b.2
  have ha := (BraidWord.isSeifertLoop_iff w).mp haL
  have hb := (BraidWord.isSeifertLoop_iff w).mp hbL
  have hsk1 := BraidWord.signAt_eq_one_or_eq_neg_one (w := w) hk
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    by_cases h1 : a.1.1 = k <;> by_cases h2 : a.1.2 = k
    · exact absurd (h1.trans h2.symm) ha.1.ne
    · simp only [h1, h2, ↓reduceIte, hs a.1.2 h2, hsk]
      rcases hsk1 with hsk1 | hsk1 <;>
        rcases BraidWord.signAt_eq_one_or_eq_neg_one (w :=
          w) ha.2.1 with ht | ht <;> simp [hsk1, ht]
    · simp only [h1, h2, ↓reduceIte, hs a.1.1 h1, hsk]
      rcases hsk1 with hsk1 | hsk1 <;>
        rcases BraidWord.signAt_eq_one_or_eq_neg_one (w := w) (ha.1.trans ha.2.1) with hr | hr <;>
        simp [hsk1, hr]
    · simp only [h1, h2, ↓reduceIte, hs a.1.1 h1, hs a.1.2 h2]; ring
  · have ha1_ne_b1 : a.1.1 ≠ b.1.1 := fun heq ↦ hab (Subtype.ext (haL.eq_of_fst_eq hbL heq))
    have ha2_ne_b2 : a.1.2 ≠ b.1.2 ∨ w.levelAt a.1.1 ≠ w.levelAt b.1.1 := by
      by_contra hcon; push Not at hcon
      rcases lt_trichotomy a.1.1 b.1.1 with hlt | heq | hgt
      · exact ha.2.2.2 b.1.1 (hcon.1 ▸ hb.1) hlt hcon.2.symm
      · exact ha1_ne_b1 heq
      · exact hb.2.2.2 a.1.1 (hcon.1.symm ▸ ha.1) hgt hcon.2
    simp only [hab, ↓reduceIte]
    by_cases hl : w.levelAt a.1.1 = w.levelAt b.1.1
    · simp only [hl, ↓reduceIte]
      have ha2_ne_b2' : a.1.2 ≠ b.1.2 := ha2_ne_b2.elim id fun h ↦ absurd hl h
      by_cases h21 : a.1.2 = b.1.1
      · have h12 : b.1.2 ≠ a.1.1 := by have := hb.1; omega
        simp only [h21, ↓reduceIte]
        by_cases hk' : b.1.1 = k
        · simp only [hk', hsk, show a.1.1 ≠ k by have := ha.1; omega,
            show b.1.2 ≠ k by have := hb.1; omega, ↓reduceIte]
          rcases hsk1 with hsk1 | hsk1 <;> simp [hsk1]
        · simp only [hs b.1.1 hk', hk', ↓reduceIte]
          by_cases ha1k' : a.1.1 = k
          · simp [ha1k', show b.1.2 ≠ k from fun hbk ↦ h12 (hbk.trans ha1k'.symm)]
          · simp [ha1k']
      · simp only [h21, ↓reduceIte]
        by_cases h12 : b.1.2 = a.1.1
        · simp only [h12, ↓reduceIte]
          by_cases hk' : a.1.1 = k
          · simp only [hk', hsk, show a.1.2 ≠ k by have := ha.1; omega,
              show b.1.1 ≠ k by have := hb.1; omega, ↓reduceIte]
            rcases hsk1 with hsk1 | hsk1 <;> simp [hsk1]
          · simp only [hs a.1.1 hk', hk', ↓reduceIte]
            by_cases ha2k : a.1.2 = k <;> by_cases hb1k : b.1.1 = k <;>
              first | (have := ha.1; have := hb.1; omega) | simp [ha2k, hb1k]
        · simp only [h12, ↓reduceIte]
          by_cases ha1 : a.1.1 = k <;> by_cases ha2 : a.1.2 = k <;>
            by_cases hb1 : b.1.1 = k <;> by_cases hb2 : b.1.2 = k <;>
            simp [ha1, ha2, hb1, hb2] at *
    · simp only [hl, ↓reduceIte]
      have hno : ¬ ((a.1.1 = k ∨ a.1.2 = k) ∧ (b.1.1 = k ∨ b.1.2 = k)) := fun ⟨ha_k, hb_k⟩ ↦ by
        have hwa : w.levelAt a.1.1 = w.levelAt k :=
          ha_k.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ ha.2.2.1.symm)
        have hwb : w.levelAt b.1.1 = w.levelAt k :=
          hb_k.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ hb.2.2.1.symm)
        exact hl (hwa.trans hwb.symm)
      by_cases ha_k : a.1.1 = k ∨ a.1.2 = k
      · have hb_k : ¬ (b.1.1 = k ∨ b.1.2 = k) := fun h' ↦ hno ⟨ha_k, h'⟩
        push Not at hb_k; simp [hb_k.1, hb_k.2]
      · push Not at ha_k; simp [ha_k.1, ha_k.2]

/-- **Rank-1 perturbation cokernel cyclic-quotient lemma**: over any `CommRing R`, if
`A' - A = c • vecMulVec v u`, then `moduleMinGen R (coker A) ≤ moduleMinGen R (coker A') + 1`. -/
theorem moduleMinGen_coker_le_add_one_of_sub_eq_smul_vecMulVec {R ι : Type*} [CommRing R]
    [Fintype ι] {A A' : Matrix ι ι R} {c : R} {v u : ι → R}
    (hdiff : A' - A = c • Matrix.vecMulVec v u) :
    moduleMinGen R ((ι → R) ⧸ LinearMap.range A.mulVecLin) ≤
      moduleMinGen R ((ι → R) ⧸ LinearMap.range A'.mulVecLin) + 1 := by
  let K : Submodule R (ι → R) := LinearMap.range A.mulVecLin
  let K' : Submodule R (ι → R) := LinearMap.range A'.mulVecLin
  let Q := (ι → R) ⧸ K
  let Q' := (ι → R) ⧸ K'
  let L : Submodule R (ι → R) := K ⊔ Submodule.span R {v}
  let L' : Submodule R (ι → R) := K' ⊔ Submodule.span R {v}
  have hsub : ∀ {B B' : Matrix ι ι R} {d : R}, B' - B = d • Matrix.vecMulVec v u →
      LinearMap.range B.mulVecLin ≤ LinearMap.range B'.mulVecLin ⊔ Submodule.span R {v} := by
    rintro B B' d hBB' _ ⟨x, rfl⟩
    have hmul : B.mulVecLin x = B'.mulVecLin x - (d * (u ⬝ᵥ x)) • v := by
      ext i
      have hdiff_i : (B' *ᵥ x) i - (B *ᵥ x) i = (d * (u ⬝ᵥ x)) * v i := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
        calc ∑ j, (B' i j - B i j) * x j
            = ∑ j, (d * (v i * u j)) * x j := Finset.sum_congr rfl fun j _ ↦ by
                have := congrFun (congrFun hBB' i) j
                simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                  Matrix.vecMulVec_apply] at this; rw [this]
          _ = (d * (∑ j, u j * x j)) * v i := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact eq_sub_of_add_eq (by
        simp only [Pi.smul_apply, smul_eq_mul, mulVecLin_apply]; rw [add_comm,
          ← eq_add_of_sub_eq hdiff_i])
    rw [hmul]; exact sub_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hL : L = L' := le_antisymm (sup_le (hsub hdiff) le_sup_right)
    (sup_le (hsub (show A - A' = (-c) • Matrix.vecMulVec v u by
      rw [← neg_sub, hdiff, neg_smul])) le_sup_right)
  have hmap : L.map K.mkQ = Submodule.span R {K.mkQ v} := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
      Set.image_singleton]
  have hmap' : L'.map K'.mkQ = Submodule.span R {K'.mkQ v} := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
      Set.image_singleton]
  have e₁₂ : (Q ⧸ Submodule.span R {K.mkQ v}) ≃ₗ[R] (Q' ⧸ Submodule.span R {K'.mkQ v}) :=
    ((Submodule.quotEquivOfEq _ _ hmap.symm).trans
      (Submodule.quotientQuotientEquivQuotient K L le_sup_left)).trans
      ((Submodule.quotEquivOfEq L L' hL).trans ((Submodule.quotEquivOfEq _ _ hmap'.symm).trans
        (Submodule.quotientQuotientEquivQuotient K' L' le_sup_left)).symm)
  let _ : Module.Finite R Q := Module.Finite.quotient R K
  let _ : Module.Finite R Q' := Module.Finite.quotient R K'
  calc moduleMinGen R Q
      ≤ moduleMinGen R (Q ⧸ Submodule.span R {K.mkQ v}) + 1 :=
        moduleMinGen_le_add_one_of_quotient_cyclic (K.mkQ v)
    _ = moduleMinGen R (Q' ⧸ Submodule.span R {K'.mkQ v}) + 1 := by rw [moduleMinGen_congr e₁₂]
    _ ≤ moduleMinGen R Q' + 1 :=
        Nat.add_le_add_right (moduleMinGen_le_of_surjective (Submodule.mkQ_surjective _)) 1

/-- **Crossing-step flip-sign witness**: any single crossing step between Markov braids is
represented by two all-level braid words of the same length and level profile whose Seifert
matrices differ by a rank-1 symmetric perturbation `s • vecMulVec v v` (`s = ±1`). -/
theorem exists_flipSign_words_of_isCrossingStep {β γ : MarkovBraid} (h : IsCrossingStep β γ) :
    ∃ (n : ℕ) (w w' : BraidWord (n + 1)) (e : w.seifertLoops ≃ w'.seifertLoops)
      (s : ℤ) (v : w.seifertLoops → ℤ),
      toBraidKnot ⟨n, w.toBraid⟩ = toBraidKnot β ∧
      toBraidKnot ⟨n, w'.toBraid⟩ = toBraidKnot γ ∧
      BraidUsesAllLevels w ∧ BraidUsesAllLevels w' ∧ (s = 1 ∨ s = -1) ∧
      w'.seifertMatrix.submatrix e e - w.seifertMatrix = s • Matrix.vecMulVec v v := by
  obtain ⟨n, b, c, i, ε, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective b
  obtain ⟨v₀, rfl⟩ := BraidWord.toBraid_surjective c
  let v' : BraidWord (n + 1) := v₀ ++ braidLevelPad (n + 1)
  let i' : Fin (n + 1 - 1) := i
  let w : BraidWord (n + 1) := u ++ (i', ε) :: v'
  let w' : BraidWord (n + 1) := u ++ (i', -ε) :: v'
  have hall : ∀ (δ : ℤˣ), BraidUsesAllLevels (u ++ (i', δ) :: v') := fun δ j ↦
    let ⟨x, hx, hxj⟩ := braidUsesAllLevels_append_pad v₀ j
    ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hxj⟩
  have hlvl : ∀ j, w'.levelAt j = w.levelAt j := fun j ↦ by
    rw [BraidWord.levelAt_def, BraidWord.levelAt_def]
    rcases lt_or_ge j u.length with hj | hj
    · simp [w, w', List.getElem?_append_left hj]
    · rcases eq_or_lt_of_le hj with rfl | _
      · simp [w, w']
      · obtain ⟨t, rfl⟩ : ∃ t, j = u.length + (t + 1) := ⟨j - u.length - 1, by omega⟩
        simp [w, w', List.getElem?_append_right (Nat.le_add_right _ _)]
  have hk : u.length < w.length := by simp [w]
  have hs : ∀ j, j ≠ u.length → w'.signAt j = w.signAt j := fun j hj ↦ by
    rw [BraidWord.signAt_def, BraidWord.signAt_def]
    rcases lt_or_ge j u.length with hjlt | hjge
    · simp [w, w', List.getElem?_append_left hjlt]
    · obtain ⟨t, rfl⟩ : ∃ t, j = u.length + (t + 1) := ⟨j - u.length - 1, by omega⟩
      simp [w, w', List.getElem?_append_right (Nat.le_add_right _ _)]
  obtain ⟨e, _, hdiff⟩ :=
    braidWord_seifertMatrix_flipSign (by simp [w, w']) hlvl hk (by simp [w, w']) hs
  have hwb : w.toBraid = u.toBraid * BraidGroup.sigma (n := n + 1) i ^ (ε : ℤ) * v₀.toBraid := by
    dsimp only [w, i', v']; rw [BraidWord.toBraid_append, BraidWord.toBraid_cons,
      BraidWord.toBraid_append, toBraid_braidLevelPad, mul_one, mul_assoc]
  have hwb' :
      w'.toBraid = u.toBraid * BraidGroup.sigma (n := n + 1) i ^ (-(ε : ℤ)) * v₀.toBraid := by
    dsimp only [w', i', v']; rw [BraidWord.toBraid_append, BraidWord.toBraid_cons,
      BraidWord.toBraid_append, toBraid_braidLevelPad, mul_one, Units.val_neg, mul_assoc]
  exact ⟨n, w, w', e, w.signAt u.length, _, congrArg (fun x ↦ toBraidKnot ⟨n, x⟩) hwb,
    congrArg (fun x ↦ toBraidKnot ⟨n, x⟩) hwb', hall ε, hall (-ε),
    BraidWord.signAt_eq_one_or_eq_neg_one (w := w) hk, hdiff⟩

/-- Under a rank-1 symmetric perturbation `V' - V = c • vecMulVec v v`, `seifertNakanishiIndex`
changes by at most `1`. -/
theorem seifertNakanishiIndex_le_add_one_of_sub_eq_smul_vecMulVec {ι : Type*} [Fintype ι]
    {V V' : Matrix ι ι ℤ} {c : ℤ} {v : ι → ℤ}
    (hdiff : V' - V = c • Matrix.vecMulVec v v) :
    seifertNakanishiIndex V ≤ seifertNakanishiIndex V' + 1 := by
  have hA : alexanderMatrix V' - alexanderMatrix V =
      ((T 1 - 1) * C c) • Matrix.vecMulVec (fun i ↦ C (v i)) (fun i ↦ C (v i)) := by
    refine Matrix.ext fun i j ↦ ?_
    have hij : V' i j = V i j + c * (v i * v j) :=
      eq_add_of_sub_eq' (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hdiff i) j)
    have hji : V' j i = V j i + c * (v j * v i) :=
      eq_add_of_sub_eq' (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hdiff j) i)
    simp only [Matrix.sub_apply, alexanderMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, hij, hji, map_add, map_mul]; ring
  exact moduleMinGen_coker_le_add_one_of_sub_eq_smul_vecMulVec hA

/-- A single crossing move increases `nakanishiIndex` by at most `1`. -/
theorem IsCrossingMove.nakanishiIndex_le_add_one {K L : BraidKnotQuotient}
    (h : IsCrossingMove K L) : nakanishiIndex K ≤ nakanishiIndex L + 1 := by
  obtain ⟨β, γ, hstep, rfl, rfl⟩ := h
  obtain ⟨n, w, w', e, _, _, hw_K, hw'_L, hw_all, hw'_all, _, hdiff⟩ :=
    exists_flipSign_words_of_isCrossingStep hstep
  rw [← hw_K, ← hw'_L, nakanishiIndex_eq_of_toBraid_eq rfl hw_all,
    nakanishiIndex_eq_of_toBraid_eq rfl hw'_all, ← seifertNakanishiIndex_submatrix_equiv _ e]
  exact seifertNakanishiIndex_le_add_one_of_sub_eq_smul_vecMulVec hdiff

end NakanishiIndex

end KnotTheory.Unknotting
