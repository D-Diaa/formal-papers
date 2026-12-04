module

public import PaperLib.Computability.CommunicationComplexity.Distributional
public import PaperLib.Computability.CommunicationComplexity.SetDisjointness
public import PaperLib.Computability.ProbabilisticPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.LinearAlgebra.Matrix.BinaryRank
import PaperLib.LinearAlgebra.Matrix.PrimitiveRect
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Protocol Trees, Matrix Rank, Fooling Sets, AUY, and Discrepancy Bounds

This module develops foundational two-party communication complexity bounds on canonical
`CommunicationComplexity.CommTree` protocol trees, matrix rank, monochromatic rectangle covers,
and public-coin discrepancy, proved completely under standard Lean axioms:

1. **Deterministic and Public-Coin Protocol Trees**:
   `CommunicationProtocolTree`, `detCommComplexity`, `PublicCoinProtocolTree`,
   `PublicCoinProtocolTree.ComputesWithError`, `HasPublicCoinDepth`, `randCommComplexity`,
   universe-polymorphic seed transport `randCommComplexity_le_of_fintype`, error antitonicity,
   and `randCommComplexity_le_detCommComplexity`.
2. **Combinatorial-Rectangle Leaf Partition and Fooling-Set Lower Bounds**:
   `protocolLeaves_monochromaticRectangle_partition`, the fooling-set lower bounds
   `card_foolingSet_le_two_pow_detCommComplexity`, `logb_card_foolingSet_le_detCommComplexity`,
   and `card_foolingSetForVal_add_one_le_two_pow_detCommComplexity`, yielding exact deterministic
   communication complexity `n + 1` for equality (`eqBitString n`), set disjointness (`disjFn n`),
   and Boolean intersection (`setDisjointness n`) for `1 ≤ n` (and `0` at `n = 0`).
3. **Mehlhorn--Schmidt Matrix-Rank Lower Bound**:
   `commMatrix`, `rank_le_two_pow_detCommComplexity`,
   `rank_commMatrix_le_two_pow_detCommComplexity`, and `mehlhornSchmidt_logRank_lowerBound`.
4. **Aho--Ullman--Yannakakis Upper Bound**:
   `IsRectCover`, `rectCoverNum`, `nondetComm`, and `ahoUllmanYannakakis_det_le_nondet_prod`
   proving `detCommComplexity f ≤ 2 + 24 * nondetComm f false * nondetComm f true` via an
   explicit recursive protocol tree halving the active `0`-cover at each round.
5. **Discrepancy Lower Bound and Hadamard Inner Product `IP_n`**:
   `rectDiscrepancy`, `discrepancy`, `discrepancy_randomizedComm_lowerBound`
   (`log₂((1 - 2ε) / Disc_μ(f)) ≤ R_ε(f)` via Yao averaging over `PMF`), `innerProductBool`,
   Lindsey's lemma `lindsey_innerProductBool`, `discrepancy_innerProductBool_le`,
   `discrepancy_innerProductBool_pos`, and `randCommComplexity_innerProductBool_lowerBound`
   (`n / 2 + log₂(1 - 2ε) ≤ R_ε(IP_n)`).
-/

public section

namespace Computability.RazborovYaoKleene

open CommunicationComplexity

/-! ### 1. Deterministic and Public-Coin Communication Protocol Trees -/

/-- Canonical two-party deterministic communication protocol tree on `X × Y` with leaf outputs in
`Z`, abbreviating `CommunicationComplexity.CommTree`. -/
abbrev CommunicationProtocolTree (X Y Z : Type*) :=
  CommunicationComplexity.CommTree X Y Z

/-- Minimum depth of a deterministic communication protocol tree computing a total function
`f : X × Y → Z`. -/
noncomputable def detCommComplexity {X Y Z : Type*} (f : X × Y → Z) : ℕ :=
  CommunicationComplexity.classicalComplexity (some ∘ f)

/-- Definitional unfolding of `detCommComplexity`. -/
theorem detCommComplexity_def {X Y Z : Type*} (f : X × Y → Z) :
    detCommComplexity f = CommunicationComplexity.classicalComplexity (some ∘ f) := by
  unfold detCommComplexity; rfl

/-- Any deterministic protocol tree computing `f` upper-bounds `detCommComplexity f` by depth. -/
theorem detCommComplexity_le_of_computes {X Y Z : Type*} {f : X × Y → Z}
    {P : CommunicationProtocolTree X Y Z} (hP : P.Computes f) :
    detCommComplexity f ≤ P.depth :=
  CommunicationComplexity.classicalComplexity_le_of_exists
    ⟨P, le_rfl, CommTree.computes_iff_computesPartial.mp hP⟩

/-- If `f` admits a computing protocol tree and every computing protocol tree has depth at least
`b`, then `b ≤ detCommComplexity f`. -/
theorem le_detCommComplexity_of_forall_not {X Y Z : Type*} {f : X × Y → Z} {b : ℕ}
    (hEx : ∃ P : CommunicationProtocolTree X Y Z, P.Computes f)
    (hLow : ∀ P : CommunicationProtocolTree X Y Z, P.Computes f → b ≤ P.depth) :
    b ≤ detCommComplexity f := by
  rcases hEx with ⟨P₀, hP₀⟩
  refine CommunicationComplexity.le_classicalComplexity_of_forall_not
    ⟨P₀, le_rfl, CommTree.computes_iff_computesPartial.mp hP₀⟩ fun d _ ⟨P, _, hPc⟩ ↦ ?_
  have := hLow P (CommTree.computes_iff_computesPartial.mpr hPc); omega

/-- Deterministic tree complexity is bounded above by round-oblivious interactive complexity. -/
theorem detCommComplexity_le_commComplexity {X Y Z : Type*} (f : X × Y → Z) :
    detCommComplexity f ≤ CommunicationComplexity.commComplexity f :=
  CommunicationComplexity.classicalComplexity_le_commComplexity f

/-- Constant functions have deterministic tree communication complexity `0`. -/
theorem detCommComplexity_eq_zero_of_const {X Y Z : Type*} {f : X × Y → Z} (z₀ : Z)
    (hf : ∀ p, f p = z₀) : detCommComplexity f = 0 :=
  Nat.eq_zero_of_le_zero <|
    detCommComplexity_le_of_computes (P := CommTree.leaf z₀) fun x y ↦ (hf (x, y)).symm

/-- Every total function on finite domains with nonempty codomain is computed by an optimal
deterministic communication protocol tree of depth `detCommComplexity f`. -/
theorem exists_tree_computes_eq_detCommComplexity {X Y Z : Type*} [Finite X] [Finite Y]
    [Nonempty Z] (f : X × Y → Z) :
    ∃ P : CommunicationProtocolTree X Y Z, P.Computes f ∧ P.depth = detCommComplexity f := by
  classical
  have : Fintype X := Fintype.ofFinite X; have : Fintype Y := Fintype.ofFinite Y
  let P₀ : CommunicationProtocolTree X Y Z :=
    (InteractiveProtocol.ofFiniteFun (fun x y ↦ f (x, y))).toCommTree
  have hP₀ : P₀.Computes f := InteractiveProtocol.computes_toCommTree_iff.mpr fun x y ↦
    InteractiveProtocol.ofFiniteFun_run (fun x y ↦ f (x, y)) x y
  have hne : {d : ℕ | HasClassicalComplexity (some ∘ f) d}.Nonempty :=
    ⟨P₀.depth, P₀, le_rfl, CommTree.computes_iff_computesPartial.mp hP₀⟩
  rcases Nat.sInf_mem hne with ⟨P, hPd, hPc⟩
  have hComp : P.Computes f := CommTree.computes_iff_computesPartial.mpr hPc
  exact ⟨P, hComp, le_antisymm hPd (detCommComplexity_le_of_computes hComp)⟩

/-- Positive and negative non-vacuity witnesses for deterministic communication trees: the first
projection on `Bool × Bool` has depth `1` and cannot be computed in depth `0`. -/
theorem exists_detCommComplexity_witness :
    (∃ P : CommunicationProtocolTree Bool Bool Bool,
        P.depth = 1 ∧ P.Computes (Prod.fst : Bool × Bool → Bool)) ∧
      (∀ P : CommunicationProtocolTree Bool Bool Bool,
        P.depth = 0 → ¬ P.Computes (Prod.fst : Bool × Bool → Bool)) ∧
      detCommComplexity (Prod.fst : Bool × Bool → Bool) = 1 := by
  let P : CommunicationProtocolTree Bool Bool Bool :=
    CommTree.alice id (CommTree.leaf false) (CommTree.leaf true)
  have hP : P.Computes (Prod.fst : Bool × Bool → Bool) := fun x _ ↦ by cases x <;> rfl
  have hno0 : ∀ Q : CommunicationProtocolTree Bool Bool Bool,
      Q.depth = 0 → ¬ Q.Computes (Prod.fst : Bool × Bool → Bool) := by
    intro Q hQ0 hQc
    cases Q with
    | leaf l =>
      have h0 := hQc false false; have h1 := hQc true false
      simp only [CommTree.runGlobal_eq, CommTree.reachLabel_leaf] at h0 h1
      exact Bool.false_ne_true (h0.symm.trans h1)
    | alice _ _ _ | bob _ _ _ => simp at hQ0
  refine ⟨⟨P, rfl, hP⟩, hno0, le_antisymm (detCommComplexity_le_of_computes hP) ?_⟩
  refine le_detCommComplexity_of_forall_not ⟨P, hP⟩ fun Q hQ ↦ ?_
  by_contra hlt; exact hno0 Q (by omega) hQ

/-- A public-coin randomized two-party communication protocol tree: a probability distribution over
shared random seeds `R` selecting a deterministic `CommunicationProtocolTree` for each seed. -/
@[ext]
structure PublicCoinProtocolTree (X Y Z R : Type*) where
  /-- Public-coin probability distribution over random seeds `R`. -/
  dist : PMF R
  /-- Deterministic protocol tree executed on each seed `r : R`. -/
  tree : R → CommunicationProtocolTree X Y Z

/-- A public-coin protocol tree computes `f` with worst-case error at most `ε` if for every input
`(x, y)`, the probability of miscomputing `f (x, y)` is at most `ε`. -/
def PublicCoinProtocolTree.ComputesWithError {X Y Z R : Type*}
    (π : PublicCoinProtocolTree X Y Z R) (f : X × Y → Z) (ε : ℝ) : Prop :=
  ∀ x y, (π.dist.toOuterMeasure {r | (π.tree r).reachLabel x y ≠ f (x, y)}).toReal ≤ ε

/-- Definitional unfolding of `PublicCoinProtocolTree.ComputesWithError`. -/
theorem PublicCoinProtocolTree.computesWithError_def {X Y Z R : Type*}
    (π : PublicCoinProtocolTree X Y Z R) (f : X × Y → Z) (ε : ℝ) :
    π.ComputesWithError f ε =
      ∀ x y, (π.dist.toOuterMeasure {r | (π.tree r).reachLabel x y ≠ f (x, y)}).toReal ≤ ε := by
  unfold PublicCoinProtocolTree.ComputesWithError; rfl

/-- Characterization of `PublicCoinProtocolTree.ComputesWithError`. -/
@[simp, grind =]
theorem PublicCoinProtocolTree.computesWithError_iff {X Y Z R : Type*}
    {π : PublicCoinProtocolTree X Y Z R} {f : X × Y → Z} {ε : ℝ} :
    π.ComputesWithError f ε ↔
      ∀ x y, (π.dist.toOuterMeasure {r | (π.tree r).reachLabel x y ≠ f (x, y)}).toReal ≤ ε := by
  rw [PublicCoinProtocolTree.computesWithError_def]

/-- Error-bound monotonicity of `PublicCoinProtocolTree.ComputesWithError`. -/
theorem PublicCoinProtocolTree.ComputesWithError.mono {X Y Z R : Type*}
    {π : PublicCoinProtocolTree X Y Z R} {f : X × Y → Z} {ε₁ ε₂ : ℝ}
    (h : π.ComputesWithError f ε₁) (hε : ε₁ ≤ ε₂) : π.ComputesWithError f ε₂ := by
  rw [PublicCoinProtocolTree.computesWithError_iff] at h ⊢
  exact fun x y ↦ (h x y).trans hε

/-- Existence of a finite-seed public-coin protocol tree of depth at most `d` computing `f` with
error at most `ε`. -/
def HasPublicCoinDepth {X Y Z : Type*} (f : X × Y → Z) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (π : PublicCoinProtocolTree X Y Z R),
    (∀ r, (π.tree r).depth ≤ d) ∧ π.ComputesWithError f ε

/-- Definitional unfolding of `HasPublicCoinDepth`. -/
theorem hasPublicCoinDepth_def {X Y Z : Type*} (f : X × Y → Z) (ε : ℝ) (d : ℕ) :
    HasPublicCoinDepth f ε d =
      ∃ (R : Type) (_ : Fintype R) (π : PublicCoinProtocolTree X Y Z R),
        (∀ r, (π.tree r).depth ≤ d) ∧ π.ComputesWithError f ε := by
  unfold HasPublicCoinDepth; rfl

/-- Characterization of `HasPublicCoinDepth`. -/
@[simp, grind =]
theorem hasPublicCoinDepth_iff {X Y Z : Type*} {f : X × Y → Z} {ε : ℝ} {d : ℕ} :
    HasPublicCoinDepth f ε d ↔
      ∃ (R : Type) (_ : Fintype R) (π : PublicCoinProtocolTree X Y Z R),
        (∀ r, (π.tree r).depth ≤ d) ∧ π.ComputesWithError f ε := by
  rw [hasPublicCoinDepth_def]

/-- Monotonicity of `HasPublicCoinDepth` in depth and error tolerance. -/
theorem HasPublicCoinDepth.mono {X Y Z : Type*} {f : X × Y → Z} {ε₁ ε₂ : ℝ} {d₁ d₂ : ℕ}
    (h : HasPublicCoinDepth f ε₁ d₁) (hε : ε₁ ≤ ε₂) (hd : d₁ ≤ d₂) :
    HasPublicCoinDepth f ε₂ d₂ := by
  rw [hasPublicCoinDepth_iff] at h ⊢
  rcases h with ⟨R, hFin, π, hdepth, herr⟩
  exact ⟨R, hFin, π, fun r ↦ (hdepth r).trans hd, herr.mono hε⟩

/-- Public-coin randomized communication complexity of `f` at worst-case error tolerance `ε`. -/
noncomputable def randCommComplexity {X Y Z : Type*} (f : X × Y → Z) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | HasPublicCoinDepth f ε d}

/-- Definitional unfolding of `randCommComplexity`. -/
theorem randCommComplexity_def {X Y Z : Type*} (f : X × Y → Z) (ε : ℝ) :
    randCommComplexity f ε = sInf {d : ℕ | HasPublicCoinDepth f ε d} := by
  unfold randCommComplexity; rfl

/-- Universe-polymorphic transport: any public-coin protocol tree over any finite seed type `R`
in any universe upper-bounds `randCommComplexity f ε`. -/
theorem randCommComplexity_le_of_fintype {X Y Z R : Type*} [Finite R]
    {f : X × Y → Z} {ε : ℝ} {d : ℕ} (π : PublicCoinProtocolTree X Y Z R)
    (hd : ∀ r, (π.tree r).depth ≤ d) (hErr : π.ComputesWithError f ε) :
    randCommComplexity f ε ≤ d := by
  have : Fintype R := Fintype.ofFinite R
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let π' : PublicCoinProtocolTree X Y Z (Fin (Fintype.card R)) :=
    { dist := π.dist.map e, tree := fun i ↦ π.tree (e.symm i) }
  have hErr' : π'.ComputesWithError f ε := by
    rw [PublicCoinProtocolTree.computesWithError_iff] at hErr ⊢; intro x y
    have hpre : e ⁻¹' {i | (π.tree (e.symm i)).reachLabel x y ≠ f (x, y)} =
        {r | (π.tree r).reachLabel x y ≠ f (x, y)} := by ext r; simp [e.symm_apply_apply]
    change ((π.dist.map e).toOuterMeasure
      {i | (π.tree (e.symm i)).reachLabel x y ≠ f (x, y)}).toReal ≤ ε
    rw [PMF.toOuterMeasure_map_apply, hpre]; exact hErr x y
  rw [randCommComplexity_def]
  exact Nat.sInf_le ⟨Fin (Fintype.card R), inferInstance, π', fun i ↦ hd (e.symm i), hErr'⟩

private lemma hasPublicCoinDepth_of_det_tree {X Y Z : Type*} {f : X × Y → Z} {ε : ℝ}
    (hε : 0 ≤ ε) {P : CommunicationProtocolTree X Y Z} (hP : P.Computes f) :
    HasPublicCoinDepth f ε P.depth := by
  let π : PublicCoinProtocolTree X Y Z Unit := { dist := PMF.pure (), tree := fun _ ↦ P }
  rw [hasPublicCoinDepth_iff]; refine ⟨Unit, inferInstance, π, fun _ ↦ le_rfl, ?_⟩
  rw [PublicCoinProtocolTree.computesWithError_iff]; intro x y
  have hreach : P.reachLabel x y = f (x, y) := by simpa [CommTree.runGlobal_eq] using hP x y
  have hempty : {r : Unit | (π.tree r).reachLabel x y ≠ f (x, y)} = ∅ := by
    ext r; simp [π, hreach]
  rw [hempty]; simpa [MeasureTheory.OuterMeasure.empty] using hε

/-- Public-coin randomized communication complexity is bounded above by deterministic tree
communication complexity for every `ε ≥ 0` on finite domains with nonempty codomain. -/
theorem randCommComplexity_le_detCommComplexity {X Y Z : Type*} [Finite X] [Finite Y]
    [Nonempty Z] (f : X × Y → Z) {ε : ℝ} (hε : 0 ≤ ε) :
    randCommComplexity f ε ≤ detCommComplexity f := by
  rcases exists_tree_computes_eq_detCommComplexity f with ⟨P, hP, hdepth⟩
  rw [← hdepth, randCommComplexity_def]; exact Nat.sInf_le (hasPublicCoinDepth_of_det_tree hε hP)

/-- Antitonicity of `randCommComplexity` in the error tolerance `ε`. -/
theorem randCommComplexity_anti {X Y Z : Type*} {f : X × Y → Z} {ε₁ ε₂ : ℝ}
    (hEx : ∃ d, HasPublicCoinDepth f ε₁ d) (hε : ε₁ ≤ ε₂) :
    randCommComplexity f ε₂ ≤ randCommComplexity f ε₁ := by
  have hne : {d : ℕ | HasPublicCoinDepth f ε₁ d}.Nonempty := hEx
  have hmem : HasPublicCoinDepth f ε₁ (randCommComplexity f ε₁) := by
    rw [randCommComplexity_def]; exact Nat.sInf_mem hne
  rw [randCommComplexity_def]; exact Nat.sInf_le (hmem.mono hε le_rfl)

/-- Antitonicity of `randCommComplexity` on finite domains with nonempty codomain. -/
theorem randCommComplexity_anti_finite {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (f : X × Y → Z) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    randCommComplexity f ε₂ ≤ randCommComplexity f ε₁ := by
  rcases exists_tree_computes_eq_detCommComplexity f with ⟨P, hP, _⟩
  exact randCommComplexity_anti ⟨P.depth, hasPublicCoinDepth_of_det_tree hε₁ hP⟩ hε

private lemma pmf_toOuterMeasure_toReal_eq_sum {R : Type*} [Fintype R] (p : PMF R)
    (P : R → Prop) [DecidablePred P] :
    (p.toOuterMeasure {r | P r}).toReal = ∑ r : R, if P r then (p r).toReal else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hfin : ∀ r ∈ (Finset.univ : Finset R), {r | P r}.indicator p r ≠ ⊤ := fun r _ ↦ by
    by_cases hr : P r
    · simp only [Set.indicator_of_mem hr]; exact p.apply_ne_top r
    · simp [Set.indicator_of_notMem hr]
  rw [ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : P r <;> simp [hr]

/-- Non-vacuity witness for `PublicCoinProtocolTree`: `Prod.fst` admits a depth-1 public-coin
protocol tree with error `0 ≤ 1 / 4`, whereas no depth-0 public-coin protocol tree computes it
with error `≤ 1 / 4`. -/
theorem exists_publicCoinProtocolTree_witness :
    HasPublicCoinDepth (Prod.fst : Bool × Bool → Bool) (1 / 4) 1 ∧
      ¬ HasPublicCoinDepth (Prod.fst : Bool × Bool → Bool) (1 / 4) 0 := by
  constructor
  · let P : CommunicationProtocolTree Bool Bool Bool :=
      CommTree.alice id (CommTree.leaf false) (CommTree.leaf true)
    exact hasPublicCoinDepth_of_det_tree (by norm_num) (P := P) (fun x _ ↦ by cases x <;> rfl)
  · rw [hasPublicCoinDepth_iff]; rintro ⟨R, hFin, π, hdepth, hErr⟩
    classical
    rw [PublicCoinProtocolTree.computesWithError_iff] at hErr
    have h0 := hErr false false; have h1 := hErr true false
    rw [pmf_toOuterMeasure_toReal_eq_sum] at h0 h1
    have hconst : ∀ r : R,
        (π.tree r).reachLabel false false = (π.tree r).reachLabel true false := fun r ↦ by
      have hd := hdepth r
      cases ht : π.tree r with
      | leaf _ => simp
      | alice _ _ _ | bob _ _ _ => simp [ht] at hd
    have hsum1 :
        (∑ r : R, if (π.tree r).reachLabel false false ≠ false then (π.dist r).toReal else 0) +
        (∑ r : R, if (π.tree r).reachLabel true false ≠ true then (π.dist r).toReal else 0) =
          ∑ r : R, (π.dist r).toReal := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hconst r]; cases (π.tree r).reachLabel false false <;> simp
    rw [PMF.sum_toReal_eq_one π.dist] at hsum1; linarith

/-! ### 2. Combinatorial-Rectangle Leaf Partition and Fooling-Set Lower Bounds -/

/-- Exact combinatorial-rectangle leaf partition of a deterministic communication protocol tree:
if `P` computes `f`, then `P` has at most `2 ^ P.depth` leaves, whose leaf regions are
combinatorial rectangles, `f`-monochromatic, pairwise disjoint, and uniquely cover `X × Y`. -/
theorem protocolLeaves_monochromaticRectangle_partition {X Y Z : Type*}
    (P : CommunicationProtocolTree X Y Z) {f : X × Y → Z} (hP : P.Computes f) :
    P.numLeaves ≤ 2 ^ P.depth ∧
      (∀ i : Fin P.numLeaves,
        CommunicationComplexity.IsCombRectangle
          ((P.leafRegions i).1 ×ˢ (P.leafRegions i).2.1)) ∧
      (∀ i : Fin P.numLeaves,
        CommunicationComplexity.IsMonochromatic f
          ((P.leafRegions i).1 ×ˢ (P.leafRegions i).2.1)) ∧
      Pairwise (fun i j : Fin P.numLeaves ↦
        Disjoint ((P.leafRegions i).1 ×ˢ (P.leafRegions i).2.1)
          ((P.leafRegions j).1 ×ˢ (P.leafRegions j).2.1)) ∧
      (∀ x : X, ∀ y : Y,
        ∃! i : Fin P.numLeaves, (x, y) ∈ (P.leafRegions i).1 ×ˢ (P.leafRegions i).2.1) := by
  refine ⟨P.numLeaves_le_two_pow, fun _ ↦ isCombRectangle_prod _ _, ?_,
    P.pairwise_disjoint_leafRegions, fun x y ↦ by
      simpa only [Set.mem_prod] using P.existsUnique_leafRegions x y⟩
  intro i; rw [isMonochromatic_iff]; rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp₁ hp₂
  have h1 := hP x₁ y₁; have h2 := hP x₂ y₂; rw [CommTree.runGlobal_eq] at h1 h2
  exact h1.symm.trans ((P.reachLabel_eq_of_mem_leafRegions hp₁.1 hp₁.2).trans
    ((P.reachLabel_eq_of_mem_leafRegions hp₂.1 hp₂.2).symm.trans h2))

/-- Fooling-set cardinality lower bound for deterministic protocol trees: every fooling set `S`
satisfies `S.card ≤ 2 ^ detCommComplexity f`. -/
theorem card_foolingSet_le_two_pow_detCommComplexity {X Y Z : Type*} [Finite X] [Finite Y]
    {f : X × Y → Z} {S : Finset (X × Y)}
    (hS : CommunicationComplexity.IsFoolingSet f (S : Set (X × Y))) :
    S.card ≤ 2 ^ detCommComplexity f := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, _⟩
  · simp
  · have : Nonempty Z := ⟨f p⟩
    rcases exists_tree_computes_eq_detCommComplexity f with ⟨P, hP, hdepth⟩
    rw [← hdepth]
    exact CommunicationComplexity.card_crossFoolingSet_le_two_pow
      ⟨P, le_rfl, CommTree.computes_iff_computesPartial.mp hP⟩ hS.isCrossFoolingSet

private lemma logb_two_nat_le_of_le_two_pow {m d : ℕ} (h : m ≤ 2 ^ d) :
    Real.logb 2 (m : ℝ) ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.logb_zero]; positivity
  · have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr hm) (by exact_mod_cast h : (m : ℝ) ≤ (2 : ℝ) ^ d)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- Logarithmic fooling-set lower bound: `log₂ |S| ≤ detCommComplexity f`. -/
theorem logb_card_foolingSet_le_detCommComplexity {X Y Z : Type*} [Finite X] [Finite Y]
    {f : X × Y → Z} {S : Finset (X × Y)}
    (hS : CommunicationComplexity.IsFoolingSet f (S : Set (X × Y))) :
    Real.logb 2 (S.card : ℝ) ≤ (detCommComplexity f : ℝ) :=
  logb_two_nat_le_of_le_two_pow (card_foolingSet_le_two_pow_detCommComplexity hS)

/-- Refined fooling-set lower bound for value-specific fooling sets: if `S` is a fooling set at
output `z₀` and `f` also attains some value `≠ z₀`, then `S.card + 1 ≤ 2 ^ detCommComplexity f`. -/
theorem card_foolingSetForVal_add_one_le_two_pow_detCommComplexity {X Y Z : Type*}
    [Finite X] [Finite Y] {f : X × Y → Z} {z₀ : Z} {S : Finset (X × Y)}
    (hS : CommunicationComplexity.IsFoolingSetForVal f z₀ (S : Set (X × Y)))
    (hne : ∃ p₀, f p₀ ≠ z₀) :
    S.card + 1 ≤ 2 ^ detCommComplexity f := by
  classical
  rcases hne with ⟨p₀, hp₀⟩; have : Nonempty Z := ⟨z₀⟩
  rcases exists_tree_computes_eq_detCommComplexity f with ⟨P, hP, hdepth⟩
  rw [← hdepth]; have hpart := protocolLeaves_monochromaticRectangle_partition P hP
  let φ : X × Y → Fin P.numLeaves := fun p ↦ P.leafIndex p.1 p.2
  have hinj : Set.InjOn φ (S : Set (X × Y)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hsub := subsingleton_inter_of_isCombRectangle_of_isFoolingSet
      (hpart.2.1 (φ p₁)) (hpart.2.2.1 (φ p₁)) ⟨z₀, hS⟩
    exact hsub ⟨P.mem_leafRegions_leafIndex p₁.1 p₁.2, hp₁⟩
      ⟨by rw [heq]; exact P.mem_leafRegions_leafIndex p₂.1 p₂.2, hp₂⟩
  have hval : ∀ p : X × Y, (P.leafRegions (φ p)).2.2 = f p := fun p ↦ by
    have hm := P.mem_leafRegions_leafIndex p.1 p.2
    have hc := hP p.1 p.2; rw [CommTree.runGlobal_eq] at hc
    exact (P.reachLabel_eq_of_mem_leafRegions hm.1 hm.2).symm.trans hc
  have hnotmem : φ p₀ ∉ S.image φ := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨p, hpS, hpEq⟩
    exact hp₀ ((hval p₀).symm.trans (by rw [← hpEq, hval p, hS.1 p (Finset.mem_coe.mpr hpS)]))
  have hle_leaves : S.card + 1 ≤ P.numLeaves := by
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_insert_of_notMem hnotmem]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin P.numLeaves)
  exact hle_leaves.trans P.numLeaves_le_two_pow

private lemma add_one_le_of_two_pow_add_one_le_two_pow {n d : ℕ} (h : 2 ^ n + 1 ≤ 2 ^ d) :
    n + 1 ≤ d := by
  have hnd : n < d := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  omega

private lemma commComplexity_bitString_le (n : ℕ)
    (f : (Fin n → Bool) × (Fin n → Bool) → Bool) : commComplexity f ≤ n + 1 := by
  calc commComplexity f
      ≤ Nat.clog 2 (Fintype.card (Fin n → Bool)) + Nat.clog 2 (Fintype.card Bool) :=
        commComplexity_le_clog_of_fintype_codomain f
    _ = n + 1 := by
        have hc2 : Nat.clog 2 2 = 1 := by decide
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Nat.clog_pow _ _ (by norm_num : 1 < 2), hc2]

/-- Deterministic tree complexity of `eqBitString 0` is `0`. -/
theorem detCommComplexity_eqBitString_zero : detCommComplexity (eqBitString 0) = 0 :=
  detCommComplexity_eq_zero_of_const true fun ⟨_, _⟩ ↦ by
    rw [eqBitString_apply, decide_eq_true_eq]; funext i; exact Fin.elim0 i

/-- Exact deterministic tree complexity of `n`-bit equality for `1 ≤ n`: `D(EQ_n) = n + 1`. -/
theorem detCommComplexity_eqBitString_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    detCommComplexity (eqBitString n) = n + 1 := by
  refine le_antisymm
    ((detCommComplexity_le_commComplexity _).trans (commComplexity_bitString_le n _)) ?_
  apply add_one_le_of_two_pow_add_one_le_two_pow; rw [← card_diagFinset_fin_bool n]
  refine card_foolingSetForVal_add_one_le_two_pow_detCommComplexity (z₀ := true)
    (by rw [coe_diagFinset]; exact isFoolingSetForVal_diagSet (Fin n → Bool)) ?_
  refine ⟨(fun _ ↦ false, fun _ ↦ true), ?_⟩
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩)
  simp [eqBitString_apply, hne]

/-- Exact round-oblivious interactive complexity of `n`-bit equality for `1 ≤ n`:
`commComplexity (eqBitString n) = n + 1`. -/
theorem commComplexity_eqBitString_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    CommunicationComplexity.commComplexity (eqBitString n) = n + 1 :=
  le_antisymm (commComplexity_bitString_le n _) <| by
    rw [← detCommComplexity_eqBitString_of_one_le hn]
    exact detCommComplexity_le_commComplexity _

/-- Deterministic tree complexity of `disjFn 0` is `0`. -/
theorem detCommComplexity_disjFn_zero : detCommComplexity (disjFn 0) = 0 :=
  detCommComplexity_eq_zero_of_const true fun ⟨_, _⟩ ↦ by
    rw [disjFn_apply, decide_eq_true_eq, Finset.disjoint_left]; intro i; exact Fin.elim0 i

/-- Exact deterministic tree complexity of `disjFn n` for `1 ≤ n`: `D(DISJ_n) = n + 1`. -/
theorem detCommComplexity_disjFn_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    detCommComplexity (disjFn n) = n + 1 := by
  refine le_antisymm
    ((detCommComplexity_le_commComplexity _).trans_eq (commComplexity_disjFn_of_one_le hn)) ?_
  apply add_one_le_of_two_pow_add_one_le_two_pow
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.image fun A : Finset (Fin n) ↦ (A, Aᶜ)
  have hcard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [← hcard]
  refine card_foolingSetForVal_add_one_le_two_pow_detCommComplexity (z₀ := true) (S :=
    S) ⟨?_, ?_⟩ ?_
  · intro p hp; rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨A, _, rfl⟩
    exact (disjFn_eq_true_iff n A Aᶜ).mpr disjoint_compl_right
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨A, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨B, _, rfl⟩
    by_contra hboth; push Not at hboth
    have h1 := (disjFn_eq_true_iff n A Bᶜ).mp hboth.1
    have h2 := (disjFn_eq_true_iff n B Aᶜ).mp hboth.2
    have hAB : A = B := Finset.Subset.antisymm
      (fun x hx ↦ by by_contra h; exact Finset.disjoint_left.mp h1 hx (Finset.mem_compl.mpr h))
      (fun x hx ↦ by by_contra h; exact Finset.disjoint_left.mp h2 hx (Finset.mem_compl.mpr h))
    exact hne (by subst hAB; rfl)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨(Finset.univ, Finset.univ), ?_⟩
    have hnd : ¬ Disjoint (Finset.univ : Finset (Fin n)) Finset.univ := fun h ↦
      Finset.disjoint_left.mp h (Finset.mem_univ ⟨0, hn⟩) (Finset.mem_univ _)
    rw [disjFn_apply, decide_eq_false_iff_not.mpr hnd]; exact Bool.false_ne_true

/-- Deterministic tree complexity of `setDisjointness 0` is `0`. -/
theorem detCommComplexity_setDisjointness_zero :
    detCommComplexity (setDisjointness 0) = 0 :=
  detCommComplexity_eq_zero_of_const false fun ⟨_, _⟩ ↦
    setDisjointness_eq_false_iff.mpr fun i ↦ Fin.elim0 i

/-- Exact deterministic tree complexity of `setDisjointness n` for `1 ≤ n`:
`detCommComplexity (setDisjointness n) = n + 1`. -/
theorem detCommComplexity_setDisjointness_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    detCommComplexity (setDisjointness n) = n + 1 := by
  refine le_antisymm
    ((detCommComplexity_le_commComplexity _).trans (commComplexity_bitString_le n _)) ?_
  apply add_one_le_of_two_pow_add_one_le_two_pow
  have hcard : (complementPairFinset (Fin n)).card = 2 ^ n := by
    rw [card_complementPairFinset, Fintype.card_fin]
  rw [← hcard]
  refine card_foolingSetForVal_add_one_le_two_pow_detCommComplexity (z₀ := false)
    (S := complementPairFinset (Fin n)) ?_ ?_
  · rw [setDisjointness_def]
    exact isFoolingSetForVal_setIntersectIndicator_false.mono fun p hp ↦ by
      rw [Finset.mem_coe, mem_complementPairFinset] at hp; exact hp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨(fun _ ↦ true, fun _ ↦ true), ?_⟩
    have ht : setDisjointness n (fun _ ↦ true, fun _ ↦ true) = true :=
      setDisjointness_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl, rfl⟩
    rw [ht]; exact Bool.false_ne_true.symm

/-! ### 3. Mehlhorn--Schmidt Matrix-Rank Lower Bound -/

/-- Communication matrix of a Boolean function `f : X × Y → Bool` over a `{0, 1}`-carrier `F`. -/
def commMatrix (F : Type*) [Zero F] [One F] {X Y : Type*} (f : X × Y → Bool) : Matrix X Y F :=
  Matrix.of fun x y ↦ if f (x, y) then (1 : F) else 0

/-- Definitional unfolding of `commMatrix`. -/
theorem commMatrix_def (F : Type*) [Zero F] [One F] {X Y : Type*} (f : X × Y → Bool) :
    commMatrix F f = Matrix.of (fun x y ↦ if f (x, y) then (1 : F) else 0) := by
  unfold commMatrix; rfl

/-- Entry evaluation of `commMatrix`. -/
@[simp, grind =]
theorem commMatrix_apply (F : Type*) [Zero F] [One F] {X Y : Type*} (f : X × Y → Bool)
    (x : X) (y : Y) : commMatrix F f x y = if f (x, y) then (1 : F) else 0 := by
  rw [commMatrix_def]; rfl

private lemma rank_smul_le {X Y F : Type*} [Fintype Y] [Field F] (c : F) (A : Matrix X Y F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
  · simp only [Matrix.rank]; refine Submodule.finrank_mono ?_; rintro v ⟨w, rfl⟩
    refine ⟨c • w, ?_⟩; ext x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma rank_sum_le {ι X Y F : Type*} [Fintype Y] [Field F]
    (s : Finset ι) (M : ι → Matrix X Y F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (M a) (∑ i ∈ s, M i)).trans (Nat.add_le_add_left ih _)

/-- General Mehlhorn--Schmidt rank lower bound: for any matrix `M : Matrix X Y F` over a field `F`,
`M.rank ≤ 2 ^ detCommComplexity (Function.uncurry M)`. -/
theorem rank_le_two_pow_detCommComplexity {X Y F : Type*} [Finite X] [Fintype Y] [Field F]
    (M : Matrix X Y F) :
    M.rank ≤ 2 ^ detCommComplexity (Function.uncurry M) := by
  classical
  rcases exists_tree_computes_eq_detCommComplexity (Function.uncurry M) with ⟨P, hP, hdepth⟩
  rw [← hdepth]
  let R : Fin P.numLeaves → Matrix X Y F := fun i ↦
    (P.leafRegions i).2.2 • Matrix.rectMatrix (R := F) (P.leafRegions i).1 (P.leafRegions i).2.1
  have hdecomp : M = ∑ i : Fin P.numLeaves, R i := by
    ext x y; rw [Matrix.sum_apply]
    rcases P.existsUnique_leafRegions x y with ⟨i₀, hi₀, hi₀_uniq⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [R, Matrix.smul_apply, smul_eq_mul,
        Matrix.rectMatrix_apply_of_mem hi₀.1 hi₀.2, mul_one]
      have hc := hP x y; rw [CommTree.runGlobal_eq] at hc
      exact (hc.symm.trans (P.reachLabel_eq_of_mem_leafRegions hi₀.1 hi₀.2))
    · intro i _ hne
      have hnot : ¬ (x ∈ (P.leafRegions i).1 ∧ y ∈ (P.leafRegions i).2.1) :=
        fun h ↦ hne (hi₀_uniq i h)
      simp [R, Matrix.rectMatrix_apply_of_not_mem hnot]
    · intro habs; exact absurd (Finset.mem_univ i₀) habs
  calc M.rank
      = (∑ i : Fin P.numLeaves, R i).rank := by rw [hdecomp]
    _ ≤ ∑ i : Fin P.numLeaves, (R i).rank := rank_sum_le Finset.univ R
    _ ≤ ∑ _i : Fin P.numLeaves, 1 :=
        Finset.sum_le_sum fun i _ ↦ (rank_smul_le _ _).trans (Matrix.rectMatrix_rank_le_one _ _)
    _ = P.numLeaves := by simp
    _ ≤ 2 ^ P.depth := P.numLeaves_le_two_pow

/-- Rank lower bound for the Boolean communication matrix `commMatrix F f`. -/
theorem rank_commMatrix_le_two_pow_detCommComplexity {X Y F : Type*} [Finite X] [Fintype Y]
    [Field F] (f : X × Y → Bool) :
    (commMatrix F f).rank ≤ 2 ^ detCommComplexity f := by
  have hle : detCommComplexity (Function.uncurry (commMatrix F f)) ≤ detCommComplexity f := by
    have : Fintype X := Fintype.ofFinite X
    rcases exists_tree_computes_eq_detCommComplexity f with ⟨P, hP, hdepth⟩
    let φ : Bool → F := fun b ↦ if b then 1 else 0
    have hPm : (P.mapLeaves φ).Computes (Function.uncurry (commMatrix F f)) := fun x y ↦ by
      have hc := hP x y; rw [CommTree.runGlobal_eq] at hc ⊢
      rw [CommTree.reachLabel_mapLeaves, hc]; rfl
    exact (detCommComplexity_le_of_computes hPm).trans_eq ((P.depth_mapLeaves φ).trans hdepth)
  exact (rank_le_two_pow_detCommComplexity (commMatrix F f)).trans
    (Nat.pow_le_pow_right (by norm_num) hle)

/-- **Mehlhorn--Schmidt Log-Rank Lower Bound**: for every Boolean function `f : X × Y → Bool` on
finite domains and every field `F`, `(commMatrix F f).rank ≤ 2 ^ detCommComplexity f` and
`log₂ (rank_F (M_f)) ≤ detCommComplexity f`. -/
theorem mehlhornSchmidt_logRank_lowerBound {X Y F : Type*} [Finite X] [Fintype Y] [Field F]
    (f : X × Y → Bool) :
    (commMatrix F f).rank ≤ 2 ^ detCommComplexity f ∧
      Real.logb 2 ((commMatrix F f).rank : ℝ) ≤ (detCommComplexity f : ℝ) :=
  ⟨rank_commMatrix_le_two_pow_detCommComplexity f,
    logb_two_nat_le_of_le_two_pow (rank_commMatrix_le_two_pow_detCommComplexity f)⟩

/-- General logarithmic rank lower bound for arbitrary field-valued matrices. -/
theorem logb_rank_le_detCommComplexity {X Y F : Type*} [Finite X] [Fintype Y] [Field F]
    (M : Matrix X Y F) :
    Real.logb 2 (M.rank : ℝ) ≤ (detCommComplexity (Function.uncurry M) : ℝ) :=
  logb_two_nat_le_of_le_two_pow (rank_le_two_pow_detCommComplexity M)

/-- Non-vacuity witness for `commMatrix`: `commMatrix F (eqBitString n)` is the identity matrix. -/
theorem commMatrix_eqBitString_eq_one (F : Type*) [Zero F] [One F] (n : ℕ) :
    commMatrix F (eqBitString n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) F) := by
  ext x y; simp [commMatrix_apply, eqBitString_apply, Matrix.one_apply]

/-! ### 4. Aho--Ullman--Yannakakis Upper Bound (`D(f) ≤ 2 + 24 · N^0(f) · N^1(f)`) -/

/-- A `k`-rectangle monochromatic cover of the `b`-fiber `f⁻¹(b)` of `f : X × Y → Bool`. -/
def IsRectCover {X Y : Type*} (f : X × Y → Bool) (b : Bool) (k : ℕ)
    (A : Fin k → Set X) (B : Fin k → Set Y) : Prop :=
  (∀ i : Fin k, ∀ x ∈ A i, ∀ y ∈ B i, f (x, y) = b) ∧
    (∀ x y, f (x, y) = b → ∃ i : Fin k, x ∈ A i ∧ y ∈ B i)

/-- Definitional unfolding of `IsRectCover`. -/
theorem isRectCover_def {X Y : Type*} (f : X × Y → Bool) (b : Bool) (k : ℕ)
    (A : Fin k → Set X) (B : Fin k → Set Y) :
    IsRectCover f b k A B =
      ((∀ i : Fin k, ∀ x ∈ A i, ∀ y ∈ B i, f (x, y) = b) ∧
        (∀ x y, f (x, y) = b → ∃ i : Fin k, x ∈ A i ∧ y ∈ B i)) := by
  unfold IsRectCover; rfl

/-- Characterization of `IsRectCover`. -/
@[simp, grind =]
theorem isRectCover_iff {X Y : Type*} {f : X × Y → Bool} {b : Bool} {k : ℕ}
    {A : Fin k → Set X} {B : Fin k → Set Y} :
    IsRectCover f b k A B ↔
      (∀ i : Fin k, ∀ x ∈ A i, ∀ y ∈ B i, f (x, y) = b) ∧
        (∀ x y, f (x, y) = b → ∃ i : Fin k, x ∈ A i ∧ y ∈ B i) := by
  rw [isRectCover_def]

/-- Minimum number of monochromatic `b`-rectangles covering `f⁻¹(b)`. -/
noncomputable def rectCoverNum {X Y : Type*} (f : X × Y → Bool) (b : Bool) : ℕ :=
  sInf {k : ℕ | ∃ (A : Fin k → Set X) (B : Fin k → Set Y), IsRectCover f b k A B}

/-- Definitional unfolding of `rectCoverNum`. -/
theorem rectCoverNum_def {X Y : Type*} (f : X × Y → Bool) (b : Bool) :
    rectCoverNum f b =
      sInf {k : ℕ | ∃ (A : Fin k → Set X) (B : Fin k → Set Y), IsRectCover f b k A B} := by
  unfold rectCoverNum; rfl

/-- Nondeterministic `b`-communication complexity `N^b(f) = ⌈log₂ C^b(f)⌉`. -/
noncomputable def nondetComm {X Y : Type*} (f : X × Y → Bool) (b : Bool) : ℕ :=
  Nat.clog 2 (rectCoverNum f b)

/-- Definitional unfolding of `nondetComm`. -/
theorem nondetComm_def {X Y : Type*} (f : X × Y → Bool) (b : Bool) :
    nondetComm f b = Nat.clog 2 (rectCoverNum f b) := by
  unfold nondetComm; rfl

/-- Every `b`-fiber on finite domains admits a minimum-size monochromatic rectangle cover. -/
theorem exists_isRectCover_rectCoverNum {X Y : Type*} [Finite X] [Finite Y]
    (f : X × Y → Bool) (b : Bool) :
    ∃ (A : Fin (rectCoverNum f b) → Set X) (B : Fin (rectCoverNum f b) → Set Y),
      IsRectCover f b (rectCoverNum f b) A B := by
  classical
  have : Fintype X := Fintype.ofFinite X; have : Fintype Y := Fintype.ofFinite Y
  let s : Finset (X × Y) := Finset.univ.filter fun p ↦ f p = b
  let e : Fin s.card ≃ {p // p ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hne :
      {k : ℕ | ∃ (A : Fin k → Set X) (B : Fin k → Set Y), IsRectCover f b k A B}.Nonempty := by
    refine ⟨s.card, fun i ↦ {(e i).1.1}, fun i ↦ {(e i).1.2}, ?_, ?_⟩
    · intro i x hx y hy
      rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy
      exact (Finset.mem_filter.mp (e i).2).2
    · intro x y hxy
      refine ⟨e.symm ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩, ?_, ?_⟩ <;> simp
  rw [rectCoverNum_def]; exact Nat.sInf_mem hne

/-- Upper bound on `rectCoverNum` from any explicit cover. -/
theorem rectCoverNum_le_of_isRectCover {X Y : Type*}
    {f : X × Y → Bool} {b : Bool} {k : ℕ} {A : Fin k → Set X} {B : Fin k → Set Y}
    (h : IsRectCover f b k A B) : rectCoverNum f b ≤ k := by
  rw [rectCoverNum_def]; exact Nat.sInf_le ⟨A, B, h⟩

private def aliceSendBits {X Y Z : Type*} :
    ∀ (_m : ℕ), (X → ℕ) → (ℕ → CommunicationProtocolTree X Y Z) →
      CommunicationProtocolTree X Y Z
  | 0, _, cont => cont 0
  | m + 1, choice, cont =>
    CommTree.alice (fun x ↦ decide (choice x % 2 = 1))
      (aliceSendBits m (fun x ↦ choice x / 2) (fun q ↦ cont (2 * q)))
      (aliceSendBits m (fun x ↦ choice x / 2) (fun q ↦ cont (2 * q + 1)))

private lemma reachLabel_aliceSendBits {X Y Z : Type*} :
    ∀ (m : ℕ) (choice : X → ℕ) (cont : ℕ → CommunicationProtocolTree X Y Z) (x : X) (y : Y),
      choice x < 2 ^ m →
      (aliceSendBits m choice cont).reachLabel x y = (cont (choice x)).reachLabel x y
  | 0, choice, cont, x, y, hx => by simp [aliceSendBits, show choice x = 0 by simpa using hx]
  | m + 1, choice, cont, x, y, hx => by
    have hdiv : choice x / 2 < 2 ^ m := by have := Nat.pow_succ 2 m; omega
    simp only [aliceSendBits, CommTree.reachLabel_alice]
    by_cases hmod : choice x % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]
      rw [reachLabel_aliceSendBits m _ _ x y hdiv, show 2 * (choice x / 2) + 1 = choice x by omega]
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [reachLabel_aliceSendBits m _ _ x y hdiv, show 2 * (choice x / 2) = choice x by omega]

private lemma depth_aliceSendBits_le {X Y Z : Type*} :
    ∀ (m d : ℕ) (choice : X → ℕ) (cont : ℕ → CommunicationProtocolTree X Y Z),
      (∀ q, (cont q).depth ≤ d) → (aliceSendBits m choice cont).depth ≤ m + d
  | 0, _, _, cont, hcont => by simpa [aliceSendBits] using hcont 0
  | m + 1, d, choice, cont, hcont => by
    simp only [aliceSendBits, CommTree.depth_alice]
    have h0 := depth_aliceSendBits_le m d (fun x ↦ choice x / 2) _ fun q ↦ hcont (2 * q)
    have h1 := depth_aliceSendBits_le m d (fun x ↦ choice x / 2) _ fun q ↦ hcont (2 * q + 1)
    omega

private def bobSendBits {X Y Z : Type*} :
    ∀ (_m : ℕ), (Y → ℕ) → (ℕ → CommunicationProtocolTree X Y Z) →
      CommunicationProtocolTree X Y Z
  | 0, _, cont => cont 0
  | m + 1, choice, cont =>
    CommTree.bob (fun y ↦ decide (choice y % 2 = 1))
      (bobSendBits m (fun y ↦ choice y / 2) (fun q ↦ cont (2 * q)))
      (bobSendBits m (fun y ↦ choice y / 2) (fun q ↦ cont (2 * q + 1)))

private lemma reachLabel_bobSendBits {X Y Z : Type*} :
    ∀ (m : ℕ) (choice : Y → ℕ) (cont : ℕ → CommunicationProtocolTree X Y Z) (x : X) (y : Y),
      choice y < 2 ^ m →
      (bobSendBits m choice cont).reachLabel x y = (cont (choice y)).reachLabel x y
  | 0, choice, cont, x, y, hy => by simp [bobSendBits, show choice y = 0 by simpa using hy]
  | m + 1, choice, cont, x, y, hy => by
    have hdiv : choice y / 2 < 2 ^ m := by have := Nat.pow_succ 2 m; omega
    simp only [bobSendBits, CommTree.reachLabel_bob]
    by_cases hmod : choice y % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]
      rw [reachLabel_bobSendBits m _ _ x y hdiv, show 2 * (choice y / 2) + 1 = choice y by omega]
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [reachLabel_bobSendBits m _ _ x y hdiv, show 2 * (choice y / 2) = choice y by omega]

private lemma depth_bobSendBits_le {X Y Z : Type*} :
    ∀ (m d : ℕ) (choice : Y → ℕ) (cont : ℕ → CommunicationProtocolTree X Y Z),
      (∀ q, (cont q).depth ≤ d) → (bobSendBits m choice cont).depth ≤ m + d
  | 0, _, _, cont, hcont => by simpa [bobSendBits] using hcont 0
  | m + 1, d, choice, cont, hcont => by
    simp only [bobSendBits, CommTree.depth_bob]
    have h0 := depth_bobSendBits_le m d (fun y ↦ choice y / 2) _ fun q ↦ hcont (2 * q)
    have h1 := depth_bobSendBits_le m d (fun y ↦ choice y / 2) _ fun q ↦ hcont (2 * q + 1)
    omega

private noncomputable def singleZeroRectTree {X Y : Type*} (C : Set X) (D : Set Y) :
    CommunicationProtocolTree X Y Bool := by
  classical
  exact CommTree.alice (fun x ↦ decide (x ∈ C)) (CommTree.leaf true)
    (CommTree.bob (fun y ↦ decide (y ∈ D)) (CommTree.leaf true) (CommTree.leaf false))

private lemma depth_singleZeroRectTree {X Y : Type*} (C : Set X) (D : Set Y) :
    (singleZeroRectTree C D).depth = 2 := by classical simp [singleZeroRectTree]

private lemma reachLabel_singleZeroRectTree {X Y : Type*} (C : Set X) (D : Set Y) (x : X) (y : Y) :
    (singleZeroRectTree C D).reachLabel x y = false ↔ x ∈ C ∧ y ∈ D := by
  classical
  simp only [singleZeroRectTree, CommTree.reachLabel_alice, CommTree.reachLabel_bob,
    CommTree.reachLabel_leaf]
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ D <;> simp [hx, hy]

private lemma reachLabel_baseZeroCover {X Y : Type*} {f : X × Y → Bool} {k₀ : ℕ}
    {C : Fin k₀ → Set X} {D : Fin k₀ → Set Y}
    (h0mono : ∀ j : Fin k₀, ∀ x ∈ C j, ∀ y ∈ D j, f (x, y) = false)
    {J : Finset (Fin k₀)} (hJ1 : J.card ≤ 1) {x : X} {y : Y}
    (hJcov : f (x, y) = false → ∃ j ∈ J, x ∈ C j ∧ y ∈ D j) :
    (if hJ : J.Nonempty then singleZeroRectTree (C hJ.choose) (D hJ.choose)
      else CommTree.leaf true).reachLabel x y = f (x, y) := by
  split_ifs with hJ
  · have hJeq : J = {hJ.choose} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hJ.choose_spec, fun j hj ↦ by
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨j, hj, hJ.choose, hJ.choose_spec, hne⟩; omega⟩
    cases hxy : f (x, y)
    · rcases hJcov hxy with ⟨j, hj, hxj, hyj⟩
      rw [hJeq, Finset.mem_singleton] at hj; subst hj
      exact (reachLabel_singleZeroRectTree _ _ x y).mpr ⟨hxj, hyj⟩
    · cases hres : (singleZeroRectTree (C hJ.choose) (D hJ.choose)).reachLabel x y
      · rcases (reachLabel_singleZeroRectTree _ _ x y).mp hres with ⟨hx, hy⟩
        exact absurd ((h0mono hJ.choose x hx y hy).symm.trans hxy) Bool.false_ne_true
      · rfl
  · cases hxy : f (x, y)
    · rcases hJcov hxy with ⟨j, hj, _, _⟩; exact absurd ⟨j, hj⟩ hJ
    · rfl

private noncomputable def auyTree {X Y : Type*} {k₁ k₀ : ℕ}
    (A : Fin k₁ → Set X) (B : Fin k₁ → Set Y) (C : Fin k₀ → Set X) (D : Fin k₀ → Set Y) :
    ∀ (_m : ℕ), Finset (Fin k₁) → Finset (Fin k₀) → CommunicationProtocolTree X Y Bool
  | 0, _, J => by
    classical
    exact if hJ : J.Nonempty then singleZeroRectTree (C hJ.choose) (D hJ.choose)
      else CommTree.leaf true
  | m + 1, I, J => by
    classical
    exact if J.card ≤ 1 then
      if hJ : J.Nonempty then singleZeroRectTree (C hJ.choose) (D hJ.choose)
      else CommTree.leaf true
    else
      let Irow : Finset (Fin k₁) :=
        I.filter fun i ↦ J.card ≤ 2 * (J.filter fun j ↦ Disjoint (A i) (C j)).card
      let Icol : Finset (Fin k₁) := I \ Irow
      let n₁ : ℕ := Nat.clog 2 k₁
      CommTree.alice (fun x ↦ decide (∃ i ∈ Irow, x ∈ A i))
        (CommTree.bob (fun y ↦ decide (∃ i ∈ Icol, y ∈ B i)) (CommTree.leaf false)
          (bobSendBits n₁ (fun y ↦ if h : ∃ i ∈ Icol, y ∈ B i then h.choose.1 else 0)
            (fun q ↦ if hq : q < k₁ then
              auyTree A B C D m Icol (J.filter fun j ↦ ¬ Disjoint (B ⟨q, hq⟩) (D j))
              else CommTree.leaf false)))
        (aliceSendBits n₁ (fun x ↦ if h : ∃ i ∈ Irow, x ∈ A i then h.choose.1 else 0)
          (fun q ↦ if hq : q < k₁ then
            auyTree A B C D m I (J.filter fun j ↦ ¬ Disjoint (A ⟨q, hq⟩) (C j))
            else CommTree.leaf false))

private lemma depth_auyTree_le {X Y : Type*} {k₁ k₀ : ℕ}
    (A : Fin k₁ → Set X) (B : Fin k₁ → Set Y) (C : Fin k₀ → Set X) (D : Fin k₀ → Set Y) :
    ∀ (m : ℕ) (I : Finset (Fin k₁)) (J : Finset (Fin k₀)),
      (auyTree A B C D m I J).depth ≤ 2 + (2 + Nat.clog 2 k₁) * m
  | 0, _, J => by
    classical
    simp only [auyTree, mul_zero, add_zero]
    split_ifs <;> [rw [depth_singleZeroRectTree]; simp]
  | m + 1, I, J => by
    classical
    simp only [auyTree]; split_ifs
    · rw [depth_singleZeroRectTree]; omega
    · simp
    · simp only [CommTree.depth_alice, CommTree.depth_bob, CommTree.depth_leaf]
      let c := Nat.clog 2 k₁ + (2 + (2 + Nat.clog 2 k₁) * m)
      refine (Nat.add_le_add_left (max_le
        (Nat.add_le_add_left (max_le (Nat.zero_le c)
          (depth_bobSendBits_le _ (2 + (2 + Nat.clog 2 k₁) * m) _ _ fun q ↦ ?_)) 1)
        ((depth_aliceSendBits_le _ (2 + (2 + Nat.clog 2 k₁) * m) _ _ fun q ↦ ?_).trans
          (Nat.le_add_left c 1))) 1).trans ?_
      · split_ifs
        · exact depth_auyTree_le A B C D m _ _
        · simp
      · split_ifs
        · exact depth_auyTree_le A B C D m _ _
        · simp
      · dsimp only [c]; rw [Nat.mul_succ]; omega

private lemma reachLabel_auyTree {X Y : Type*} {f : X × Y → Bool} {k₁ k₀ : ℕ}
    {A : Fin k₁ → Set X} {B : Fin k₁ → Set Y} {C : Fin k₀ → Set X} {D : Fin k₀ → Set Y}
    (h1mono : ∀ i : Fin k₁, ∀ x ∈ A i, ∀ y ∈ B i, f (x, y) = true)
    (h0mono : ∀ j : Fin k₀, ∀ x ∈ C j, ∀ y ∈ D j, f (x, y) = false) :
    ∀ (m : ℕ) (I : Finset (Fin k₁)) (J : Finset (Fin k₀)),
      J.card ≤ 2 ^ m → ∀ (x : X) (y : Y),
        (f (x, y) = true → ∃ i ∈ I, x ∈ A i ∧ y ∈ B i) →
        (f (x, y) = false → ∃ j ∈ J, x ∈ C j ∧ y ∈ D j) →
        (auyTree A B C D m I J).reachLabel x y = f (x, y)
  | 0, _, J, hJcard, x, y, _, hJcov =>
    reachLabel_baseZeroCover h0mono (by simpa using hJcard) hJcov
  | m + 1, I, J, hJcard, x, y, hIcov, hJcov => by
    classical
    simp only [auyTree]
    by_cases hJ1 : J.card ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hJ1 h]; exact reachLabel_baseZeroCover h0mono hJ1 hJcov
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ1]
      set Irow : Finset (Fin k₁) :=
        I.filter fun i ↦ J.card ≤ 2 * (J.filter fun j ↦ Disjoint (A i) (C j)).card
      set Icol : Finset (Fin k₁) := I \ Irow
      rw [CommTree.reachLabel_alice]
      by_cases hA : ∃ i ∈ Irow, x ∈ A i
      · simp only [hA, decide_true, ↓reduceIte]
        have hch : (if h : ∃ i ∈ Irow, x ∈ A i then h.choose.1 else 0) = hA.choose.1 := by
          split_ifs; rfl
        have hi_lt : hA.choose.1 < 2 ^ Nat.clog 2 k₁ :=
          lt_of_lt_of_le hA.choose.2 (Nat.le_pow_clog (by norm_num : 1 < 2) k₁)
        rw [reachLabel_aliceSendBits _ _ _ x y (by rw [hch]; exact hi_lt), hch]
        split_ifs with hq
        · have hrow_card := (Finset.mem_filter.mp hA.choose_spec.1).2
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := J) (p := fun j ↦ Disjoint (A hA.choose) (C j))
          have hJ'_card : (J.filter fun j ↦ ¬ Disjoint (A hA.choose) (C j)).card ≤ 2 ^ m := by
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          refine reachLabel_auyTree h1mono h0mono m I _ hJ'_card x y hIcov fun hxy ↦ ?_
          rcases hJcov hxy with ⟨j, hjJ, hxj, hyj⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, fun hd ↦
            Set.disjoint_left.mp hd hA.choose_spec.2 hxj⟩, hxj, hyj⟩
        · exact absurd hA.choose.2 hq
      · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, CommTree.reachLabel_bob]
        by_cases hB : ∃ i ∈ Icol, y ∈ B i
        · simp only [hB, decide_true, ↓reduceIte]
          have hch : (if h : ∃ i ∈ Icol, y ∈ B i then h.choose.1 else 0) = hB.choose.1 := by
            split_ifs; rfl
          have hi_lt : hB.choose.1 < 2 ^ Nat.clog 2 k₁ :=
            lt_of_lt_of_le hB.choose.2 (Nat.le_pow_clog (by norm_num : 1 < 2) k₁)
          rw [reachLabel_bobSendBits _ _ _ x y (by rw [hch]; exact hi_lt), hch]
          split_ifs with hq
          · have hi_I : hB.choose ∈ I := (Finset.mem_sdiff.mp hB.choose_spec.1).1
            have hi_nr : hB.choose ∉ Irow := (Finset.mem_sdiff.mp hB.choose_spec.1).2
            have hrow_lt : 2 * (J.filter fun j ↦ Disjoint (A hB.choose) (C j)).card < J.card := by
              by_contra hge; exact hi_nr (Finset.mem_filter.mpr ⟨hi_I, Nat.le_of_not_lt hge⟩)
            have hsub : J ⊆ (J.filter fun j ↦ Disjoint (A hB.choose) (C j)) ∪
                (J.filter fun j ↦ Disjoint (B hB.choose) (D j)) := fun j hj ↦ by
              by_cases h1 : Disjoint (A hB.choose) (C j)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, ?_⟩)
                by_contra h2
                rcases Set.not_disjoint_iff.mp h1 with ⟨x', hx'A, hx'C⟩
                rcases Set.not_disjoint_iff.mp h2 with ⟨y', hy'B, hy'D⟩
                exact Bool.false_ne_true ((h0mono j x' hx'C y' hy'D).symm.trans
                  (h1mono hB.choose x' hx'A y' hy'B))
            have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hsplit := Finset.card_filter_add_card_filter_not
              (s := J) (p := fun j ↦ Disjoint (B hB.choose) (D j))
            have hJ'_card : (J.filter fun j ↦ ¬ Disjoint (B hB.choose) (D j)).card ≤ 2 ^ m := by
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
              omega
            refine reachLabel_auyTree h1mono h0mono m Icol _ hJ'_card x y (fun hxy ↦ ?_)
              (fun hxy ↦ ?_)
            · rcases hIcov hxy with ⟨i, hiI, hxi, hyi⟩
              exact ⟨i, Finset.mem_sdiff.mpr ⟨hiI, fun hir ↦ hA ⟨i, hir, hxi⟩⟩, hxi, hyi⟩
            · rcases hJcov hxy with ⟨j, hjJ, hxj, hyj⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, fun hd ↦
                Set.disjoint_left.mp hd hB.choose_spec.2 hyj⟩, hxj, hyj⟩
          · exact absurd hB.choose.2 hq
        · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, CommTree.reachLabel_leaf]
          cases hxy : f (x, y)
          · rfl
          · rcases hIcov hxy with ⟨i, hiI, hxi, hyi⟩
            by_cases hir : i ∈ Irow
            · exact absurd ⟨i, hir, hxi⟩ hA
            · exact absurd ⟨i, Finset.mem_sdiff.mpr ⟨hiI, hir⟩, hyi⟩ hB

/-- **Aho--Ullman--Yannakakis Upper Bound**: every Boolean function `f : X × Y → Bool` on finite
domains satisfies `detCommComplexity f ≤ 2 + 24 * nondetComm f false * nondetComm f true`. -/
theorem ahoUllmanYannakakis_det_le_nondet_prod {X Y : Type*} [Finite X] [Finite Y]
    (f : X × Y → Bool) :
    detCommComplexity f ≤ 2 + 24 * nondetComm f false * nondetComm f true := by
  classical
  rcases exists_isRectCover_rectCoverNum f true with ⟨A, B, h1mono, h1cov⟩
  rcases exists_isRectCover_rectCoverNum f false with ⟨C, D, h0mono, h0cov⟩
  let k₁ := rectCoverNum f true; let k₀ := rectCoverNum f false
  let n₁ := nondetComm f true; let n₀ := nondetComm f false
  by_cases hk0 : k₀ = 0
  · have hconst : ∀ p, f p = true := fun ⟨x, y⟩ ↦ by
      cases hxy : f (x, y)
      · rcases h0cov x y hxy with ⟨j, _, _⟩; exact Fin.elim0 (hk0 ▸ j)
      · rfl
    rw [detCommComplexity_eq_zero_of_const true hconst]; omega
  · by_cases hk1 : k₁ = 0
    · have hconst : ∀ p, f p = false := fun ⟨x, y⟩ ↦ by
        cases hxy : f (x, y)
        · rfl
        · rcases h1cov x y hxy with ⟨i, _, _⟩; exact Fin.elim0 (hk1 ▸ i)
      rw [detCommComplexity_eq_zero_of_const false hconst]; omega
    · by_cases hk0_1 : k₀ = 1
      · let P := if hJ : (Finset.univ : Finset (Fin (rectCoverNum f false))).Nonempty then
          singleZeroRectTree (C hJ.choose) (D hJ.choose) else CommTree.leaf true
        have hJ1 : (Finset.univ : Finset (Fin (rectCoverNum f false))).card ≤ 1 := by
          rw [Finset.card_univ, Fintype.card_fin]; exact hk0_1.le
        have hP : P.Computes f := fun x y ↦ by
          rw [CommTree.runGlobal_eq]; dsimp only [P]
          refine reachLabel_baseZeroCover h0mono hJ1 fun hxy ↦ ?_
          rcases h0cov x y hxy with ⟨j, hxj, hyj⟩; exact ⟨j, Finset.mem_univ j, hxj, hyj⟩
        have hd : P.depth ≤ 2 := by
          dsimp only [P]; split_ifs <;> [rw [depth_singleZeroRectTree]; simp]
        exact (detCommComplexity_le_of_computes hP).trans (by omega)
      · by_cases hk1_1 : k₁ = 1
        · let i₀ : Fin (rectCoverNum f true) := ⟨0, by dsimp only [k₁] at hk1_1; omega⟩
          let P := (singleZeroRectTree (A i₀) (B i₀)).mapLeaves (!·)
          have hP : P.Computes f := fun x y ↦ by
            rw [CommTree.runGlobal_eq, CommTree.reachLabel_mapLeaves]
            cases hxy : f (x, y)
            · cases hres : (singleZeroRectTree (A i₀) (B i₀)).reachLabel x y
              · rcases (reachLabel_singleZeroRectTree (A i₀) (B i₀) x y).mp hres with ⟨hx, hy⟩
                exact absurd (hxy.symm.trans (h1mono i₀ x hx y hy)) Bool.false_ne_true
              · rfl
            · rcases h1cov x y hxy with ⟨i, hxi, hyi⟩
              have hi : i = i₀ := Fin.ext (by have := i.2; dsimp only [k₁] at hk1_1; omega)
              subst hi
              simp [(reachLabel_singleZeroRectTree (A i₀) (B i₀) x y).mpr ⟨hxi, hyi⟩]
          have hd : P.depth = 2 := by rw [CommTree.depth_mapLeaves, depth_singleZeroRectTree]
          exact (detCommComplexity_le_of_computes hP).trans (by omega)
        · have hn1_pos : 1 ≤ n₁ := by
            have hclog := Nat.clog_mono_right 2 (show 2 ≤ rectCoverNum f true by
              dsimp only [k₁] at hk1 hk1_1; omega)
            have h2 : Nat.clog 2 2 = 1 := by decide
            change 1 ≤ Nat.clog 2 (rectCoverNum f true); rw [← h2]; exact hclog
          let P := auyTree A B C D n₀ Finset.univ Finset.univ
          have hJcard : (Finset.univ : Finset (Fin (rectCoverNum f false))).card ≤ 2 ^ n₀ := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact Nat.le_pow_clog (by norm_num) (rectCoverNum f false)
          have hP : P.Computes f := fun x y ↦ by
            rw [CommTree.runGlobal_eq]; dsimp only [P]
            refine reachLabel_auyTree h1mono h0mono n₀ Finset.univ Finset.univ hJcard x y
              (fun hxy ↦ let ⟨i, hx, hy⟩ := h1cov x y hxy; ⟨i, Finset.mem_univ i, hx, hy⟩)
              (fun hxy ↦ let ⟨j, hx, hy⟩ := h0cov x y hxy; ⟨j, Finset.mem_univ j, hx, hy⟩)
          have hdepth := depth_auyTree_le A B C D n₀ Finset.univ Finset.univ
          have hstep : (2 + n₁) * n₀ ≤ 24 * n₀ * n₁ :=
            (Nat.mul_le_mul_right n₀ (by omega : 2 + n₁ ≤ 24 * n₁)).trans (by ring : _ = _).le
          exact (detCommComplexity_le_of_computes hP).trans
            (hdepth.trans (Nat.add_le_add_left hstep 2))

/-- Non-vacuity witness for `rectCoverNum` and `nondetComm`: for the constant-`true` function on
`Bool × Bool`, `rectCoverNum = 1` at `true` and `0` at `false`. -/
theorem exists_rectCoverNum_witness :
    rectCoverNum (fun _ : Bool × Bool ↦ true) false = 0 ∧
      rectCoverNum (fun _ : Bool × Bool ↦ true) true = 1 := by
  refine ⟨Nat.eq_zero_of_le_zero (rectCoverNum_le_of_isRectCover (A := Fin.elim0) (B := Fin.elim0)
    ⟨fun i ↦ Fin.elim0 i, fun _ _ h ↦ absurd h.symm Bool.false_ne_true⟩), le_antisymm ?_ ?_⟩
  · exact rectCoverNum_le_of_isRectCover (k := 1) (A := fun _ ↦ Set.univ) (B := fun _ ↦ Set.univ)
      ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨0, trivial, trivial⟩⟩
  · rcases exists_isRectCover_rectCoverNum (fun _ : Bool × Bool ↦ true) true with ⟨_, _, _, hcov⟩
    rcases hcov false false rfl with ⟨i, _, _⟩
    exact Nat.pos_of_ne_zero fun h ↦ absurd i.2 (by simp [h])

/-! ### 5. Discrepancy Lower Bound and Hadamard Inner Product `IP_n` -/

/-- Signed discrepancy of a Boolean function `f` under distribution `μ` on a finite combinatorial
rectangle `A × B`: `|∑_{x ∈ A} ∑_{y ∈ B} μ(x, y) (-1)^{f(x, y)}|`. -/
noncomputable def rectDiscrepancy {X Y : Type*}
    (μ : PMF (X × Y)) (f : X × Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  |∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal * (if f (x, y) then (-1 : ℝ) else 1)|

/-- Definitional unfolding of `rectDiscrepancy`. -/
theorem rectDiscrepancy_def {X Y : Type*}
    (μ : PMF (X × Y)) (f : X × Y → Bool) (A : Finset X) (B : Finset Y) :
    rectDiscrepancy μ f A B =
      |∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal * (if f (x, y) then (-1 : ℝ) else 1)| := by
  unfold rectDiscrepancy; rfl

/-- `rectDiscrepancy` is always nonnegative. -/
theorem rectDiscrepancy_nonneg {X Y : Type*}
    (μ : PMF (X × Y)) (f : X × Y → Bool) (A : Finset X) (B : Finset Y) :
    0 ≤ rectDiscrepancy μ f A B := abs_nonneg _

/-- Maximum discrepancy of `f` under `μ` over all combinatorial rectangles `A × B`. -/
noncomputable def discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) : ℝ :=
  (Finset.univ : Finset (Finset X × Finset Y)).fold max 0
    (fun R ↦ rectDiscrepancy μ f R.1 R.2)

/-- Definitional unfolding of `discrepancy`. -/
theorem discrepancy_def {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) :
    discrepancy μ f =
      (Finset.univ : Finset (Finset X × Finset Y)).fold max 0
        (fun R ↦ rectDiscrepancy μ f R.1 R.2) := by
  unfold discrepancy; rfl

private lemma fold_max_le_iff {α : Type*} (s : Finset α) (g : α → ℝ) {c : ℝ} :
    s.fold max 0 g ≤ c ↔ 0 ≤ c ∧ ∀ a ∈ s, g a ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.fold_insert hb, max_le_iff, ih]
    exact ⟨fun ⟨hgb, hc0, hr⟩ ↦ ⟨hc0, fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ hgb) (hr a)⟩,
      fun ⟨hc0, ha⟩ ↦ ⟨ha b (Finset.mem_insert_self _ _), hc0,
        fun a h ↦ ha a (Finset.mem_insert_of_mem h)⟩⟩

/-- Discrepancy is always nonnegative. -/
theorem discrepancy_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) : 0 ≤ discrepancy μ f := by
  rw [discrepancy_def]
  exact ((fold_max_le_iff (Finset.univ : Finset (Finset X × Finset Y))
    (fun R ↦ rectDiscrepancy μ f R.1 R.2)).mp le_rfl).1

/-- Every rectangle discrepancy is bounded above by `discrepancy μ f`. -/
theorem rectDiscrepancy_le_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) (A : Finset X) (B : Finset Y) :
    rectDiscrepancy μ f A B ≤ discrepancy μ f := by
  rw [discrepancy_def]
  exact ((fold_max_le_iff (Finset.univ : Finset (Finset X × Finset Y))
    (fun R ↦ rectDiscrepancy μ f R.1 R.2)).mp le_rfl).2 (A, B) (Finset.mem_univ _)

/-- Upper-bound characterization of `discrepancy μ f`. -/
theorem discrepancy_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) {c : ℝ} :
    discrepancy μ f ≤ c ↔
      0 ≤ c ∧ ∀ (A : Finset X) (B : Finset Y), rectDiscrepancy μ f A B ≤ c := by
  rw [discrepancy_def, fold_max_le_iff]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun A B ↦ h (A, B) (Finset.mem_univ _)⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, fun R _ ↦ h R.1 R.2⟩⟩

private lemma one_sub_two_mul_distTreeError_le {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (T : CommunicationProtocolTree X Y Bool) (f : X × Y → Bool) :
    1 - 2 * distTreeError μ T f ≤ (T.numLeaves : ℝ) * discrepancy μ f := by
  classical
  have hbias : 1 - 2 * distTreeError μ T f =
      ∑ p : X × Y, (μ p).toReal *
        ((if T.reachLabel p.1 p.2 then (-1 : ℝ) else 1) * (if f p then (-1 : ℝ) else 1)) := by
    rw [distTreeError_def, ← PMF.sum_toReal_eq_one μ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      cases T.reachLabel p.1 p.2 <;> cases f p <;> simp <;> ring
  rw [hbias]
  let A : Fin T.numLeaves → Finset X := fun i ↦ Finset.univ.filter fun x ↦ x ∈ (T.leafRegions i).1
  let B : Fin T.numLeaves → Finset Y :=
    fun i ↦ Finset.univ.filter fun y ↦ y ∈ (T.leafRegions i).2.1
  have hpart_sum :
      (∑ p : X × Y, (μ p).toReal *
          ((if T.reachLabel p.1 p.2 then (-1 : ℝ) else 1) * (if f p then (-1 : ℝ) else 1))) =
        ∑ i : Fin T.numLeaves,
          (if (T.leafRegions i).2.2 then (-1 : ℝ) else 1) *
            ∑ x ∈ A i, ∑ y ∈ B i, (μ (x, y)).toReal * (if f (x, y) then (-1 : ℝ) else 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : X × Y ↦ T.leafIndex p.1 p.2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib : Finset.univ.filter (fun p : X × Y ↦ T.leafIndex p.1 p.2 = i) = A i ×ˢ B i := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, A, B]
      refine ⟨fun h ↦ by subst h; exact T.mem_leafRegions_leafIndex x y, fun ⟨hx, hy⟩ ↦ ?_⟩
      rcases T.existsUnique_leafRegions x y with ⟨i₀, _, huniq⟩
      exact (huniq _ (T.mem_leafRegions_leafIndex x y)).trans (huniq _ ⟨hx, hy⟩).symm
    rw [hfib, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [T.reachLabel_eq_of_mem_leafRegions (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2]; ring
  rw [hpart_sum]
  calc ∑ i : Fin T.numLeaves,
          (if (T.leafRegions i).2.2 then (-1 : ℝ) else 1) *
            ∑ x ∈ A i, ∑ y ∈ B i, (μ (x, y)).toReal * (if f (x, y) then (-1 : ℝ) else 1)
      ≤ ∑ i : Fin T.numLeaves, rectDiscrepancy μ f (A i) (B i) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hle := le_abs_self ((if (T.leafRegions i).2.2 then (-1 : ℝ) else 1) *
            ∑ x ∈ A i, ∑ y ∈ B i, (μ (x, y)).toReal * (if f (x, y) then (-1 : ℝ) else 1))
          have hsign : |if (T.leafRegions i).2.2 then (-1 : ℝ) else 1| = 1 := by
            cases (T.leafRegions i).2.2 <;> norm_num
          rw [abs_mul, hsign, one_mul] at hle; simpa [rectDiscrepancy_def] using hle
    _ ≤ ∑ _i : Fin T.numLeaves, discrepancy μ f :=
        Finset.sum_le_sum fun i _ ↦ rectDiscrepancy_le_discrepancy μ f (A i) (B i)
    _ = (T.numLeaves : ℝ) * discrepancy μ f := by simp

/-- **Discrepancy Lower Bound for Public-Coin Randomized Communication**: for any distribution `μ`
on `X × Y`, any Boolean function `f : X × Y → Bool` with `0 < discrepancy μ f`, and any
`0 ≤ ε < 1 / 2`, we have `log₂((1 - 2ε) / Disc_μ(f)) ≤ randCommComplexity f ε`. -/
theorem discrepancy_randomizedComm_lowerBound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X × Y → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hDisc : 0 < discrepancy μ f) :
    Real.logb 2 ((1 - 2 * ε) / discrepancy μ f) ≤ (randCommComplexity f ε : ℝ) := by
  classical
  rcases exists_tree_computes_eq_detCommComplexity f with ⟨P₀, hP₀, _⟩
  have hmem : HasPublicCoinDepth f ε (randCommComplexity f ε) := by
    rw [randCommComplexity_def]
    exact Nat.sInf_mem (s := {d | HasPublicCoinDepth f ε d})
      ⟨P₀.depth, hasPublicCoinDepth_of_det_tree hε0 hP₀⟩
  rcases hmem with ⟨R, hFin, π, hdepth, hErr⟩
  rw [PublicCoinProtocolTree.computesWithError_iff] at hErr
  have havg_err : ∑ r : R, (π.dist r).toReal * distTreeError μ (π.tree r) f ≤ ε := by
    have hswap : ∑ r : R, (π.dist r).toReal * distTreeError μ (π.tree r) f =
        ∑ p : X × Y, (μ p).toReal *
          (∑ r : R, if (π.tree r).reachLabel p.1 p.2 ≠ f p then (π.dist r).toReal else 0) := by
      calc ∑ r : R, (π.dist r).toReal * distTreeError μ (π.tree r) f
          = ∑ r : R, ∑ p : X × Y, (π.dist r).toReal *
              (if (π.tree r).reachLabel p.1 p.2 = f p then 0 else (μ p).toReal) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [distTreeError_def, Finset.mul_sum]
        _ = ∑ p : X × Y, ∑ r : R, (π.dist r).toReal *
              (if (π.tree r).reachLabel p.1 p.2 = f p then 0 else (μ p).toReal) := Finset.sum_comm
        _ = ∑ p : X × Y, (μ p).toReal *
              (∑ r : R, if (π.tree r).reachLabel p.1 p.2 ≠ f p then (π.dist r).toReal else 0) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by
              by_cases h : (π.tree r).reachLabel p.1 p.2 = f p <;> simp [h, mul_comm]
    rw [hswap]
    calc ∑ p : X × Y, (μ p).toReal *
            (∑ r : R, if (π.tree r).reachLabel p.1 p.2 ≠ f p then (π.dist r).toReal else 0)
        ≤ ∑ p : X × Y, (μ p).toReal * ε := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hp := hErr p.1 p.2; rwa [pmf_toOuterMeasure_toReal_eq_sum] at hp
      _ = ε := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]
  have hmain : 1 - 2 * ε ≤ (2 : ℝ) ^ randCommComplexity f ε * discrepancy μ f := by
    calc 1 - 2 * ε
        ≤ 1 - 2 * (∑ r : R, (π.dist r).toReal * distTreeError μ (π.tree r) f) := by linarith
      _ = (∑ r : R, (π.dist r).toReal) -
            ∑ r : R, (π.dist r).toReal * (2 * distTreeError μ (π.tree r) f) := by
          rw [PMF.sum_toReal_eq_one π.dist, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : R, (π.dist r).toReal * (1 - 2 * distTreeError μ (π.tree r) f) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ ∑ r : R, (π.dist r).toReal * ((2 : ℝ) ^ randCommComplexity f ε * discrepancy μ f) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h2 : ((π.tree r).numLeaves : ℝ) ≤ (2 : ℝ) ^ randCommComplexity f ε := by
            exact_mod_cast (π.tree r).numLeaves_le_two_pow.trans
              (Nat.pow_le_pow_right (by norm_num) (hdepth r))
          exact (one_sub_two_mul_distTreeError_le μ (π.tree r) f).trans
            (mul_le_mul_of_nonneg_right h2 (discrepancy_nonneg μ f))
      _ = (2 : ℝ) ^ randCommComplexity f ε * discrepancy μ f := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one π.dist, one_mul]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (by linarith) hDisc) ((div_le_iff₀ hDisc).mpr hmain)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- Inner product modulo `2` (`IP_n`) on pairs of `n`-bit Boolean strings. -/
def innerProductBool (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) : Bool :=
  @Finset.fold (Fin n) Bool Bool.xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false
    (fun i ↦ p.1 i && p.2 i) Finset.univ

/-- Definitional unfolding of `innerProductBool`. -/
theorem innerProductBool_def (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    innerProductBool n p =
      @Finset.fold (Fin n) Bool Bool.xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false
        (fun i ↦ p.1 i && p.2 i) Finset.univ := by
  unfold innerProductBool; rfl

/-- Evaluation of `innerProductBool` at `n = 0`. -/
@[simp, grind =]
theorem innerProductBool_zero (p : (Fin 0 → Bool) × (Fin 0 → Bool)) :
    innerProductBool 0 p = false := by
  rw [innerProductBool_def]; simp [Finset.univ_eq_empty, @Finset.fold_empty]

/-- Symmetry of `innerProductBool`. -/
theorem innerProductBool_symm (n : ℕ) (x y : Fin n → Bool) :
    innerProductBool n (x, y) = innerProductBool n (y, x) := by
  rw [innerProductBool_def, innerProductBool_def]
  congr 1; funext i; exact Bool.and_comm (x i) (y i)

/-- On the all-`false` input pair, `innerProductBool` evaluates to `false`. -/
@[simp, grind =]
theorem innerProductBool_false_false (n : ℕ) :
    innerProductBool n (fun _ ↦ false, fun _ ↦ false) = false := by
  rw [innerProductBool_def]
  exact (fun s : Finset (Fin n) ↦ Finset.induction_on s rfl fun a s ha ih ↦ by
    rw [@Finset.fold_insert _ _ _ ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ _ _ _ _ _ ha, ih]; rfl
    : ∀ s : Finset (Fin n),
        @Finset.fold (Fin n) Bool Bool.xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false
          (fun _ ↦ false) s = false) Finset.univ

private lemma sign_fold_xor {α : Type*} (s : Finset α) (g : α → Bool) :
    (if @Finset.fold α Bool Bool.xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false g s
      then (-1 : ℝ) else 1) = ∏ i ∈ s, (if g i then (-1 : ℝ) else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@Finset.fold_empty]
  | insert a s ha ih =>
    rw [@Finset.fold_insert _ _ _ ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ _ _ _ _ _ ha,
      Finset.prod_insert ha, ← ih]
    cases g a <;> cases @Finset.fold α Bool Bool.xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false g s <;>
      norm_num

private lemma sign_innerProductBool (n : ℕ) (x y : Fin n → Bool) :
    (if innerProductBool n (x, y) then (-1 : ℝ) else 1) =
      ∏ i : Fin n, (if x i && y i then (-1 : ℝ) else 1) := by
  rw [innerProductBool_def]; exact sign_fold_xor Finset.univ fun i ↦ x i && y i

private lemma hadamard_row_orthogonality (n : ℕ) (x₁ x₂ : Fin n → Bool) :
    (∑ y : Fin n → Bool,
        (if innerProductBool n (x₁, y) then (-1 : ℝ) else 1) *
          (if innerProductBool n (x₂, y) then (-1 : ℝ) else 1)) =
      if x₁ = x₂ then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ y : Fin n → Bool,
      (if innerProductBool n (x₁, y) then (-1 : ℝ) else 1) *
        (if innerProductBool n (x₂, y) then (-1 : ℝ) else 1) =
      ∏ i : Fin n,
        ((if x₁ i && y i then (-1 : ℝ) else 1) * (if x₂ i && y i then (-1 : ℝ) else 1)) :=
    fun y ↦ by rw [sign_innerProductBool, sign_innerProductBool, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    (if x₁ i && b then (-1 : ℝ) else 1) * (if x₂ i && b then (-1 : ℝ) else 1))]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, (if x₁ i && b then (-1 : ℝ) else 1) * (if x₂ i && b then (-1 : ℝ) else 1)) =
        if x₁ i = x₂ i then (2 : ℝ) else 0 := fun i ↦ by cases x₁ i <;> cases x₂ i <;> norm_num
  simp_rw [hcoord]
  by_cases heq : x₁ = x₂
  · subst heq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hex : ∃ i : Fin n, x₁ i ≠ x₂ i := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)

/-- **Lindsey's Lemma** for the Sylvester--Hadamard inner-product matrix: for all subsets
`A, B ⊆ {0, 1}^n`, `(∑_{x ∈ A} ∑_{y ∈ B} (-1)^{IP_n(x, y)})^2 ≤ |A| · |B| · 2^n`. -/
theorem lindsey_innerProductBool (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ n := by
  rw [Finset.sum_comm]
  have hcs := sq_sum_le_card_mul_sum_sq (s := B)
    (f := fun y ↦ ∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1))
  have hall : (∑ y ∈ B, (∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2) ≤
      ∑ y : Fin n → Bool, (∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hnorm :
      (∑ y : Fin n → Bool, (∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2) =
        (A.card : ℝ) * (2 : ℝ) ^ n := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ x₁ ∈ A, ∑ y : Fin n → Bool, ∑ x₂ ∈ A,
            (if innerProductBool n (x₁, y) then (-1 : ℝ) else 1) *
              (if innerProductBool n (x₂, y) then (-1 : ℝ) else 1)
        = ∑ x₁ ∈ A, ∑ x₂ ∈ A, ∑ y : Fin n → Bool,
            (if innerProductBool n (x₁, y) then (-1 : ℝ) else 1) *
              (if innerProductBool n (x₂, y) then (-1 : ℝ) else 1) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x₁ ∈ A, ∑ x₂ ∈ A, (if x₁ = x₂ then (2 : ℝ) ^ n else 0) :=
          Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
            hadamard_row_orthogonality n x₁ x₂
      _ = (A.card : ℝ) * (2 : ℝ) ^ n := by simp_rw [Finset.sum_ite_eq]; simp
  calc (∑ y ∈ B, ∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2
      ≤ (B.card : ℝ) * ∑ y ∈ B,
          (∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2 := hcs
    _ ≤ (B.card : ℝ) * ∑ y : Fin n → Bool,
          (∑ x ∈ A, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hall (Nat.cast_nonneg _)
    _ = (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ n := by rw [hnorm]; ring

/-- Uniform-distribution discrepancy upper bound for `IP_n`:
`discrepancy (Computability.uniformPMF _) (innerProductBool n) ≤ 2 ^ (-n / 2)`. -/
theorem discrepancy_innerProductBool_le (n : ℕ) :
    discrepancy (Computability.uniformPMF ((Fin n → Bool) × (Fin n → Bool)))
        (innerProductBool n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [discrepancy_le_iff]; refine ⟨by positivity, fun A B ↦ ?_⟩
  let μ := Computability.uniformPMF ((Fin n → Bool) × (Fin n → Bool))
  have hcard_dom : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 2 ^ n * 2 ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hμ_val : ∀ p, (μ p).toReal = ((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ := fun p ↦ by
    rw [Computability.uniformPMF_apply, hcard_dom, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast; rfl
  have hrect : rectDiscrepancy μ (innerProductBool n) A B =
      ((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
        |∑ x ∈ A, ∑ y ∈ B, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)| := by
    rw [rectDiscrepancy_def]; simp_rw [hμ_val, ← Finset.mul_sum]
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hA : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle := Finset.card_le_univ A
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle; exact_mod_cast hle
  have hB : (B.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle := Finset.card_le_univ B
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle; exact_mod_cast hle
  have hsq_le : (rectDiscrepancy μ (innerProductBool n) A B) ^ 2 ≤
      ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by
    have hrhs : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrhs, hrect, mul_pow, sq_abs]
    have hcard_prod : (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc (((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹) ^ 2 *
            (∑ x ∈ A, ∑ y ∈ B, (if innerProductBool n (x, y) then (-1 : ℝ) else 1)) ^ 2
        ≤ (((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ((lindsey_innerProductBool n A B).trans hcard_prod)
            (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ := by field_simp [hpos2.ne']
  nlinarith [rectDiscrepancy_nonneg μ (innerProductBool n) A B,
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℝ) / 2)]

/-- Uniform-distribution discrepancy of `IP_n` is strictly positive. -/
theorem discrepancy_innerProductBool_pos (n : ℕ) :
    0 < discrepancy (Computability.uniformPMF ((Fin n → Bool) × (Fin n → Bool)))
      (innerProductBool n) := by
  let μ := Computability.uniformPMF ((Fin n → Bool) × (Fin n → Bool))
  let z : Fin n → Bool := fun _ ↦ false
  have hle := rectDiscrepancy_le_discrepancy μ (innerProductBool n) {z} {z}
  have hval : rectDiscrepancy μ (innerProductBool n) {z} {z} =
      ((Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ))⁻¹ := by
    rw [rectDiscrepancy_def]; simp [μ, z, Computability.uniformPMF_apply, abs_of_nonneg]
  have hpos : 0 < ((Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ))⁻¹ := by
    have : 0 < Fintype.card ((Fin n → Bool) × (Fin n → Bool)) := Fintype.card_pos; positivity
  linarith

/-- **Randomized Communication Lower Bound for Inner Product `IP_n`**: for every `n : ℕ` and
`0 ≤ ε < 1 / 2`, `n / 2 + log₂(1 - 2ε) ≤ randCommComplexity (innerProductBool n) ε`. -/
theorem randCommComplexity_innerProductBool_lowerBound (n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 2 + Real.logb 2 (1 - 2 * ε) ≤
      (randCommComplexity (innerProductBool n) ε : ℝ) := by
  let μ := Computability.uniformPMF ((Fin n → Bool) × (Fin n → Bool))
  have hDiscPos := discrepancy_innerProductBool_pos n
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hpowPos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
  have hlog_le : Real.logb 2 ((1 - 2 * ε) / (2 : ℝ) ^ (-(n : ℝ) / 2)) ≤
      Real.logb 2 ((1 - 2 * ε) / discrepancy μ (innerProductBool n)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos h12 hpowPos)
      (div_le_div_of_nonneg_left h12.le hDiscPos (discrepancy_innerProductBool_le n))
  have hlog_eq : Real.logb 2 ((1 - 2 * ε) / (2 : ℝ) ^ (-(n : ℝ) / 2)) =
      (n : ℝ) / 2 + Real.logb 2 (1 - 2 * ε) := by
    rw [Real.logb_div h12.ne' hpowPos.ne', Real.logb_rpow (by norm_num) (by norm_num)]; ring
  rw [← hlog_eq]
  exact hlog_le.trans (discrepancy_randomizedComm_lowerBound μ (innerProductBool n) hε0 hε hDiscPos)

end Computability.RazborovYaoKleene

end
